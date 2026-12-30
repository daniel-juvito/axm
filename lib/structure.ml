(* Algebraic structures (section 15): sets with operations, and the laws they
   must follow. A law is a type and a predicate, as in proof(T, law), so
   Subtype decides about it. The predicates are written in axm, and the
   interpreter and the checker run the same code. *)

(* A theorem is used where it says something about the same values. *)
let given = Parser.file "" "fn(x, if(p(x), q(x), true))"

let not_proven what =
  if what <> "" then "this proof has a gap: " ^ what
  else "this proof has a gap" ^ match !Subtype.progress with Some s -> ": " ^ s | None -> ""

let open_claim name laws =
  Printf.sprintf "the claim %s is not proven: %s; a `proof` of that, before this claim, can help" name laws

(* Why f(x, y, z) or sum(f, xs) means nothing, if f is claimed to be associative
   or transitive on a type that does not have all of x, y and z. *)
let outside_claim how count =
  match how with
  | `Sum -> "`sum` needs a monoid, but the elements are not in the type of the claim"
  | `Chain -> Printf.sprintf "%d arguments are in a chain, but they are not in the type of the claim" count
  | `Fold -> Printf.sprintf "%d arguments are folded, but they are not in the type of the claim" count

let not_in_domain v domain laws = Printf.sprintf "%s is not proven to be in the domain %s%s" v domain laws

let lift_not_proven = "`lift`: it is not proven that this function gives the same result for equal classes"

let false_step = "a step of this proof is false"
let false_assumption why = "this assumption is false" ^ if why = "" then "" else ": " ^ why
let assumed = "this is an assumption, not an axiom: nothing proves it"
let not_a_theorem v = "`assumptions` expects a Theorem, got " ^ v

(* How a Theorem is written *)
let theorem_name ~assumed count =
  if assumed then "Assumption"
  else if count = 0 then "Theorem"
  else Printf.sprintf "Theorem with %d assumption%s" count (if count = 1 then "" else "s")

(* What a proof does with the theorems that need assumptions: those that it can
   do without are left out. [ask] tries it with some of them. The result is the
   ones that are left, and the answer with these. *)
let least ask theorems =
  let rec go kept proven = function
    | [] -> (kept, match proven with Some answer -> answer | None -> ask kept)
    | thm :: rest -> (
      match ask (kept @ rest) with
      | `Proven as answer -> go kept (Some answer) rest
      | _ -> go (kept @ [ thm ]) None rest)
  in
  go [] None theorems

let no_step v = "a step of a proof is a claim or a Theorem, got " ^ v


(* What shows that two functions differ: one value, for which they give different
   results. Several steps are the parts of a tuple. *)
let is_value is_theorem steps = steps <> [] && not (List.exists is_theorem steps)

let no_difference ~at ~result = Printf.sprintf "both functions give %s for %s, so that does not show a difference" result at

type law = {
  about : string;
  sets : string list;  (* it is about one value of each of these *)
  test : Ast.t;  (* a function of these values; S, op and e are around it *)
  detail : Ast.t option;
      (* for a law about morphisms, where the values are objects: a function of
         them that gives the type of the morphisms and what must hold *)
  broken : string -> string;  (* what to say, given a counterexample *)
}

let parse source =
  Parser.file "" source

let law about sets source broken =
  { about; sets; test = parse source; detail = None; broken }

(* The laws of one operation on [set]. [the] says which one it is, if there
   are more. *)
type operation = { set : string; op : string; e : string; the : string }

let of_ o = if o.the = "" then "" else " of the " ^ o.the
let it o = if o.the = "" then "it" else "the " ^ o.the

(* @ is the set, $ the operation, and # its identity. *)
let fill o source =
  let put c x s = String.concat x (String.split_on_char c s) in
  put '@' o.set (put '$' o.op (put '#' o.e source))

let closed o =
  let it = if o.the = "" then "the operation" else it o in
  law (it ^ " stays in the set") [ o.set; o.set ] (fill o "fn((x, y), has(@, $(x, y)))")
    (( ^ ) (it ^ " leaves the set for "))

let associative o =
  law ("associativity" ^ of_ o) [ o.set; o.set; o.set ]
    (fill o "fn((x, y, z), =($($(x, y), z), $(x, $(y, z))))")
    (( ^ ) (it o ^ " is not associative for "))

let member o =
  law ("the identity" ^ of_ o ^ " is in the set") [] (fill o "fn(_, has(@, #))")
    (fun _ -> "the identity" ^ of_ o ^ " is not in the set")

let neutral o =
  law ("the identity" ^ of_ o ^ " is neutral") [ o.set ]
    (fill o "fn(x, and(=($(#, x), x), =($(x, #), x)))")
    (( ^ ) ("the identity" ^ of_ o ^ " is not neutral for "))

let inverses o =
  law ("inverses" ^ of_ o) [ o.set ]
    (fill o "fn(x, not(sub(inter(@, fn(y, =($(x, y), #))), {})))")
    (( ^ ) ("there is no inverse" ^ of_ o ^ " for "))

let commutative o =
  law ("commutativity" ^ of_ o) [ o.set; o.set ] (fill o "fn((x, y), =($(x, y), $(y, x)))")
    (( ^ ) (it o ^ " is not commutative for "))

let transitive =
  law "transitivity" [ "S"; "S"; "S" ] "fn((x, y, z), or(not(and(rel(x, y), rel(y, z))), rel(x, z)))"
    (( ^ ) "it is not transitive for ")

let equivalence =
  [ law "reflexivity" [ "S" ] "fn(x, rel(x, x))" (( ^ ) "it is not reflexive for ");
    law "symmetry" [ "S"; "S" ] "fn((x, y), or(not(rel(x, y)), rel(y, x)))"
      (( ^ ) "it is not symmetric for ");
    transitive ]

let semigroup o = [ closed o; associative o ]
let monoid o = semigroup o @ [ member o; neutral o ]

(* The lists over a type are the free monoid on it: joining lists is
   associative, and [] is neutral. Subtype proves it only for elements that `=`
   can compare, so it is known here.
   [elements] tells whether a part is what it is in that monoid. *)
let is_free law ~elements parts =
  let known = [ (closed, [ "S"; "op" ]); (associative, [ "S"; "op" ]); (member, [ "S"; "e" ]); (neutral, [ "S"; "op"; "e" ]) ] in
  let o = { set = "S"; op = "op"; e = "e"; the = "" } in
  List.exists
    (fun (l, needs) ->
      (l o).about = law.about
      && List.for_all (fun x -> match List.assoc_opt x parts with Some v -> elements (x, v) | None -> false) needs)
    known

(* The two operations of a ring on [set]. What it holds is called [of_what], if
   there are other operations. *)
let additions set of_what = { set; op = "add"; e = "zero"; the = "addition" ^ of_what }
let multiplications set of_what = { set; op = "mul"; e = "one"; the = "multiplication" ^ of_what }

let distributive mul =
  law ("distributivity" ^ of_ mul) [ mul.set; mul.set; mul.set ]
    "fn((x, y, z), and(=(mul(x, add(y, z)), add(mul(x, y), mul(x, z))), \
     =(mul(add(x, y), z), add(mul(x, z), mul(y, z)))))"
    (( ^ ) (it mul ^ " is not distributive for "))

let absorbing mul =
  law "zero times anything is zero" [ mul.set ]
    "fn(x, and(=(mul(zero, x), zero), =(mul(x, zero), zero)))"
    (( ^ ) "zero times it is not zero for ")

let different =
  law "zero is not one" [] "fn(_, ≠(zero, one))" (fun _ -> "zero and one are the same")

(* With the laws of a ring, the rest of what makes the multiplication a group
   without zero follows: if x and y have inverses, x * y is not zero. *)
let divisible mul =
  law ("inverses" ^ of_ mul) [ mul.set ]
    (fill mul "fn(x, or(=(x, zero), not(sub(inter(@, fn(y, =(mul(x, y), one))), {}))))")
    (( ^ ) ("there is no inverse" ^ of_ mul ^ " for "))

let group o = monoid o @ [ inverses o ]
let abelian o = group o @ [ commutative o ]

let semiring add mul =
  monoid add @ [ commutative add ] @ monoid mul @ [ distributive mul; absorbing mul ]

let ring add mul = semiring add mul @ [ inverses add ]
let field add mul = ring add mul @ [ commutative mul; different; divisible mul ]

(* The elements of S are the vectors, and those of R the scalars. *)
let scaling =
  [ law "scaling stays in the set" [ "R"; "S" ] "fn((r, v), has(S, scale(r, v)))"
      (( ^ ) "scaling leaves the set for ");
    law "scaling a sum of vectors" [ "R"; "S"; "S" ]
      "fn((r, v, w), =(scale(r, op(v, w)), op(scale(r, v), scale(r, w))))"
      (( ^ ) "scaling a sum of vectors is not the sum of the scaled vectors for ");
    law "scaling by a sum" [ "R"; "R"; "S" ]
      "fn((r, s, v), =(scale(add(r, s), v), op(scale(r, v), scale(s, v))))"
      (( ^ ) "scaling by a sum is not the sum of the scaled vectors for ");
    law "scaling by a product" [ "R"; "R"; "S" ]
      "fn((r, s, v), =(scale(mul(r, s), v), scale(r, scale(s, v))))"
      (( ^ ) "scaling by a product is not scaling twice for ");
    law "scaling by one" [ "S" ] "fn(v, =(scale(one, v), v))"
      (( ^ ) "scaling by one changes ") ]

(* A monoid (S, mul, e) acts on a set of states X by act. From the right, a
   word is read from its first letter on: act(act(x, a), b) is act(x, mul(a,
   b)), which is what foldl(act) does. From the left it is the other way round,
   as in foldr(act). *)
let acting right =
  let m = { set = "S"; op = "mul"; e = "e"; the = "monoid" } in
  let side = if right then "act(x, a)" else "act(a, x)" in
  let sets = if right then [ "X"; "S" ] else [ "S"; "X" ] in
  let pair = if right then "(x, a)" else "(a, x)" in
  monoid m
  @ [ law "acting stays in the set of states" sets (Printf.sprintf "fn(%s, has(X, %s))" pair side)
        (( ^ ) "acting leaves the set of states for ");
      law "acting by the identity" [ "X" ]
        (if right then "fn(x, =(act(x, e), x))" else "fn(x, =(act(e, x), x))")
        (( ^ ) "acting by the identity changes ");
      (if right then
         law "acting twice" [ "X"; "S"; "S" ] "fn((x, a, b), =(act(act(x, a), b), act(x, mul(a, b))))"
           (( ^ ) "acting by a and then by b is not acting by mul(a, b) for ")
       else
         law "acting twice" [ "S"; "S"; "X" ] "fn((a, b, x), =(act(a, act(b, x)), act(mul(a, b), x)))"
           (( ^ ) "acting by b and then by a is not acting by mul(a, b) for ")) ]

(* What Builtins asks about a function f, see Subtype.maps_into. *)
let gives = parse "fn(x, has(b, f(x)))"
let defined = parse "fn(x, snd(f(x), true))"
let inverts = parse "fn(y, =(op(x, y), e))"
let in_class = parse "fn(y, and(S(y), r(x, y)))"
let same_relation = parse "fn((x, y), =(r(x, y), s(x, y)))"
let pointwise = parse "fn((f, g), sub(a, fn(x, same(f(x), g(x)))))"

(* same(T) says when two morphisms of type T are the same, see
   Builtins.same_in. *)

(* For all objects of the first category, all morphisms of [homs] pass
   [test]. *)
let arrows ?(set = "Obj") about objects homs test broken =
  let over = Printf.sprintf "fn((%s), %s)" (String.concat ", " objects) in
  { about; sets = List.map (fun _ -> set) objects;
    test = parse (over (Printf.sprintf "sub(%s, %s)" homs test));
    detail = Some (parse (over (Printf.sprintf "(%s, %s)" homs test))); broken }

(* comp(f, g) is g first, and then f. The parts of the category end with [n],
   which is where the $ is, and [which] says which category it is. *)
let category ?(n = "") ?(which = "") () =
  let set = "Obj" ^ n and at s = String.concat n (String.split_on_char '$' s) in
  let arrows about objects homs test = arrows ~set (about ^ which) objects (at homs) (at test) in
  [ law ("the identities" ^ which ^ " are morphisms") [ set ]
      (at "fn(a, has(Hom$(a, a), id$(a)))")
      (fun v -> "the identity" ^ which ^ " is not a morphism from " ^ v ^ " to itself");
    arrows "the composition of two morphisms is a morphism" [ "a"; "b"; "c" ]
      "×(Hom$(b, c), Hom$(a, b))" "fn((f, g), has(Hom$(a, c), comp$(f, g)))"
      (( ^ ) ("the composition" ^ which ^ " is not a morphism for "));
    arrows "neutral identities" [ "a"; "b" ] "Hom$(a, b)"
      "fn(f, and(same(Hom$(a, b))(comp$(id$(b), f), f), same(Hom$(a, b))(comp$(f, id$(a)), f)))"
      (( ^ ) ("the identity" ^ which ^ " is not neutral for "));
    arrows "associativity" [ "a"; "b"; "c"; "d" ] "×(Hom$(c, d), Hom$(b, c), Hom$(a, b))"
      "fn((f, g, h), same(Hom$(a, d))(comp$(comp$(f, g), h), comp$(f, comp$(g, h))))"
      (( ^ ) ("the composition" ^ which ^ " is not associative for ")) ]

let categories =
  category ~which:" in the first category" ()
  @ category ~n:"2" ~which:" in the second category" ()

(* From the first category to the second. @ is the map of the objects, and $
   that of the morphisms. *)
let functor_ f fmap =
  let fill s =
    String.concat f (String.split_on_char '@' (String.concat fmap (String.split_on_char '$' s)))
  in
  [ law (f ^ " gives objects") [ "Obj" ] (fill "fn(a, has(Obj2, @(a)))")
      (( ^ ) (f ^ " does not give an object for "));
    arrows (fmap ^ " gives morphisms") [ "a"; "b" ] "Hom(a, b)"
      (fill "fn(f, has(Hom2(@(a), @(b)), $(f)))")
      (( ^ ) (fmap ^ " does not give a morphism for "));
    law (fmap ^ " keeps the identities") [ "Obj" ] (fill "fn(a, same(Hom2(@(a), @(a)))($(id(a)), id2(@(a))))")
      (( ^ ) (fmap ^ " does not keep the identity of "));
    arrows (fmap ^ " keeps the composition") [ "a"; "b"; "c" ] "×(Hom(b, c), Hom(a, b))"
      (fill "fn((f, g), same(Hom2(@(a), @(c)))($(comp(f, g)), comp2($(f), $(g))))")
      (( ^ ) (fmap ^ " does not keep the composition for ")) ]

let natural =
  [ law "η gives morphisms" [ "Obj" ] "fn(a, has(Hom2(F(a), G(a)), η(a)))"
      (( ^ ) "η does not give a morphism for ");
    arrows "naturality" [ "a"; "b" ] "Hom(a, b)"
      "fn(f, same(Hom2(F(a), G(b)))(comp2(η(b), fmap(f)), comp2(gmap(f), η(a))))" (( ^ ) "η is not natural for ") ]

(* ---- functions between two sets (section 16) ---- *)

(* [f] goes from [a] to [b]. *)
let into f a b =
  law (f ^ " gives members of " ^ b) [ a ] (Printf.sprintf "fn(x, has(%s, %s(x)))" b f)
    (( ^ ) (Printf.sprintf "%s does not give a member of %s for " f b))

(* [g] after [f] changes nothing in [a]. *)
let undoes g f a =
  law (Printf.sprintf "%s undoes %s" g f) [ a ] (Printf.sprintf "fn(x, same(%s)(%s(%s(x)), x))" a g f)
    (( ^ ) (Printf.sprintf "%s does not undo %s for " g f))

let one_to_one =
  law "different members give different results" [ "A"; "A" ]
    "fn((x, y), or(not(same(B)(f(x), f(y))), same(A)(x, y)))" (( ^ ) "f gives the same for both parts of ")

let injective = [ into "f" "A" "B"; one_to_one ]
let surjective = [ into "f" "A" "B"; into "g" "B" "A"; undoes "f" "g" "B" ]
let iso = [ into "f" "A" "B"; into "g" "B" "A"; undoes "g" "f" "A"; undoes "f" "g" "B" ]

(* ---- the category Axm ---- *)

(* Its morphisms, their composition, and the identities. The objects are all
   types. *)
let axm = List.map parse [ "fn((a, b), →(a, b))"; "."; "fn(a, id)" ]

(* A law about all types that is not proven may be false for some of these.
   [inside] is as in [check], and [fails] is for a law without morphisms. *)
let try_types law ~inside ~fails =
  let set vs = Value.Map (Value.make_map (List.map (fun v -> (v, Value.ready (Value.Bool true))) vs)) in
  let types = [ set [ Value.int 0; Value.int 1 ]; set [ Value.Bool false; Value.Bool true ] ] in
  let rec choices = function
    | 0 -> [ [] ]
    | n -> List.concat_map (fun t -> List.map (List.cons t) (choices (n - 1))) types
  in
  let broken v =
    match law.detail with
    | Some e -> (match inside e v with `Not _ -> true | _ -> false)
    | None -> fails v
  in
  let pack = function [ v ] -> v | vs -> Value.Tuple vs in
  match Subtype.altogether (fun () -> List.find_opt broken (List.map pack (choices (List.length law.sets)))) with
  | Some v -> `Not v
  | None -> `Undecided

(* ---- the structures ---- *)

(* What a structure is made of. A module has an Abelian group and a ring. *)
type part = One of string | Several of string * string list

(* The parts, and the laws. *)
let all =
  let one = { set = "S"; op = "op"; e = "e"; the = "" } in
  let add = additions "S" "" and mul = multiplications "S" "" in
  let ones = List.map (fun x -> One x) in
  let ring_parts = [ "add"; "zero"; "mul"; "one" ] in
  let vectors = { one with the = "addition of vectors" } in
  let plus = additions "R" " of scalars" and times = multiplications "R" " of scalars" in
  let over =
    [ Several ("group of vectors", [ "S"; "op"; "e" ]); Several ("ring of scalars", "R" :: ring_parts); One "scale" ]
  in
  let between =
    [ Several ("first category", [ "Obj"; "Hom"; "comp"; "id" ]);
      Several ("second category", [ "Obj2"; "Hom2"; "comp2"; "id2" ]) ]
  in
  [ ("Transitive", (ones [ "S"; "rel" ], [ transitive ]));
    ("Equivalence", (ones [ "S"; "rel" ], equivalence));
    ("Magma", (ones [ "S"; "op" ], [ closed one ]));
    ("Semigroup", (ones [ "S"; "op" ], semigroup one));
    ("Monoid", (ones [ "S"; "op"; "e" ], monoid one));
    ("Group", (ones [ "S"; "op"; "e" ], group one));
    ("Abelian", (ones [ "S"; "op"; "e" ], abelian one));
    ("Semiring", (ones ("S" :: ring_parts), semiring add mul));
    ("Ring", (ones ("S" :: ring_parts), ring add mul));
    ("Field", (ones ("S" :: ring_parts), field add mul));
    ("Module", (over, abelian vectors @ ring plus times @ scaling));
    ("VectorSpace", (over, abelian vectors @ field plus times @ scaling));
    ("Category", (ones [ "Obj"; "Hom"; "comp"; "id" ], category ()));
    ("Functor", (between @ ones [ "F"; "fmap" ], categories @ functor_ "F" "fmap"));
    ( "NatTrans",
      ( between
        @ [ Several ("first functor", [ "F"; "fmap" ]); Several ("second functor", [ "G"; "gmap" ]);
            One "η" ],
        categories @ functor_ "F" "fmap" @ functor_ "G" "gmap" @ natural ) );
    ("RightAction", (One "X" :: Several ("monoid", [ "S"; "mul"; "e" ]) :: ones [ "act" ], acting true));
    ("LeftAction", (One "X" :: Several ("monoid", [ "S"; "mul"; "e" ]) :: ones [ "act" ], acting false));
    ("injective", (ones [ "A"; "B"; "f" ], injective));
    ("surjective", (ones [ "A"; "B"; "f"; "g" ], surjective));
    ("iso", (ones [ "A"; "B"; "f"; "g" ], iso)) ]

(* ---- structures of one type ---- *)

(* The first five have one operation, and the others have two. Every one is also
   the ones before it with as many operations. *)
type kind = Magma | Semigroup | Monoid | Group | Abelian | Semiring | Ring | Field

let kinds =
  [ ("Magma", Magma); ("Semigroup", Semigroup); ("Monoid", Monoid); ("Group", Group);
    ("Abelian", Abelian); ("Semiring", Semiring); ("Ring", Ring); ("Field", Field) ]

let has_identity kind = kind >= Monoid
let has_two kind = kind >= Semiring

(* Small structures, to find out that a law about all of them is false. Each
   one comes with its kind and with how to write it. *)
let examples =
  lazy
    (let set vs = Value.Map (Value.make_map (List.map (fun v -> (v, Value.ready (Value.Bool true))) vs)) in
     let numbers n = List.init n Value.int in
     let write v = Value.show (fun t -> match t.state with Done v -> Some v | _ -> None) v in
     let function_ op =
         match (parse op).node with
         | Fn (params, body) ->
           Value.Closure { params; body; env = { modul = Subtype.no_module; vars = [] }; folds = [] }
         | _ -> assert false
     in
     (* [parts] are the operations, each with its identity if it has one. *)
     let example kind vs parts =
       let values = List.concat_map (fun (op, e) -> function_ op :: Option.to_list e) parts in
       let written = List.concat_map (fun (op, e) -> op :: List.map write (Option.to_list e)) parts in
       ( kind, Value.Tuple (set vs :: values),
         Printf.sprintf "({%s}, %s)" (String.concat ", " (List.map write vs)) (String.concat ", " written) )
     in
     let zero = Value.int 0 and one = Value.int 1 in
     let pair a b = Value.Tuple [ Value.int a; Value.int b ] in
     let with_identity =
       [ (Abelian, numbers 2, "fn((x, y), mod(x(+, y), 2))", zero);
         (Abelian, numbers 3, "fn((x, y), mod(x(+, y), 3))", zero);
         (* The symmetries of a triangle: (a, b) maps x to a + b * x, modulo 3. *)
         ( Group, List.concat_map (fun b -> List.map (fun a -> pair a b) [ 0; 1; 2 ]) [ 1; 2 ],
           "fn((p, q), (mod(fst(p)(+, snd(p)(*, fst(q))), 3), mod(snd(p)(*, snd(q)), 3)))", pair 0 1 );
         (Monoid, numbers 2, "fn((x, y), x(*, y))", one);
         (Monoid, numbers 3, "fn((x, y), if(=(x, 0), y, x))", zero);
         (Abelian, numbers 1, "fn((x, y), 0)", zero) ]
     in
     List.map (fun (kind, vs, op, e) -> example kind vs [ (op, Some e) ]) with_identity
     @ [ example Semigroup (numbers 2) [ ("fn((x, y), x)", None) ];
         example Semigroup (numbers 2) [ ("fn((x, y), y)", None) ];
         example Magma (numbers 2) [ ("fn((x, y), 1(-, x))", None) ] ]
     @ List.map (fun (kind, vs, op, _) -> example kind vs [ (op, None) ]) with_identity
     @ [ example Semigroup [] [ ("fn((x, y), x)", None) ] ]
     @
     let modulo kind n =
       let op o = Printf.sprintf "fn((x, y), mod(x(%s, y), %d))" o n in
       example kind (numbers n) [ (op "+", Some zero); (op "*", Some one) ]
     in
     let bits = [ 0; 1 ] in
     let triple (a, b, c) = Value.Tuple [ Value.int a; Value.int b; Value.int c ] in
     [ modulo Field 2; modulo Field 3; modulo Field 5; modulo Ring 4;
       (* (a, b, c) is the matrix with rows (a, b) and (0, c), modulo 2. *)
       example Ring
         (List.concat_map
            (fun a -> List.concat_map (fun b -> List.map (fun c -> triple (a, b, c)) bits) bits) bits)
         [ ( "fn((p, q), fn((a, b, c), fn((x, y, z), (mod(a(+, x), 2), mod(b(+, y), 2), \
              mod(c(+, z), 2))))(p)(q))", Some (triple (0, 0, 0)) );
           ( "fn((p, q), fn((a, b, c), fn((x, y, z), (a(*, x), mod(a(*, y)(+, b(*, z)), 2), \
              c(*, z))))(p)(q))", Some (triple (1, 0, 1)) ) ];
       (* `or` and `and` *)
       example Semiring (numbers 2)
         [ ("fn((x, y), if(=(x, 0), y, 1))", Some zero); ("fn((x, y), x(*, y))", Some one) ];
       example Ring (numbers 1) [ ("fn((x, y), 0)", Some zero); ("fn((x, y), 0)", Some zero) ] ])

let examples_of kind =
  List.filter_map
    (fun (k, v, _) ->
      let identity = match v with Value.Tuple [ _; _ ] -> false | _ -> true in
      if k >= kind && has_two k = has_two kind && identity = has_identity kind then Some v else None)
    (Lazy.force examples)

(* As Value.describe, but an example is written out. *)
let describe v =
  match List.find_opt (fun (_, v', _) -> v == v') (Lazy.force examples) with
  | Some (_, _, written) -> "the structure " ^ written
  | None -> Value.describe v

(* ---- functions on a quotient ---- *)

(* The type a that lift(a, f) gets: a quotient, or a product with quotients in it. *)
type 'f shape = Quotient of { set : 'f; rel : 'f } | Parts of 'f shape list | Plain of 'f

let rec has_quotient = function
  | Quotient _ -> true
  | Parts ps -> List.exists has_quotient ps
  | Plain _ -> false

(* Laws with a text that is made here. The same text gives the same code. *)
let made : (string, Ast.t) Hashtbl.t = Hashtbl.create 16
let parse_once source =
  match Hashtbl.find_opt made source with
  | Some e -> e
  | None ->
    let e = parse source in
    Hashtbl.replace made source e;
    e

(* What a type with quotients in it is made of, see Subtype.cover. *)
type 'f covered =
  | Itself of 'f
  | Classes of { of_ : 'f; members : 'f covered }  (* [of_] gives the class of a member *)
  | Tuples of 'f covered list
  | Some_of of { all : 'f covered; tests : ('f * bool) list }  (* inter and diff *)
  | Listed of { places : 'f; at : 'f }  (* a finite set: [at] gives the member at each place *)

let rec is_covered = function
  | Itself _ -> false
  | Classes _ | Listed _ -> true
  | Tuples ts -> List.exists is_covered ts
  | Some_of { all; _ } -> is_covered all

(* The types of the variables, their names, the member that they stand for, what
   must hold for them, and what the other names are. *)
let cover covered =
  let types = ref [] and names = ref [] and tests = ref [] and vars = ref [] in
  let name letter list = Printf.sprintf "%s%d" letter (List.length !list) in
  let variable t =
    let x = name "x" names in
    types := t :: !types;
    names := x :: !names;
    x
  in
  let bind letter f =
    let x = name letter vars in
    vars := (x, f) :: !vars;
    x
  in
  let rec go = function
    | Itself t -> variable t
    | Classes { of_; members } -> let x = go members in Printf.sprintf "%s(%s)" (bind "c" of_) x
    | Tuples ts -> "(" ^ String.concat ", " (List.map go ts) ^ ")"
    | Listed { places; at } -> let x = variable places in Printf.sprintf "%s(%s)" (bind "k" at) x
    | Some_of { all; tests = ts } ->
      let y = go all in
      List.iter
        (fun (t, yes) -> tests := Printf.sprintf (if yes then "%s(%s)" else "not(%s(%s))") (bind "t" t) y :: !tests)
        ts;
      y
  in
  let y = go covered in
  let names = List.rev !names in
  let function_ body =
    let params = match names with [ x ] -> x | xs -> "(" ^ String.concat ", " xs ^ ")" in
    parse_once (Printf.sprintf "fn(%s, %s)" params body)
  in
  let test = match !tests with [] -> None | ts -> Some (function_ ("and(" ^ String.concat ", " (List.rev ts) ^ ")")) in
  (List.rev !types, test, function_ ("law(" ^ y ^ ")"), !vars)

(* A set with these members as a type. `=` finds them. *)
let one_of count =
  parse_once
    ("fn(x, or(" ^ String.concat ", " (List.init count (fun i -> Printf.sprintf "x = k(%d)" i)) ^ "))")

(* Equal classes must give the same result: if x and y are in the same class, then
   f(x) = f(y). In a product all the members change at once, and what is in no class
   stays the same. The answer is the types of the variables, the law, and what the
   relations in it are. *)
let lift_law shape =
  let types = ref [] and rels = ref [] and names = ref [] in
  let fresh letter t =
    let x = Printf.sprintf "%s%d" letter (List.length !rels + List.length !names) in
    types := t :: !types;
    names := x :: !names;
    x
  in
  let rec sides = function
    | Plain t -> let x = fresh "z" t in (x, x)
    | Quotient { set; rel } ->
      let x = fresh "x" set in
      let y = fresh "y" set in
      rels := (Printf.sprintf "r%d" (List.length !rels), rel, x, y) :: !rels;
      (x, y)
    | Parts ps ->
      let left, right = List.split (List.map sides ps) in
      let tuple xs = "(" ^ String.concat ", " xs ^ ")" in
      (tuple left, tuple right)
  in
  let left, right = sides shape in
  let related = List.rev_map (fun (r, _, x, y) -> Printf.sprintf "not(%s(%s, %s))" r x y) !rels in
  let law =
    Printf.sprintf "fn((%s), or(%s, =(f(%s), f(%s))))" (String.concat ", " (List.rev !names))
      (String.concat ", " related) left right
  in
  (List.rev !types, parse law, List.rev_map (fun (r, rel, _, _) -> (r, rel)) !rels)

(* Why f is no function on the classes, for values of the variables of that law. *)
let not_lifted shape v =
  let left = ref (match v with Value.Tuple vs -> vs | v -> [ v ]) in
  let next () = match !left with v :: vs -> left := vs; v | [] -> assert false in
  let rec sides = function
    | Plain _ -> let x = next () in (x, x)
    | Quotient _ -> let x = next () in let y = next () in (x, y)
    | Parts ps -> let l, r = List.split (List.map sides ps) in (Value.Tuple l, Value.Tuple r)
  in
  let write v = Value.show (fun t -> match t.state with Done v -> Some v | _ -> None) v in
  let x, y = sides shape in
  Printf.sprintf "`lift`: %s and %s stand for the same argument, but this function gives different results for them"
    (write x) (write y)

let no_quotient = "`lift` expects a quotient, or a product with a quotient in it"

(* The question that a structure answers. *)
let question = function
  | "iso" -> "these are inverse functions"
  | "Transitive" -> "this relation is transitive"
  | "Equivalence" -> "this is an equivalence relation"
  | ("injective" | "surjective") as name -> "this is " ^ name
  | name -> "this is a " ^ name

let parts name = fst (List.assoc name all)
let arity name = List.length (parts name)
let is_set x = List.mem x [ "S"; "R"; "Obj"; "Obj2"; "A"; "B"; "X" ]
let is_function_part x = not (is_set x || List.mem x [ "e"; "zero"; "one" ])

(* Give every part its name. [split what n v] takes v apart into n values. *)
let named name ~split args =
  List.concat
    (List.map2
       (fun part v ->
         match part with
         | One x -> [ (x, v) ]
         | Several (what, xs) ->
           List.combine xs
             (split (Printf.sprintf "the %s of `%s`" what name) (List.length xs) v))
       (parts name) args)

let counterexample ~inside law v =
  let v' = Value.describe v in
  match law.detail with
  | None -> v'
  | Some e -> (
    match inside e v with
    | `Not f -> Value.describe f ^ ", with the objects " ^ v'
    | _ -> "the objects " ^ v')

(* One broken law is enough. Otherwise all must be proven, and `Open has the
   ones that are not. [decide] finds objects for which a law about morphisms is
   broken, and [inside] finds the morphisms. *)
let check name ~inside decide =
  let rec go open_ = function
    | [] -> if open_ = [] then `Proven else `Open (String.concat ", " (List.rev open_))
    | law :: rest -> (
      match decide law with
      | `Not v -> `Broken (law.broken (counterexample ~inside law v))
      | `Proven -> go open_ rest
      | `Undecided -> go (law.about :: open_) rest)
  in
  go [] (snd (List.assoc name all))

(* ---- claims ---- *)

(* Semigroup(T, op) = true at the top level of a module, unless the module has
   its own Semigroup. *)
let claimed ~bound (l : Ast.t) (r : Ast.t) =
  match (Subtype.strip l).node, (Subtype.strip r).node with
  | Call ({ node = Name s; _ }, args), Bool true when List.mem_assoc s all && not (bound s) ->
    Some (s, args)
  | _ -> None

(* claim(assumption((), Semigroup(T, op)), body): the same, but only assumed.
   The parser makes Theorem(assumption(set, law, statement, about, steps)) = true
   of it, and [about] has the structure and its parts. *)
let assumed_claim ~bound (l : Ast.t) (r : Ast.t) =
  match (Subtype.strip l).node, (Subtype.strip r).node with
  | Call ({ node = Op "Theorem"; _ }, [ thm ]), Bool true -> (
    match (Subtype.strip thm).node with
    | Call ({ node = Op "assumption"; _ }, [ _; _; _; about; _ ]) -> (
      match (Subtype.strip about).node with
      | Tuple [ { node = Name s; _ }; { node = Fn ([], { node = Tuple args; _ }); _ } ]
        when List.mem_assoc s all && not (bound s) ->
        Some (s, args)
      | _ -> None)
    | _ -> None)
  | _ -> None

(* A function that a claim allows to take more than two arguments: on which set
   of the structure, whether it is a relation, and what its identity is. *)
type fold = { operation : string; on : string; type_ : Ast.t; relation : bool; identity : Ast.t option }

let folds ~bound l r =
  match match claimed ~bound l r with None -> assumed_claim ~bound l r | found -> found with
  | None | Some ("Magma", _) -> []
  | Some (name, args) -> (
    let split _ n (e : Ast.t) =
      match (Subtype.strip e).node with
      | Tuple es when List.length es = n -> es
      | _ -> raise Exit
    in
    match
      named name ~split (match args with [ { node = Tuple es; _ } ] -> es | es -> es)
    with
    | exception (Exit | Invalid_argument _) -> []
    | named ->
      let ring = if List.mem_assoc "R" named then "R" else "S" in
      List.filter_map
        (fun (x, (e : Ast.t)) ->
          let fold on e =
            match e with
            | { Ast.node = Name operation; _ } ->
              fun id -> Some { operation; on; type_ = List.assoc on named; relation = x = "rel"; identity = List.assoc_opt id named }
            | _ -> fun _ -> None
          in
          match x with
          | "op" | "rel" -> fold "S" e "e"
          | "add" -> fold ring e "zero"
          | "mul" -> fold ring e "one"
          | _ -> None)
        named)

(* A function of two arguments, or of one tuple, written out. Only its own
   module can say that it folds. *)
let is_operation e =
  match (Subtype.strip e).node with Fn (([ _ ] | [ _; _ ]), _) -> true | _ -> false
