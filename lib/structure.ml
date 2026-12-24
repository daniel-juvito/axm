(* Algebraic structures (section 15): a set with an operation, and the laws it
   must follow. A law is a type and a predicate, as in proof(T, law), so
   Subtype decides about it. The predicates are written in axm, and the
   interpreter and the checker run the same code. *)

type law = {
  about : string;
  parts : int;  (* it is about this many values of S *)
  test : Ast.t;  (* a function of these values; S, op and e are around it *)
  broken : string -> string;  (* what to say, given a counterexample *)
}

let law about parts source broken =
  let test =
    match Parser.program "" source with [ Expr e ] -> e | _ -> assert false
  in
  { about; parts; test; broken }

(* The laws of one operation. [the] says which one it is, if there are two. *)
type operation = { op : string; e : string; the : string }

let of_ o = if o.the = "" then "" else " of the " ^ o.the
let it o = if o.the = "" then "it" else "the " ^ o.the

(* $ is the operation, and # its identity. *)
let fill o source =
  let put c x s = String.concat x (String.split_on_char c s) in
  put '$' o.op (put '#' o.e source)

let closed o =
  let it = if o.the = "" then "the operation" else it o in
  law (it ^ " stays in the set") 2 (fill o "fn((x, y), has(S, $(x, y)))")
    (( ^ ) (it ^ " leaves the set for "))

let associative o =
  law ("associativity" ^ of_ o) 3 (fill o "fn((x, y, z), =($($(x, y), z), $(x, $(y, z))))")
    (( ^ ) (it o ^ " is not associative for "))

let member o =
  law ("the identity" ^ of_ o ^ " is in the set") 0 (fill o "fn(_, has(S, #))")
    (fun _ -> "the identity" ^ of_ o ^ " is not in the set")

let neutral o =
  law ("the identity" ^ of_ o ^ " is neutral") 1 (fill o "fn(x, and(=($(#, x), x), =($(x, #), x)))")
    (( ^ ) ("the identity" ^ of_ o ^ " is not neutral for "))

let inverses o =
  law ("inverses" ^ of_ o) 1 (fill o "fn(x, not(sub(inter(S, fn(y, =($(x, y), #))), {})))")
    (( ^ ) ("there is no inverse" ^ of_ o ^ " for "))

let commutative o =
  law ("commutativity" ^ of_ o) 2 (fill o "fn((x, y), =($(x, y), $(y, x)))")
    (( ^ ) (it o ^ " is not commutative for "))

let semigroup o = [ closed o; associative o ]
let monoid o = semigroup o @ [ member o; neutral o ]

let distributive =
  law "distributivity" 3
    "fn((x, y, z), and(=(mul(x, add(y, z)), add(mul(x, y), mul(x, z))), \
     =(mul(add(x, y), z), add(mul(x, z), mul(y, z)))))"
    (( ^ ) "it is not distributive for ")

let absorbing =
  law "zero times anything is zero" 1 "fn(x, and(=(mul(zero, x), zero), =(mul(x, zero), zero)))"
    (( ^ ) "zero times it is not zero for ")

let different =
  law "zero is not one" 0 "fn(_, ≠(zero, one))" (fun _ -> "zero and one are the same")

(* With the laws of a ring, the rest of what makes the multiplication a group
   without zero follows: if x and y have inverses, x * y is not zero. *)
let divisible =
  law "inverses of the multiplication" 1
    "fn(x, or(=(x, zero), not(sub(inter(S, fn(y, =(mul(x, y), one))), {}))))"
    (( ^ ) "there is no inverse of the multiplication for ")

(* What comes after S, and the laws. *)
let all =
  let one = { op = "op"; e = "e"; the = "" } in
  let add = { op = "add"; e = "zero"; the = "addition" } in
  let mul = { op = "mul"; e = "one"; the = "multiplication" } in
  let group = monoid one @ [ inverses one ] in
  let semiring = monoid add @ [ commutative add ] @ monoid mul @ [ distributive; absorbing ] in
  let ring = semiring @ [ inverses add ] in
  let field = ring @ [ commutative mul; different; divisible ] in
  let two = [ "add"; "zero"; "mul"; "one" ] in
  [ ("Magma", ([ "op" ], [ closed one ])); ("Semigroup", ([ "op" ], semigroup one));
    ("Monoid", ([ "op"; "e" ], monoid one)); ("Group", ([ "op"; "e" ], group));
    ("Abelian", ([ "op"; "e" ], group @ [ commutative one ]));
    ("Semiring", (two, semiring)); ("Ring", (two, ring)); ("Field", (two, field)) ]

let arity name = 1 + List.length (fst (List.assoc name all))
let is_function_part x = List.mem x [ "op"; "add"; "mul" ]

(* One broken law is enough. Otherwise all must be proven, and `Open has the
   ones that are not. *)
let check name decide =
  let rec go open_ = function
    | [] -> if open_ = [] then `Proven else `Open (String.concat ", " (List.rev open_))
    | law :: rest -> (
      match decide law with
      | `Not v -> `Broken (law.broken (Value.describe v))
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

(* The functions that a claim allows to fold. *)
let folds ~bound l r =
  match claimed ~bound l r with
  | None | Some ("Magma", _) -> []
  | Some (name, args) -> (
    match (match args with [ { node = Tuple es; _ } ] -> es | es -> es) with
    | _ :: rest ->
      let names = fst (List.assoc name all) in
      List.concat
        (List.mapi
           (fun i (e : Ast.t) ->
             match List.nth_opt names i, e.node with
             | Some x, Name f when is_function_part x -> [ f ]
             | _ -> [])
           rest)
    | [] -> [])

(* A function of two arguments, written out. Only its own module can say that
   it folds. *)
let is_operation e =
  match (Subtype.strip e).node with Fn ([ _; _ ], _) -> true | _ -> false
