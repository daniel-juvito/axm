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

let closed =
  law "the operation stays in the set" 2 "fn((x, y), has(S, op(x, y)))"
    (( ^ ) "the operation leaves the set for ")

let associative =
  law "associativity" 3 "fn((x, y, z), =(op(op(x, y), z), op(x, op(y, z))))"
    (( ^ ) "it is not associative for ")

let member =
  law "the identity is in the set" 0 "fn(_, has(S, e))"
    (fun _ -> "the identity is not in the set")

let neutral =
  law "the identity is neutral" 1 "fn(x, and(=(op(e, x), x), =(op(x, e), x)))"
    (( ^ ) "the identity is not neutral for ")

let inverses =
  law "inverses" 1 "fn(x, not(sub(inter(S, fn(y, =(op(x, y), e))), {})))"
    (( ^ ) "there is no inverse for ")

let commutative =
  law "commutativity" 2 "fn((x, y), =(op(x, y), op(y, x)))"
    (( ^ ) "it is not commutative for ")

(* The number of arguments, and the laws. *)
let all =
  let semigroup = [ closed; associative ] in
  let monoid = semigroup @ [ member; neutral ] in
  let group = monoid @ [ inverses ] in
  [ ("Magma", (2, [ closed ])); ("Semigroup", (2, semigroup)); ("Monoid", (3, monoid));
    ("Group", (3, group)); ("Abelian", (3, group @ [ commutative ])) ]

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

(* The function that a claim allows to fold. *)
let folds ~bound l r =
  match claimed ~bound l r with
  | None | Some ("Magma", _) -> None
  | Some (_, args) -> (
    match (match args with [ { node = Tuple es; _ } ] -> es | es -> es) with
    | _ :: { node = Name f; _ } :: _ -> Some f
    | _ -> None)

(* A function of two arguments, written out. Only its own module can say that
   it folds. *)
let is_operation e =
  match (Subtype.strip e).node with Fn ([ _; _ ], _) -> true | _ -> false
