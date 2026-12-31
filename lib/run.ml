(* Not trusted: the base environment, the loader of files, how values are
   shown, and the host that carries out effects. *)
module E = Eval

let files : (string, E.value) Hashtbl.t = Hashtbl.create 8
let loading : string list ref = ref []

let base =
  lazy
    (let prims = E.base () in
     let prims = ("%at", List.assoc "at" prims) :: prims in
     let v = E.eval (E.env_of prims) (Desugar.core_of_text ~locs:false "prelude.axm" Prelude_src.text) in
     match E.force v with
     | E.Tuple [| m; _ |] -> (
       match E.force m with
       | E.MapV m -> E.env_of (prims @ List.map (fun (k, v) -> (E.text k, v)) m.pairs)
       | _ -> assert false)
     | _ -> assert false)

let load path =
  match Hashtbl.find_opt files path with
  | Some v -> v
  | None ->
    if List.mem path !loading then raise (E.Fail ("files import each other: " ^ String.concat ", " (path :: !loading)));
    loading := path :: !loading;
    let src = Desugar.read_file path in
    let v = Fun.protect ~finally:(fun () -> loading := List.tl !loading) (fun () -> E.eval (Lazy.force base) (Desugar.core_of_text path src)) in
    Hashtbl.replace files path v;
    v

let () = E.hooks.loader <- load

let eval_text ?(file = "input") src = E.eval (Lazy.force base) (Desugar.core_of_text file src)

(* ---- showing values ---- *)

let show_num (q : Q.t) =
  if Z.equal q.den Z.one then Z.to_string q.num
  else
    (* a decimal when it ends, as 0.25, and a fraction otherwise *)
    let rec strip d n2 n5 = if Z.equal (Z.rem d (Z.of_int 2)) Z.zero then strip (Z.div d (Z.of_int 2)) (n2 + 1) n5
      else if Z.equal (Z.rem d (Z.of_int 5)) Z.zero then strip (Z.div d (Z.of_int 5)) n2 (n5 + 1) else (d, n2, n5) in
    let rest, n2, n5 = strip q.den 0 0 in
    if Z.equal rest Z.one then
      let k = max n2 n5 in
      let scaled = Z.div (Z.mul q.num (Z.pow (Z.of_int 10) k)) q.den in
      let neg = Z.sign scaled < 0 in
      let s = Z.to_string (Z.abs scaled) in
      let s = String.make (max 0 (k + 1 - String.length s)) '0' ^ s in
      let i = String.length s - k in
      (if neg then "-" else "") ^ String.sub s 0 i ^ "." ^ String.sub s i k
    else Z.to_string q.num ^ "/" ^ Z.to_string q.den

let char_lit c =
  match c with
  | 10 -> "\\n" | 9 -> "\\t" | 92 -> "\\\\" | 39 -> "\\'" | 34 -> "\\\""
  | c -> Lexer.encode c

let rec show v =
  match E.force v with
  | E.Num q -> show_num q
  | Chr c -> "'" ^ char_lit c ^ "'"
  | Bool b -> string_of_bool b
  | Tuple a -> (
    match as_list v with
    | Some (_ :: _ as xs) when List.for_all (fun x -> match E.force x with E.Chr _ -> true | _ -> false) xs ->
      "\"" ^ String.concat "" (List.map (fun x -> match E.force x with E.Chr c -> char_lit c | _ -> "") xs) ^ "\""
    | Some xs when Array.length a = 2 -> "[" ^ String.concat ", " (List.map show xs) ^ "]"
    | _ -> "(" ^ String.concat ", " (Array.to_list (Array.map show a)) ^ ")")
  | Clo _ -> "fn"
  | Prim (n, _) -> n
  | MapV m when m.set && m.default = None -> "{" ^ String.concat ", " (List.map (fun (k, _) -> show k) m.pairs) ^ "}"
  | MapV m ->
    let d = match m.default with Some d -> [ "_: " ^ show d ] | None -> [] in
    "map(" ^ String.concat ", " (List.map (fun (k, x) -> show k ^ ": " ^ show x) m.pairs @ d) ^ ")"
  | Sym _ -> "?"
  | Susp _ -> assert false

(* A tuple whose tail is a list is shown as a list, up to 10000 elements. *)
and as_list v =
  let rec go v n acc =
    if n > 10000 then None
    else
      match E.force v with
      | E.Tuple [||] -> Some (List.rev acc)
      | E.Tuple [| h; t |] -> go t (n + 1) (h :: acc)
      | _ -> None
  in
  go v 0 []

(* ---- the host: it carries out an effect, which is data ---- *)

let lookup m k = match E.force m with E.MapV m -> List.find_opt (fun (k', _) -> E.text k' = k) m.pairs | _ -> None

let rec perform v =
  match lookup v "ok", lookup v "err", lookup v "log", lookup v "read", lookup v "then", lookup v "open" with
  | Some (_, x), _, _, _, _, _ -> Ok (E.force x)
  | _, Some (_, e), _, _, _, _ -> Error (E.text e)
  | _, _, Some (_, m), _, _, _ -> print_endline (E.text m); Ok (E.Tuple [||])
  | _, _, _, Some (_, p), _, _ -> (
    match Desugar.read_file (E.text p) with
    | s -> Ok (E.eval E.Env.empty (Desugar.text s))
    | exception E.Fail m -> Error m)
  | _, _, _, _, Some (_, ek), _ -> (
    match E.force ek with
    | E.Tuple [| e; k |] -> (match perform e with Ok x -> perform (E.apply (E.force k) x) | Error m -> Error m)
    | _ -> Error "then takes an effect and a function")
  | _, _, _, _, _, Some (_, p) -> Ok (load (E.text p))
  | _ -> Ok v

let is_effect v =
  match E.force v with
  | E.MapV m -> (match m.pairs with [ (k, _) ] -> List.mem (E.text k) [ "ok"; "err"; "log"; "read"; "then"; "open" ] | _ -> false)
  | _ -> false
