(* ========================================================================= *)
(* main.ml — 检查器驱动（手写部分）                                          *)
(*                                                                           *)
(* 读取事件文件，逐条调用抽取自 Coq 的已证明语义 step_obs：                  *)
(*   - 合法事件：推进状态；DISPATCH 时打印派工决策；                         *)
(*   - 非法事件：打印 REJECTED 并以状态码 1 退出。                           *)
(*                                                                           *)
(* 事件文件格式（# 开头为注释，空行忽略）：                                  *)
(*   ROSTER <w1> <w2> ...        工位名册（首行，必须）                      *)
(*   CAP <w>:<k>,<w>:<k>,...     初始班表（第二行，必须；空表写 CAP）        *)
(*   ARRIVE <id> <cls> <prio>    工单到达                                    *)
(*   DISPATCH                    触发一次派工                                *)
(*   COMPLETE <w>                工位 w 报完成                               *)
(*   SHIFT <w>:<k>,...           切班到新能力表（空表写 SHIFT）              *)
(* ========================================================================= *)

open Checker

(* ---- N 与 OCaml int 的相互转换（数值范围远小于 max_int，安全） ---- *)

let rec int_of_positive = function
  | XI p -> (2 * int_of_positive p) + 1
  | XO p -> 2 * int_of_positive p
  | XH -> 1

let int_of_n = function
  | N0 -> 0
  | Npos p -> int_of_positive p

let rec positive_of_int i =
  if i <= 1 then XH
  else if i mod 2 = 1 then XI (positive_of_int (i / 2))
  else XO (positive_of_int (i / 2))

let n_of_int i =
  if i < 0 then invalid_arg "n_of_int: negative"
  else if i = 0 then N0
  else Npos (positive_of_int i)

let string_of_n n = string_of_int (int_of_n n)

(* ---- 解析 ---- *)

let parse_pairs s =
  (* "1:1,1:2,2:2" -> (wk, cls) 列表 *)
  if String.trim s = "" then []
  else
    String.split_on_char ',' s
    |> List.map (fun p ->
           match String.split_on_char ':' p with
           | [a; b] -> (n_of_int (int_of_string (String.trim a)),
                        n_of_int (int_of_string (String.trim b)))
           | _ -> failwith ("bad-pair " ^ p))

let tokens_of_line line =
  String.split_on_char ' ' line |> List.filter (fun t -> t <> "")

(* ---- 主流程 ---- *)

let () =
  let file = ref "" and quiet = ref false in
  Arg.parse
    [ ("--quiet", Arg.Set quiet, "suppress per-DISPATCH output") ]
    (fun a -> file := a)
    "checker [--quiet] <events-file>";
  if !file = "" then begin
    Printf.eprintf "usage: checker [--quiet] <events-file>\n"; exit 2
  end;
  let ic = open_in !file in
  let roster = ref None in
  let state = ref None in
  let lineno = ref 0 in
  let nevents = ref 0 in
  let reject msg =
    Printf.printf "REJECTED line=%d %s\n" !lineno msg;
    exit 1
  in
  let get_state () =
    match !state with
    | Some s -> s
    | None -> reject "event-before-ROSTER/CAP"
  in
  (try
     (try
        while true do
          let raw = input_line ic in
          incr lineno;
          let line = String.trim raw in
          if line = "" || line.[0] = '#' then ()
          else
            match tokens_of_line line with
            | "ROSTER" :: ws ->
                roster := Some (List.map (fun w -> n_of_int (int_of_string w)) ws)
            | ["CAP"] ->
                (match !roster with
                 | Some r -> state := Some (init r [])
                 | None -> reject "CAP-before-ROSTER")
            | ["CAP"; pairs] ->
                (match !roster with
                 | Some r -> state := Some (init r (parse_pairs pairs))
                 | None -> reject "CAP-before-ROSTER")
            | ["ARRIVE"; id; cls; prio] ->
                incr nevents;
                let j = { j_id = n_of_int (int_of_string id);
                          j_cls = n_of_int (int_of_string cls);
                          j_prio = n_of_int (int_of_string prio) } in
                (match step_obs (get_state ()) (Arrive j) with
                 | Some (s', _) -> state := Some s'
                 | None -> reject line)
            | ["DISPATCH"] ->
                incr nevents;
                (match step_obs (get_state ()) Dispatch with
                 | Some (s', Some (j, w)) ->
                     state := Some s';
                     if not !quiet then
                       Printf.printf "DISPATCH job=%s wk=%s cls=%s prio=%s\n"
                         (string_of_n j.j_id) (string_of_n w)
                         (string_of_n j.j_cls) (string_of_n j.j_prio)
                 | Some (s', None) -> state := Some s'
                 | None -> reject line)
            | ["COMPLETE"; w] ->
                incr nevents;
                (match step_obs (get_state ())
                         (Complete (n_of_int (int_of_string w))) with
                 | Some (s', _) -> state := Some s'
                 | None -> reject line)
            | ["SHIFT"] ->
                incr nevents;
                (match step_obs (get_state ()) (ShiftChange []) with
                 | Some (s', _) -> state := Some s'
                 | None -> reject line)
            | ["SHIFT"; pairs] ->
                incr nevents;
                (match step_obs (get_state ()) (ShiftChange (parse_pairs pairs)) with
                 | Some (s', _) -> state := Some s'
                 | None -> reject line)
            | _ -> reject ("unparsable: " ^ line)
        done
      with End_of_file -> ());
     let s = get_state () in
     let (ip, q) = summary s in
     Printf.printf "DONE events=%d rejected=0 inprog=%d queue=%d\n"
       !nevents (List.length ip) (List.length q);
     List.iter
       (fun (jid, w) ->
         Printf.printf "INPROG job=%s wk=%s\n" (string_of_n jid) (string_of_n w))
       ip
  with
  | Failure msg -> reject msg
  | Invalid_argument msg -> reject msg)
