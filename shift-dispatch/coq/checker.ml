
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

(** val fst : ('a1*'a2) -> 'a1 **)

let fst = function
| x,_ -> x

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a::l1 -> a::(app l1 m)

type comparison =
| Eq
| Lt
| Gt

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a::t -> (f a)::(map f t)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b::t -> fold_left f t (f a0 b)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a::l0 -> if f a then true else existsb f l0

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x::l0 -> if f x then x::(filter f l0) else filter f l0

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| [] -> None
| x::tl -> if f x then Some x else find f tl

type positive =
| XI of positive
| XO of positive
| XH

type n =
| N0
| Npos of positive

module Pos =
 struct
  (** val compare_cont : comparison -> positive -> positive -> comparison **)

  let rec compare_cont r x y =
    match x with
    | XI p ->
      (match y with
       | XI q -> compare_cont r p q
       | XO q -> compare_cont Gt p q
       | XH -> Gt)
    | XO p ->
      (match y with
       | XI q -> compare_cont Lt p q
       | XO q -> compare_cont r p q
       | XH -> Gt)
    | XH -> (match y with
             | XH -> r
             | _ -> Lt)

  (** val compare : positive -> positive -> comparison **)

  let compare =
    compare_cont Eq

  (** val eqb : positive -> positive -> bool **)

  let rec eqb p q =
    match p with
    | XI p0 -> (match q with
                | XI q0 -> eqb p0 q0
                | _ -> false)
    | XO p0 -> (match q with
                | XO q0 -> eqb p0 q0
                | _ -> false)
    | XH -> (match q with
             | XH -> true
             | _ -> false)
 end

module N =
 struct
  (** val compare : n -> n -> comparison **)

  let compare n0 m =
    match n0 with
    | N0 -> (match m with
             | N0 -> Eq
             | Npos _ -> Lt)
    | Npos n' -> (match m with
                  | N0 -> Gt
                  | Npos m' -> Pos.compare n' m')

  (** val eqb : n -> n -> bool **)

  let eqb n0 m =
    match n0 with
    | N0 -> (match m with
             | N0 -> true
             | Npos _ -> false)
    | Npos p -> (match m with
                 | N0 -> false
                 | Npos q -> Pos.eqb p q)

  (** val ltb : n -> n -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> true
    | _ -> false
 end

type wk = n

type cls = n

type prio = n

type job = { j_id : n; j_cls : cls; j_prio : prio }

(** val j_id : job -> n **)

let j_id j =
  j.j_id

(** val j_cls : job -> cls **)

let j_cls j =
  j.j_cls

(** val j_prio : job -> prio **)

let j_prio j =
  j.j_prio

type cap = (wk*cls) list

(** val qual : cap -> wk -> cls -> bool **)

let qual c w k =
  existsb (fun pat ->
    let w',k' = pat in if N.eqb w w' then N.eqb k k' else false) c

type state = { roster : wk list; cap0 : cap; inprog : ((job*wk)*cap) list;
               queue : job list }

(** val roster : state -> wk list **)

let roster s =
  s.roster

(** val cap0 : state -> cap **)

let cap0 s =
  s.cap0

(** val inprog : state -> ((job*wk)*cap) list **)

let inprog s =
  s.inprog

(** val queue : state -> job list **)

let queue s =
  s.queue

type event =
| Arrive of job
| ShiftChange of cap
| Complete of wk
| Dispatch

(** val queued : state -> n -> bool **)

let queued s id =
  existsb (fun j -> N.eqb j.j_id id) s.queue

(** val assigned : state -> n -> bool **)

let assigned s id =
  existsb (fun pat -> let y,_ = pat in let j,_ = y in N.eqb j.j_id id)
    s.inprog

(** val busy_wk : state -> wk -> bool **)

let busy_wk s w =
  existsb (fun pat -> let y,_ = pat in let _,w' = y in N.eqb w' w) s.inprog

(** val free_wk : state -> wk -> bool **)

let free_wk s w =
  negb (busy_wk s w)

(** val dispatchable : state -> job -> bool **)

let dispatchable s j =
  existsb (fun w -> if free_wk s w then qual s.cap0 w j.j_cls else false)
    s.roster

(** val pick_job : state -> job list -> job option **)

let rec pick_job s = function
| [] -> None
| j::rest ->
  if dispatchable s j
  then (match pick_job s rest with
        | Some b -> if N.ltb j.j_prio b.j_prio then Some b else Some j
        | None -> Some j)
  else pick_job s rest

(** val pick_wk : state -> cls -> wk option **)

let pick_wk s k =
  find (fun w -> if free_wk s w then qual s.cap0 w k else false) s.roster

(** val remove_job : n -> job list -> job list **)

let remove_job id q =
  filter (fun j -> negb (N.eqb j.j_id id)) q

(** val do_dispatch : state -> (state*(job*wk)) option **)

let do_dispatch s =
  match pick_job s s.queue with
  | Some j ->
    (match pick_wk s j.j_cls with
     | Some w ->
       Some ({ roster = s.roster; cap0 = s.cap0; inprog =
         (((j,w),s.cap0)::s.inprog); queue =
         (remove_job j.j_id s.queue) },(j,w))
     | None -> None)
  | None -> None

(** val step : state -> event -> state option **)

let step s = function
| Arrive j ->
  if if queued s j.j_id then true else assigned s j.j_id
  then None
  else Some { roster = s.roster; cap0 = s.cap0; inprog = s.inprog; queue =
         (app s.queue (j::[])) }
| ShiftChange c ->
  Some { roster = s.roster; cap0 = c; inprog = s.inprog; queue = s.queue }
| Complete w ->
  if busy_wk s w
  then Some { roster = s.roster; cap0 = s.cap0; inprog =
         (filter (fun pat ->
           let y,_ = pat in let _,w' = y in negb (N.eqb w' w)) s.inprog);
         queue = s.queue }
  else None
| Dispatch -> option_map fst (do_dispatch s)

(** val step_obs : state -> event -> (state*(job*wk) option) option **)

let step_obs s e = match e with
| Dispatch ->
  (match do_dispatch s with
   | Some p -> let s',jw = p in Some (s',(Some jw))
   | None -> None)
| _ -> (match step s e with
        | Some s' -> Some (s',None)
        | None -> None)

(** val step_opt : state option -> event -> state option **)

let step_opt acc e =
  match acc with
  | Some s -> step s e
  | None -> None

(** val run : event list -> state -> state option **)

let run t s =
  fold_left step_opt t (Some s)

(** val init : wk list -> cap -> state **)

let init r c =
  { roster = r; cap0 = c; inprog = []; queue = [] }

(** val summary : state -> (n*n) list*n list **)

let summary s =
  (map (fun pat -> let y,_ = pat in let j,w = y in j.j_id,w) s.inprog),
    (map (fun j -> j.j_id) s.queue)
