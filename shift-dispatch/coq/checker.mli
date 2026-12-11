
val negb : bool -> bool

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1*'a2) -> 'a1

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

type positive =
| XI of positive
| XO of positive
| XH

type n =
| N0
| Npos of positive

module Pos :
 sig
  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val eqb : positive -> positive -> bool
 end

module N :
 sig
  val compare : n -> n -> comparison

  val eqb : n -> n -> bool

  val ltb : n -> n -> bool
 end

type wk = n

type cls = n

type prio = n

type job = { j_id : n; j_cls : cls; j_prio : prio }

val j_id : job -> n

val j_cls : job -> cls

val j_prio : job -> prio

type cap = (wk*cls) list

val qual : cap -> wk -> cls -> bool

type state = { roster : wk list; cap0 : cap; inprog : ((job*wk)*cap) list;
               queue : job list }

val roster : state -> wk list

val cap0 : state -> cap

val inprog : state -> ((job*wk)*cap) list

val queue : state -> job list

type event =
| Arrive of job
| ShiftChange of cap
| Complete of wk
| Dispatch

val queued : state -> n -> bool

val assigned : state -> n -> bool

val busy_wk : state -> wk -> bool

val free_wk : state -> wk -> bool

val dispatchable : state -> job -> bool

val pick_job : state -> job list -> job option

val pick_wk : state -> cls -> wk option

val remove_job : n -> job list -> job list

val do_dispatch : state -> (state*(job*wk)) option

val step : state -> event -> state option

val step_obs : state -> event -> (state*(job*wk) option) option

val step_opt : state option -> event -> state option

val run : event list -> state -> state option

val init : wk list -> cap -> state

val summary : state -> (n*n) list*n list
