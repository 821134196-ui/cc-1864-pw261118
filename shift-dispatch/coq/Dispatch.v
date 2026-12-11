(* ========================================================================= *)
(* Dispatch.v                                                                *)
(*                                                                           *)
(* 两班工位能力表下的派工与核验：模型、安全不变式、可执行检查器。            *)
(*                                                                           *)
(* 场景：                                                                    *)
(*   - 每个班次有一张能力表（哪些工位可办哪些类别的工单）；                  *)
(*   - 切班时正在加工（在办）的工单必须保留归属，不允许被新班重复领走；      *)
(*   - 已等待的工单按"派工时刻"的能力表与已约定的优先级派工；                *)
(*   - 切班事务前后，旧工位都可以报完成；释放的名额能否接新活，              *)
(*     取决于派工时生效的（新）班表。                                        *)
(*                                                                           *)
(* 证明目标：                                                                *)
(*   (1) 任意合法事件序列不会重派（no_redispatch / dispatch_fresh_job）；    *)
(*   (2) 任意合法事件序列不会误配（no_misassign / dispatch_spec）；          *)
(*   (3) 派工按当前班表资格与优先级、同优先级先到先派（dispatch_spec）；     *)
(*   (4) 切班保持在办归属与等待队列（shiftchange_keeps_state）；             *)
(*   (5) 不靠冻结整个队列规避冲突：各事件类在局部条件下恒可放行（no_freeze） *)
(*   (6) 只有更新资格表后才能选对工位的具体例子（replay 一组 Example）。     *)
(* ========================================================================= *)

From Coq Require Import List Arith Bool NArith.
Import ListNotations.

(* ------------------------------------------------------------------------- *)
(* 基本类型                                                                  *)
(* ------------------------------------------------------------------------- *)

Definition Wk   := N.   (* 工位编号 *)
Definition Cls  := N.   (* 工单类别 *)
Definition Prio := N.   (* 优先级，数值越大越急 *)

Record Job := mkJob {
  j_id   : N;     (* 工单号，系统内唯一（在办与在队合计） *)
  j_cls  : Cls;
  j_prio : Prio
}.

(* 能力表：允许的 (工位, 类别) 对。用具体数据而非函数，便于事件文件序列化。 *)
Definition Cap := list (Wk * Cls).

Definition qual (c : Cap) (w : Wk) (k : Cls) : bool :=
  existsb (fun '(w', k') => (w =? w')%N && (k =? k')%N) c.

(* 系统状态。inprog 的每个表项记录派工时刻的能力表快照，
   使"在办合法"成为可归纳保持的状态性质（派工时合法，切班后仍合法）。 *)
Record State := mkState {
  roster : list Wk;                  (* 工位名册（固定） *)
  cap    : Cap;                      (* 当前班次能力表 *)
  inprog : list (Job * Wk * Cap);    (* 在办：工单、工位、派工时能力表快照 *)
  queue  : list Job                  (* 等待队列，按到达顺序 *)
}.

Inductive Event :=
| Arrive      : Job -> Event   (* 新工单到达 *)
| ShiftChange : Cap -> Event   (* 切班：原子切换到新能力表 *)
| Complete    : Wk -> Event    (* 工位报完成其在办工单 *)
| Dispatch    : Event.         (* 触发一次派工决策 *)

(* ------------------------------------------------------------------------- *)
(* 谓词与派工规则                                                            *)
(* ------------------------------------------------------------------------- *)

Definition queued (s : State) (id : N) : bool :=
  existsb (fun j => (j_id j =? id)%N) (queue s).

Definition assigned (s : State) (id : N) : bool :=
  existsb (fun '(j, _, _) => (j_id j =? id)%N) (inprog s).

Definition busy_wk (s : State) (w : Wk) : bool :=
  existsb (fun '(_, w', _) => (w' =? w)%N) (inprog s).

Definition free_wk (s : State) (w : Wk) : bool := negb (busy_wk s w).

(* 工单 j 当前可派：名册中存在空闲且按当前班表有资格的工位 *)
Definition dispatchable (s : State) (j : Job) : bool :=
  existsb (fun w => free_wk s w && qual (cap s) w (j_cls j)) (roster s).

(* 选工单：优先级最高者优先；同优先级先到（队列位置靠前）者优先 *)
Fixpoint pick_job (s : State) (q : list Job) : option Job :=
  match q with
  | [] => None
  | j :: rest =>
      if dispatchable s j
      then match pick_job s rest with
           | None => Some j
           | Some b => if (j_prio j <? j_prio b)%N then Some b else Some j
           end
      else pick_job s rest
  end.

(* 选工位：名册顺序中第一个空闲且有资格者 *)
Definition pick_wk (s : State) (k : Cls) : option Wk :=
  find (fun w => free_wk s w && qual (cap s) w k) (roster s).

Definition remove_job (id : N) (q : list Job) : list Job :=
  filter (fun j => negb (j_id j =? id)%N) q.

(* 一次派工：返回新状态与 (工单, 工位) 决策 *)
Definition do_dispatch (s : State) : option (State * (Job * Wk)) :=
  match pick_job s (queue s) with
  | None => None
  | Some j =>
      match pick_wk s (j_cls j) with
      | None => None
      | Some w =>
          Some (mkState (roster s) (cap s)
                        ((j, w, cap s) :: inprog s)
                        (remove_job (j_id j) (queue s)),
                (j, w))
      end
  end.

(* ------------------------------------------------------------------------- *)
(* 事件步进（检查器语义）：不合法事件返回 None                               *)
(* ------------------------------------------------------------------------- *)

Definition step (s : State) (e : Event) : option State :=
  match e with
  | Arrive j =>
      (* 拒绝重复工单号：防止在办/在队项目被再次领走 *)
      if queued s (j_id j) || assigned s (j_id j) then None
      else Some (mkState (roster s) (cap s) (inprog s) (queue s ++ [j]))
  | ShiftChange c =>
      (* 切班只换能力表：在办归属与等待队列原样保留 *)
      Some (mkState (roster s) c (inprog s) (queue s))
  | Complete w =>
      (* 工位报完成：只要其在办即受理，与当前班表资格无关 *)
      if busy_wk s w
      then Some (mkState (roster s) (cap s)
                         (filter (fun '(_, w', _) => negb (w' =? w)%N) (inprog s))
                         (queue s))
      else None
  | Dispatch =>
      (* 无可派工单视为非法事件（调用方不应发出） *)
      option_map fst (do_dispatch s)
  end.

(* 带观测的步进：供抽取的检查器输出每次派工决策；语义与 step 一致（见下） *)
Definition step_obs (s : State) (e : Event) : option (State * option (Job * Wk)) :=
  match e with
  | Dispatch =>
      match do_dispatch s with
      | None => None
      | Some (s', jw) => Some (s', Some jw)
      end
  | _ =>
      match step s e with
      | None => None
      | Some s' => Some (s', None)
      end
  end.

Definition step_opt (acc : option State) (e : Event) : option State :=
  match acc with
  | Some s => step s e
  | None => None
  end.

Definition run (t : list Event) (s : State) : option State :=
  fold_left step_opt t (Some s).

Definition init (r : list Wk) (c : Cap) : State := mkState r c [] [].

(* 供抽取程序打印的终态摘要：(在办 (工单号,工位) 列表, 在队工单号列表) *)
Definition summary (s : State) : (list (N * N)) * (list N) :=
  (map (fun '(j, w, _) => (j_id j, w)) (inprog s), map j_id (queue s)).

(* ------------------------------------------------------------------------- *)
(* 安全不变式                                                                *)
(* ------------------------------------------------------------------------- *)

Definition q_ids  (s : State) : list N := map j_id (queue s).
Definition ip_ids (s : State) : list N := map (fun '(j, _, _) => j_id j) (inprog s).
Definition ip_wks (s : State) : list N := map (fun '(_, w, _) => w) (inprog s).

Record Inv (s : State) : Prop := {
  inv_roster_nodup : NoDup (roster s);
  inv_q_nodup      : NoDup (q_ids s);                 (* 等待工单号不重复 *)
  inv_ip_nodup     : NoDup (ip_ids s);                (* 在办工单号不重复：不重派 *)
  inv_wk_nodup     : NoDup (ip_wks s);                (* 一工位一单 *)
  inv_disj         : forall id, In id (q_ids s) -> ~ In id (ip_ids s);
  inv_qual         : forall j w c, In (j, w, c) (inprog s) ->
                       qual c w (j_cls j) = true;     (* 派工时刻有资格：不误配 *)
  inv_in_roster    : forall j w c, In (j, w, c) (inprog s) -> In w (roster s)
}.

(* ------------------------------------------------------------------------- *)
(* 辅助引理                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma NoDup_snoc : forall (A : Type) (l : list A) (x : A),
  NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros A l x. induction l as [|a l IH]; intros Hnd Hnin; simpl.
  - constructor; auto.
  - inversion Hnd as [|y l0 Hnin0 Hnd0]; subst. constructor.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Heq|[]]].
      * apply Hnin0; auto.
      * apply Hnin. left. auto.
    + apply IH; auto. intro Hin. apply Hnin. right. auto.
Qed.

Lemma NoDup_map_filter : forall (A B : Type) (g : A -> B) (P : A -> bool) (l : list A),
  NoDup (map g l) -> NoDup (map g (filter P l)).
Proof.
  intros A B g P l. induction l as [|a l IH]; intros H; simpl.
  - constructor.
  - inversion H as [|x l0 Hnin Hnd]; subst. destruct (P a) eqn:PA; simpl.
    + constructor; auto. intro Hin. apply Hnin.
      apply in_map_iff in Hin. destruct Hin as [y [Hy Hin]].
      apply filter_In in Hin. destruct Hin.
      apply in_map_iff. exists y. auto.
    + auto.
Qed.

Lemma find_some_ex : forall (A : Type) (f : A -> bool) (l : list A),
  (exists x, In x l /\ f x = true) -> exists y, find f l = Some y.
Proof.
  intros A f l. induction l as [|a l IH]; intros [x [Hin Hf]].
  - destruct Hin.
  - simpl. destruct (f a) eqn:FA.
    + exists a; reflexivity.
    + apply IH. destruct Hin as [->|Hin]; [congruence|]. exists x; auto.
Qed.

Lemma busy_wk_iff : forall s w, busy_wk s w = true <-> In w (ip_wks s).
Proof.
  intros s w. unfold busy_wk, ip_wks. rewrite existsb_exists. split.
  - intros [[[j w'] c] [Hin Heq]]. apply N.eqb_eq in Heq. subst w'.
    apply in_map_iff. exists (j, w, c). auto.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as [[[j w'] c] [Heq Hin]].
    simpl in Heq. subst w'. exists (j, w, c). split; auto. apply N.eqb_refl.
Qed.

Lemma free_wk_iff : forall s w, free_wk s w = true <-> ~ In w (ip_wks s).
Proof.
  intros s w. unfold free_wk. rewrite negb_true_iff. split.
  - intros Hf Hin. apply busy_wk_iff in Hin. rewrite Hf in Hin. discriminate.
  - intros Hnin. destruct (busy_wk s w) eqn:E; auto.
    apply busy_wk_iff in E. contradiction.
Qed.

Lemma queued_iff : forall s id, queued s id = true <-> In id (q_ids s).
Proof.
  intros s id. unfold queued, q_ids. rewrite existsb_exists. split.
  - intros [j [Hin Heq]]. apply N.eqb_eq in Heq. subst id.
    apply in_map_iff. exists j. auto.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as [j [Heq Hin]].
    subst id. exists j. split; auto. apply N.eqb_refl.
Qed.

Lemma assigned_iff : forall s id, assigned s id = true <-> In id (ip_ids s).
Proof.
  intros s id. unfold assigned, ip_ids. rewrite existsb_exists. split.
  - intros [[[j w] c] [Hin Heq]]. apply N.eqb_eq in Heq. subst id.
    apply in_map_iff. exists (j, w, c). auto.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as [[[j w] c] [Heq Hin]].
    simpl in Heq. subst id. exists (j, w, c). split; auto. apply N.eqb_refl.
Qed.

Lemma remove_job_in : forall id q j,
  In j (remove_job id q) -> In j q /\ (j_id j <> id)%N.
Proof.
  intros id q j Hin. unfold remove_job in Hin. apply filter_In in Hin.
  destruct Hin as [Hin Hf]. split; auto.
  apply negb_true_iff in Hf. apply N.eqb_neq in Hf. auto.
Qed.

Lemma dispatchable_iff : forall s j,
  dispatchable s j = true <->
  exists w, In w (roster s) /\ free_wk s w = true /\ qual (cap s) w (j_cls j) = true.
Proof.
  intros s j. unfold dispatchable. rewrite existsb_exists. split.
  - intros [w [Hin H]]. apply andb_true_iff in H. exists w. tauto.
  - intros [w [Hin [H1 H2]]]. exists w. split; auto.
    apply andb_true_iff. auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* 派工选择的规约引理                                                        *)
(* ------------------------------------------------------------------------- *)

Lemma pick_job_none : forall s q,
  pick_job s q = None -> forall j', In j' q -> dispatchable s j' = false.
Proof.
  intros s q. induction q as [|j0 rest IH]; intros H j' Hin.
  - destruct Hin.
  - simpl in H. destruct (dispatchable s j0) eqn:D.
    + destruct (pick_job s rest) as [b|] eqn:P.
      * destruct (N.ltb (j_prio j0) (j_prio b)); discriminate.
      * discriminate.
    + destruct Hin as [->|Hin]; auto.
Qed.

Lemma pick_job_some_ex : forall s q,
  (exists j, In j q /\ dispatchable s j = true) ->
  exists j', pick_job s q = Some j'.
Proof.
  intros s q. induction q as [|j0 rest IH]; intros [j [Hin D]].
  - destruct Hin.
  - simpl. destruct (dispatchable s j0) eqn:D0.
    + destruct (pick_job s rest) as [b|].
      * destruct (N.ltb (j_prio j0) (j_prio b)); eexists; reflexivity.
      * eexists; reflexivity.
    + apply IH. destruct Hin as [->|Hin]; [congruence|]. exists j; auto.
Qed.

(* 选中工单的确切规约：可派、优先级最大、同优先级中位置最靠前 *)
Lemma pick_job_spec : forall s q j,
  pick_job s q = Some j ->
  exists pre post, q = pre ++ j :: post /\
    dispatchable s j = true /\
    (forall j', In j' pre -> dispatchable s j' = true -> (j_prio j' < j_prio j)%N) /\
    (forall j', In j' post -> dispatchable s j' = true -> (j_prio j' <= j_prio j)%N).
Proof.
  intros s q. induction q as [|j0 rest IH]; intros j H.
  - discriminate.
  - simpl in H. destruct (dispatchable s j0) eqn:D0.
    + destruct (pick_job s rest) as [b|] eqn:P.
      * (* IH 中 pick_job s rest 已被 destruct 替换为 Some b *)
        destruct (IH b eq_refl) as [pre [post [Heq [Db [Hpre Hpost]]]]].
        subst rest. destruct (N.ltb (j_prio j0) (j_prio b)) eqn:E.
        -- (* 后者 b 更急：b 中选 *)
           injection H as ->.
           exists (j0 :: pre), post. split; [reflexivity|]. split; [assumption|].
           split; [|assumption].
           intros j' [->|Hin] Dj'.
           ++ apply N.ltb_lt. assumption.
           ++ apply Hpre; assumption.
        -- (* j0 不劣于 b：j0 中选（同优先级先到先派） *)
           injection H as ->.
           apply N.ltb_ge in E.
           exists [], (pre ++ b :: post). split; [reflexivity|]. split; [assumption|].
           split; [intros j' []|].
           intros j' Hin Dj'. apply in_app_or in Hin.
           destruct Hin as [Hin|[->|Hin]].
           ++ apply Hpre in Hin; auto.
              exact (N.lt_le_incl _ _ (N.lt_le_trans _ _ _ Hin E)).
           ++ assumption.
           ++ apply Hpost in Hin; auto.
              exact (N.le_trans _ _ _ Hin E).
      * injection H as ->.
        exists [], rest. split; [reflexivity|]. split; [assumption|].
        split; [intros j' []|].
        intros j' Hin Dj'.
        pose proof (pick_job_none s rest P j' Hin) as Pn. congruence.
    + apply IH in H. destruct H as [pre [post [Heq [D [Hpre Hpost]]]]].
      subst rest. exists (j0 :: pre), post. split; [reflexivity|].
      split; [assumption|]. split; [|assumption].
      intros j' [->|Hin] Dj'; [congruence|]. apply Hpre; auto.
Qed.

Lemma pick_wk_spec : forall s k w,
  pick_wk s k = Some w ->
  In w (roster s) /\ free_wk s w = true /\ qual (cap s) w k = true.
Proof.
  intros s k w H. unfold pick_wk in H. apply find_some in H.
  destruct H as [Hin Hf]. apply andb_true_iff in Hf. tauto.
Qed.

Lemma pick_wk_some_ex : forall s k,
  (exists w, In w (roster s) /\ free_wk s w = true /\ qual (cap s) w k = true) ->
  exists w', pick_wk s k = Some w'.
Proof.
  intros s k H. unfold pick_wk. apply find_some_ex.
  destruct H as [w [Hin [H1 H2]]]. exists w. split; auto.
  apply andb_true_iff. auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* 核心定理                                                                  *)
(* ------------------------------------------------------------------------- *)

(* 派工步的完整刻画：按当前班表资格选工位（不误配），按优先级与先到先派选工单 *)
Theorem dispatch_spec : forall s s',
  step s Dispatch = Some s' ->
  exists j w pre post,
    queue s = pre ++ j :: post /\
    s' = mkState (roster s) (cap s) ((j, w, cap s) :: inprog s)
                 (remove_job (j_id j) (queue s)) /\
    In j (queue s) /\
    dispatchable s j = true /\
    In w (roster s) /\ free_wk s w = true /\ qual (cap s) w (j_cls j) = true /\
    (forall j', In j' pre -> dispatchable s j' = true -> (j_prio j' < j_prio j)%N) /\
    (forall j', In j' post -> dispatchable s j' = true -> (j_prio j' <= j_prio j)%N).
Proof.
  intros s s' H. unfold step, do_dispatch in H.
  destruct (pick_job s (queue s)) as [j|] eqn:P; [|discriminate].
  apply pick_job_spec in P. destruct P as [pre [post [Hq [Dj [Hpre Hpost]]]]].
  destruct (pick_wk s (j_cls j)) as [w|] eqn:PW.
  2: { exfalso. apply dispatchable_iff in Dj.
       destruct Dj as [w0 [Hin [Hfr Hq0]]].
       destruct (pick_wk_some_ex s (j_cls j)) as [w1 HW]; [exists w0; auto|].
       congruence. }
  apply pick_wk_spec in PW. destruct PW as [Hwr [Hfr Hqual]].
  simpl in H. injection H as Hs'. subst s'.
  exists j, w, pre, post. repeat split; auto.
  rewrite Hq. apply in_or_app. right. left. reflexivity.
Qed.

(* 不变式在任意单步下保持 *)
Theorem step_preserves_inv : forall s e s',
  Inv s -> step s e = Some s' -> Inv s'.
Proof.
  intros s e s' HI Hstep. destruct HI. destruct e.
  - (* Arrive *)
    simpl in Hstep.
    destruct (queued s (j_id j) || assigned s (j_id j)) eqn:F; [discriminate|].
    apply orb_false_iff in F. destruct F as [Fq Fa].
    injection Hstep as Hs'. subst s'. constructor; unfold q_ids, ip_ids, ip_wks; simpl; auto.
    + (* 队列工单号仍不重复 *)
      rewrite map_app. simpl. apply NoDup_snoc; auto.
      intro Hin. apply queued_iff in Hin. congruence.
    + (* 在办与在队仍不相交 *)
      intros id Hin. rewrite map_app in Hin. simpl in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin|[Heq|[]]].
      * intro Hin2. apply (inv_disj0 id); auto.
      * subst id. intro Hin2. apply assigned_iff in Hin2. congruence.
  - (* ShiftChange：在办与队列不动，全部不变式原样保持 *)
    simpl in Hstep. injection Hstep as Hs'. subst s'.
    constructor; unfold q_ids, ip_ids, ip_wks; simpl; auto.
  - (* Complete *)
    simpl in Hstep. destruct (busy_wk s w) eqn:B; [|discriminate].
    injection Hstep as Hs'. subst s'. constructor; unfold q_ids, ip_ids, ip_wks; simpl; auto.
    + apply NoDup_map_filter; auto.
    + apply NoDup_map_filter; auto.
    + intros id Hq Hin. apply (inv_disj0 id Hq).
      apply in_map_iff in Hin. destruct Hin as [x [Hg Hin]].
      apply filter_In in Hin. destruct Hin as [Hin _].
      apply in_map_iff. exists x. auto.
    + intros j0 w0 c0 Hin. apply filter_In in Hin. destruct Hin as [Hin _].
      exact (inv_qual0 j0 w0 c0 Hin).
    + intros j0 w0 c0 Hin. apply filter_In in Hin. destruct Hin as [Hin _].
      exact (inv_in_roster0 j0 w0 c0 Hin).
  - (* Dispatch *)
    apply dispatch_spec in Hstep.
    destruct Hstep as [j [w [pre [post [Hq [Hs' [Hinq [Dj [Hwr [Hfr [Hqual _]]]]]]]]]]].
    subst s'. constructor; unfold q_ids, ip_ids, ip_wks; simpl; auto.
    + apply NoDup_map_filter; auto.
    + (* 新在办工单号此前不在在办中 *)
      constructor; auto. intro Hin. apply (inv_disj0 (j_id j)).
      * apply in_map_iff. exists j. auto.
      * exact Hin.
    + (* 新占用工位此前空闲 *)
      constructor; auto. intro Hin. apply free_wk_iff in Hfr.
      apply Hfr. exact Hin.
    + (* 在办与在队仍不相交 *)
      intros id Hin. apply in_map_iff in Hin. destruct Hin as [j' [Hid Hin]].
      apply remove_job_in in Hin. destruct Hin as [Hin Hne]. subst id.
      intros [Heq|Hin'].
      * apply Hne. symmetry. exact Heq.
      * apply (inv_disj0 (j_id j')); auto.
        apply in_map_iff. exists j'. auto.
    + (* 新表项按当前班表有资格；旧表项由归纳假设保持 *)
      intros j0 w0 c0 Hin. destruct Hin as [Heq|Hin];
        [|exact (inv_qual0 j0 w0 c0 Hin)].
      injection Heq as Hj Hw Hc. subst. assumption.
    + intros j0 w0 c0 Hin. destruct Hin as [Heq|Hin];
        [|exact (inv_in_roster0 j0 w0 c0 Hin)].
      injection Heq as Hj Hw Hc. subst. assumption.
Qed.

Lemma run_none : forall t, fold_left step_opt t None = None.
Proof. induction t; simpl; auto. Qed.

(* 不变式在任意合法事件序列下保持 *)
Theorem run_preserves_inv : forall t s s',
  Inv s -> fold_left step_opt t (Some s) = Some s' -> Inv s'.
Proof.
  induction t as [|e t IH]; intros s s' HI Hrun.
  - simpl in Hrun. injection Hrun as ->. assumption.
  - simpl in Hrun. destruct (step s e) as [s0|] eqn:E; [|rewrite run_none in Hrun; discriminate].
    apply (IH s0 s'); auto. apply (step_preserves_inv s e s0); auto.
Qed.

Lemma init_inv : forall r c, NoDup r -> Inv (init r c).
Proof.
  intros r c Hnd. unfold init. constructor; unfold q_ids, ip_ids, ip_wks; simpl.
  - exact Hnd.
  - constructor.
  - constructor.
  - constructor.
  - intros id [].
  - intros j w c0 [].
  - intros j w c0 [].
Qed.

(* 任意合法事件序列到达的状态都满足安全不变式 *)
Theorem safe_trace : forall t r c s,
  NoDup r -> run t (init r c) = Some s -> Inv s.
Proof.
  intros t r c s Hnd Hrun. unfold run in Hrun.
  apply (run_preserves_inv t (init r c) s); auto. apply init_inv; auto.
Qed.

(* (1) 不重派：在办工单号互不重复，一工位一单，在队与在办不相交 *)
Theorem no_redispatch : forall t r c s,
  NoDup r -> run t (init r c) = Some s ->
  NoDup (ip_ids s) /\ NoDup (ip_wks s) /\
  (forall id, In id (q_ids s) -> ~ In id (ip_ids s)).
Proof.
  intros t r c s Hnd Hrun. apply safe_trace in Hrun as HI; auto.
  destruct HI. split; [exact inv_ip_nodup0|].
  split; [exact inv_wk_nodup0|]. exact inv_disj0.
Qed.

(* (2) 不误配：每个在办表项在其派工时刻的班表下有资格 *)
Theorem no_misassign : forall t r c s,
  NoDup r -> run t (init r c) = Some s ->
  forall j w cs, In (j, w, cs) (inprog s) -> qual cs w (j_cls j) = true.
Proof.
  intros t r c s Hnd Hrun. apply safe_trace in Hrun as HI; auto.
  destruct HI. exact inv_qual0.
Qed.

(* (1') 不重派的逐步表述：新派工单此前不在办，派后在办 *)
Corollary dispatch_fresh_job : forall s s',
  Inv s -> step s Dispatch = Some s' ->
  exists j w, In (j, w, cap s) (inprog s') /\
              ~ In (j_id j) (ip_ids s) /\
              In (j_id j) (ip_ids s').
Proof.
  intros s s' HI Hstep. destruct HI.
  apply dispatch_spec in Hstep.
  destruct Hstep as [j [w [pre [post [Hq [Hs' [Hinq _]]]]]]]. subst s'.
  exists j, w. split; [|split].
  - simpl. left. reflexivity.
  - intro Hin. apply (inv_disj0 (j_id j)).
    + apply in_map_iff. exists j. auto.
    + exact Hin.
  - unfold ip_ids. simpl. left. reflexivity.
Qed.

(* (4) 切班保持在办归属与等待队列 *)
Theorem shiftchange_keeps_state : forall s c s',
  step s (ShiftChange c) = Some s' ->
  inprog s' = inprog s /\ queue s' = queue s /\ roster s' = roster s.
Proof.
  intros s c s' H. simpl in H. injection H as Hs'. subst s'. repeat split.
Qed.

(* (5) 各类事件在局部条件下恒可放行：不靠冻结规避冲突 *)
Theorem complete_enabled : forall s w,
  busy_wk s w = true -> exists s', step s (Complete w) = Some s'.
Proof. intros s w Hb. unfold step. rewrite Hb. eexists. reflexivity. Qed.

(* 旧工位在切班后仍可报完成，哪怕新班表已无其资格 *)
Theorem complete_enabled_unqualified : forall s j w cs,
  In (j, w, cs) (inprog s) ->
  qual (cap s) w (j_cls j) = false ->
  exists s', step s (Complete w) = Some s'.
Proof.
  intros s j w cs Hin _. apply complete_enabled.
  apply busy_wk_iff. apply in_map_iff. exists (j, w, cs). auto.
Qed.

Theorem arrive_enabled : forall s j,
  queued s (j_id j) = false -> assigned s (j_id j) = false ->
  exists s', step s (Arrive j) = Some s'.
Proof.
  intros s j Hq Ha. unfold step. rewrite Hq, Ha. eexists. reflexivity.
Qed.

Theorem shiftchange_enabled : forall s c,
  exists s', step s (ShiftChange c) = Some s'.
Proof. intros s c. eexists. reflexivity. Qed.

(* 只要队列里存在与某个空闲工位资格匹配的工单，派工即可行 *)
Theorem dispatch_enabled : forall s,
  (exists j, In j (queue s) /\ dispatchable s j = true) ->
  exists s', step s Dispatch = Some s'.
Proof.
  intros s [j [Hin Dj]].
  destruct (pick_job_some_ex s (queue s)) as [j' P]; [exists j; auto|].
  pose proof P as Pj. apply pick_job_spec in P.
  destruct P as [pre [post [_ [Dj' _]]]].
  apply dispatchable_iff in Dj'. destruct Dj' as [w [Hinw [Hfr Hq]]].
  destruct (pick_wk_some_ex s (j_cls j')) as [w' PW]; [exists w; auto|].
  unfold step, do_dispatch. rewrite Pj, PW. eexists. reflexivity.
Qed.

(* 汇总：任何状态下，切班/完成/到达/派工各自只受局部条件约束，
   系统不存在"冻结整个队列"的全局阻塞态 *)
Theorem no_freeze : forall s,
  (forall c, exists s', step s (ShiftChange c) = Some s') /\
  (forall w, busy_wk s w = true -> exists s', step s (Complete w) = Some s') /\
  (forall j, queued s (j_id j) = false -> assigned s (j_id j) = false ->
             exists s', step s (Arrive j) = Some s') /\
  ((exists j, In j (queue s) /\ dispatchable s j = true) ->
   exists s', step s Dispatch = Some s').
Proof.
  intros s. repeat split.
  - apply shiftchange_enabled.
  - apply complete_enabled.
  - apply arrive_enabled.
  - apply dispatch_enabled.
Qed.

(* step_obs 与 step 语义一致：抽取的检查器执行的就是已证明的语义 *)
Lemma step_obs_agree_some : forall s e s' o,
  step_obs s e = Some (s', o) -> step s e = Some s'.
Proof.
  intros s e s' o H. destruct e; unfold step_obs in H.
  - destruct (step s (Arrive j)) as [s0|] eqn:E; [|discriminate].
    injection H as Hs Ho. subst. reflexivity.
  - destruct (step s (ShiftChange c)) as [s0|] eqn:E; [|discriminate].
    injection H as Hs Ho. subst. reflexivity.
  - destruct (step s (Complete w)) as [s0|] eqn:E; [|discriminate].
    injection H as Hs Ho. subst. reflexivity.
  - unfold step. destruct (do_dispatch s) as [[s0 jw]|] eqn:D; [|discriminate].
    injection H as Hs Ho. subst. reflexivity.
Qed.

Lemma step_obs_agree_none : forall s e,
  step_obs s e = None -> step s e = None.
Proof.
  intros s e H. destruct e; unfold step_obs in H.
  - destruct (step s (Arrive j)) as [s0|] eqn:E; [discriminate|].
    reflexivity.
  - destruct (step s (ShiftChange c)) as [s0|] eqn:E; [discriminate|].
    reflexivity.
  - destruct (step s (Complete w)) as [s0|] eqn:E; [discriminate|].
    reflexivity.
  - unfold step. destruct (do_dispatch s) as [[s0 jw]|] eqn:D; [discriminate|].
    reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* (6) 具体例子：两班能力表、两种完成先后的回放、更新资格后才选对人          *)
(* ------------------------------------------------------------------------- *)

Section Examples.
Local Open Scope N_scope.

Definition w1 : Wk := 1.   (* 工位一 *)
Definition w2 : Wk := 2.   (* 工位二 *)
Definition clsA : Cls := 1. (* 甲类 *)
Definition clsB : Cls := 2. (* 乙类 *)

(* 旧班表：w1 可办甲、乙；w2 可办乙 *)
Definition oldCap : Cap := [(w1, clsA); (w1, clsB); (w2, clsB)].
(* 新班表：甲类资格移到 w2；w1 只保留乙 *)
Definition newCap : Cap := [(w1, clsB); (w2, clsA); (w2, clsB)].

Definition jA1 := mkJob 10 clsA 5.  (* 在办的甲类工单 *)
Definition jA2 := mkJob 11 clsA 5.  (* 等待的甲类工单 *)
Definition jB1 := mkJob 12 clsB 5.  (* 等待的乙类工单 *)

Definition roster2 := [w1; w2].

Lemma roster2_nodup : NoDup roster2.
Proof.
  unfold roster2, w1, w2. constructor.
  - intros [H|[]]. discriminate.
  - constructor; [intros []|constructor].
Qed.

(* 公共前缀：jA1 到达并派给 w1（旧表），jA2、jB1 入队等待 *)
Definition prefix :=
  [Arrive jA1; Dispatch; Arrive jA2; Arrive jB1].

(* 回放一：切班前完成 *)
Definition seq_complete_first :=
  prefix ++ [Complete w1; ShiftChange newCap; Dispatch; Dispatch].
(* 回放二：切班后完成 *)
Definition seq_shift_first :=
  prefix ++ [ShiftChange newCap; Complete w1; Dispatch; Dispatch].

(* 回放一终态：jA2 按新表派给 w2，jB1 派给 w1 *)
Example replay_complete_first :
  run seq_complete_first (init roster2 oldCap) =
  Some (mkState roster2 newCap [(jB1, w1, newCap); (jA2, w2, newCap)] []).
Proof. vm_compute. reflexivity. Qed.

(* 回放二终态：与回放一完全一致（同一切班、两种完成先后殊途同归） *)
Example replay_shift_first :
  run seq_shift_first (init roster2 oldCap) =
  Some (mkState roster2 newCap [(jB1, w1, newCap); (jA2, w2, newCap)] []).
Proof. vm_compute. reflexivity. Qed.

(* 回放二中间态：切班后在办归属保持（jA1 仍挂在 w1，快照为旧表），
   等待队列原样保留 *)
Example shift_preserves_ownership :
  run (prefix ++ [ShiftChange newCap]) (init roster2 oldCap) =
  Some (mkState roster2 newCap [(jA1, w1, oldCap)] [jA2; jB1]).
Proof. vm_compute. reflexivity. Qed.

(* 切班后旧工位 w1 报完成被受理（新表已无 w1 的甲类资格） *)
Example old_wk_completes_after_shift :
  run (prefix ++ [ShiftChange newCap; Complete w1]) (init roster2 oldCap) =
  Some (mkState roster2 newCap [] [jA2; jB1]).
Proof. vm_compute. reflexivity. Qed.

(* 对照：不切班时，同一队列下甲类工单 jA2 派给 w1（旧资格）。
   只有更新资格表后，派工才会把甲类派给 w2 —— 即"选对人"。 *)
Example old_table_picks_w1 :
  run (prefix ++ [Complete w1; Dispatch]) (init roster2 oldCap) =
  Some (mkState roster2 oldCap [(jA2, w1, oldCap)] [jB1]).
Proof. vm_compute. reflexivity. Qed.

(* 优先级规约的具体体现：高优先级后来者先派 *)
Example priority_respected :
  run [Arrive (mkJob 20 clsB 1); Arrive (mkJob 21 clsB 9); Dispatch]
      (init roster2 oldCap) =
  Some (mkState roster2 oldCap [(mkJob 21 clsB 9, w1, oldCap)] [mkJob 20 clsB 1]).
Proof. vm_compute. reflexivity. Qed.

(* 核验拒绝：重复工单号（在办项目被再次领取的尝试） *)
Example reject_duplicate_arrive :
  run [Arrive jA1; Dispatch; Arrive jA1] (init roster2 oldCap) = None.
Proof. vm_compute. reflexivity. Qed.

(* 核验拒绝：空闲工位报完成 *)
Example reject_idle_complete :
  run [Complete w1] (init roster2 oldCap) = None.
Proof. vm_compute. reflexivity. Qed.

(* 核验拒绝：无可派工单时的派工事件 *)
Example reject_empty_dispatch :
  run [Dispatch] (init roster2 oldCap) = None.
Proof. vm_compute. reflexivity. Qed.

End Examples.
