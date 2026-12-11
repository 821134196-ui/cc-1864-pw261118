(* ========================================================================= *)
(* Extract.v — 把已证明的派工/核验语义抽取为 OCaml 检查器核心                *)
(*                                                                           *)
(* 用法：coqc Dispatch.v && coqc Extract.v  （生成 checker.ml）              *)
(* 生成的 checker.ml 与 ocaml/main.ml（手写驱动）一起编译即可得到检查器。    *)
(* ========================================================================= *)

From Coq Require Import Extraction.
Require Import Dispatch.

Extraction Language OCaml.

(* 用 OCaml 原生类型，避免额外包装。
   注意：构造子列表必须与 Coq 归纳类型的构造子声明顺序一致：
   option 在 Coq 中先 Some 后 None。 *)
Extract Inductive list => "list" [ "[]" "(::)" ].
Extract Inductive option => "option" [ "Some" "None" ].
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive prod => "(*)" [ "(,)" ].

(* N 抽取为 OCaml 代数二进制数（N0 | Npos of positive），
   比较为结构递归，深度为数值的二进制位数，无栈溢出风险。 *)

Extraction "checker.ml"
  (* 构造与访问 *)
  mkJob mkState init
  j_id j_cls j_prio roster cap inprog queue
  (* 语义函数（即已证明安全的 step/run）；Event 类型及其构造子
     Arrive/ShiftChange/Complete/Dispatch 作为依赖自动抽出 *)
  step step_obs run summary
  qual dispatchable pick_job pick_wk.
