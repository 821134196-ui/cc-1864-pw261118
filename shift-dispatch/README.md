# 切班派工的形式化核验（Coq + 抽取检查器）

两班工位的能力表不同，切班时正在加工的项目有时被新班**重复领走**，而
已等待的项目仍按**旧班资格**排队。本交付用 Coq 建立派工/核验语义并证明：

- **保留合法在办项目**：切班不清空在办，在办工单按其*派工时刻*的班表快照
  保持合法（祖父条款是状态不变量，而非时序论证）；
- **新派项目按新资格和已约定的优先级运行**：切班后的派工只看新班表，
  优先级高者先派，同优先级按到达先后（FIFO），工位按名册顺序取第一个
  空闲且具备新班资格者；
- **任意合法事件序列不会重派或误配**：对任意事件轨迹证明安全性
  （`no_redispatch`、`no_misassign`），不限于具体样例；
- **不会通过冻结整个队列规避冲突**：逐事件类别证明可执行性
  （`no_freeze`）——到达、切班*总是*可执行；完成、派工只依赖各自的
  局部条件，系统无需停摆；
- **只有更新资格后才能选对人**：同一队列，旧表把甲类派给 w1，
  切班更新后派给 w2（`old_table_picks_w1` vs `replay_*`）；
- **同一次切班、两种完成先后的回放**：切班前完成与切班后完成两条
  事件序列收敛到同一末态（`replay_complete_first` ≡ `replay_shift_first`），
  且切班事务未完成时旧工位报完成仍被受理
  （`old_wk_completes_after_shift`），释放名额能否接新活由**新班表**决定。

全部证明 **0 公理**（`coqchk` 报告 `Axioms: <none>`），样例结论由
`vm_compute` 在 Coq 内算出，抽取出的检查器在相同样例上给出一致结果。

## 目录结构

```
shift-dispatch/
├── coq/
│   ├── Dispatch.v      核心交付：模型、不变量、安全性/活性证明、样例
│   └── Extract.v       抽取入口：coqc Extract.v 生成 checker.ml
├── ocaml/
│   └── main.ml         手写驱动：解析事件文件，逐条调用已证明的 step_obs
├── samples/            本地样例（.events）及期望输出（.expected）
│   ├── seqA_complete_first.events   回放一：切班前完成
│   ├── seqB_shift_first.events      回放二：切班后完成（同一次切班）
│   ├── seqC_old_table.events        对照组：不切班（旧表选 w1）
│   └── seqD_reject.events           核验拒绝：重复领取在办工单
├── tools/
│   └── gen_events.py   本地工单生成器：把负载扩到 10 万事件 / 500 工位
└── Makefile            Unix 便利目标（Windows 命令见下文）
```

## 模型设计（coq/Dispatch.v）

- **类型**：`Wk / Cls / Prio := N`（二进制正数，抽取为高效 OCaml 代数类型，
  避免一元 nat 爆炸）；`Job = { j_id; j_cls; j_prio }`；
  **能力表是具体数据** `Cap = list (Wk * Cls)`，可序列化进事件文件，
  切班事件直接携带新表。
- **状态**：`State = { roster; cap; inprog; queue }`。
  关键设计：`inprog : list (Job * Wk * Cap)` —— 每条在办记录携带
  **派工时刻的班表快照**。"在办合法"因此是普通的状态不变量
  `qual 快照 w (j_cls j) = true`，切班（只换 `cap` 字段）自动保持它，
  无需任何时序推理。
- **事件**：`Arrive j | ShiftChange c | Complete w | Dispatch`。
  `step : State -> Event -> option State` 即**核验器**：非法事件返回
  `None`（重复工单号、空闲工位报完成、无可派工单时派工，均被拒绝）。
- **派工规则**（`do_dispatch`）：`pick_job` 扫队列取优先级最高者
  （并列取先到者），且要求存在空闲且按*当前*班表具备资格的工位；
  `pick_wk` 按名册顺序取第一个空闲且具备资格的工位。派工记录以
  当前班表为快照写入在办。
- **不变量** `Inv`（7 条）：名册/队列/在办工单号/在办工位各自无重复，
  队列与在办工单号不交，在办按其快照具备资格，在办工位在名册内。

## 定理地图

| 定理 | 内容 |
|---|---|
| `dispatch_spec` | 单次派工的结果刻画：所派工单在队列中、按新表具备资格、工位空闲在名册；队列中无更优先的可派工单 |
| `step_preserves_inv` | 任意合法一步保持 `Inv` |
| `run_preserves_inv` | 任意合法事件序列保持 `Inv`（对轨迹归纳） |
| `safe_trace` | 初态起任意合法轨迹全程满足 `Inv` |
| `no_redispatch` | **不重派**：任意轨迹下，在办或队列中的工单号互不重复，同一工单不会被领取两次 |
| `no_misassign` | **不误配**：任意轨迹下，每条在办记录按其班表快照具备资格且工位在名册内 |
| `dispatch_fresh_job` | 派工出的工单此前既不在办也不在队列 |
| `shiftchange_keeps_state` | 切班只换班表：在办、队列、名册原样保留 |
| `complete_enabled_unqualified` | 旧工位在切班后报完成仍被受理——即使新表已无其资格 |
| `no_freeze` | **不冻结**：到达、切班恒可执行；完成只需该工位忙；派工只需存在可派工单。无需冻结队列规避冲突 |
| `replay_complete_first` / `replay_shift_first` | 同一次切班、两种完成先后，两条回放收敛到同一末态 |
| `shift_preserves_ownership` | 切班后在办归属不变（jA1 仍挂 w1，快照为旧表） |
| `old_table_picks_w1` | 对照：不切班时甲类新单派给 w1 —— 只有更新资格表后才派给 w2 |
| `reject_duplicate_arrive` 等 | 核验拒绝：重复领取、空闲报完成、空派工 |

## 复核证明与运行检查器

### Linux / macOS（本机已验证：Coq 8.16.1 + OCaml 4.13.1）

```sh
# 1. 编译并独立复核证明（0 公理）
cd coq
coqc Dispatch.v
coqchk -o Dispatch         # 末尾应见 Axioms: <none>

# 2. 抽取 OCaml 核心并构建检查器
coqc Extract.v             # 生成 checker.ml / checker.mli
ocamlopt -c checker.mli
ocamlopt -c checker.ml
cd ..
ocamlopt -I coq coq/checker.cmx ocaml/main.ml -o checker

# 3. 回放样例（输出应与 .expected 完全一致）
./checker samples/seqA_complete_first.events
diff <(./checker samples/seqB_shift_first.events) samples/seqB_shift_first.expected
./checker samples/seqD_reject.events   # 应打印 REJECTED 并以状态码 1 退出

# 4. 负载测试：10 万事件 / 500 工位
python3 tools/gen_events.py --events 100000 --wks 500 --classes 4 \
    --seed 20261211 --out load.events
/usr/bin/time -v ./checker load.events --quiet   # 观察 Maximum resident set size
```

或直接 `make` / `make samples` / `make load`。

### Windows（命令按 Coq Platform / Diskuv OCaml 标准用法给出）

前置：安装 **Coq Platform 8.16**（含 coqc、coqchk）与 **OCaml**
（Coq Platform 自带的 cygwin 环境即含 ocamlopt；或 Diskuv OCaml）。
在"Coq Platform 命令行"（或普通 cmd，PATH 配好）中：

```bat
cd coq
coqc Dispatch.v
coqchk -o Dispatch
coqc Extract.v
ocamlopt -c checker.mli
ocamlopt -c checker.ml
cd ..
ocamlopt -I coq coq\checker.cmx ocaml\main.ml -o checker.exe

checker.exe samples\seqA_complete_first.events
checker.exe samples\seqD_reject.events

python tools\gen_events.py --events 100000 --wks 500 --classes 4 --seed 20261211 --out load.events
checker.exe load.events --quiet
```

若只有字节码编译器，把 `ocamlopt` 换成 `ocamlc`（产物为 checker.cmo，
链接命令相应改为 `ocamlc -I coq coq\checker.cmo ocaml\main.ml -o checker.exe`）。
Windows 没有 `/usr/bin/time`：计时可用 PowerShell
`Measure-Command { .\checker.exe load.events --quiet }`，
峰值内存可在任务管理器"峰值工作集"列观察。

## 事件文件格式

```
ROSTER 1 2            工位名册（首行）
CAP 1:1,1:2,2:2       初始班表：工位:类别 对，逗号分隔（空表写 CAP）
ARRIVE 10 1 5         工单到达：工单号 类别 优先级
DISPATCH              触发一次派工
COMPLETE 1            工位 1 报完成
SHIFT 1:2,2:1,2:2     切班到新能力表（空表写 SHIFT）
# 注释行与空行忽略
```

检查器逐条调用**抽取自已证明语义的** `step_obs`：合法事件推进状态并
打印 `DISPATCH job=.. wk=.. cls=.. prio=..`；非法事件打印
`REJECTED line=<n> <原文>` 并以状态码 1 退出；正常结束打印
`DONE events=<n> rejected=0 inprog=<k> queue=<m>` 及在办清单。

## 样例回放（与 Coq Examples 一一对应）

两班能力表：旧班 `oldCap`：w1 可办甲(1)、乙(2)，w2 可办乙(2)；
新班 `newCap`：甲类资格移到 w2，w1 只留乙。在办：甲类工单 10 挂在 w1；
等待队列：甲类 11、乙类 12。

| 文件 | 事件序列 | 结果 |
|---|---|---|
| seqA | 完成 w1 → **切班** → 派×2 | 甲 11→**w2**（新表），乙 12→w1 |
| seqB | **切班** → 完成 w1 → 派×2 | 与 seqA 同一末态（汇合）；切班后、完成前在办归属不变 |
| seqC | 完成 w1 → 派×2（不切班） | 甲 11→**w1**（旧表）——对照：只有更新资格后才选对 w2 |
| seqD | 在办工单 10 再次 ARRIVE | `REJECTED line=7`，退出码 1 |

## 负载测试（本机实测）

`tools/gen_events.py` 生成全资格表（500 工位 × 4 类 = 2000 对）、
在办钉在 90%（450/500）高水位、队列保持小积压的事件流，
途中插入 3 次切班。实测（`/usr/bin/time -v`）：

```
DONE events=100000 rejected=0 inprog=448 queue=2
Maximum resident set size: 7296 KB  (≈ 7.1 MiB，预算 128 MiB 的 5.6%)
Elapsed (wall clock): 0:49
```

10 万事件全部接受、0 拒绝，**峰值 RSS 7.1 MiB ≤ 128 MiB**。
说明：检查器刻意保持与已证明模型逐行对应的朴素链表实现，
单次派工复杂度 O(队列长 × 名册 × 在办)；90% 占用下名册扫描约
W/10 次探测即短路，故 10 万事件约 49 s 完成。内存与事件数无关
（状态大小恒定），预算余量充足。

## 验证状态清单（如实）

| 项目 | 状态 |
|---|---|
| `coqc Dispatch.v` 编译 | ✅ 本机（Linux, Coq 8.16.1）通过 |
| `coqchk -o Dispatch` 独立复核 | ✅ 通过，`Axioms: <none>`，0 Admitted |
| `coqc Extract.v` 抽取 | ✅ 生成 checker.ml（315 行） |
| ocamlopt 构建检查器 | ✅ 本机（OCaml 4.13.1）通过 |
| 4 个样例回放与 .expected 逐一 diff | ✅ 全部一致（含拒绝路径退出码 1） |
| 负载：10 万事件 / 500 工位 / RSS ≤ 128 MiB | ✅ 实测 7.1 MiB / 49 s / 0 拒绝 |
| Windows 下命令 | ⚠️ 按 Coq Platform / Diskuv OCaml 标准用法写出；本机无 Windows 环境，未实际执行（按要求未安装任何工具、未用 Docker/WSL） |
