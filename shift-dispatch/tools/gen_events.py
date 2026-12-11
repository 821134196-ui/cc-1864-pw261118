#!/usr/bin/env python3
"""本地工单/事件生成器：为负载测试生成合法事件流。

生成的事件流保证被检查器全部接受（合法性由生成器的不变量保证）：
  - ARRIVE 使用递增工单号，绝不重复；
  - DISPATCH 只在"队列非空且有空闲工位"时发出（全资格表下必可派）；
  - COMPLETE 只针对忙碌工位；
  - SHIFT 使用同一张全资格表（不改变派工行为，仅增加事件压力）。

负载形态：先以到达爆发制造积压，随后把在办数钉在工位数的 90%
（默认 500 工位时在办约 450，空闲约 50），队列保持个位数小积压。
这样 500 工位规模被充分应力（名册 500、在办 450、资格表 2000 项），
同时单次派工的名册扫描在约 W/10 次探测内短路，检查器整体为
O(事件数 × 队列长 × 名册/10 × 在办)，十万事件可在数秒内完成。

用法：
  python3 gen_events.py --events 100000 --wks 500 --classes 4 \
      --seed 20261211 --out load.events
"""

import argparse
import heapq
import random


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--events", type=int, default=100000, help="事件条数")
    ap.add_argument("--wks", type=int, default=500, help="工位数")
    ap.add_argument("--classes", type=int, default=4, help="工单类别数")
    ap.add_argument("--maxbusy", type=int, default=0,
                    help="在办数上限（默认工位数的 90%%）")
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--out", required=True, help="输出事件文件")
    args = ap.parse_args()

    rng = random.Random(args.seed)
    W, K = args.wks, args.classes
    maxbusy = args.maxbusy if args.maxbusy > 0 else (W * 9) // 10

    # 全资格表：每个工位可办每个类别（负载测试关注规模而非资格组合）
    cap = ",".join(f"{w}:{k}" for w in range(W) for k in range(K))

    lines = [
        f"ROSTER {' '.join(str(w) for w in range(W))}",
        f"CAP {cap}",
    ]

    free = list(range(W))  # 空闲工位小根堆（与名册顺序一致）
    heapq.heapify(free)
    busy = []              # 忙碌工位（供随机挑选完成）
    queued = 0             # 等待队列长度
    next_id = 1
    emitted = 0
    busy_high = 0          # 在办数高水位
    # 途中插入若干次切班（同一张表，合法且不改派工行为）
    shift_at = {args.events // 4, args.events // 2, 3 * args.events // 4}

    def arrive() -> None:
        nonlocal next_id, queued
        lines.append(f"ARRIVE {next_id} {rng.randrange(K)} {rng.randrange(1, 10)}")
        next_id += 1
        queued += 1

    def complete() -> None:
        i = rng.randrange(len(busy))
        w = busy.pop(i)
        heapq.heappush(free, w)
        lines.append(f"COMPLETE {w}")

    def dispatch() -> None:
        nonlocal queued
        w = heapq.heappop(free)
        busy.append(w)
        queued -= 1
        lines.append("DISPATCH")

    # 第一阶段：到达爆发，制造积压（随后派工把在办推到 maxbusy）
    burst = min(maxbusy + 8, args.events)
    for _ in range(burst):
        arrive()
    emitted += burst

    while emitted < args.events:
        if emitted in shift_at:
            lines.append(f"SHIFT {cap}")
            emitted += 1
            continue
        if len(busy) >= maxbusy and busy:
            # 在办到顶：只报完成，腾出名册前段的空闲工位
            complete()
        elif queued == 0:
            arrive()
        elif queued > 6:
            # 高水位：只出不进，把队列压回个位数
            if busy and rng.random() < 0.5:
                complete()
            else:
                dispatch()
        else:
            # 主区间：完成 0.42 / 派工 0.44 / 到达 0.14
            # 完成与派工大致平衡，在办数被钉在 maxbusy 附近
            r = rng.random()
            if busy and r < 0.42:
                complete()
            elif free and r < 0.86:
                dispatch()
            else:
                arrive()
        emitted += 1
        if len(busy) > busy_high:
            busy_high = len(busy)

    with open(args.out, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"wrote {args.out}: events={emitted} arrivals={next_id - 1} "
          f"final_queue={queued} final_busy={len(busy)} busy_high={busy_high}")


if __name__ == "__main__":
    main()
