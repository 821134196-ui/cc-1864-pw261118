# Unix 便利目标（Windows 命令见 README.md）
COQC    := coqc
COQCHK  := coqchk
OCAMLOPT:= ocamlopt
PYTHON  := python3

SAMPLES := seqA_complete_first seqB_shift_first seqC_old_table

.PHONY: all coq check extract checker samples load clean

all: checker

# 编译证明
coq: coq/Dispatch.vo

coq/Dispatch.vo: coq/Dispatch.v
	cd coq && $(COQC) Dispatch.v

# 独立复核（应报告 Axioms: <none>）
check: coq
	cd coq && $(COQCHK) -o Dispatch

# 抽取 OCaml 核心
extract: coq/checker.ml

coq/checker.ml: coq/Dispatch.vo coq/Extract.v
	cd coq && $(COQC) Extract.v

# 构建检查器
checker: extract
	cd coq && $(OCAMLOPT) -c checker.mli && $(OCAMLOPT) -c checker.ml
	$(OCAMLOPT) -I coq coq/checker.cmx ocaml/main.ml -o checker

# 回放样例并与期望输出比对（seqD 必须被拒绝且退出码为 1）
samples: checker
	@for s in $(SAMPLES); do \
		./checker samples/$$s.events | diff - samples/$$s.expected \
			&& echo "OK $$s" || exit 1; \
	done
	@! ./checker samples/seqD_reject.events > /tmp/seqD.out 2>&1 \
		&& diff /tmp/seqD.out samples/seqD_reject.expected \
		&& echo "OK seqD_reject (rejected as expected)"

# 负载测试：10 万事件 / 500 工位，观测峰值 RSS
load: checker
	$(PYTHON) tools/gen_events.py --events 100000 --wks 500 --classes 4 \
		--seed 20261211 --out load.events
	/usr/bin/time -v ./checker load.events --quiet 2>&1 | grep -E "DONE|Maximum resident|Elapsed"

clean:
	rm -f coq/*.vo coq/*.vok coq/*.vos coq/*.glob coq/.*.aux \
		coq/checker.ml coq/checker.mli coq/*.cmi coq/*.cmx coq/*.o \
		ocaml/*.cmi ocaml/*.cmx ocaml/*.o checker load.events
