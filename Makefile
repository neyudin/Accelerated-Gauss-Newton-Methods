PYTHON ?= python3
LATEXMK ?= latexmk
BUILD_DIR ?= ../.accelerated-gn-build
BUILD_ROOT := $(shell $(PYTHON) -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$(BUILD_DIR)")
export PYTHONDONTWRITEBYTECODE := 1

.PHONY: help build-dir clean paper experiments smoke figures drawings check-lemmas lean lean-prepare lean-cache audit check-data

help:
	@echo "make paper        compile the manuscript with the stored figures and tables"
	@echo "make lean         build both Lean libraries in the external build directory"
	@echo "make lean-cache   download mathlib's compiled files before the first build"
	@echo "make audit        build the project and inspect its axiom dependencies"
	@echo "make check-data   verify the stored datasets"
	@echo "make experiments  repeat the full benchmark and regenerate its figures and tables"
	@echo "make smoke        run the short deterministic, sketching, and stochastic benchmarks"
	@echo "make figures      regenerate figures and tables from stored measurements"
	@echo "make drawings     regenerate the two explanatory drawings"
	@echo "make check-lemmas run the numerical checks of the inexact-step inequalities"
	@echo "Build directory: $(BUILD_ROOT)"

build-dir:
	@$(PYTHON) scripts/stage_lean.py "$(BUILD_ROOT)" --check

paper: build-dir
	mkdir -p "$(BUILD_ROOT)/paper"
	cd paper && $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -outdir="$(BUILD_ROOT)/paper" main.tex

lean-prepare:
	$(PYTHON) scripts/stage_lean.py "$(BUILD_ROOT)"

lean-cache: lean-prepare
	cd "$(BUILD_ROOT)/formal" && lake exe cache get

lean: lean-prepare
	cd "$(BUILD_ROOT)/formal" && lake build AcceleratedGN GaussNewtonPrior

audit: lean
	cd "$(BUILD_ROOT)/formal" && $(PYTHON) audit.py

check-data:
	cd experiments/data && shasum -a 256 -c SHA256SUMS

experiments:
	bash experiments/run_all.sh

smoke:
	cd experiments && $(PYTHON) run_deterministic.py --quick
	cd experiments && $(PYTHON) run_sketch.py --quick
	cd experiments && $(PYTHON) run_stochastic.py --quick

figures:
	cd experiments && $(PYTHON) make_figures.py
	cd experiments && $(PYTHON) make_main_figures.py results results ../paper/figures ../paper/tables

drawings: build-dir
	mkdir -p "$(BUILD_ROOT)/drawings"
	set -e; for f in fig_iteration fig_kappa; do \
	  (cd paper/figures/src && pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD_ROOT)/drawings" "$$f.tex"); \
	  cp "$(BUILD_ROOT)/drawings/$$f.pdf" "paper/figures/$$f.pdf"; \
	  pdftocairo -svg "paper/figures/$$f.pdf" "paper/figures/$$f.svg"; \
	done

check-lemmas:
	cd experiments && $(PYTHON) check_new_lemmas.py

clean: build-dir
	@if test -f "$(BUILD_ROOT)/paper/main.fdb_latexmk"; then cd paper && $(LATEXMK) -C -outdir="$(BUILD_ROOT)/paper" main.tex; fi
	@if test -f "$(BUILD_ROOT)/.accelerated-gn-formal.json"; then cd "$(BUILD_ROOT)/formal" && lake clean AcceleratedGN; fi
