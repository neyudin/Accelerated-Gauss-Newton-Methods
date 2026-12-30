#!/usr/bin/env bash
# Runs every experiment sequentially (for undisturbed single-threaded timing), then builds
# the figures and tables. Total time on an Apple M2 Max laptop: about 30 minutes, about half of
# it in run_stochastic.py. The two additional experiments take about ten more minutes.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
for script in run_deterministic.py run_inexact.py run_sketch.py run_stochastic.py; do
    echo "== $script"
    python3 -u "$script" 2>&1 | tee "results/${script%.py}.log"
done
# Two additional experiments with their own solvers: Figures 3(a) and 9, Table 15.
for script in run_hard_convex.py run_root_sampling.py; do
    echo "== $script"
    python3 -u "$script" 2>&1 | tee "results/${script%.py}.log"
done
python3 make_figures.py                                   # figures and tables of the appendix
python3 make_main_figures.py results results ../paper/figures ../paper/tables   # Figures 3, 9; Tables 9, 15
echo "done"
