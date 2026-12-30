# Accelerated Gauss-Newton Methods

[![arXiv:2612.45365](https://img.shields.io/badge/arXiv-2612.45365-b31b1b)](https://arxiv.org/abs/2612.45365)

This repository accompanies *Accelerated Gauss-Newton Methods: Uniform Optimality with Inexact, Sketched and Stochastic Linearizations* by Nikita Yudin and Alexander Gasnikov. It contains the manuscript sources, the code, data, and recorded results of the six numerical experiments, and the Lean 4 formalization of the mathematical statements. Section 7 and Appendix J describe the experiments. Appendix I relates the code to the algorithms in the paper. Appendix K explains the scope of the formal verification. All section, figure, table, and lemma numbers in this file refer to version 1 of the preprint.

Run the commands below from the repository root, the directory containing this file. They require GNU Make, Python 3.9 or later, and a POSIX shell. On Windows, run them in WSL. `make help` lists the main targets. The paper uses the stored figures and tables. Building it and checking the proofs are independent of the Python experiments. [WSL installation](https://learn.microsoft.com/en-us/windows/wsl/install).

## Reproduce the experiments

Install Python 3.12. With uv, use `uv venv --python 3.12 --seed ../.accelerated-gn-venv` in place of the first command below. [Python downloads](https://www.python.org/downloads/), [Python installation with uv](https://docs.astral.sh/uv/guides/install-python/), [package versions](experiments/requirements.txt).

```sh
python3.12 -m venv ../.accelerated-gn-venv
. ../.accelerated-gn-venv/bin/activate
python -m pip install -r experiments/requirements.txt
make check-data
make experiments
```

The NIST regression, Wisconsin diagnostic, and Hudson Bay data are included. `make check-data` uses `shasum` to verify the distributed data files. The scripts generate the remaining instances from fixed seeds. [Data descriptions and attribution](experiments/data/SOURCES.md).

`make experiments` executes the six scripts in sequence, saves the measurements and logs in `experiments/results/`, and regenerates the corresponding figures and tables in `paper/figures/` and `paper/tables/`. The new files replace the recorded ones.

| Experiment script in `experiments/` | Problem or comparison | Stored results in `experiments/results/` | Figures and tables in the paper |
|---|---|---|---|
| `run_deterministic.py` | Adaptive Gauss-Newton, three squares, accelerated methods, and Levenberg-Marquardt | `deterministic.json`, `deterministic_summary.csv` | Figures 3(b), 3(c), 4, and 5, Tables 9 to 12 |
| `run_inexact.py` | Lotka-Volterra fitting and imposed residual or Jacobian errors | `inexact_lv.*`, `inexact_injected.*`, `inexact_relative.*` | Figure 6, Table 13 |
| `run_sketch.py` | Sketch-and-solve and sketch-and-precondition | `sketch.json`, `sketch.csv` | Figure 7 |
| `run_stochastic.py` | Online and finite-sum sampled linearizations | `stochastic_online.json`, `stochastic_finite.json` | Figure 8, Table 14 |
| `run_hard_convex.py` | Worst-case convex-like instance | `hard_convex.json` | Figure 3(a) |
| `run_root_sampling.py` | Batch schedules near a nondegenerate root | `root_sampling.json` | Figure 9, Table 15 |

The first four scripts are the core benchmarks and use the solvers in `experiments/agnlib/`. `run_hard_convex.py` contains its own solver, and `run_root_sampling.py` uses the step solver in `experiments/gnsteps.py`.

The recorded runs of the core benchmarks used Python 3.12.0 and the pinned package versions and took about 30 minutes on an Apple M2 Max. The two additional runs used Python 3.13.18, NumPy 2.5.3, and SciPy 1.18.1 and took less than 10 minutes on a two-core Intel Xeon virtual machine. The core benchmarks limit BLAS and OpenMP to one thread. Hardware and numerical libraries affect wall times and can change iteration counts and final values.

For short deterministic, sketching, and stochastic runs, use `make smoke`. They take about two minutes on an Apple M2 Max and write separate `*_quick.*` files, which Git ignores.

## Regenerate the figures and tables from the recorded measurements

To regenerate the figures and tables without rerunning the experiments, run the following command in the same virtual environment. It replaces the stored figures and tables of the experiments.

```sh
make figures
```

The two explanatory drawings, Figures 1 and 2, have separate TikZ sources in `paper/figures/src/`. The optional `make drawings` target compiles them with pdfLaTeX and also requires Poppler's `pdftocairo`.

## Run the numerical checks

In the same virtual environment, run the following command.

```sh
make check-lemmas
```

It runs the numerical checks of the one-step inequalities for inexact linearizations in Lemmas D.4 and E.4 on random test instances. The Lean audit checks the mathematical proofs independently of these numerical checks.

## Verify the Lean 4 proofs

Install Elan, the Lean toolchain manager, and put `git`, `curl`, and `lake` on `PATH`. The project specifies Lean `v4.35.0-rc2` in `formal/lean-toolchain`. The Lake manifest fixes the revisions of mathlib and its dependencies. [Lean installation guide](https://lean-lang.org/install/), [Elan installation instructions](https://github.com/leanprover/elan).

```sh
make lean-cache
make audit
```

The first command downloads the matching compiled dependencies. The second builds both Lean libraries, `AcceleratedGN` for this paper and `GaussNewtonPrior` for the imported proofs, loads their declarations, and collects the axioms on which they depend. The audit fails if a declaration depends on an axiom other than the standard `propext`, `Classical.choice`, and `Quot.sound`. For a build without the audit, use `make lean`.

These commands stage the Lean sources in `../.accelerated-gn-build/formal/`, where Lake keeps its dependencies and compilation products. The first build needs network access. Allow about 12 GB of free disk space for the toolchain, dependencies, and caches.

The verification map links the numbered statements of the paper to Lean declarations and gives the statement and scope of each group of declarations. A numbered statement can correspond to several declarations. [Verification map](formal/Verification.md).

## Build the paper

Install a TeX distribution with pdfLaTeX, BibTeX, and `latexmk`. The ICML 2027 style and bibliography files are included.

```sh
make paper
```

The PDF is written to `../.accelerated-gn-build/paper/main.pdf`. LaTeX reads `paper/main.tex`, the section and appendix files, and the PDF figures and LaTeX tables in `paper/`.

The default build directory `../.accelerated-gn-build/` is a sibling of the repository. To use a different one outside the repository, pass `BUILD_DIR=/path/to/build` to each `make` command.

## License and attribution

This repository is released under the MIT license. The imported Lean development in `formal/prior/` consists of proofs from *Optimal Gauss-Newton Methods* and four files from LongTails. It retains its MIT license and the Apache 2.0 notices for the LongTails files. The data and conference style files retain their respective terms. The arXiv preprint is distributed under CC BY 4.0. [License](LICENSE), [MIT notice](formal/prior/LICENSE), [Apache 2.0 notice](formal/prior/LongTails/LICENSE.txt), [Optimal Gauss-Newton Methods](https://github.com/neyudin/Optimal-Gauss-Newton-Methods), [LongTails source](https://github.com/k3nfalt/longtails/tree/2154f61c04612a198e4d162f253d795e3c8ab18a).

## Citation

If you use the code, data, or proofs in this repository, please cite the preprint.

```bibtex
@misc{yudin2026acceleratedgaussnewtonmethodsuniform,
  author = {Yudin, Nikita and Gasnikov, Alexander},
  title = {Accelerated {Gauss-Newton} Methods: Uniform Optimality with Inexact, Sketched and Stochastic Linearizations},
  year = {2026},
  eprint = {2612.45365},
  archivePrefix = {arXiv},
  primaryClass = {math.OC},
  howpublished = {arXiv:2612.45365 [math.OC]},
  url = {https://arxiv.org/abs/2612.45365},
}
```
