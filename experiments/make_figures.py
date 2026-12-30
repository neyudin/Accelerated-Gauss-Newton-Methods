"""Figures (vector PDF and SVG) and LaTeX tables from the saved results.

Reads results/*.json and writes paper/figures/fig_*.{pdf,svg} and paper/tables/tab_*.tex.
Run after the experiment scripts:  python make_figures.py
"""

import json
import warnings
from collections import defaultdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

from agnlib.common import FIGURES, RESULTS  # noqa: E402

TABLES = FIGURES.parent / "tables"

plt.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix", "font.size": 8,
    "axes.titlesize": 8, "axes.labelsize": 8, "legend.fontsize": 6.5, "xtick.labelsize": 7,
    "ytick.labelsize": 7, "axes.linewidth": 0.5, "grid.linewidth": 0.4, "grid.color": "#e3e3e3",
    "axes.edgecolor": "#666666", "xtick.color": "#444444", "ytick.color": "#444444",
    "axes.labelcolor": "#191919", "axes.grid": True, "axes.axisbelow": True,
    "pdf.fonttype": 42, "ps.fonttype": 42, "svg.fonttype": "path", "lines.linewidth": 1.2,
    "legend.frameon": False, "figure.dpi": 150, "savefig.bbox": "tight",
    "savefig.pad_inches": 0.02,
})

# Categorical slots (validated, fixed order); proposed methods solid, baselines dashed/dotted.
BLUE, ORANGE, AQUA, VIOLET, RED, YELLOW, GREEN, MAGENTA = (
    "#257de0", "#f47230", "#00b894", "#6a4ce2", "#ec4647", "#f2a600", "#008a17", "#ee7fac")
GRAY = "#555555"
STYLE = {
    "AGN-R": dict(color=BLUE, ls="-", lw=1.8, marker="o", zorder=6),
    "ATS-R": dict(color=ORANGE, ls="-", lw=1.8, marker="s", zorder=5),
    "AGN": dict(color=VIOLET, ls="-", lw=1.2, marker="^", zorder=4),
    "GN": dict(color=GRAY, ls="--", lw=1.1, marker="v", zorder=3),
    "TS": dict(color=AQUA, ls="--", lw=1.1, marker="D", zorder=3),
    "LM": dict(color=RED, ls="-.", lw=1.1, marker="x", zorder=3),
    "APL-12": dict(color=YELLOW, ls=":", lw=1.3, marker="P", zorder=2),
    "APL-8": dict(color=MAGENTA, ls=":", lw=1.3, marker="*", zorder=2),
}
LABEL = {"AGN-R": "AGN-R (Alg. 2)", "ATS-R": "ATS-R (Alg. 2, three squares)",
         "AGN": "AGN (Alg. 1)", "GN": "GN (prox-linear)", "TS": "Three squares",
         "LM": "LM (MINPACK)", "APL-12": "APL, DP19 Alg. 12", "APL-8": "APL, DP19 Alg. 8"}
PROPOSED = ("AGN-R", "ATS-R", "AGN")


def save(fig, name):
    FIGURES.mkdir(parents=True, exist_ok=True)
    for ext in ("pdf", "svg"):
        fig.savefig(FIGURES / f"{name}.{ext}")
    plt.close(fig)


def style(name, markevery=None):
    st = dict(STYLE.get(name, dict(color=GRAY, ls="-")))
    st["ms"] = 3.2
    st["markevery"] = markevery
    st["label"] = LABEL.get(name, name)
    st["mfc"] = "white" if name not in PROPOSED else st["color"]
    st["mew"] = 0.8
    return st


def load(name):
    p = RESULTS / name
    return json.loads(p.read_text()) if p.exists() else None


def first_hit(lin, f, target):
    for li, fi in zip(lin, f):
        if fi <= target:
            return li
    return None


# ------------------------------------------------------------------------------------------
# Deterministic benchmark
# ------------------------------------------------------------------------------------------
NORM_ORDER = ["GN", "TS", "APL-12", "LM", "AGN", "AGN-R", "ATS-R"]
SCALAR_ORDER = ["GN", "APL-8", "APL-12", "AGN", "AGN-R"]


def det_table(data, eps=1e-8):
    """Per problem and method: (linearizations, seconds) to reach the relative target."""
    table = {}
    for run in data["runs"]:
        f0, fs = run["f0"], run["f_star"]
        tgt = fs + eps * (f0 - fs)
        row = {}
        for t in run["traces"]:
            hit = None
            for li, ti, fi in zip(t["lin"], t["time"], t["f"]):
                if fi <= tgt:
                    hit = (li, ti)
                    break
            row[t["method"]] = hit
        table[run["problem"]] = row
    return table


def profiles(data):
    table = det_table(data)
    norm = {p: r for p, r in table.items() if "TS" in r}
    fig, axes = plt.subplots(1, 2, figsize=(6.75, 2.3))
    for ax, idx, xl in ((axes[0], 0, "linearizations"), (axes[1], 1, "wall-clock time")):
        ratios = defaultdict(list)
        for p, row in norm.items():
            vals = {m: (h[idx] if h else np.inf) for m, h in row.items()}
            if idx == 1:  # floor tiny times at 0.1 ms to avoid timer noise dominating ratios
                vals = {m: max(v, 1e-4) for m, v in vals.items()}
            best = min(vals.values())
            if not np.isfinite(best):
                continue
            for m in NORM_ORDER:
                ratios[m].append(vals.get(m, np.inf) / best)
        taus = np.logspace(0, np.log10(64), 400)
        for m in NORM_ORDER:
            r = np.array(ratios[m])
            rho = [(r <= tau).mean() for tau in taus]
            ax.step(taus, rho, where="post", **{k: v for k, v in style(m).items()
                                                  if k not in ("marker", "markevery", "ms",
                                                               "mfc", "mew")})
        ax.set_xscale("log", base=2)
        ax.set_xlim(1, 64)
        ax.set_ylim(0, 1.02)
        ax.set_xlabel(r"performance ratio $\tau$ (" + xl + ")")
        ax.set_ylabel(r"fraction of problems with ratio $\leq\tau$")
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=4, bbox_to_anchor=(0.5, 1.17),
               handlelength=2.6, columnspacing=1.4)
    # Problems that no method solves (MGH10 from start 1) carry no ratio and are not counted.
    n = len(ratios[NORM_ORDER[0]])
    axes[0].set_title(f"(a) linearizations to relative accuracy $10^{{-8}}$ ({n} problems)")
    axes[1].set_title(f"(b) time to relative accuracy $10^{{-8}}$ ({n} problems)")
    save(fig, "fig_profiles")


def curves(data):
    pick = [("UCI WDBC l1-logistic (lam=0.001)", "(a) WDBC $\\ell_1$, $\\lambda=10^{-3}$"),
            ("Synthetic l1-logistic", "(b) synthetic $\\ell_1$, $n=400$"),
            ("Nesterov-Chebyshev-Rosenbrock (n=8)", "(c) NCR, $n=8$"),
            ("NIST Bennett5 (start 1)", "(d) Bennett5, start 1")]
    runs = {r["problem"]: r for r in data["runs"]}
    fig, axes = plt.subplots(1, 4, figsize=(6.75, 2.05), sharey=True)
    for ax, (key, title) in zip(axes, pick):
        run = next(r for p, r in runs.items() if p.startswith(key))
        f0, fs = run["f0"], run["f_star"]
        for t in run["traces"]:
            m = t["method"]
            gap = np.maximum((np.array(t["f"]) - fs) / (f0 - fs), 1e-16)
            lin = np.array(t["lin"])
            ax.plot(lin, gap, **style(m, markevery=max(1, len(lin) // 6)))
        ax.set_yscale("log")
        ax.set_ylim(1e-13, 2)
        ax.set_xlabel("linearizations")
        ax.set_title(title)
        xmax = max(first_hit(t["lin"], t["f"], fs + 1e-11 * (f0 - fs)) or t["lin"][-1]
                   for t in run["traces"] if t["method"] in ("AGN-R", "GN"))
        ax.set_xlim(0, min(5000, 1.15 * xmax))
    axes[0].set_ylabel(r"$(f(x)-f^*)/(f(x_0)-f^*)$")
    handles = {}
    for ax in axes:
        for h, lab in zip(*ax.get_legend_handles_labels()):
            handles.setdefault(lab, h)
    order = [LABEL[m] for m in ("AGN-R", "ATS-R", "AGN", "GN", "TS", "LM", "APL-12", "APL-8")]
    labs = [lab for lab in order if lab in handles]
    fig.legend([handles[lab] for lab in labs], labs, loc="upper center", ncol=4,
               bbox_to_anchor=(0.5, 1.2), handlelength=2.6, columnspacing=1.4)
    fig.tight_layout(w_pad=0.4)
    save(fig, "fig_curves")


def fmt_hit(h, idx):
    if h is None:
        return None
    return h[idx]


def det_tables(data):
    table = det_table(data)
    TABLES.mkdir(parents=True, exist_ok=True)
    short = {}
    for p in table:
        s = (p.replace("NIST ", "").replace(" (start ", "-").replace(")", "")
             .replace("Nesterov-Chebyshev-Rosenbrock (n=", "NCR, $n=").replace("UCI ", "")
             .replace("Soft Bellman residual (|S|=60, gamma=0.95", "Soft Bellman")
             .replace("Softplus regression (m=1000, n=100, cond=1000", "Softplus regr.")
             .replace("WDBC logistic residuals (mu=", "WDBC logistic, $\\mu=")
             .replace("WDBC l1-logistic (lam=", "WDBC $\\ell_1$, $\\lambda=")
             .replace("Synthetic l1-logistic (N=2000, n=400, rho=0.95", "Synth. $\\ell_1$-logistic"))
        if "$n=" in s or "$\\mu=" in s or "$\\lambda=" in s:
            s = s + "$"
        short[p] = s
    cols = ["GN", "TS", "APL-8", "APL-12", "LM", "AGN", "AGN-R", "ATS-R"]
    lines = [r"\begin{tabular}{l" + "r" * len(cols) + "}", r"\toprule",
             "Problem & " + " & ".join(LABEL_SHORT[c] for c in cols) + r" \\", r"\midrule"]
    for p, row in table.items():
        vals = {c: (row[c][0] if (c in row and row[c]) else None) for c in cols}
        avail = [v for c, v in vals.items() if c in row and v is not None]
        best = min(avail) if avail else None
        cells = []
        for c in cols:
            if c not in row:
                cells.append(r"{\color{gray}n/a}")
            elif vals[c] is None:
                cells.append("--")
            elif vals[c] == best:
                cells.append(r"\textbf{" + str(vals[c]) + "}")
            else:
                cells.append(str(vals[c]))
        lines.append(short[p] + " & " + " & ".join(cells) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_deterministic_lin.tex").write_text("\n".join(lines) + "\n")
    # time table
    lines = [r"\begin{tabular}{l" + "r" * len(cols) + "}", r"\toprule",
             "Problem & " + " & ".join(LABEL_SHORT[c] for c in cols) + r" \\", r"\midrule"]
    for p, row in table.items():
        vals = {c: (row[c][1] if (c in row and row[c]) else None) for c in cols}
        avail = [v for c, v in vals.items() if c in row and v is not None]
        best = min(avail) if avail else None
        cells = []
        for c in cols:
            if c not in row:
                cells.append(r"{\color{gray}n/a}")
            elif vals[c] is None:
                cells.append("--")
            else:
                txt = f"{1e3 * vals[c]:.1f}" if vals[c] < 10 else f"{1e3 * vals[c]:.0f}"
                cells.append(r"\textbf{" + txt + "}" if vals[c] == best else txt)
        lines.append(short[p] + " & " + " & ".join(cells) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_deterministic_time.tex").write_text("\n".join(lines) + "\n")
    # summary: solved counts and geometric means of ratios to the best GN-type method
    groups = {"norm": [p for p, r in table.items() if "TS" in r],
              "scalar": [p for p, r in table.items() if "TS" not in r]}
    summ = []
    for m in cols:
        entry = [LABEL_SHORT[m]]
        for gname, probs in groups.items():
            ps = [p for p in probs if m in table[p]]
            if not ps:
                entry += ["n/a", "n/a", "n/a"]
                continue
            solved = sum(1 for p in ps if table[p][m])
            rl, rt = [], []
            for p in ps:
                row = table[p]
                hits = {k: v for k, v in row.items() if v}
                if not hits:
                    continue
                bl = min(v[0] for v in hits.values())
                bt = min(max(v[1], 1e-4) for v in hits.values())
                h = row[m]
                rl.append((h[0] / bl) if h else 64.0)
                rt.append((max(h[1], 1e-4) / bt) if h else 64.0)
            entry += [f"{solved}/{len(ps)}", f"{np.exp(np.mean(np.log(rl))):.2f}",
                      f"{np.exp(np.mean(np.log(rt))):.2f}"]
        summ.append(entry)
    # bold the best per numeric column
    for j in range(1, 7):
        vals = []
        for e in summ:
            try:
                vals.append(float(e[j]) if "/" not in e[j] else
                            -int(e[j].split("/")[0]))
            except ValueError:
                vals.append(np.inf)
        b = min(vals)
        for e, v in zip(summ, vals):
            if v == b and np.isfinite(v):
                e[j] = r"\textbf{" + e[j] + "}"
    lines = [r"\begin{tabular}{lrrrrrr}", r"\toprule",
             r" & \multicolumn{3}{c}{Euclidean residuals (" + str(len(groups["norm"])) +
             r" problems)} & \multicolumn{3}{c}{$\ell_1$-logistic (" + str(len(groups["scalar"]))
             + r" problems)} \\",
             r"\cmidrule(lr){2-4}\cmidrule(lr){5-7}",
             r"Method & solved & lin. ratio & time ratio & solved & lin. ratio & time ratio \\",
             r"\midrule"]
    for e in summ:
        lines.append(" & ".join(e) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_deterministic_summary.tex").write_text("\n".join(lines) + "\n")


LABEL_SHORT = {"GN": "GN", "TS": "TS", "APL-8": "APL-8", "APL-12": "APL-12", "LM": "LM",
               "AGN": "AGN", "AGN-R": "AGN-R", "ATS-R": "ATS-R"}


# ------------------------------------------------------------------------------------------
# Stochastic experiments
# ------------------------------------------------------------------------------------------
def on_grid(cost, f, grid):
    cost = np.asarray(cost, float)
    f = np.asarray(f, float)
    out = np.full(len(grid), np.nan)
    for i, g in enumerate(grid):
        idx = np.searchsorted(cost, g, side="right") - 1
        if idx >= 0:
            out[i] = f[idx]
    return out


SSTYLE = {
    "S-AGN-R, b_J = b_F/16, MoM": dict(color=BLUE, ls="-", lw=1.8),
    "S-AGN-R, b_J = b_F/16, mean": dict(color=AQUA, ls="-", lw=1.2),
    "S-AGN-R, b_J = b_F, MoM": dict(color=YELLOW, ls="-", lw=1.2),
    "S-GN, b_J = b_F/16, MoM": dict(color=GRAY, ls="--", lw=1.1),
    "Adam": dict(color=RED, ls="-.", lw=1.1),
    "Full batch AGN-R": dict(color=VIOLET, ls="-", lw=1.2),
    "S-AGN-R, without replacement": dict(color=BLUE, ls="-", lw=1.8),
    "S-AGN-R, with replacement": dict(color=ORANGE, ls="--", lw=1.2),
    "S-AGN-R, loopless VR": dict(color=GREEN, ls="-", lw=1.2),
    "LM (full data)": dict(color=GRAY, ls=":", lw=1.3),
}


def stochastic():
    d = load("stochastic_online.json")
    fin = load("stochastic_finite.json")
    if d is None or fin is None:
        return
    fig = plt.figure(figsize=(6.75, 2.8))
    gs = fig.add_gridspec(1, 3, wspace=0.42, left=0.07, right=0.99, top=0.66, bottom=0.155)
    axes = [fig.add_subplot(gs[0, 0])]
    axes.append(fig.add_subplot(gs[0, 1], sharey=axes[0]))
    axes.append(fig.add_subplot(gs[0, 2]))
    handles = {}
    for ax, key, title in ((axes[0], "gaussian", "(a) online, Gaussian noise"),
                           (axes[1], "student", r"(b) online, Student $t_{1.5}$ noise")):
        part = d[key]
        f0 = part["f0"]
        grid = np.logspace(3, np.log10(d["budget"]), 60)
        by = defaultdict(list)
        for r in part["runs"]:
            by[r["method"]].append(on_grid(r["cost"], np.array(r["f"]) / f0, grid))
        for m, arr in by.items():
            arr = np.array(arr)
            med = np.nanmedian(arr, axis=0)
            q90 = np.nanquantile(arr, 0.9, axis=0)
            st = SSTYLE[m]
            h, = ax.plot(grid, med, **st)
            handles[m.replace("b_J", "$b_J$").replace("b_F", "$b_F$")] = h
            ax.fill_between(grid, med, q90, color=st["color"], alpha=0.12, lw=0)
        # Adam: best learning rate in hindsight (median final value)
        adam = defaultdict(list)
        for r in part["adam"]:
            adam[r["lr"]].append(r)
        best_lr = min(adam, key=lambda lr: np.median([r["f"][-1] for r in adam[lr]]))
        arr = np.array([on_grid(r["cost"], np.array(r["f"]) / f0, grid) for r in adam[best_lr]])
        h, = ax.plot(grid, np.nanmedian(arr, axis=0), **SSTYLE["Adam"])
        handles["Adam (best learning rate)"] = h
        saa = defaultdict(list)
        for r in part["saa"]:
            saa[r["N"]].append((r["cost"], r["f"] / f0))
        xs = [np.median([c for c, _ in v]) for v in saa.values()]
        ys = [np.median([y for _, y in v]) for v in saa.values()]
        h, = ax.plot(xs, ys, ls="none", marker="s", ms=3.5, mfc="white", mec="black", mew=0.8)
        handles["SAA + LM"] = h
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlabel("sample evaluations")
        ax.set_title(title)
    plt.setp(axes[1].get_yticklabels(), visible=False)
    axes[0].set_ylabel(r"$f(x)/f(x_0)$, median")
    fig.legend(list(handles.values()), list(handles.keys()), loc="lower center", ncol=3,
               bbox_to_anchor=(0.36, 0.755), fontsize=6.2, handlelength=2.2, columnspacing=1.0)
    # finite population
    f0, fs = fin["f0"], fin["f_star"]
    grid = np.logspace(3, np.log10(max(max(r["cost"]) for r in fin["runs"])), 80)
    by = defaultdict(list)
    for r in fin["runs"]:
        by[r["method"]].append(on_grid(r["cost"], (np.array(r["f"]) - fs) / (f0 - fs), grid))
    adam_best = None
    for m in list(by):
        if m.startswith("Adam"):
            fin_med = np.nanmedian(np.array(by[m])[:, -1])
            if adam_best is None or fin_med < adam_best[1]:
                adam_best = (m, fin_med)
    fh = {}
    for m, arr in by.items():
        if m.startswith("Adam") and m != adam_best[0]:
            continue
        arr = np.maximum(np.array(arr), 1e-16)
        st = SSTYLE["Adam"] if m.startswith("Adam") else SSTYLE[m]
        with warnings.catch_warnings():
            # Grid points where every seed is NaN give NaN medians, which are not drawn.
            warnings.simplefilter("ignore", RuntimeWarning)
            med = np.nanmedian(arr, axis=0)
        h, = axes[2].plot(grid, med, **st)
        label = "Adam (best learning rate)" if m.startswith("Adam") else m
        fh[label.replace("S-AGN-R, ", "S-AGN-R ")] = h
    axes[2].set_xscale("log")
    axes[2].set_yscale("log")
    axes[2].set_ylim(1e-13, 3)
    axes[2].set_xlabel(f"sample evaluations ($N={fin['N']}$)")
    axes[2].set_ylabel(r"relative gap")
    axes[2].set_title("(c) finite data set, $f^*>0$")
    fig.legend(list(fh.values()), list(fh.keys()), loc="lower center", ncol=2,
               bbox_to_anchor=(0.855, 0.755), fontsize=6.2, handlelength=2.2, columnspacing=0.8)
    FIGURES.mkdir(parents=True, exist_ok=True)
    for ext in ("pdf", "svg"):
        fig.savefig(FIGURES / f"fig_stochastic.{ext}", bbox_inches=None)
    plt.close(fig)
    # table: accuracy at the budget
    rows = []
    adam_lr = {}
    for key in ("gaussian", "student"):
        part = d[key]
        f0 = part["f0"]
        by = defaultdict(list)
        for r in part["runs"]:
            by[r["method"]].append(on_grid(r["cost"], np.array(r["f"]) / f0, [d["budget"]])[0])
        adam = defaultdict(list)
        for r in part["adam"]:
            adam[r["lr"]].append(on_grid(r["cost"], np.array(r["f"]) / f0, [d["budget"]])[0])
        best_lr = min(adam, key=lambda lr: np.nanmedian(adam[lr]))
        by["Adam (best lr in hindsight)"] = adam[best_lr]
        adam_lr[key] = best_lr
        rows.append((key, {m: (np.nanmedian(v), np.nanquantile(v, 0.9)) for m, v in by.items()}))
    TABLES.mkdir(parents=True, exist_ok=True)
    methods = list(rows[0][1])
    lines = [r"\begin{tabular}{lrrrr}", r"\toprule",
             r" & \multicolumn{2}{c}{Gaussian noise} & \multicolumn{2}{c}{Student $t_{1.5}$ noise} \\",
             r"\cmidrule(lr){2-3}\cmidrule(lr){4-5}",
             r"Method & median & 90\% quantile & median & 90\% quantile \\", r"\midrule"]
    def fmt(v):
        return "$" + f"{v:.2e}".replace("e-0", r"\mathrm{e}{-}").replace("e-", r"\mathrm{e}{-}") + "$"

    # entries equal to the best one at the displayed precision are set in bold
    best = [fmt(min(r[1][m][j] for m in methods)) for r in rows for j in (0, 1)]
    for m in methods:
        cells = []
        i = 0
        for r in rows:
            for j in (0, 1):
                txt = fmt(r[1][m][j])
                cells.append(r"{\boldmath" + txt + "}" if txt == best[i] else txt)
                i += 1
        name = m.replace("b_J", "$b_J$").replace("b_F", "$b_F$")
        lines.append(name + " & " + " & ".join(cells) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_stochastic.tex").write_text("\n".join(lines) + "\n")
    (TABLES / "tab_stochastic_adam_lr.json").write_text(json.dumps(adam_lr))


# ------------------------------------------------------------------------------------------
# Sketching
# ------------------------------------------------------------------------------------------
KSTYLE = {
    "GN": dict(color=GRAY, ls="--", lw=1.1, marker="v"),
    "LM": dict(color=RED, ls="-.", lw=1.1, marker="x"),
    "AGN-R": dict(color=VIOLET, ls="-", lw=1.2, marker="^"),
    "ATS-R": dict(color=AQUA, ls="-", lw=1.2, marker="D"),
    "AGN-R + CountSketch": dict(color=BLUE, ls="-", lw=1.8, marker="o"),
    "AGN-R + SRDCT": dict(color=GREEN, ls="-", lw=1.2, marker="P"),
    "AGN-R + row sampling": dict(color=YELLOW, ls="-", lw=1.2, marker="*"),
    "ATS-R + sketch-precond.": dict(color=ORANGE, ls="-", lw=1.8, marker="s"),
}


def sketch():
    d = load("sketch.json")
    if d is None:
        return
    fig, axes = plt.subplots(1, 2, figsize=(6.75, 2.2))
    for ax, run, title in zip(axes, d["runs"], ("(a) consistent system, $f^*=0$",
                                                 "(b) noisy data, $f^*>0$")):
        f0, fs = run["f0"], run["f_star"]
        for t in run["traces"]:
            gap = np.maximum((np.array(t["f"]) - fs) / (f0 - fs), 1e-16)
            st = dict(KSTYLE[t["method"]])
            st.update(ms=3.2, mfc="white", mew=0.8)
            ax.plot(np.maximum(t["time"], 1e-3), gap, label=t["method"], **st)
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_ylim(1e-15, 2)
        ax.set_xlabel("wall-clock time, s (one thread)")
        ax.set_title(title + f", $m={d['extra']['m']}$, $n={d['extra']['n']}$")
    axes[0].set_ylabel(r"$(f(x)-f^*)/(f(x_0)-f^*)$")
    axes[1].legend(loc="lower left", fontsize=5.8)
    save(fig, "fig_sketch")


# ------------------------------------------------------------------------------------------
# Inexact oracles
# ------------------------------------------------------------------------------------------
def inexact():
    lv = load("inexact_lv.json")
    inj = load("inexact_injected.json")
    rel = load("inexact_relative.json")
    if lv is None or inj is None or rel is None:
        return
    fig, axes = plt.subplots(1, 4, figsize=(6.75, 1.95))
    # (a) LV: AGN-R, start A, true gap versus time for several tolerance pairs
    ax = axes[0]
    cols = {(1e-10, 1e-10): VIOLET, (1e-10, 1e-4): BLUE, (1e-4, 1e-4): ORANGE,
            (1e-2, 1e-2): RED}
    for r in lv["runs"]:
        key = (r["tolF"], r["tolJ"])
        if r["start"] != "A" or r["method"] != "AGN-R" or key not in cols:
            continue
        gap = np.maximum(np.array(r["gap"]) / (r["f0"] - lv["extra"]["f_star"]), 1e-16)
        ax.plot(np.array(r["time"]) * 1e3, gap, color=cols[key], marker="o", ms=2.2,
                lw=1.6 if key == (1e-10, 1e-4) else 1.1,
                label=rf"$10^{{{int(np.log10(key[0]))}}}$ / $10^{{{int(np.log10(key[1]))}}}$")
    for r in lv["runs"]:
        if r["start"] == "A" and r["method"] == "LM":
            gap = np.maximum(np.array(r["gap"]) / (r["f0"] - lv["extra"]["f_star"]), 1e-16)
            ax.plot(np.array(r["time"]) * 1e3, gap, color=GRAY, ls="-.", lw=0.9,
                    label=r"LM, $10^{-12}$")
    ax.set_yscale("log")
    ax.set_ylim(1e-16, 1e13)
    ax.set_yticks([1e-16, 1e-12, 1e-8, 1e-4, 1e0])
    ax.set_xlim(0, 250)
    ax.set_xlabel("time, ms")
    ax.set_ylabel("relative gap (exact $f$)")
    ax.set_title("(a) Lotka--Volterra, AGN-R")
    ax.legend(fontsize=5, loc="upper center", ncol=2, title=r"$\tau_F$ / $\tau_J$",
              title_fontsize=5, handlelength=1.6, columnspacing=0.8, borderaxespad=0.2)
    # (b) value-error floors
    ax = axes[1]
    import csv
    rows = list(csv.DictReader(open(RESULTS / "inexact_injected.csv")))
    for systematic, mk, col in (("True", "o", BLUE), ("False", "s", ORANGE)):
        es = sorted({float(r["error"]) for r in rows if r["kind"] == "F"})
        med = [np.median([float(r["floor"]) for r in rows if r["kind"] == "F" and
                          r["systematic"] == systematic and float(r["error"]) == e]) for e in es]
        ax.plot(es, med, marker=mk, color=col, ms=3.5, lw=1.2, mfc="white",
                label="systematic" if systematic == "True" else "random")
    xs = np.array([1e-10, 1e-2])
    ax.plot(xs, xs, color="#999999", lw=0.8, ls="--", label="$f(x)=e_F$")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("residual error $e_F$")
    ax.set_ylabel("final $f(x)$  ($f^*=0$)")
    ax.set_title("(b) value errors set a floor")
    ax.legend(fontsize=5.5, loc="upper left")
    # (c) slope errors: linearizations to 1e-10
    ax = axes[2]
    smin = inj["extra"]["sigma_min"]
    for systematic, mk, col in (("True", "o", BLUE), ("False", "s", ORANGE)):
        es = sorted({float(r["error"]) for r in rows if r["kind"] == "J"})
        med = [np.median([float(r["lin_to_1e10"]) for r in rows if r["kind"] == "J" and
                          r["systematic"] == systematic and float(r["error"]) == e
                          and r["lin_to_1e10"] != ""]) for e in es]
        ax.plot(np.array(es) / smin, med, marker=mk, color=col, ms=3.5, lw=1.2, mfc="white",
                label="systematic" if systematic == "True" else "random")
    ax.set_xscale("log")
    ax.set_xlabel(r"Jacobian error $e_J/\sigma_{\min}(J(x_0))$")
    ax.set_ylabel(r"linearizations to $f\leq 10^{-10}$")
    ax.set_title("(c) slope errors cost speed only")
    ax.legend(fontsize=5.5, loc="upper left")
    # (d) relative and mixed errors
    ax = axes[3]
    dcol = {0.0: GRAY, 0.1: BLUE, 0.3: ORANGE}
    for r in rel["runs"]:
        if r["delta"] in dcol and r["eF_abs"] in (0.0, 1e-8):
            ax.plot(r["lin"], np.maximum(r["gap"], 1e-16), color=dcol[r["delta"]],
                    ls="-" if r["eF_abs"] == 0 else "--", lw=1.2,
                    label=rf"$\delta={r['delta']:g}$" + (r", $\alpha=10^{-8}$" if r["eF_abs"]
                                                       else ""))
    ax.set_yscale("log")
    ax.set_xlim(0, 30)
    ax.set_ylim(1e-16, 1e13)
    ax.set_yticks([1e-16, 1e-12, 1e-8, 1e-4, 1e0])
    ax.set_xlabel("linearizations")
    ax.set_ylabel("$f(x)$  ($f^*=0$)")
    ax.set_title("(d) relative and mixed errors")
    ax.legend(fontsize=5, loc="upper center", ncol=2, handlelength=1.8, columnspacing=0.8,
              borderaxespad=0.2)
    fig.tight_layout(w_pad=0.6)
    save(fig, "fig_inexact")
    # table for LV
    rows = list(csv.DictReader(open(RESULTS / "inexact_lv.csv")))
    pairs = [(1e-10, 1e-10), (1e-10, 1e-6), (1e-10, 1e-4), (1e-10, 1e-2), (1e-6, 1e-6),
             (1e-4, 1e-4), (1e-2, 1e-2)]
    lines = [r"\begin{tabular}{llrrrr}", r"\toprule",
             r"$\tau_F$ & $\tau_J$ & AGN-R: lin. & AGN-R: ms & GN: ms & final rel. gap \\",
             r"\midrule"]
    tbest = []
    for tf, tj in pairs:
        def pick(method):
            sel = [r for r in rows if float(r["tolF"]) == tf and float(r["tolJ"]) == tj
                   and r["method"] == method and float(r["target"]) == 1e-8]
            lins = [int(r["lin"]) for r in sel if r["lin"]]
            secs = [float(r["seconds"]) for r in sel if r["seconds"]]
            gaps = [float(r["final_rel_gap"]) for r in sel]
            ok = len(secs) == len(sel)
            return (np.median(lins) if ok else None, 1e3 * np.median(secs) if ok else None,
                    np.median(gaps))
        a = pick("AGN-R")
        g = pick("GN")
        tbest.append((tf, tj, a, g))
    # best (smallest) time over both methods and all tolerance pairs is set in bold
    bt = min(v for x in tbest for v in (x[2][1], x[3][1]) if v is not None)

    def ms(v):
        if v is None:
            return "--"
        return r"\textbf{" + f"{v:.0f}" + "}" if v == bt else f"{v:.0f}"

    for tf, tj, a, g in tbest:
        def e(v):
            return rf"$10^{{{int(np.log10(v))}}}$"
        lines.append(f"{e(tf)} & {e(tj)} & {'--' if a[0] is None else f'{a[0]:.0f}'} & {ms(a[1])} & "
                     f"{ms(g[1])} & ${a[2]:.1e}$".replace("e-", r"\mathrm{e}{-}") + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_lv.tex").write_text("\n".join(lines) + "\n")


def main():
    det = load("deterministic.json")
    if det is not None:
        profiles(det)
        curves(det)
        det_tables(det)
    stochastic()
    sketch()
    inexact()


if __name__ == "__main__":
    main()
