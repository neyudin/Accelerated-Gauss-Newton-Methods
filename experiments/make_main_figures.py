"""Figures and tables of the two additional experiments: large panels, few curves.

fig_regimes.pdf   the two regimes (main text; from results/deterministic.json and hard_convex.json)
fig_sampling.pdf  sampled linearizations at a nondegenerate root (appendix; from results/root_sampling.json)

tab_main_summary.tex    main-text summary of the deterministic benchmark (re-formatted from
                        tab_deterministic_summary.tex, which make_figures.py writes)
tab_root_sampling.tex   final values of the sampling experiment (from results/root_sampling.json)

Usage: python3 make_main_figures.py <stored results dir> <new results dir> <figures dir> [<tables dir>]
(the new results dir holds hard_convex.json and root_sampling.json; the tables are written only if
the tables directory is given)
"""
import json
import sys
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

RES, NEW, OUT = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
TABLES = Path(sys.argv[4]) if len(sys.argv) > 4 else None
ROOT = NEW / "root_sampling.json"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix", "font.size": 10.5, "axes.titlesize": 10.5, "axes.labelsize": 10.5,
    "xtick.labelsize": 9.5, "ytick.labelsize": 9.5, "legend.fontsize": 9.5,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.7,
    "grid.color": "#dddddd", "grid.linewidth": 0.6, "pdf.fonttype": 42, "svg.fonttype": "none",
})

GRAY, RED, SKY, BLUE, GREEN, BLACK = "#666666", "#D55E00", "#56B4E9", "#0072B2", "#009E73", "#111111"
STYLE = {
    "GN":     dict(color=GRAY, ls=(0, (5, 2)), lw=1.6, label="Gauss\u2013Newton (GN)"),
    "APL-12": dict(color=RED, ls=(0, (1, 1.2)), lw=1.9, label="accelerated prox-linear"),
    "AGN":    dict(color=SKY, ls="-", lw=1.6, label="AGN (this paper)"),
    "AGN-R":  dict(color=BLUE, ls="-", lw=2.4, label="AGN-R (this paper)"),
}


def save(fig, name):
    fig.savefig(OUT / (name + ".pdf"), bbox_inches="tight", pad_inches=0.02)
    fig.savefig(OUT / (name + ".svg"), bbox_inches="tight", pad_inches=0.02)
    plt.close(fig)


def regimes():
    det = json.load(open(RES / "deterministic.json"))
    runs = {r["problem"]: r for r in det["runs"]}
    hard = json.load(open(NEW / "hard_convex.json"))
    fig, axes = plt.subplots(1, 3, figsize=(6.9, 1.85))
    # (a) worst-case convex-like instance
    ax = axes[0]
    g0 = hard["traces"]["GN"]["gap"][0]
    for m, key in (("GN", "GN"), ("APL-12", "APL"), ("AGN", "AGN"), ("AGN-R", "AGN-R")):
        t = hard["traces"][key]
        lin = np.asarray(t["lin"], dtype=float)
        ax.semilogy(lin, np.maximum(np.asarray(t["gap"]) / g0, 1e-16), **STYLE[m])
    ax.set_xlim(0, 3000); ax.set_ylim(1e-11, 3)
    ax.set_yticks([1, 1e-2, 1e-4, 1e-6, 1e-8, 1e-10])
    ax.set_title("(a) convex-like, worst case", loc="left")
    # (b), (c) stored benchmark runs
    panels = [
        ("UCI WDBC l1-logistic (lam=0.001)", r"(b) convex-like, real data", (0, 2300)),
        ("Soft Bellman residual (|S|=60, gamma=0.95)", "(c) nondegenerate system", (0, 30)),
    ]
    for ax, (key, title, xlim) in zip(axes[1:], panels):
        r = runs[key]
        den = r["f0"] - r["f_star"]
        order = ["APL-12", "AGN", "AGN-R", "GN"]
        tr = {t["method"]: t for t in r["traces"]}
        for m in order:
            t = tr[m]
            lin = np.asarray(t["lin"], dtype=float)
            gap = np.maximum((np.asarray(t["f"], dtype=float) - r["f_star"]) / den, 1e-16)
            ax.semilogy(lin, gap, **STYLE[m])
        ax.set_xlim(*xlim)
        ax.set_ylim(1e-11, 3)
        ax.set_yticks([1, 1e-2, 1e-4, 1e-6, 1e-8, 1e-10])
        ax.set_title(title, loc="left")
    for ax in axes:
        ax.grid(True, axis="y")
        ax.set_xlabel("linearizations")
    axes[0].set_ylabel("relative gap")
    h, l = axes[0].get_legend_handles_labels()
    fig.legend(h, l, loc="upper center", ncol=4, frameon=False, bbox_to_anchor=(0.5, 1.13),
               handlelength=2.6, columnspacing=1.6)
    fig.tight_layout(w_pad=0.9)
    save(fig, "fig_regimes")


def quantile_curve(traces, xkey, grid, q):
    vals = []
    for t in traces:
        x = np.asarray(t[xkey], dtype=float)
        f = np.asarray(t["f"], dtype=float)
        idx = np.searchsorted(x, grid, side="right") - 1
        v = np.where(idx >= 0, f[np.clip(idx, 0, len(f) - 1)], np.nan)
        v = np.where(grid > x[-1] * 1.0001, np.nan, v)
        vals.append(v)
    return np.nanquantile(np.array(vals), q, axis=0)


def median_points(traces, xkey):
    """Median over seeds of the value after each iteration (all seeds share the sample counts)."""
    k = min(len(t["f"]) for t in traces)
    x = np.asarray(traces[0][xkey][:k], dtype=float)
    f = np.median(np.array([t["f"][:k] for t in traces]), axis=0)
    return x[1:], f[1:]


def sampling():
    d = json.load(open(ROOT))
    sig = d["sigma_F"]
    fig, axes = plt.subplots(1, 3, figsize=(6.9, 1.95))
    sty = {
        "sgn_geom":  dict(color=BLUE, ls="-", lw=2.2, marker="o", ms=4.5,
                          label="GN: growing residual batch, fixed Jacobian batch"),
        "sgn_equal": dict(color=SKY, ls="-", lw=1.5, marker="s", ms=3.5, label="GN: equal batches"),
        "sgn_fixed": dict(color=GRAY, ls=(0, (5, 2)), lw=1.5, label="GN: fixed batches"),
        "sgd":       dict(color=RED, ls=(0, (1, 1.2)), lw=1.9, label=r"SGD on $\frac{1}{2}\|F\|^{2}$ (tuned)"),
    }
    # (a) Gaussian noise, residual samples
    ax = axes[0]
    tr = d["runs"]["gauss"]["traces"]
    grid = np.logspace(2.4, np.log10(2e6), 200)
    ax.loglog(grid[grid <= 2e5], quantile_curve(tr["sgn_fixed"], "nF", grid, 0.5)[grid <= 2e5], **sty["sgn_fixed"])
    ax.loglog(grid, quantile_curve(tr["sgd"], "nF", grid, 0.5), **sty["sgd"])
    ax.loglog(*median_points(tr["sgn_geom"], "nF"), **sty["sgn_geom"])
    nn = np.array([2e2, 2e7])
    ax.loglog(nn, sig / np.sqrt(nn), color=BLACK, lw=0.9, ls=":", label=r"reference $\sigma_F/\sqrt{n}$")
    ax.set_xlim(1.5e2, 2e7); ax.set_ylim(8e-4, 5)
    ax.set_title("(a) Gaussian noise", loc="left")
    ax.set_xlabel("residual samples $n$")
    ax.set_ylabel(r"$\|F(x)\|$  (median)")
    # (b) Gaussian noise, Jacobian samples
    ax = axes[1]
    ax.loglog(grid, quantile_curve(tr["sgd"], "nJ", grid, 0.5), **sty["sgd"])
    ax.loglog(*median_points(tr["sgn_equal"], "nJ"), **sty["sgn_equal"])
    ax.loglog(*median_points(tr["sgn_geom"], "nJ"), **sty["sgn_geom"])
    ax.set_xlim(1.5e2, 2e7); ax.set_ylim(8e-4, 5)
    ax.set_title("(b) the same runs", loc="left")
    ax.set_xlabel("Jacobian samples")
    # (c) Student noise
    ax = axes[2]
    tr = d["runs"]["student"]["traces"]
    grid = np.logspace(2.4, np.log10(2e6), 200)
    ax.loglog(grid, quantile_curve(tr["sgd"], "nF", grid, 0.5), **sty["sgd"])
    x, f = median_points(tr["sgn_geom"], "nF")
    ax.loglog(x, f, **sty["sgn_geom"])
    nn = np.array([2e2, 3e6])
    ax.loglog(nn, f[-1] * (nn / x[-1]) ** (-1 / 3), color=BLACK, lw=0.9, ls="--", label=r"slope $n^{-1/3}$")
    ax.set_xlim(1.5e2, 3e6); ax.set_ylim(8e-2, 8)
    ax.set_title(r"(c) Student $t_{1.5}$ noise", loc="left")
    ax.set_xlabel("residual samples $n$")
    for ax in axes:
        ax.grid(True, which="major")
        ax.minorticks_off()
    for ax in axes[:2]:
        ax.set_yticks([1e-3, 1e-2, 1e-1, 1e0])
    handles, labels = [], []
    for ax in axes:
        for h, l in zip(*ax.get_legend_handles_labels()):
            if l not in labels:
                handles.append(h); labels.append(l)
    want = [sty["sgn_geom"]["label"], sty["sgn_equal"]["label"], sty["sgn_fixed"]["label"],
            sty["sgd"]["label"], r"reference $\sigma_F/\sqrt{n}$", r"slope $n^{-1/3}$"]
    order = [labels.index(w) for w in want]
    fig.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper center", ncol=3,
               frameon=False, bbox_to_anchor=(0.5, 1.22), handlelength=2.6, columnspacing=1.4)
    fig.tight_layout(w_pad=0.8)
    save(fig, "fig_sampling")


def main_summary_table():
    """Re-format tab_deterministic_summary.tex: seven methods, readable labels."""
    rows = {}
    for line in (TABLES / "tab_deterministic_summary.tex").read_text().splitlines():
        cells = [c.strip() for c in line.rstrip("\\ ").split("&")]
        if len(cells) == 7 and cells[0] not in ("Method", ""):
            rows[cells[0]] = cells[1:]
    labels = [("GN", "GN (prox-linear)"), ("TS", "Three squares (TS)"), ("LM", "Levenberg--Marquardt (MINPACK)"),
              ("APL-12", "Accelerated prox-linear"), None, ("AGN", r"\algname{AGN} (\cref{alg:agn})"),
              ("AGN-R", r"\algname{AGN-R} (\cref{alg:agnr})"), ("ATS-R", r"\algname{ATS-R} (three squares, restarts)")]

    def solved(c):                       # "23/24" -> "23", keeping the bold face
        return c.replace("/24", "").replace("/3", "").replace("/6", "")

    out = ["% Written by experiments/make_main_figures.py from tab_deterministic_summary.tex.",
           r"\begin{tabular}{@{}lcccccc@{}}", r"\toprule",
           r" & \multicolumn{3}{c}{Systems and least squares (24 instances)} & "
           r"\multicolumn{3}{c}{$\ell_1$-regularized logistic regression (3 instances)} \\",
           r"\cmidrule(lr){2-4}\cmidrule(l){5-7}",
           r"Method & solved & linearizations & time & solved & linearizations & time \\", r"\midrule"]
    for item in labels:
        if item is None:
            out.append(r"\midrule")
            continue
        key, label = item
        c = rows[key]
        left = " & ".join([solved(c[0]), c[1], c[2]])
        if c[3] == "n/a":
            right = r"\multicolumn{3}{c}{not applicable}"
        else:
            right = " & ".join([solved(c[3]), c[4], c[5]])
        out.append(f"{label} & {left} & {right} \\\\")
    out += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_main_summary.tex").write_text("\n".join(out) + "\n")


def root_sampling_table():
    r = json.load(open(ROOT))
    names = {"sgn_geom": "GN, growing residual batch, $b_J=256$", "sgn_equal": "GN, equal batches",
             "sgn_fixed": "GN, fixed batches", "sgn_geom_mean": "GN, growing batch, plain mean",
             "sgd": r"SGD on $\frac12\norm F^{2}$ (tuned)"}

    def fmt(x):
        m, e = ("%.2e" % x).split("e")
        return "$%s\\cdot10^{%d}$" % (m, int(e))

    out = ["% Written by experiments/make_main_figures.py from results/root_sampling.json.",
           r"\begin{tabular}{@{}llcccc@{}}", r"\toprule",
           r"Noise & Method & median & $90\%$ quantile & residual samples & Jacobian samples \\", r"\midrule"]
    for kind, label in (("gauss", "Gaussian"), ("student", "Student $t_{1.5}$")):
        tr = r["runs"][kind]["traces"]
        best = min(np.median([t["f"][-1] for t in tr[m]]) for m in tr)
        k = 0
        for m in ("sgn_geom", "sgn_geom_mean", "sgn_equal", "sgn_fixed", "sgd"):
            if m not in tr:
                continue
            fin = np.array([t["f"][-1] for t in tr[m]])
            med = fmt(np.median(fin))
            if np.median(fin) == best:
                med = "{\\boldmath" + med + "}"
            cells = [med, fmt(np.quantile(fin, 0.9)), fmt(np.median([t["nF"][-1] for t in tr[m]])),
                     fmt(np.median([t["nJ"][-1] for t in tr[m]]))]
            out.append((label if k == 0 else "") + " & " + names[m] + " & " + " & ".join(cells) + " \\\\")
            k += 1
        if kind == "gauss":
            out.append(r"\midrule")
    out += [r"\bottomrule", r"\end{tabular}"]
    (TABLES / "tab_root_sampling.tex").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    regimes()
    sampling()
    if TABLES is not None:
        main_summary_table()
        root_sampling_table()
    print("figures written to", OUT)
