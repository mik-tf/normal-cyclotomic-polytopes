#!/usr/bin/env python3
"""Generate publication-grade vector figures for the complete cyclotomic polytope paper."""

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

ROOT = Path(__file__).parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

NAVY = "#1B365D"
TEAL = "#1F7A8C"
CRIMSON = "#B23A48"
AMBER = "#C87D28"
SLATE = "#5C6B73"
LIGHT_BG = "#F6F8FA"
MUTE = "#E3E8EE"


def make_fig1():
    """Figure 1: Universal 8-Octant Even Splicing layout across j < 5 and j >= 5."""
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 4.1), gridspec_kw={"width_ratios": [1.22, 1.0]})

    # Left panel: j < 5 (the four active octants: 1, 2, 4, 8)
    ax = axes[0]
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 8.2)
    ax.axis("off")
    ax.set_title(r"Active slab $j \in \{0, 1, 2, 3, 4\}$ ($Q$-base)", fontweight="bold", color=NAVY, pad=8)

    # Octant 1: i < 3, k < 7
    r1 = patches.FancyBboxPatch((0.5, 4.2), 4.1, 3.3, boxstyle="round,pad=0.12",
                                facecolor="#DCE8F5", edgecolor=NAVY, linewidth=1.8)
    ax.add_patch(r1)
    ax.text(2.55, 6.85, "Octant 1 (Base)", ha="center", va="center", fontweight="bold", color=NAVY, fontsize=9.5)
    ax.text(2.55, 6.20, r"$i < 3,\; j < 5,\; k < 7$", ha="center", va="center", fontsize=8.5, color="#333333")
    ax.text(2.55, 5.45, r"$A = A_0$  ($|S_0| = 31$)", ha="center", va="center", fontsize=9, color=NAVY)
    ax.text(2.55, 4.75, r"$Y = Y_0$,  denom $7$,  $|Y|_{S^c} \leq 6/7$", ha="center", va="center", fontsize=8.3, color=CRIMSON)

    # Octant 4: i < 3, k >= 7
    r4 = patches.FancyBboxPatch((5.0, 4.2), 4.5, 3.3, boxstyle="round,pad=0.12",
                                facecolor="#E2F1EE", edgecolor=TEAL, linewidth=1.5)
    ax.add_patch(r4)
    ax.text(7.25, 6.85, "Octant 4 (Axis 3)", ha="center", va="center", fontweight="bold", color=TEAL, fontsize=9.5)
    ax.text(7.25, 6.20, r"$i < 3,\; j < 5,\; k \geq 7$  ($R - 7$ even)", ha="center", va="center", fontsize=8.3, color="#333333")
    ax.text(7.25, 5.45, r"$A = B_W(i, j)$  ($4$ per slice)", ha="center", va="center", fontsize=9, color=TEAL)
    ax.text(7.25, 4.75, r"$Y = (-1)^{k-7} E_W(i, j)$,  denom $3$", ha="center", va="center", fontsize=8.3, color="#222222")

    # Octant 2: i >= 3, k < 7
    r2 = patches.FancyBboxPatch((0.5, 0.4), 4.1, 3.3, boxstyle="round,pad=0.12",
                                facecolor="#E2F1EE", edgecolor=TEAL, linewidth=1.5)
    ax.add_patch(r2)
    ax.text(2.55, 3.05, "Octant 2 (Axis 1)", ha="center", va="center", fontweight="bold", color=TEAL, fontsize=9.5)
    ax.text(2.55, 2.40, r"$i \geq 3,\; j < 5,\; k < 7$  ($P - 3$ even)", ha="center", va="center", fontsize=8.3, color="#333333")
    ax.text(2.55, 1.65, r"$A = B_U(j, k)$  ($10$ per slice)", ha="center", va="center", fontsize=9, color=TEAL)
    ax.text(2.55, 0.95, r"$Y = (-1)^{i-3} E_U(j, k)$,  denom $3$", ha="center", va="center", fontsize=8.3, color="#222222")

    # Octant 8: i >= 3, k >= 7
    r8 = patches.FancyBboxPatch((5.0, 0.4), 4.5, 3.3, boxstyle="round,pad=0.12",
                                facecolor="#FBE9E7", edgecolor=CRIMSON, linewidth=1.6)
    ax.add_patch(r8)
    ax.text(7.25, 3.05, "Octant 8 (Active Corner)", ha="center", va="center", fontweight="bold", color=CRIMSON, fontsize=9.5)
    ax.text(7.25, 2.40, r"$i \geq 3,\; j < 5,\; k \geq 7$", ha="center", va="center", fontsize=8.5, color="#333333")
    ax.text(7.25, 1.65, r"$A = -q_{\mathrm{tot}}(j)$  ($2$ per $(i,k)$)", ha="center", va="center", fontsize=9, color=CRIMSON)
    ax.text(7.25, 0.95, r"$Y = (-1)^{(i-3)+(k-7)} z(j)$,  denom $3$", ha="center", va="center", fontsize=8.3, color="#222222")

    # Axis arrows on left panel
    ax.annotate("", xy=(9.6, 7.85), xytext=(0.4, 7.85), arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.1))
    ax.text(5.0, 8.05, r"Axis 3 ($k \in [R]$)", ha="center", va="center", fontsize=8.5, color=SLATE)
    ax.annotate("", xy=(0.15, 0.35), xytext=(0.15, 7.65), arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.1))
    ax.text(-0.18, 4.0, r"Axis 1 ($i \in [P]$)", ha="center", va="center", rotation=90, fontsize=8.5, color=SLATE)

    # Right panel: j >= 5 (Octant 3 active, Octants 5, 6, 7 identically zero)
    ax2 = axes[1]
    ax2.set_xlim(0, 8.6)
    ax2.set_ylim(0, 8.2)
    ax2.axis("off")
    ax2.set_title(r"Extended slab $j \geq 5$ ($Q - 5$ even)", fontweight="bold", color=NAVY, pad=8)

    # Octant 3: i < 3, k < 7
    r3 = patches.FancyBboxPatch((0.4, 4.2), 3.8, 3.3, boxstyle="round,pad=0.12",
                                facecolor="#FEF5E7", edgecolor=AMBER, linewidth=1.6)
    ax2.add_patch(r3)
    ax2.text(2.30, 6.85, "Octant 3 (Axis 2)", ha="center", va="center", fontweight="bold", color=AMBER, fontsize=9.5)
    ax2.text(2.30, 6.20, r"$i < 3,\; j \geq 5,\; k < 7$", ha="center", va="center", fontsize=8.5, color="#333333")
    ax2.text(2.30, 5.45, r"$A = B_V(i, k)$  ($6$ per slice)", ha="center", va="center", fontsize=9, color="#8C5311")
    ax2.text(2.30, 4.75, r"$Y = (-1)^{j-5} E_V(i, k)$,  denom $4$", ha="center", va="center", fontsize=8.3, color="#222222")

    # Octant 5: i < 3, k >= 7
    r5 = patches.FancyBboxPatch((4.6, 4.2), 3.6, 3.3, boxstyle="round,pad=0.12",
                                facecolor=LIGHT_BG, edgecolor=SLATE, linewidth=1.1, linestyle="--")
    ax2.add_patch(r5)
    ax2.text(6.40, 6.25, "Octant 5", ha="center", va="center", fontweight="bold", color=SLATE, fontsize=9.5)
    ax2.text(6.40, 5.45, r"$A = 0,\quad Y = 0$", ha="center", va="center", fontsize=9, color=SLATE)
    ax2.text(6.40, 4.80, r"forces $u_3 \equiv 0$", ha="center", va="center", fontsize=8.2, color="#666666")

    # Octant 6: i >= 3, k < 7
    r6 = patches.FancyBboxPatch((0.4, 0.4), 3.8, 3.3, boxstyle="round,pad=0.12",
                                facecolor=LIGHT_BG, edgecolor=SLATE, linewidth=1.1, linestyle="--")
    ax2.add_patch(r6)
    ax2.text(2.30, 2.45, "Octant 6", ha="center", va="center", fontweight="bold", color=SLATE, fontsize=9.5)
    ax2.text(2.30, 1.65, r"$A = 0,\quad Y = 0$", ha="center", va="center", fontsize=9, color=SLATE)
    ax2.text(2.30, 1.00, r"forces $w_3 \equiv 0$", ha="center", va="center", fontsize=8.2, color="#666666")

    # Octant 7: i >= 3, k >= 7
    r7 = patches.FancyBboxPatch((4.6, 0.4), 3.6, 3.3, boxstyle="round,pad=0.12",
                                facecolor=LIGHT_BG, edgecolor=SLATE, linewidth=1.1, linestyle="--")
    ax2.add_patch(r7)
    ax2.text(6.40, 2.45, "Octant 7", ha="center", va="center", fontweight="bold", color=SLATE, fontsize=9.5)
    ax2.text(6.40, 1.65, r"$A = 0,\quad Y = 0$", ha="center", va="center", fontsize=9, color=SLATE)
    ax2.text(6.40, 1.00, "(empty corner)", ha="center", va="center", fontsize=8.2, color="#666666")

    ax2.annotate("", xy=(8.3, 7.85), xytext=(0.3, 7.85), arrowprops=dict(arrowstyle="->", color=SLATE, lw=1.1))
    ax2.text(4.3, 8.05, r"Axis 3 ($k \in [R]$)", ha="center", va="center", fontsize=8.5, color=SLATE)

    fig.suptitle(
        r"Universal 8-Octant Even Splicing for all odd $P \geq 3,\; Q \geq 5,\; R \geq 7$  (common denominator $84$, off-support $|Y| \leq 6/7$)",
        fontsize=10.5, fontweight="bold", color=NAVY, y=0.99
    )
    plt.tight_layout(rect=[0, 0, 1, 0.94])
    p1 = FIG_DIR / "fig1_eight_octants.pdf"
    fig.savefig(p1, bbox_inches="tight")
    fig.savefig(INTRO_FIG_DIR / "fig1_eight_octants.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Saved", p1)


def make_fig2():
    """Figure 2: Exact 2D extenders (B_U, 3 E_U), (B_V, 4 E_V), (B_W, 3 E_W) with complement spanning trees."""
    BU = np.array([
        [0, -2, -1, -1, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1, 2],
        [0, 0, 0, 0, 0, 0, 0],
        [0, -1, 0, 0, 0, 0, 0],
    ])
    EU3 = np.array([
        [2, -3, 3, -3, 2, -3, 2],
        [-2, 2, 2, 2, 2, -3, -3],
        [1, 0, -2, -2, -3, 3, 3],
        [1, -2, -2, 2, -1, 2, 0],
        [-2, 3, -1, 1, 0, 1, -2],
    ])
    BV = np.array([
        [0, 1, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, -1, 0],
        [0, 1, 0, 0, 0, 0, -1],
    ])
    EV4 = np.array([
        [3, -4, -4, -4, 3, 3, 3],
        [0, 0, 1, 3, -1, -4, 1],
        [-3, 4, 3, 1, -2, 1, -4],
    ])
    BW = np.array([
        [-1, -1, 0, 0, 0],
        [-1, 0, 1, 0, 0],
        [0, 0, 0, 0, 0],
    ])
    EW3 = np.array([
        [3, -3, 2, -2, 0],
        [-3, 2, -3, 2, 2],
        [0, 1, 1, 0, -2],
    ])

    trees = [
        [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6)],
        [(0, 0), (1, 0), (2, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 5), (1, 6)],
        [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (0, 2), (1, 1)],
    ]
    specs = [
        (BU, EU3, 3, trees[0], r"Extender $U$ ($5 \times 7$, denom $3$)", r"$k$", r"$j$"),
        (BV, EV4, 4, trees[1], r"Extender $V$ ($3 \times 7$, denom $4$)", r"$k$", r"$i$"),
        (BW, EW3, 3, trees[2], r"Extender $W$ ($3 \times 5$, denom $3$)", r"$j$", r"$i$"),
    ]

    fig, axes = plt.subplots(1, 3, figsize=(9.4, 3.2), gridspec_kw={"width_ratios": [1.2, 1.15, 0.9]})
    for ax, (B, E, den, tree, title, xlabel, ylabel) in zip(axes, specs):
        rows, cols = B.shape
        tree_set = set(tree)
        for r in range(rows):
            for c in range(cols):
                b = B[r, c]
                e = E[r, c]
                if b != 0:
                    fc = "#1B365D" if e > 0 else "#B23A48"
                    tc = "white"
                    lw = 1.2
                    ec = "white"
                elif (r, c) in tree_set:
                    fc = "#E3F2EF"
                    tc = "#1B365D"
                    lw = 1.6
                    ec = TEAL
                else:
                    fc = "#F7F9FB"
                    tc = "#444444"
                    lw = 0.7
                    ec = "#CCCCCC"
                rect = patches.Rectangle((c, rows - 1 - r), 1, 1, facecolor=fc, edgecolor=ec, linewidth=lw)
                ax.add_patch(rect)
                if b != 0:
                    ax.text(c + 0.5, rows - 1 - r + 0.64, f"B={b:+d}", ha="center", va="center",
                            fontsize=7.3, fontweight="bold", color=tc)
                    ax.text(c + 0.5, rows - 1 - r + 0.28, f"{den}E={e:+d}", ha="center", va="center",
                            fontsize=6.8, color="#EAEFF5")
                else:
                    ax.text(c + 0.5, rows - 1 - r + 0.5, f"{e:+d}", ha="center", va="center",
                            fontsize=7.5, color=tc, fontweight=("bold" if (r, c) in tree_set else "normal"))
        ax.set_xlim(0, cols)
        ax.set_ylim(0, rows)
        ax.set_xticks(np.arange(cols) + 0.5)
        ax.set_xticklabels([str(x) for x in range(cols)])
        ax.set_yticks(np.arange(rows) + 0.5)
        ax.set_yticklabels([str(rows - 1 - x) for x in range(rows)])
        ax.set_xlabel(xlabel)
        ax.set_ylabel(ylabel)
        ax.set_title(title, fontweight="bold", color=NAVY, pad=6)
        ax.set_aspect("equal")
        for spine in ax.spines.values():
            spine.set_visible(False)

    legend_elems = [
        patches.Patch(facecolor=NAVY, label=r"Tight ($B \neq 0$, $E = +1$)"),
        patches.Patch(facecolor=CRIMSON, label=r"Tight ($B \neq 0$, $E = -1$)"),
        patches.Patch(facecolor="#E3F2EF", edgecolor=TEAL, linewidth=1.4, label=r"Spanning-tree edge ($B = 0$)"),
        patches.Patch(facecolor="#F7F9FB", edgecolor="#CCCCCC", label=r"Other off-support ($|E| < 1$)"),
    ]
    fig.legend(handles=legend_elems, loc="lower center", ncol=4, frameon=False, fontsize=8.2, bbox_to_anchor=(0.5, -0.02))
    plt.tight_layout(rect=[0, 0.06, 1, 1])
    p2 = FIG_DIR / "fig2_extenders_graphs.pdf"
    fig.savefig(p2, bbox_inches="tight")
    plt.close(fig)
    print("Saved", p2)


def make_fig3():
    """Figure 3: Complete characterization map + 12/12 exact zero-float verification ladder."""
    data = json.loads((ROOT / "code" / "even_verification_results.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 3.9), gridspec_kw={"width_ratios": [1.08, 1.32]})

    # Left panel: Complete characterization of C_m for all m >= 1
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 10)
    ax1.axis("off")
    ax1.set_title(r"Complete characterization of $C_m$ ($m \geq 1$)", fontweight="bold", color=NAVY, pad=6)

    boxes = [
        (0.25, 6.75, 9.5, 2.7, "#E6F4EA", "#1E7E34",
         r"$\omega_{\mathrm{odd}}(m) \leq 2$  (NORMAL)",
         r"$m = 1, 2^a, p^b, 2^a p^b, p^b q^c, 2^a p^b q^c$ ($C_{30}, C_{42}, \dots$)",
         "Beck & Hosten (2006), Thm. 7, Lem. 11, Thm. 13"),
        (0.25, 3.55, 9.5, 2.65, "#DCE8F5", NAVY,
         r"$\omega_{\mathrm{odd}}(m) \geq 3,\; m$ odd  (NON-NORMAL)",
         r"Base $C_{105}$ + uniform $5 \times 5 \times 5$ block family ($p \geq 5$)",
         "Companion papers (zenodo.24940663, 24962130)"),
        (0.25, 0.35, 9.5, 2.65, "#FBE9E7", CRIMSON,
         r"$\omega_{\mathrm{odd}}(m) \geq 3,\; m$ even  (NON-NORMAL)",
         r"Base $C_{210}$ + 8-octant splicing ($P \geq 3, Q \geq 5, R \geq 7$)",
         "THIS PAPER (18 Lean 4 theorems + lifting)"),
    ]
    for x, y, w, h, fc, ec, t1, t2, t3 in boxes:
        patch = patches.FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.14",
                                       facecolor=fc, edgecolor=ec, linewidth=1.6)
        ax1.add_patch(patch)
        ax1.text(x + 0.28, y + h - 0.55, t1, ha="left", va="center", fontweight="bold", color=ec, fontsize=8.5)
        ax1.text(x + 0.28, y + h - 1.38, t2, ha="left", va="center", color="#222222", fontsize=7.5)
        ax1.text(x + 0.28, y + 0.42, t3, ha="left", va="center", color="#555555", fontsize=7.2, style="italic")

    # Right panel: 12/12 verified even cases (dimension phi(m) and |S|, h)
    labels = [f"$C_{{{d['m']}}}$" for d in data]
    phis = [d["phi"] for d in data]
    Ss = [d["|S|"] for d in data]
    hs = [d["h"] for d in data]
    kinds = [d["kind"] for d in data]

    y_pos = np.arange(len(data))
    colors = [NAVY if k == "8-octant" else (TEAL if "free-sum" in k else CRIMSON) for k in kinds]

    ax2.barh(y_pos, phis, height=0.68, color=MUTE, edgecolor="#B0BEC5", linewidth=0.7, label=r"Dimension $\varphi(m)$")
    ax2.barh(y_pos, Ss, height=0.42, color=colors, alpha=0.92, label=r"Tight vertices $|S|$ (rank $= |S| - 1$)")
    ax2.scatter(hs, y_pos, color=AMBER, edgecolor="white", s=34, zorder=5, label=r"Witness degree $h$")

    for idx, (phi, s_val, h_val) in enumerate(zip(phis, Ss, hs)):
        ax2.text(phi + 16, idx, f"$\\varphi={phi},\\; |S|={s_val},\\; h={h_val}$", va="center", fontsize=7.2, color="#222222")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.3)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 1140)
    ax2.set_xlabel(r"Dimension $\varphi(m)$, tight face size $|S|$, and degree $h$")
    ax2.set_title(r"12/12 Exact zero-float $\mathbb{Q}(\zeta_m)$ checks ($|Y|_{S^c} \leq 6/7$)", fontweight="bold", color=NAVY, pad=6)
    ax2.grid(axis="x", linestyle=":", alpha=0.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.48, -0.18), ncol=3, fontsize=7.5, frameon=False)

    plt.tight_layout(rect=[0, 0.05, 1, 1])
    p3 = FIG_DIR / "fig3_even_verification_ladder.pdf"
    fig.savefig(p3, bbox_inches="tight")
    plt.close(fig)
    print("Saved", p3)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
