#!/usr/bin/env python3
"""Generate 3 publication-grade vector PDF figures from verified certificates."""
import json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certificates")
FIG_DIR = os.path.join(BASE_DIR, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# Load real data from verified certificates
certs = {}
for p in ("A", "F", "Q"):
    with open(os.path.join(CERT_DIR, f"cert_{p}.json"), "r") as fh:
        certs[p] = json.load(fh)

# =============================================================================
# FIG 1: Record Progression & Strict Super-Additivity across A, F, Q
# =============================================================================
fig, axes = plt.subplots(1, 3, figsize=(10.6, 3.7), sharey=False)

port_data = [
    ("A", r"Port $A = \mathrm{port}(AG(3,2)')$",
     [("FKMP 2020\n(AK lemma)", 9/8, "9/8", "#9aa5b1"),
      ("Solo $B_2$\n(2-copy lumped)", 17/15, "17/15", "#5b8fd9"),
      ("Solo $B_1$ (Gürpınar\n2022/2024)", 57/50, "57/50", "#2f5d9f"),
      ("Coupled $B_1 \\cap B_2$\n(This Work)", 202/177, "202/177", "#c0392b")],
     (1.120, 1.1455), "+11/8850\n(+1.24e-3)"),
    ("F", r"Port $F = \mathrm{port}(F_8)$",
     [("FKMP 2020\n(AK lemma)", 9/8, "9/8", "#9aa5b1"),
      ("Solo $B_2$\n(2-copy lumped)", 17/15, "17/15", "#5b8fd9"),
      ("Solo $B_1$ (Gürpınar\n2022/2024)", 17/15, "17/15", "#2f5d9f"),
      ("Coupled $B_1 \\cap B_2$\n(This Work)", 25/22, "25/22", "#c0392b")],
     (1.120, 1.1405), "+1/330\n(+3.03e-3)"),
    ("Q", r"Port $Q = \mathrm{port}(Q_8)$",
     [("FKMP 2020\n(AK lemma)", 9/8, "9/8", "#9aa5b1"),
      ("Solo $B_1$\n(1-copy unlumped)", 26/23, "26/23", "#5b8fd9"),
      ("Solo $B_2$ (Gürpınar\n2022/2024)", 17/15, "17/15", "#2f5d9f"),
      ("Coupled $B_1 \\cap B_2$\n(This Work)", 67/59, "67/59", "#c0392b")],
     (1.120, 1.1405), "+2/885\n(+2.26e-3)"),
]

for ax, (p, title, items, ylim, gain_txt) in zip(axes, port_data):
    labels = [it[0] for it in items]
    vals = [it[1] for it in items]
    fracs = [it[2] for it in items]
    colors = [it[3] for it in items]
    x = np.arange(len(items))
    bars = ax.bar(x, vals, width=0.58, color=colors, edgecolor="#222222", linewidth=0.7, zorder=3)
    ax.set_ylim(ylim)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.6)
    ax.set_title(title, fontweight="bold", pad=8)
    ax.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
    if p == "A":
        ax.set_ylabel("Certified lower bound on $\\sigma(\\Gamma)$")
    # Dashed ceiling line at max(B1, B2)
    ceil_val = max(vals[1], vals[2])
    ax.axhline(ceil_val, color="#2f5d9f", linestyle="--", linewidth=0.9, alpha=0.85, zorder=2)
    for idx, (bar, v, fr) in enumerate(zip(bars, vals, fracs)):
        weight = "bold" if idx == 3 else "normal"
        col = "#9b1c1c" if idx == 3 else "#222222"
        ax.text(bar.get_x() + bar.get_width()/2, v + (ylim[1]-ylim[0])*0.025,
                f"${fr}$\n({v:.5f})", ha="center", va="bottom", fontsize=7.5,
                fontweight=weight, color=col)
    # Super-additive gain bracket annotation
    ax.annotate(
        gain_txt,
        xy=(3, vals[3] - (vals[3]-ceil_val)*0.45),
        xytext=(1.75, ylim[1] - (ylim[1]-ylim[0])*0.18),
        fontsize=7.6, fontweight="bold", color="#9b1c1c",
        ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c0392b", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.9, connectionstyle="arc3,rad=-0.12"),
    )

fig.suptitle("Strict Coupling Synergy and World-Record Lower Bounds (Ingleton = 5/4; Linear = 4/3)",
             fontsize=10.5, fontweight="bold", y=0.99)
fig.tight_layout(rect=[0, 0, 1, 0.94])
fig.savefig(os.path.join(FIG_DIR, "fig1_record_progression.pdf"), bbox_inches="tight")
plt.close(fig)

# =============================================================================
# FIG 2: Resolution-Multiplicity Duality Architecture Schematic
# =============================================================================
fig, ax = plt.subplots(figsize=(10.0, 4.1))
ax.set_xlim(0, 10)
ax.set_ylim(0, 4.3)
ax.axis("off")

def draw_box(x, y, w, h, title, body, fc, ec, title_col="#111111"):
    box = mpatches.FancyBboxPatch(
        (x, y), w, h, boxstyle="round,pad=0.10,rounding_size=0.12",
        facecolor=fc, edgecolor=ec, linewidth=1.4, zorder=3
    )
    ax.add_patch(box)
    ax.text(x + w/2, y + h - 0.25, title, ha="center", va="top",
            fontsize=9.3, fontweight="bold", color=title_col, zorder=4)
    ax.text(x + w/2, y + h - 0.56, body, ha="center", va="top",
            fontsize=8.0, color="#222222", linespacing=1.35, zorder=4)

# Left box: Block B1
draw_box(
    0.20, 1.55, 2.95, 2.35,
    r"Block $B_1$: Fine Resolution ($m = 1$)",
    "12 variables ($\\bar{\\Gamma}_{12}$ + Copy Lemma)\n"
    "1 unlumped 4-var copy over $Z$:\n"
    "$A$: $(S_0',S_3',S_4',S_7')$ over $\\{1,2,5,6\\}$\n"
    "$F,Q$: $(S_0',S_2',S_4',S_6')$ over $\\{1,3,5,7\\}$\n"
    "Solo ceilings: $57/50, 17/15, 26/23$",
    fc="#eef4fc", ec="#2b5c9f", title_col="#1a3d6d"
)

# Center box: Base 8-var cone
draw_box(
    3.58, 1.70, 2.84, 2.05,
    r"Shared Base Cone $\Gamma_8 / G_8$ ($\supseteq \bar{\Gamma}_8^*/G_8$)",
    "8 variables: secret $S_0$ + shares $S_1,\\dots,S_7$\n"
    "Direct-sum $G_8$-symmetrization:\n"
    "$|G_8| = 24\\,(A),\\; 8\\,(F),\\; 4\\,(Q)$\n"
    "Access equalities + $H(S_k) \\leq R$\n"
    "43 ($A$), 75 ($F$), 111 ($Q$) base orbits",
    fc="#fef9e7", ec="#b7791f", title_col="#744210"
)

# Right box: Block B2
draw_box(
    6.85, 1.55, 2.95, 2.35,
    r"Block $B_2$: High Multiplicity ($m = 2$)",
    "12 variables ($\\bar{\\Gamma}_{12}$ + 2-Step Copy)\n"
    "2 i.i.d. copies of lumped pairs over $Z$:\n"
    "$A$: $((0,3),(4,7))^{(1),(2)}$ over $\\{1,2,5,6\\}$\n"
    "$F,Q$: $((0,4),(2,6))^{(1),(2)}$ over $\\{1,3,5,7\\}$\n"
    "$\\tau$-swap invariant; Solo: $17/15$ on $A,F,Q$",
    fc="#edf7ed", ec="#2e7d32", title_col="#1b5e20"
)

# Coupling arrows
arrow_kw = dict(arrowstyle="<->", lw=1.6, color="#444444", mutation_scale=13)
ax.annotate("", xy=(3.54, 2.72), xytext=(3.19, 2.72), arrowprops=arrow_kw)
ax.annotate("", xy=(6.81, 2.72), xytext=(6.46, 2.72), arrowprops=arrow_kw)
ax.text(3.365, 2.95, r"$\pi_8$", ha="center", va="bottom", fontsize=8.8, fontweight="bold")
ax.text(6.635, 2.95, r"$\pi_8$", ha="center", va="bottom", fontsize=8.8, fontweight="bold")

# Bottom box: Coupled Intersection vs Intractable 16-var Joint
draw_box(
    0.70, 0.15, 8.60, 1.05,
    r"Coupled Projection $\mathcal{P}_{B_1} \cap \mathcal{P}_{B_2}$ vs. Joint 14-Variable (or Naive 16-Variable) Distribution",
    "Joint construction requires $\\geq 14$ vars ($16{,}383$ coords; $16$ vars / $65{,}535$ coords naively).   "
    "Coupling $B_1$ and $B_2$ on $\\{0,\\dots,7\\}$ needs only\n"
    "2,698 ($A$), 4,938 ($F$), 6,766 ($Q$) LP vars, yielding 18 exact strong-duality integer certificates ($|S|=0$) strictly breaking both ceilings.",
    fc="#fdf2f2", ec="#c0392b", title_col="#9b1c1c"
)

# Arrows down to bottom box
down_kw = dict(arrowstyle="->", lw=1.2, color="#c0392b", mutation_scale=11)
ax.annotate("", xy=(2.5, 1.24), xytext=(1.9, 1.53), arrowprops=down_kw)
ax.annotate("", xy=(5.0, 1.24), xytext=(5.0, 1.68), arrowprops=down_kw)
ax.annotate("", xy=(7.5, 1.24), xytext=(8.1, 1.53), arrowprops=down_kw)

fig.tight_layout()
fig.savefig(os.path.join(FIG_DIR, "fig2_rm_duality_architecture.pdf"), bbox_inches="tight")
plt.close(fig)

# =============================================================================
# FIG 3: Exact Integer Farkas Certificate Sparsity & Block Load Anatomy
# =============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.6))

ports = ["A", "F", "Q"]
x = np.arange(len(ports))
w = 0.25

# Extract exact counts from verified JSON certificates
def count_meta(port, sec, pred):
    return sum(1 for e in certs[port]["dual"][sec] if pred(e["meta"]))

sub_b1 = [count_meta(p, "W", lambda m: m["kind"] == "submod" and m["blk"] == 0) for p in ports]
sub_b2 = [count_meta(p, "W", lambda m: m["kind"] == "submod" and m["blk"] == 1) for p in ports]
other_w = [count_meta(p, "W", lambda m: m["kind"] != "submod") for p in ports]

b1_bars = ax1.bar(x - w, sub_b1, width=w, label=r"Submodularity ($B_1$)", color="#2b5c9f", edgecolor="#222", lw=0.6)
b2_bars = ax1.bar(x,     sub_b2, width=w, label=r"Submodularity ($B_2$)", color="#2e7d32", edgecolor="#222", lw=0.6)
ow_bars = ax1.bar(x + w, other_w, width=w, label=r"Mono + Share bounds", color="#d97706", edgecolor="#222", lw=0.6)
for bars in (b1_bars, b2_bars, ow_bars):
    for b in bars:
        h = b.get_height()
        ax1.text(b.get_x() + b.get_width()/2, h + 30, f"{int(h)}", ha="center", va="bottom", fontsize=7.8)

ax1.set_xticks(x)
ax1.set_xticklabels([r"$A$ ($202/177$)", r"$F$ ($25/22$)", r"$Q$ ($67/59$)"])
ax1.set_ylabel("Active positive dual multipliers ($W_i > 0$)")
ax1.set_title("(a) Active Inequality Rows by Block ($|S| = 0$)", fontweight="bold")
ax1.set_ylim(0, max(sub_b1 + sub_b2) * 1.18)
ax1.grid(axis="y", linestyle=":", alpha=0.5)
ax1.legend(frameon=False, loc="upper left")

# Panel (b): Active equality breakdown
eq_acc = [count_meta(p, "U", lambda m: m["kind"] in ("auth", "unauth")) for p in ports]
eq_cm1 = [count_meta(p, "U", lambda m: m["kind"] in ("copy_marg", "copy_ci") and m["blk"] == 0) for p in ports]
eq_cm2 = [count_meta(p, "U", lambda m: m["kind"] in ("copy_marg", "copy_ci") and m["blk"] == 1) for p in ports]
eq_cp1 = [count_meta(p, "U", lambda m: m["kind"] == "couple" and m["blk"] == 0) for p in ports]
eq_cp2 = [count_meta(p, "U", lambda m: m["kind"] == "couple" and m["blk"] == 1) for p in ports]

bw = 0.50
bottom = np.zeros(3)
cats = [
    (eq_acc, "Access structure (auth + unauth)", "#b7791f"),
    (eq_cm1, r"Copy Lemma ($B_1$: marg + CI)", "#2b5c9f"),
    (eq_cm2, r"Copy Lemma ($B_2$: marg + CI)", "#2e7d32"),
    (eq_cp1, r"Base coupling ($\pi_8$ to $B_1$)", "#7aa6e0"),
    (eq_cp2, r"Base coupling ($\pi_8$ to $B_2$)", "#81c784"),
]
for vals, lbl, col in cats:
    arr = np.array(vals)
    ax2.bar(x, arr, width=bw, bottom=bottom, label=lbl, color=col, edgecolor="#222", lw=0.5)
    bottom += arr

for idx, tot in enumerate(bottom):
    ax2.text(x[idx], tot + 12, f"Total: {int(tot)}", ha="center", va="bottom", fontsize=8.0, fontweight="bold")

ax2.set_xticks(x)
ax2.set_xticklabels([r"$A$ ($202/177$)", r"$F$ ($25/22$)", r"$Q$ ($67/59$)"])
ax2.set_ylabel("Active equality multipliers ($U_j \\neq 0$)")
ax2.set_title("(b) Active Equality Rows by Semantic Class", fontweight="bold")
ax2.set_ylim(0, max(bottom) * 1.18)
ax2.grid(axis="y", linestyle=":", alpha=0.5)
ax2.legend(frameon=False, loc="upper left", fontsize=7.6)

fig.tight_layout()
fig.savefig(os.path.join(FIG_DIR, "fig3_certificate_anatomy.pdf"), bbox_inches="tight")
plt.close(fig)

print("GENERATED ALL 3 FIGURES:")
for fn in sorted(os.listdir(FIG_DIR)):
    p = os.path.join(FIG_DIR, fn)
    print(f"  {fn}: {os.path.getsize(p)//1024} KB")
