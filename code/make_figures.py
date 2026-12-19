#!/usr/bin/env python3
"""Generate all 5 publication vector PDF figures for the paper and companion intro."""
from pathlib import Path
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.8,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "cm",
})

NAVY = "#1B365D"
TEAL = "#0E7C7B"
CRIMSON = "#B83A4B"
AMBER = "#D97706"
SLATE = "#64748B"
PURPLE = "#6D28D9"
LIGHT_CORAL = "#FCA5A5"
LIGHT_TEAL = "#99F6E4"


def p2_plus(x):
    t = 2.0 * np.pi * x
    return (1.0 - np.cos(t)) * (9.0 / 25.0 + (1.0 / 8.0) * np.cos(t) - (3.0 / 25.0) * np.sin(t))


def p2_vaaler(x):
    t = 2.0 * np.pi * x
    b1 = 1.0 / (3.0 * np.pi) + 2.0 / (9.0 * np.sqrt(3.0))
    b2 = 1.0 / (3.0 * np.pi) - 1.0 / (9.0 * np.sqrt(3.0))
    return (2.0 / 9.0) * (1.0 - np.cos(t)) + (1.0 / 9.0) * (1.0 - np.cos(2.0 * t)) - b1 * np.sin(t) - b2 * np.sin(2.0 * t)


def make_fig1_positive_minorant():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    x = np.linspace(0.0, 0.9995, 1600)
    y_saw = x
    y_p2 = p2_vaaler(x)
    y_p2p = p2_plus(x)

    ax1.axhline(0.0, color="#334155", lw=0.85, ls="-", zorder=3)
    ax1.fill_between(x, 0.0, y_p2, where=(y_p2 < 0.0), color=LIGHT_CORAL, alpha=0.28, zorder=1,
                     label=r"Negative trough ($> -1/14$)")
    ax1.fill_between(x, 0.0, y_p2p, color=LIGHT_TEAL, alpha=0.24, zorder=1)
    ax1.plot(x, y_saw, color=NAVY, lw=1.7, zorder=4, label=r"Sawtooth $\{x\}$")
    ax1.plot(x, y_p2, color=CRIMSON, lw=1.4, ls="--", zorder=4, label=r"Vaaler $P_2(x)$ (mean $1/3$)")
    ax1.plot(x, y_p2p, color=TEAL, lw=2.0, zorder=5, label=r"Positive $P_2^+(x)$ (mean $119/400$)")
    ax1.axhline(119.0 / 400.0, color=TEAL, lw=0.9, ls=":")
    ax1.text(0.03, 119.0 / 400.0 + 0.025, r"$\bar{P}_2^+ = 119/400 = 0.2975$",
             color=TEAL, fontsize=8.0)
    idx_min_p2 = int(np.argmin(y_p2))
    ax1.annotate(r"$\min P_2 \approx -0.0707$", xy=(x[idx_min_p2], y_p2[idx_min_p2]), xytext=(0.24, -0.135),
                 fontsize=8.0, color=CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9))
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.18, 1.05)
    ax1.set_xlabel(r"$x = -\theta/(2\pi)$")
    ax1.set_ylabel("Value")
    ax1.set_title(r"(a) Positive minorant $P_2^+$ vs. Vaaler $P_2$ and $\{x\}$")
    ax1.grid(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    t = np.linspace(0.0, 2.0 * np.pi, 1600)
    g = t / (2.0 * np.pi) - p2_plus(t / (2.0 * np.pi))
    ax2.axhline(0.0, color="#334155", lw=0.85, zorder=3)
    ax2.fill_between(t, 0.0, g, color="#BFDBFE", alpha=0.24, zorder=1)
    ax2.plot(t, g, color=NAVY, lw=1.9, zorder=4, label=r"$g(t) = t/(2\pi) - P_2^+(t/(2\pi))$")

    # Locate the two positive interior local minima c_2 and c_4
    mask_c2 = (t > 1.1) & (t < 1.5)
    idx_c2 = np.where(mask_c2)[0][np.argmin(g[mask_c2])]
    mask_c4 = (t > 3.5) & (t < 3.8)
    idx_c4 = np.where(mask_c4)[0][np.argmin(g[mask_c4])]

    ax2.scatter([t[idx_c2], t[idx_c4]], [g[idx_c2], g[idx_c4]], color=CRIMSON, s=34, zorder=5)
    ax2.annotate(r"$c_2 \in (\frac{2\pi}{5}, \frac{5\pi}{12})$" + "\n" + r"$g(c_2) \geq 0.003197$",
                 xy=(t[idx_c2], g[idx_c2]), xytext=(1.35, 0.30),
                 fontsize=8.0, color=CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9))
    ax2.annotate(r"$c_4 \in (\frac{7\pi}{6}-\frac{1}{40}, \frac{7\pi}{6})$" + "\n" + r"$g(c_4) \geq 0.001494$",
                 xy=(t[idx_c4], g[idx_c4]), xytext=(2.45, 0.56),
                 fontsize=8.0, color=CRIMSON,
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9))

    ax2.set_xlim(0.0, 2.0 * np.pi)
    ax2.set_ylim(-0.04, 1.05)
    ax2.set_xticks([0, np.pi / 2, np.pi, 3 * np.pi / 2, 2 * np.pi])
    ax2.set_xticklabels([r"$0$", r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax2.set_xlabel(r"$t = 2\pi x$")
    ax2.set_ylabel(r"Gap $g(t)$")
    ax2.set_title(r"(b) Certified strictly positive gap $g(t) > 0$ on $(0, 2\pi)$")
    ax2.grid(True)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig1_positive_minorant.pdf")
    plt.close(fig)


# --- Exact 2D peanut ray tracer for authentic geometry plots ---
def peanut_r(th, eps=0.55):
    return 1.0 + eps * np.cos(2.0 * th)


def peanut_F(x, y, eps=0.55):
    rad = math.hypot(x, y)
    if rad < 1e-12:
        return -1.0
    cx = x / rad
    c2 = 2.0 * cx * cx - 1.0
    return rad - (1.0 + eps * c2)


def peanut_normal(x, y, eps=0.55):
    t = math.atan2(y, x)
    rv = 1.0 + eps * math.cos(2.0 * t)
    drv = -2.0 * eps * math.sin(2.0 * t)
    ct, st = math.cos(t), math.sin(t)
    tx = drv * ct - rv * st
    ty = drv * st + rv * ct
    nrm = math.hypot(tx, ty)
    return (ty / nrm, -tx / nrm)


def trace_peanut_polyline(w, eta, eps=0.55, R=2.15):
    n_perp = (-w[1], w[0])
    p = (n_perp[0] * eta - w[0] * R, n_perp[1] * eta - w[1] * R)
    v = w
    pts = [p]
    bounces = 0
    for _ in range(12):
        # March from s_min = 1e-5 to 2.6 * R
        s_hit = None
        steps = 1200
        s_min, s_max = 1e-5, 2.6 * R
        ds = (s_max - s_min) / steps
        sp = s_min
        fp = peanut_F(p[0] + v[0] * sp, p[1] + v[1] * sp, eps)
        for i in range(1, steps + 1):
            sc = s_min + i * ds
            fc = peanut_F(p[0] + v[0] * sc, p[1] + v[1] * sc, eps)
            if fp > 0.0 and fc <= 0.0:
                a, b = sp, sc
                for _it in range(45):
                    m = 0.5 * (a + b)
                    if peanut_F(p[0] + v[0] * m, p[1] + v[1] * m, eps) > 0.0:
                        a = m
                    else:
                        b = m
                s_hit = 0.5 * (a + b)
                break
            sp, fp = sc, fc
        if s_hit is None:
            pts.append((p[0] + v[0] * 1.45, p[1] + v[1] * 1.45))
            break
        p = (p[0] + v[0] * s_hit, p[1] + v[1] * s_hit)
        pts.append(p)
        nu = peanut_normal(p[0], p[1], eps)
        vn = v[0] * nu[0] + v[1] * nu[1]
        v = (v[0] - 2.0 * vn * nu[0], v[1] - 2.0 * vn * nu[1])
        nrm = math.hypot(v[0], v[1])
        v = (v[0] / nrm, v[1] / nrm)
        bounces += 1
    return np.array(pts), bounces


def draw_peanut_rays(ax, title_text, show_labels=True):
    eps = 0.55
    th = np.linspace(0.0, 2.0 * np.pi, 600)
    r = peanut_r(th, eps)
    ax.fill(r * np.cos(th), r * np.sin(th), color="#E2E8F0", edgecolor=NAVY, lw=1.6, zorder=2)

    # 1. Clean 1-bounce ray in I_1 \cap kappa^{-1}(I_1) hitting the right convex lobe cleanly
    ang1 = math.radians(-145.0)
    w1 = (math.cos(ang1), math.sin(ang1))
    pts1, b1 = trace_peanut_polyline(w1, 0.42, eps=eps, R=2.05)
    assert b1 == 1
    ax.plot(pts1[:, 0], pts1[:, 1], color=TEAL, lw=2.0, zorder=4,
            label=r"1-bounce beam in $\mathcal{G}_2$ (kept)")
    ax.scatter([pts1[1, 0]], [pts1[1, 1]], color=TEAL, s=26, zorder=5)

    # 2. Multi-bounce pocket ray in the concave waist (dropped with zero error)
    ang2 = math.radians(-115.0)
    w2 = (math.cos(ang2), math.sin(ang2))
    pts2, b2 = trace_peanut_polyline(w2, -0.05, eps=eps, R=2.05)
    assert b2 >= 2
    ax.plot(pts2[:, 0], pts2[:, 1], color=AMBER, lw=1.7, ls="-", zorder=4,
            label=f"Multi-bounce pocket ({b2} hits; dropped)")
    ax.scatter(pts2[1:-1, 0], pts2[1:-1, 1], color=AMBER, s=22, zorder=5)

    # 3. Glancing ray tangent to the bottom lobe (dropped with zero error)
    ymin = np.min(r * np.sin(th))
    ax.plot([-1.95, 1.95], [ymin, ymin], color=SLATE, lw=1.4, ls="--", zorder=3,
            label=r"Glancing ray $\Sigma_{\mathrm{glanc}}$ (dropped)")

    if show_labels:
        ax.text(0.0, 0.0, r"$\Omega$", ha="center", va="center", fontsize=11.0,
                fontweight="bold", color=NAVY, zorder=6)
        ax.text(-1.55, -1.25, r"$\Omega^c$", ha="center", va="center", fontsize=10.5,
                color=SLATE)

    ax.set_xlim(-2.05, 2.05)
    ax.set_ylim(-1.60, 1.60)
    ax.set_aspect("equal")
    ax.set_xticks([])
    ax.set_yticks([])
    ax.set_title(title_text)
    ax.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.5)


def make_fig2_nonconvex_ray_geometry():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), gridspec_kw={"width_ratios": [1.05, 1.15]})

    draw_peanut_rays(ax1, r"(a) 2D peanut ($\varepsilon = 0.55$): kept vs. dropped rays")

    # Verified data from results/verify_rays_and_conjugacy.txt
    labels = [
        "2D disk",
        r"2D peanut $\varepsilon=0.25$",
        r"2D peanut $\varepsilon=0.45$",
        r"2D peanut $\varepsilon=0.65$",
        r"2D kidney $(0.35, 0.15)$",
        r"2D 4-star $\varepsilon=0.25$",
        r"2D 5-star $\varepsilon=0.25$",
        r"3D peanut $\varepsilon=0.35$",
        r"3D peanut $\varepsilon=0.50$",
        r"3D peanut $\varepsilon=0.65$",
    ]
    rho1_vals = [1.00000, 0.99967, 0.96391, 0.88380, 0.94820, 0.86104, 0.71721, 0.9977, 0.9939, 0.9825]
    xerrs = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0025, 0.0028, 0.0030]
    colors = [TEAL if v > 100.0 / 119.0 else CRIMSON for v in rho1_vals]

    y_pos = np.arange(len(labels))[::-1]
    ax2.barh(y_pos, rho1_vals, height=0.62, color=colors, alpha=0.85, edgecolor="#1E293B", lw=0.6)
    for yp, val, err in zip(y_pos, rho1_vals, xerrs):
        if err > 0:
            ax2.errorbar(val, yp, xerr=err, fmt="none", ecolor="#0F172A", elinewidth=1.0, capsize=2.5)
        ax2.text(min(val + err + 0.006, 1.006), yp, f"{val:.3f}", va="center", ha="left", fontsize=7.6)

    ax2.axvline(100.0 / 119.0, color=NAVY, lw=1.4, ls="--",
                label=r"Thm 1(a) $P_2^+$ threshold $100/119 \approx 0.840$")
    ax2.axvline(27.0 / 34.0, color=AMBER, lw=1.4, ls=":",
                label=r"Thm 1(b) $P_2$ threshold $27/34 \approx 0.794$")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.0)
    ax2.set_xlim(0.65, 1.07)
    ax2.set_ylim(-2.15, len(labels) - 0.35)
    ax2.set_xlabel(r"Two-step single-bounce shadow ratio $\rho_1(\Omega)$")
    ax2.set_title(r"(b) Certified shadow ratios $\rho_1(\Omega)$ vs. thresholds")
    ax2.grid(True, axis="x")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.96, fontsize=7.5)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig2_nonconvex_ray_geometry.pdf")
    plt.close(fig)


def make_fig3_bem_convergence():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    # Verified data from results/verify_bem_nonconvex.txt
    ks = np.array([20.3, 40.3, 60.3, 80.3, 100.3])
    shapes = [
        ("Peanut $\\varepsilon=0.30$",
         np.array([1.2498, 1.2154, 1.2081, 1.2103, 1.2025]),
         np.array([0.4203, 0.2637, 0.2005, 0.1650, 0.1419]),
         1.19 * 0.997, NAVY, "o", 0.680),
        ("Peanut $\\varepsilon=0.45$",
         np.array([1.2025, 1.1935, 1.1906, 1.1885, 1.1869]),
         np.array([0.3800, 0.2374, 0.1803, 0.1484, 0.1275]),
         1.19 * 0.96391, TEAL, "s", 0.683),
        ("4-lobe star $0.25$",
         np.array([1.1536, 1.1533, 1.1476, 1.1456, 1.1380]),
         np.array([0.3221, 0.1968, 0.1478, 0.1207, 0.1032]),
         1.19 * 0.86104, AMBER, "^", 0.713),
        ("5-lobe star $0.25$",
         np.array([1.1250, 1.0686, 1.0822, 1.0808, 1.0684]),
         np.array([0.2814, 0.1696, 0.1264, 0.1027, 0.0876]),
         1.19 * 0.71721, CRIMSON, "D", 0.731),
    ]

    ax1.axhline(1.0, color="#0F172A", lw=1.3, ls="--", zorder=3,
                label=r"Pólya break-even $\mathrm{Tr}(Q_2^+)/B_2 = 1$")
    lb_offsets = {
        "Peanut $\\varepsilon=0.30$": (101.6, 0.004, "1.186"),
        "Peanut $\\varepsilon=0.45$": (101.6, -0.008, "1.147"),
        "4-lobe star $0.25$": (101.6, 0.004, "1.025"),
    }
    for lbl, trq, _im1, lb, col, mk, _alpha in shapes:
        ax1.plot(ks, trq, color=col, marker=mk, ms=5.0, lw=1.6, zorder=4, label=lbl)
        if lb > 1.0:
            ax1.axhline(lb, color=col, lw=0.85, ls=":", zorder=2)
            lx, dy, ltxt = lb_offsets[lbl]
            ax1.text(lx, lb + dy, ltxt, color=col, fontsize=7.0, va="center", ha="left")
    ax1.plot([], [], color=SLATE, lw=0.95, ls=":", label=r"Thm 1(a) bound $1.19\,\rho_1$ (by color)")
    ax1.annotate(r"Strict asymptotic deficit above $1.0$",
                 xy=(46.0, 1.001), xytext=(22.0, 0.978), fontsize=7.5, color="#0F172A",
                 arrowprops=dict(arrowstyle="->", color="#0F172A", lw=0.85),
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.85))
    ax1.set_xlim(15.0, 111.5)
    ax1.set_ylim(0.965, 1.36)
    ax1.set_xlabel(r"Wavenumber $k$")
    ax1.set_ylabel(r"Normalized trace $\mathrm{Tr}(Q_2^+(k)) / B_2$")
    ax1.set_title(r"(a) 2D Nyström BEM: $\mathrm{Tr}(Q_2^+(k))/B_2 > 1$ up to $k = 100.3$")
    ax1.grid(True)
    ax1.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.95, fontsize=6.9, columnspacing=0.8)

    for lbl, _trq, im1, _lb, col, mk, alpha in shapes:
        ax2.loglog(ks, im1, color=col, marker=mk, ms=5.0, lw=1.6,
                   label=f"{lbl} ($\\propto k^{{-{alpha:.2f}}}$)")
    k_ref = np.array([20.3, 100.3])
    ax2.loglog(k_ref, 3.4 * k_ref ** (-2.0 / 3.0), color=SLATE, lw=1.1, ls="--",
               label=r"Reference slope $k^{-2/3}$")
    ax2.set_xlabel(r"Wavenumber $k$ (log scale)")
    ax2.set_ylabel(r"$|\mathrm{Im}\,\mathrm{Tr}(S(k) - I)| / B_2$ (log scale)")
    ax2.set_title(r"(b) Decay of $|\mathrm{Im}\,\mathrm{Tr}(S(k)-I)|/B_2$ over $k \in [20.3, 100.3]$")
    ax2.grid(True, which="both")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.5)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig3_bem_convergence.pdf")
    plt.close(fig)


def make_intro_fig1_light_filter():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), gridspec_kw={"width_ratios": [1.05, 1.1]})

    draw_peanut_rays(ax1, "(a) Exterior rays around a non-convex peanut drum")

    names = [
        "Convex drum\n(flat faces OK)",
        "Peanut\n(mild dent)",
        "Peanut\n(deep dent)",
        "4-lobe star",
        "3D peanut\n(deep dent)",
        "5-lobe star\n(too deep)",
    ]
    vals = [1.000, 0.964, 0.884, 0.861, 0.983, 0.717]
    cols = [TEAL if v > 0.8403 else CRIMSON for v in vals]
    y = np.arange(len(names))[::-1]
    ax2.barh(y, vals, height=0.58, color=cols, alpha=0.86, edgecolor="#1E293B", lw=0.6)
    for yp, v in zip(y, vals):
        ax2.text(v + 0.008, yp, f"{v:.3f}", va="center", ha="left", fontsize=8.0)
    ax2.axvline(100.0 / 119.0, color=NAVY, lw=1.5, ls="--",
                label=r"Positive-filter threshold $100/119 \approx 0.840$")
    ax2.axvline(27.0 / 34.0, color=AMBER, lw=1.4, ls=":",
                label=r"Floor-controlled threshold $27/34 \approx 0.794$")
    ax2.set_yticks(y)
    ax2.set_yticklabels(names, fontsize=8.2)
    ax2.set_xlim(0.60, 1.08)
    ax2.set_ylim(-1.65, len(names) - 0.35)
    ax2.set_xlabel(r"Clean single-bounce shadow fraction $\rho_1(\Omega)$")
    ax2.set_title("(b) Shapes clearing the single-bounce threshold")
    ax2.grid(True, axis="x")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.96, fontsize=7.5)

    fig.tight_layout(pad=1.2)
    fig.savefig(INTRO_FIG_DIR / "fig1_nonconvex_light_filter.pdf")
    plt.close(fig)


def make_intro_fig2_positive_floor():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), gridspec_kw={"width_ratios": [1.35, 0.85]})

    x = np.linspace(0.0, 0.9995, 1600)
    y_saw = x
    y_p2 = p2_vaaler(x)
    y_p2p = p2_plus(x)

    ax1.axhline(0.0, color="#334155", lw=0.85, zorder=3)
    ax1.fill_between(x, 0.0, y_p2, where=(y_p2 < 0.0), color=LIGHT_CORAL, alpha=0.28, zorder=1)
    ax1.fill_between(x, 0.0, y_p2p, color=LIGHT_TEAL, alpha=0.24, zorder=1)
    ax1.plot(x, y_saw, color=NAVY, lw=1.7, zorder=4, label=r"Sawtooth $\{x\}$")
    ax1.plot(x, y_p2, color=CRIMSON, lw=1.4, ls="--", zorder=4, label=r"Standard Vaaler $P_2(x)$ (dips below $0$)")
    ax1.plot(x, y_p2p, color=TEAL, lw=2.1, zorder=5, label=r"Our positive floor $P_2^+(x) \geq 0$ everywhere")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.14, 1.04)
    ax1.set_xlabel("Fractional scattering phase $x$")
    ax1.set_ylabel("Filter weight")
    ax1.set_title(r"(a) Trading a little height for $P_2^+(x) \geq 0$")
    ax1.grid(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=8.0)

    bars = [r"Degree 1" + "\n" + r"$P_1$", r"Positive" + "\n" + r"$P_2^+$", r"Vaaler" + "\n" + r"$P_2$", r"Vaaler" + "\n" + r"$P_3$"]
    vals = [1.0, 119.0 / 100.0, 4.0 / 3.0, 3.0 / 2.0]
    bcols = [SLATE, TEAL, CRIMSON, NAVY]
    ax2.bar(bars, vals, width=0.55, color=bcols, alpha=0.88, edgecolor="#1E293B", lw=0.7)
    ax2.axhline(1.0, color="#0F172A", lw=1.3, ls="--", label="Break-even = 1.0")
    for idx, v in enumerate(vals):
        ax2.text(idx, v + 0.035, f"{v:.3f}", ha="center", va="bottom", fontsize=8.3, fontweight="bold")
    ax2.set_ylim(0.0, 1.72)
    ax2.set_ylabel(r"Boundary subtraction $4\bar{P}$")
    ax2.set_title(r"(b) Clearing the $+1$ exterior term")
    ax2.grid(True, axis="y")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=8.0)

    fig.tight_layout(pad=1.2)
    fig.savefig(INTRO_FIG_DIR / "fig2_positive_sawtooth_floor.pdf")
    plt.close(fig)


def main():
    make_fig1_positive_minorant()
    make_fig2_nonconvex_ray_geometry()
    make_fig3_bem_convergence()
    make_intro_fig1_light_filter()
    make_intro_fig2_positive_floor()
    print("Generated all 5 vector PDF figures successfully.")


if __name__ == "__main__":
    main()
