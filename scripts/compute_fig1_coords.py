#!/usr/bin/env python3
"""High-precision 35-digit mpmath coordinate generator for Figure 1 of
Exact Blundon-Gerretsen-Pedoe, Brahmagupta-Bretschneider-Parameshvara,
and Cayley-Menger Metric Simplex Geometry.

Emits the exact 1:1 pgfplots coordinate arrays pasted verbatim into paper/main.tex.
Strictly separated from the zero-float symbolic proof verifier.
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def disphenoid_iso_ratio(tau: mp.mpf) -> mp.mpf:
    t2 = tau**2
    A2 = t2 * (4 - t2)
    V72 = t2**2 * (2 - t2)
    return mp.sqrt(A2**3 / (27 * V72**2))


def disphenoid_norm_vol(tau: mp.mpf) -> mp.mpf:
    t2 = tau**2
    return t2 * mp.sqrt(2 - t2)


def main() -> None:
    print("=== PANEL A: BLUNDON 5-LEVEL R-r-s ENVELOPE (t = R/r in [2, 6], 21 exact points) ===")
    ts = [mp.mpf(2) + mp.mpf(4) * k / 20 for k in range(21)]
    curves: dict[str, list[tuple[str, str]]] = {
        "Gerretsen_Upper": [],
        "Kooi_Upper": [],
        "Blundon_Upper": [],
        "Blundon_Lower": [],
        "Gerretsen_Lower": [],
    }
    for t in ts:
        g_lo = 16 * t - 5
        center = 2 * t**2 + 10 * t - 1
        rad = 2 * (t - 2) * mp.sqrt(t * (t - 2))
        b_lo = center - rad
        b_up = center + rad
        kooi = t * (4 * t + 1) ** 2 / (2 * (2 * t - 1))
        g_up = 4 * t**2 + 4 * t + 3
        tx = mp.nstr(t, 5)
        curves["Gerretsen_Upper"].append((tx, mp.nstr(g_up, 6)))
        curves["Kooi_Upper"].append((tx, mp.nstr(kooi, 6)))
        curves["Blundon_Upper"].append((tx, mp.nstr(b_up, 6)))
        curves["Blundon_Lower"].append((tx, mp.nstr(b_lo, 6)))
        curves["Gerretsen_Lower"].append((tx, mp.nstr(g_lo, 6)))
    for name, pts in curves.items():
        print(f"% {name}:")
        print(" ".join(f"({x},{y})" for x, y in pts))

    print("\n=== PANEL B: DISPHENOID (1, 1, tau) ISOPERIMETRIC RATIO & VOLUME ===")
    tau_vmax = 2 / mp.sqrt(3)
    tau_y34 = mp.findroot(lambda t: disphenoid_iso_ratio(t) - mp.mpf("3.4"), mp.mpf("1.368"))
    base_taus = [mp.mpf("0.25") + mp.mpf("1.13") * k / 40 for k in range(41)]
    # Exact landmarks included cleanly on the sorted grid (no manual splicing!)
    taus_vol = sorted(set(base_taus + [mp.mpf(1), tau_vmax]))
    taus_iso = sorted(set([t for t in base_taus if t < tau_y34] + [mp.mpf(1), tau_vmax, tau_y34]))
    iso_pts = [(mp.nstr(t, 6), mp.nstr(disphenoid_iso_ratio(t), 6)) for t in taus_iso]
    vol_pts = [(mp.nstr(t, 6), mp.nstr(disphenoid_norm_vol(t), 6)) for t in taus_vol]
    print("% Disphenoid_Isoperimetric_Ratio:")
    print(" ".join(f"({x},{y})" for x, y in iso_pts))
    print("% Disphenoid_Norm_Volume:")
    print(" ".join(f"({x},{y})" for x, y in vol_pts))

    # Exact benchmark values at t = 4 and disphenoid landmarks tau = 1, 2/sqrt(3), tau*(I=3.4)
    t4 = mp.mpf(4)
    print("\n=== BENCHMARKS ===")
    print("t=4: G_lo=", mp.nstr(16 * t4 - 5, 10),
          "B_lo=", mp.nstr(2 * t4**2 + 10 * t4 - 1 - 2 * (t4 - 2) * mp.sqrt(t4 * (t4 - 2)), 10),
          "B_up=", mp.nstr(2 * t4**2 + 10 * t4 - 1 + 2 * (t4 - 2) * mp.sqrt(t4 * (t4 - 2)), 10),
          "Kooi=", mp.nstr(t4 * (4 * t4 + 1) ** 2 / (2 * (2 * t4 - 1)), 10),
          "G_up=", mp.nstr(4 * t4**2 + 4 * t4 + 3, 10))
    v_max_norm = (mp.mpf(4) / 3) * mp.sqrt(mp.mpf(2) / 3)
    print("Disphenoid max volume at tau=2/sqrt(3)=", mp.nstr(tau_vmax, 10), "V/V_reg=", mp.nstr(v_max_norm, 10))
    print("Exact I(tau*)=3.4 intercept tau*=", mp.nstr(tau_y34, 10))


if __name__ == "__main__":
    main()
