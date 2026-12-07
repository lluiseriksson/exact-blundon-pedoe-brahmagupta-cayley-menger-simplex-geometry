#!/usr/bin/env python3
"""High-precision 35-digit mpmath coordinate generator for Figure 1 of
Exact Blundon-Gerretsen-Pedoe, Brahmagupta-Bretschneider-Parameshvara,
and Cayley-Menger Metric Simplex Geometry.

Strictly separated from the zero-float symbolic proof verifier.
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def main() -> None:
    print("=== PANEL A: BLUNDON 5-LEVEL R-r-s ENVELOPE (t = R/r in [2, 6]) ===")
    ts = [mp.mpf(2) + mp.mpf(4) * k / 40 for k in range(41)]
    curves: dict[str, list[tuple[str, str]]] = {
        "Gerretsen_Lower": [],
        "Blundon_Lower": [],
        "Blundon_Upper": [],
        "Kooi_Upper": [],
        "Gerretsen_Upper": [],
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
        curves["Gerretsen_Lower"].append((tx, mp.nstr(g_lo, 6)))
        curves["Blundon_Lower"].append((tx, mp.nstr(b_lo, 6)))
        curves["Blundon_Upper"].append((tx, mp.nstr(b_up, 6)))
        curves["Kooi_Upper"].append((tx, mp.nstr(kooi, 6)))
        curves["Gerretsen_Upper"].append((tx, mp.nstr(g_up, 6)))
    for name, pts in curves.items():
        print(f"% {name}:")
        print(" ".join(f"({x},{y})" for x, y in pts))

    print("\n=== PANEL B: DISPHENOID (1, 1, tau) ISOPERIMETRIC RATIO on tau in [0.25, 1.38] ===")
    # Ratio R_iso(tau) = A_tot^3 / (216*sqrt(3)*V^2) = sqrt(A2^3 / (27 * (72*V^2)^2))
    # where A2 = tau^2*(4 - tau^2), 72*V^2 = tau^4*(2 - tau^2)
    # Exact formula: R_iso(tau) = (4 - tau^2)^(3/2) / (3*sqrt(3) * tau * (2 - tau^2)) >= 1
    taus = [mp.mpf("0.25") + mp.mpf("1.13") * k / 40 for k in range(41)]
    iso_pts = []
    vol_pts = []
    for tau in taus:
        t2 = tau**2
        A2 = t2 * (4 - t2)
        V72 = t2**2 * (2 - t2)
        ratio = mp.sqrt(A2**3 / (27 * V72**2))
        # Normalized volume V / V_reg = sqrt(72*V^2) = tau^2 * sqrt(2 - tau^2)
        v_norm = t2 * mp.sqrt(2 - t2)
        iso_pts.append((mp.nstr(tau, 5), mp.nstr(ratio, 6)))
        vol_pts.append((mp.nstr(tau, 5), mp.nstr(v_norm, 6)))
    print("% Disphenoid_Isoperimetric_Ratio:")
    print(" ".join(f"({x},{y})" for x, y in iso_pts))
    print("% Disphenoid_Norm_Volume:")
    print(" ".join(f"({x},{y})" for x, y in vol_pts))

    # Exact benchmark values at t = 4 and tau = 1, 1/2, sqrt(3/2)
    t4 = mp.mpf(4)
    print("\n=== BENCHMARKS ===")
    print("t=4: G_lo=", mp.nstr(16 * t4 - 5, 10),
          "B_lo=", mp.nstr(2 * t4**2 + 10 * t4 - 1 - 2 * (t4 - 2) * mp.sqrt(t4 * (t4 - 2)), 10),
          "B_up=", mp.nstr(2 * t4**2 + 10 * t4 - 1 + 2 * (t4 - 2) * mp.sqrt(t4 * (t4 - 2)), 10),
          "Kooi=", mp.nstr(t4 * (4 * t4 + 1) ** 2 / (2 * (2 * t4 - 1)), 10),
          "G_up=", mp.nstr(4 * t4**2 + 4 * t4 + 3, 10))
    # Max volume of disphenoid (1,1,tau): maximize tau^4*(2 - tau^2) => tau^2 = 4/3 => tau = 2/sqrt(3)
    tau_vmax = 2 / mp.sqrt(3)
    v_max_norm = (mp.mpf(4) / 3) * mp.sqrt(mp.mpf(2) / 3)
    print("Disphenoid max volume at tau=2/sqrt(3)=", mp.nstr(tau_vmax, 10), "V/V_reg=", mp.nstr(v_max_norm, 10))


if __name__ == "__main__":
    main()
