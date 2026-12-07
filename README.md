# Exact Blundon–Gerretsen–Pedoe, Brahmagupta–Bretschneider–Parameshvara, and Cayley–Menger Metric Simplex Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Scope:** Standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, `0 sorry`, core axioms only) + maximally hardened zero-float AST-audited SymPy & `pytest` (`ZERO_FLOAT_AST_CLEAN`, zero `/` or `/=` operators) + 35-digit `mpmath` visualization pipeline.

## Overview

This repository provides a unified, division-free algebraic-deficit architecture across five pillars of classical Euclidean triangle, cyclic quadrilateral, and metric simplex geometry, with every inequality certified via explicit exact sum-of-squares (SOS), Schur-polynomial, or cofactor-determinant identities over $\mathbb{Z}$ (whose polynomial identities and explicit SOS/positive-factor decompositions hold identically over $\mathbb{R}$):

1. **Five-Level $R$–$r$–$s$ Triangle Envelope (Theorems 1–7):**
   - Euler–Chapple (`R >= 2r`) Ravi SOS with exact equilateral biconditional (`euler_chapple_ravi_sos`).
   - Standalone division-free degree-3 Schur inequality (`schur_degree_three_nonneg`).
   - Gerretsen lower bound exact Schur identity (`gerretsen_lower_schur_identity`) and Gerretsen upper bound exact dual Schur-SOS identity (`gerretsen_upper_dual_schur_sos`).
   - Blundon fundamental cubic discriminant perfect-square factorization $s^3((x-y)(y-z)(z-x))^2 \ge 0$ with exact isosceles biconditional (`blundon_fundamental_discriminant_square`).
   - Exact cleared dominance gaps for the entire 5-level hierarchy: Blundon lower vs. Gerretsen lower via $(2r(R-2r))^2$, Kooi vs. Gerretsen upper via $3r^2(R-2r)$, and Blundon upper vs. Kooi via the degree-6 perfect square $(r(R-2r)(4R+r))^2$ (`blundon_lower_beats_gerretsen_lower`, `kooi_sandwich_between_blundon_and_gerretsen`).

2. **Neuberg–Pedoe Two-Triangle & All-$N$ Centroid Geometry (Theorems 8–12):**
   - Dual Heron factorizations in Ravi and dot-product variables (`heron_ravi_factorization`) and coordinate shoelace identity (`heron_coordinate_shoelace_identity`).
   - Exact 2-square coordinate SOS for the Neuberg–Pedoe two-triangle inequality with direct-similarity biconditional (`neuberg_pedoe_two_square_sos`), plus its equilateral slice yielding the quartic Weitzenböck SOS (`neuberg_pedoe_squared_side_nonneg`).
   - All-$N$ planar Leibniz–Apollonius centroid-moment identity (`all_N_median_apollonius_centroid_identity`).

3. **Brahmagupta–Bretschneider–Parameshvara–Ptolemy Quadrilateral Geometry (Theorems 13–17):**
   - Universal polynomial identity proving the Brahmagupta-over-Bretschneider area excess equals $4$ times the squared Ptolemy deficit (`brahmagupta_bretschneider_ptolemy_master_identity`).
   - Complex planar Ptolemy identity & cleared Lagrange deficit (`ptolemy_complex_identity_and_deficit`), rational stereographic unit-circle equality (`ptolemy_rational_circle_equality`), and cleared Parameshvara circumradius identity $4 K_{2,\mathrm{num}}^2 = 64 f_1 f_2 f_3$ (`parameshvara_cyclic_circumradius_identity`).
   - 4-variable cyclic quadrilateral isoperimetric 3-term SOS proving $16 K \le (a+b+c+d)^2$ (`cyclic_quadrilateral_isoperimetric_square_max`).

4. **Explicit $4\times 4$ and $5\times 5$ Cayley–Menger Determinants & Disphenoid Isoperimetry (Theorems 18–22):**
   - Explicit cofactor expansions for 2D Heron (`cayley_menger_2d_heron_determinant`), 3D Tartaglia–Euler disphenoid volume $\det(\mathrm{CM}_3^{\mathrm{disp}}) = 4uvw = 288 V^2$ (`cayley_menger_3d_disphenoid_volume`), and orthocentric tetrahedron volume (`orthocentric_tetrahedron_cayley_menger`).
   - Exact cubic AM–GM SOS deficit (`cubic_amgm_exact_sos_deficit`) and cleared disphenoid isoperimetric theorem $A_{\mathrm{tot}}^6 \ge 139{,}968 V^4$ with exact regular-tetrahedron biconditional (`disphenoid_isoperimetric_deficit`).

5. **Cayley–Menger–Gram Bridge, Negative Type, Circumradius Bound & Parametric Disphenoids (Theorems 23–26):**
   - Explicit determinant bridge $\det(\mathrm{CM}_n) = (-1)^{n+1} 2^n \det(G_n)$ for $n = 1, 2, 3$ (`cayley_menger_gram_bridge_1d_2d_3d`).
   - All-$N$ Schoenberg–Menger negative-type identity $\sum_{i,j} w_i w_j (x_i - x_j)^2 = -2(\sum_i w_i x_i)^2 \le 0$ (`all_N_euclidean_distance_matrix_negative_type`).
   - All-$N$ planar circumradius-to-edge-sum bound (`all_N_simplex_barycentric_circumradius_bound`).
   - Exact 1-parameter disphenoid family $(q, q, p)$ ($0 < p^2 < 2q^2$) proving the exact factorization $A_{\mathrm{tot}}^6 - 27(72V^2)^2 = 4p^6(p-q)^2(p+q)^2(16q^2 - 7p^2) \ge 0$ and unique regular isoperimetric minimum at $\tau = p/q = 1$, contrasting with the volume maximum at $\tau = 2/\sqrt{3}$ (`disphenoid_tau_family_regular_minimum`).

## Repository Structure

```text
.
├── lean/
│   ├── lean-toolchain                          # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                           # -DwarningAsError=true
│   ├── BlundonPedoeCayleyMengerGeometry.lean   # 26 standalone theorems (0 sorry, 0 Mathlib)
│   └── AuditAxioms.lean                        # 1:1 #print axioms for all 26 theorems
├── scripts/
│   ├── verify_zero_float.py                    # Zero-float AST-audited SymPy verifier
│   └── compute_fig1_coords.py                  # Strictly isolated 35-digit mpmath Figure 1 generator
├── tests/
│   └── test_simplex_geometry.py                # 6-test AST-audited exact pytest suite
├── paper/
│   ├── main.tex                                # Publication-grade A4 manuscript (0 warnings)
│   └── references.bib                          # Primary classical & modern references
├── .github/workflows/ci.yml                    # Automated Lean 4 + Axiom + SymPy + pytest CI
├── CITATION.cff
└── LICENSE
```

## Verification & Reproducibility

```bash
# 1. Lean 4.36.0 build + strict 26/26 core-axiom audit
cd lean
lake build
lake env lean AuditAxioms.lean

# 2. Maximally hardened zero-float SymPy & pytest verification
cd ..
python scripts/verify_zero_float.py
pytest -v tests/test_simplex_geometry.py

# 3. Isolated 35-digit mpmath Figure 1 coordinates
python scripts/compute_fig1_coords.py
```

## Licensing & Attribution

- **Manuscript (`paper/`):** CC-BY-4.0
- **Lean 4 formalization & Python verification code (`lean/`, `scripts/`, `tests/`):** MIT License
- **AI Assistance Disclosure:** Formal verification engineering, symbolic verification scripts, and manuscript typesetting were prepared with assistance from Google Antigravity, with every theorem machine-checked by the Lean 4.36.0 kernel and independently verified by exact rational/integer SymPy algebra.
