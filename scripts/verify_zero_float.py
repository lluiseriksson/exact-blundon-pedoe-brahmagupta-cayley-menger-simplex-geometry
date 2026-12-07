#!/usr/bin/env python3
"""Zero-float symbolic verifier for Exact Blundon-Gerretsen-Pedoe,
Brahmagupta-Bretschneider-Parameshvara, and Cayley-Menger Metric Simplex Geometry.

Every computation uses exact SymPy Integers, Rationals, Polynomials, and Matrices:
zero float/complex literals, zero true-division '/' operators, and zero numerical solvers,
enforced by a maximally hardened AST self-audit.
"""
from __future__ import annotations

import ast
import pathlib
from typing import Any

import sympy as sp

FORBIDDEN_FLOAT_CALLS = frozenset({
    "float", "Float", "evalf", "n", "N", "nroots", "nsolve", "complex", "round", "Decimal", "sympify", "S",
})
FORBIDDEN_FLOAT_MODULES = frozenset({"math", "cmath", "numpy", "mpmath", "decimal", "scipy", "statistics"})


def _is_neg_int_const(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and node.value < 0:
        return True
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
        and node.operand.value > 0
    ):
        return True
    return False


def audit_zero_float_ast(script_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Maximally hardened AST audit: zero float/complex literals, zero '/' or '/=' operators,
    zero negative integer powers, zero forbidden float modules or numerical solver calls."""
    path = pathlib.Path(__file__) if script_path is None else script_path
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: non-exact literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                    violations.append(f"line {node.lineno}: forbidden float module import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                violations.append(f"line {node.lineno}: forbidden float module import {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden true-division '/' operator")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden augmented true-division '/=' operator")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if _is_neg_int_const(node.right):
                violations.append(f"line {node.lineno}: negative exponent on int base")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{fn.attr}()")
            elif isinstance(fn, ast.Name) and fn.id == "pow" and len(node.args) >= 2 and _is_neg_int_const(node.args[1]):
                violations.append(f"line {node.lineno}: pow() with negative exponent")
    assert not violations, f"Zero-float AST audit failed: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": path.name, "violations": 0}


def schur3(u: Any, v: Any, w: Any) -> Any:
    return u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v)


def verify_section2_blundon_gerretsen_kooi() -> dict[str, Any]:
    """Section 2: Exact Euler-Chapple, Gerretsen lower/upper dual Schur, Blundon square, and Kooi sandwich."""
    x, y, z = sp.symbols("x y z", positive=True)
    a, b, c = y + z, z + x, x + y
    s = x + y + z

    # 1. Euler-Chapple SOS
    assert sp.expand(a * b * c - 8 * x * y * z - (x * (y - z) ** 2 + y * (z - x) ** 2 + z * (x - y) ** 2)) == 0

    # 2. Schur degree-3 ordered decomposition & Gerretsen lower = exact Schur degree-3 in (x, y, z)
    u_s, v_s, w_s = sp.symbols("u_s v_s w_s", real=True)
    assert sp.expand(schur3(u_s, v_s, w_s) - ((u_s - v_s) ** 2 * (u_s + v_s - w_s) + w_s * (u_s - w_s) * (v_s - w_s))) == 0
    assert sp.expand(s**3 - (4 * a * b * c - 5 * x * y * z) - schur3(x, y, z)) == 0

    # 3. Gerretsen upper = sum x^4 (y - z)^2 + 2 * Schur3(xy, yz, zx)
    ger_up = a**2 * b**2 * c**2 + 4 * a * b * c * x * y * z + 12 * x**2 * y**2 * z**2 - 4 * s**3 * x * y * z
    ger_up_rhs = x**4 * (y - z) ** 2 + y**4 * (z - x) ** 2 + z**4 * (x - y) ** 2 + 2 * schur3(x * y, y * z, z * x)
    assert sp.expand(ger_up - ger_up_rhs) == 0

    # 4. Blundon fundamental discriminant cleared by 4*s^2*x*y*z
    blundon_cleared = (
        -4 * s**6 * x * y * z
        + (a * b * c) ** 2 * s**3
        + 20 * a * b * c * s**3 * x * y * z
        - 8 * s**3 * x**2 * y**2 * z**2
        - 4 * (a * b * c + x * y * z) ** 3
    )
    blundon_sq = s**3 * ((x - y) * (y - z) * (z - x)) ** 2
    assert sp.expand(blundon_cleared - blundon_sq) == 0

    # 5. Five-level R-r-s hierarchy exact cleared gaps
    R, r = sp.symbols("R r", positive=True)
    # Blundon lower vs Gerretsen lower: (2*(R - 2*r)*(R - r))^2 - 4*R*(R - 2*r)^3 = (2*r*(R - 2*r))^2
    assert sp.expand((2 * (R - 2 * r) * (R - r)) ** 2 - 4 * R * (R - 2 * r) ** 3 - (2 * r * (R - 2 * r)) ** 2) == 0
    # Kooi beats Gerretsen upper: 2*(2*R - r)*(4*R^2 + 4*R*r + 3*r^2) - R*(4*R + r)^2 = 3*r^2*(R - 2*r)
    assert sp.expand(2 * (2 * R - r) * (4 * R**2 + 4 * R * r + 3 * r**2) - R * (4 * R + r) ** 2 - 3 * r**2 * (R - 2 * r)) == 0
    # Blundon upper beats Kooi: unsquared sign certificate + exact degree-6 perfect square (r*(R - 2*r)*(4*R + r))^2
    kooi_center = R * (4 * R + r) ** 2 - 2 * (2 * R - r) * (2 * R**2 + 10 * R * r - r**2)
    assert sp.expand(kooi_center - (R - 2 * r) * (8 * (R - 2 * r) ** 2 + 20 * r * (R - 2 * r) + 9 * r**2)) == 0
    assert sp.expand(kooi_center**2 - 16 * (2 * R - r) ** 2 * R * (R - 2 * r) ** 3 - (r * (R - 2 * r) * (4 * R + r)) ** 2) == 0

    # Concrete scalene witness (a, b, c) = (13, 14, 15) -> Ravi (x, y, z) = (8, 7, 6)
    # s = 21, Delta = 84, r = 4, R = 65/8, t = R/r = 65/32
    s_w, r_w, R_w = sp.Integer(21), sp.Integer(4), sp.Rational(65, 8)
    g_lo = 16 * R_w * r_w - 5 * r_w**2
    g_up = 4 * R_w**2 + 4 * R_w * r_w + 3 * r_w**2
    # Kooi numerator R*(4R+r)^2 = (65/8)*(73/2)^2 = 346385/32; denominator 2*(2R-r) = 49/2 => exact integer ratio 346385 / (16 * 49) = 346385 / 784
    kooi_num_int = 65 * 73**2
    kooi_den_int = 16 * 49
    kooi_w = sp.Rational(kooi_num_int, kooi_den_int)
    assert sp.expand(kooi_w * 2 * (2 * R_w - r_w) - R_w * (4 * R_w + r_w) ** 2) == 0
    assert g_lo == sp.Integer(440)
    assert s_w**2 == sp.Integer(441)
    assert g_lo < s_w**2 < kooi_w < g_up

    return {
        "euler_chapple_sos_exact": True,
        "gerretsen_dual_schur_exact": True,
        "blundon_discriminant_square_exact": True,
        "five_level_hierarchy_exact": True,
        "witness_13_14_15_s2": int(s_w**2),
    }


def verify_section3_neuberg_pedoe_and_centroid() -> dict[str, Any]:
    """Section 3: Heron-Ravi, coordinate 2-square Neuberg-Pedoe SOS, equilateral slice, all-N centroid."""
    x, y, z = sp.symbols("x y z", positive=True)
    a, b, c = y + z, z + x, x + y
    heron = 2 * a**2 * b**2 + 2 * b**2 * c**2 + 2 * c**2 * a**2 - a**4 - b**4 - c**4
    assert sp.expand(heron - 16 * (x + y + z) * x * y * z) == 0

    # Dual u,v,w Heron form
    a1, b1, c1, L = sp.symbols("a1 b1 c1 L", positive=True)
    u1, v1, w1 = b1**2 + c1**2 - a1**2, c1**2 + a1**2 - b1**2, a1**2 + b1**2 - c1**2
    heron_1 = 2 * a1**2 * b1**2 + 2 * b1**2 * c1**2 + 2 * c1**2 * a1**2 - a1**4 - b1**4 - c1**4
    assert sp.expand(heron_1 - (u1 * v1 + v1 * w1 + w1 * u1)) == 0

    # Coordinate 2-square Neuberg-Pedoe SOS
    c1s, p1, q1, c2s, p2, q2 = sp.symbols("c1s p1 q1 c2s p2 q2", real=True)
    a1sq, b1sq = (p1 - c1s) ** 2 + q1**2, p1**2 + q1**2
    a2sq, b2sq = (p2 - c2s) ** 2 + q2**2, p2**2 + q2**2
    assert sp.expand(2 * a1sq * b1sq + 2 * b1sq * c1s**2 + 2 * c1s**2 * a1sq - a1sq**2 - b1sq**2 - c1s**4 - 4 * c1s**2 * q1**2) == 0
    H_pedoe = (
        a1sq * (-a2sq + b2sq + c2s**2)
        + b1sq * (a2sq - b2sq + c2s**2)
        + c1s**2 * (a2sq + b2sq - c2s**2)
    )
    assert sp.expand(H_pedoe - 4 * c1s * q1 * c2s * q2 - (2 * (c1s * p2 - c2s * p1) ** 2 + 2 * (c1s * q2 - c2s * q1) ** 2)) == 0

    # Equilateral Pedoe slice = exact quartic Weitzenbock SOS
    H_eq = L**2 * (a1**2 + b1**2 + c1**2)
    D_eq = 3 * L**4
    assert sp.expand(H_eq**2 - heron_1 * D_eq - 2 * L**4 * ((a1**2 - b1**2) ** 2 + (b1**2 - c1**2) ** 2 + (c1**2 - a1**2) ** 2)) == 0

    # All-N planar centroid-moment (Leibniz-Apollonius) identity for N = 2..6
    P, Q = sp.symbols("P Q", real=True)
    for N in range(2, 7):
        xs = sp.symbols(f"px1:{N + 1}", real=True)
        ys = sp.symbols(f"py1:{N + 1}", real=True)
        Sx, Sy = sum(xs), sum(ys)
        lhs = N * sum((xs[i] - P) ** 2 + (ys[i] - Q) ** 2 for i in range(N))
        rhs = (N * P - Sx) ** 2 + (N * Q - Sy) ** 2 + sum(
            (xs[i] - xs[j]) ** 2 + (ys[i] - ys[j]) ** 2 for i in range(N) for j in range(i + 1, N)
        )
        assert sp.expand(lhs - rhs) == 0

    return {
        "heron_ravi_and_coord_exact": True,
        "neuberg_pedoe_2sq_sos_exact": True,
        "equilateral_pedoe_quartic_sos_exact": True,
        "centroid_moment_N_range": [2, 3, 4, 5, 6],
    }


def verify_section4_brahmagupta_bretschneider_parameshvara() -> dict[str, Any]:
    """Section 4: Brahmagupta-Bretschneider-Ptolemy master identity, Parameshvara, cyclic isoperimetric."""
    a, b, c, d, p, q = sp.symbols("a b c d p q", real=True)
    brahma16 = (a + b + c - d) * (a + b - c + d) * (a - b + c + d) * (-a + b + c + d)
    bret16 = 4 * p**2 * q**2 - (b**2 + d**2 - a**2 - c**2) ** 2
    assert sp.expand(brahma16 - bret16 - 4 * ((a * c + b * d) ** 2 - p**2 * q**2)) == 0

    # Complex Ptolemy identity & cleared deficit in real planar coordinates
    x1, y1, x2, y2, x3, y3, x4, y4 = sp.symbols("x1 y1 x2 y2 x3 y3 x4 y4", real=True)
    z1, z2, z3, z4 = x1 + sp.I * y1, x2 + sp.I * y2, x3 + sp.I * y3, x4 + sp.I * y4
    u = (z1 - z2) * (z3 - z4)
    v = (z1 - z4) * (z2 - z3)
    w_pt = (z1 - z3) * (z2 - z4)
    assert sp.expand(w_pt - (u + v)) == 0
    ur, ui = sp.re(u), sp.im(u)
    vr, vi = sp.re(v), sp.im(v)
    u2, v2 = ur**2 + ui**2, vr**2 + vi**2
    uv_re = ur * vr + ui * vi
    uv_im = ui * vr - ur * vi
    assert sp.expand(u2 * v2 - uv_re**2 - uv_im**2) == 0

    # Stereographic unit circle Ptolemy defect == 0 and Parameshvara shoelace bridge (zero division)
    t1, t2, t3, t4 = sp.symbols("t1 t2 t3 t4", real=True)
    w1, w2, w3, w4 = 1 + t1**2, 1 + t2**2, 1 + t3**2, 1 + t4**2
    assert sp.expand((t3 - t1) * (t4 - t2) - ((t2 - t1) * (t4 - t3) + (t3 - t2) * (t4 - t1))) == 0
    cx1, cy1 = (1 - t1**2) * w2 * w3 * w4, 2 * t1 * w2 * w3 * w4
    cx2, cy2 = (1 - t2**2) * w1 * w3 * w4, 2 * t2 * w1 * w3 * w4
    cx3, cy3 = (1 - t3**2) * w1 * w2 * w4, 2 * t3 * w1 * w2 * w4
    cx4, cy4 = (1 - t4**2) * w1 * w2 * w3, 2 * t4 * w1 * w2 * w3
    ur_c = (cx1 - cx2) * (cx3 - cx4) - (cy1 - cy2) * (cy3 - cy4)
    ui_c = (cx1 - cx2) * (cy3 - cy4) + (cy1 - cy2) * (cx3 - cx4)
    vr_c = (cx1 - cx4) * (cx2 - cx3) - (cy1 - cy4) * (cy2 - cy3)
    vi_c = (cx1 - cx4) * (cy2 - cy3) + (cy1 - cy4) * (cx2 - cx3)
    assert sp.expand(ui_c * vr_c - ur_c * vi_c) == 0
    K2_shoelace = (
        ((1 - t1**2) * (2 * t2) - (2 * t1) * (1 - t2**2)) * w3 * w4
        + ((1 - t2**2) * (2 * t3) - (2 * t2) * (1 - t3**2)) * w4 * w1
        + ((1 - t3**2) * (2 * t4) - (2 * t3) * (1 - t4**2)) * w1 * w2
        + ((1 - t4**2) * (2 * t1) - (2 * t4) * (1 - t1**2)) * w2 * w3
    )
    K2_num = -4 * (t1 - t3) * (t2 - t4) * (t1 * t2 * t3 - t1 * t2 * t4 + t1 * t3 * t4 + t1 - t2 * t3 * t4 - t2 + t3 - t4)
    assert sp.expand(K2_shoelace - K2_num) == 0
    f1 = w4 * (t2 - t1) * (t3 - t2) + w2 * (t4 - t3) * (t4 - t1)
    f2 = (t2 - t1) * (t4 - t3) + (t3 - t2) * (t4 - t1)
    f3 = w3 * (t2 - t1) * (t4 - t1) + w1 * (t3 - t2) * (t4 - t3)
    assert sp.expand(4 * K2_shoelace**2 - 64 * f1 * f2 * f3) == 0

    # Cyclic quadrilateral isoperimetric (X1+X2+X3+X4)^4 - 256*X1*X2*X3*X4 exact 3-term SOS
    X1, X2, X3, X4 = sp.symbols("X1 X2 X3 X4", nonnegative=True)
    iso4_rhs = (
        (X1 + X2 - X3 - X4) ** 2 * ((X1 + X2 + X3 + X4) ** 2 + 4 * (X1 + X2) * (X3 + X4))
        + 16 * (X1 - X2) ** 2 * (X3 + X4) ** 2
        + 64 * X1 * X2 * (X3 - X4) ** 2
    )
    assert sp.expand((X1 + X2 + X3 + X4) ** 4 - 256 * X1 * X2 * X3 * X4 - iso4_rhs) == 0

    # Concrete cyclic benchmark (a,b,c,d) = (5, 7, 11, 13): s = 18, K^2 = 13*11*7*5 = 5005
    assert (18 - 5) * (18 - 7) * (18 - 11) * (18 - 13) == 5005

    return {
        "brahmagupta_bretschneider_ptolemy_exact": True,
        "parameshvara_stereographic_exact": True,
        "cyclic_isoperimetric_4var_sos_exact": True,
        "benchmark_cyclic_5_7_11_13_K2": 5005,
    }


def verify_section5_cayley_menger_disphenoid_orthocentric() -> dict[str, Any]:
    """Section 5: Cayley-Menger 2D/3D determinants, disphenoid isoperimetric, orthocentric tetrahedron."""
    a, b, c = sp.symbols("a b c", positive=True)
    CM2 = sp.Matrix([
        [0, 1, 1, 1],
        [1, 0, c**2, b**2],
        [1, c**2, 0, a**2],
        [1, b**2, a**2, 0],
    ])
    heron = 2 * a**2 * b**2 + 2 * b**2 * c**2 + 2 * c**2 * a**2 - a**4 - b**4 - c**4
    assert sp.expand(CM2.det() + heron) == 0  # det(CM_2) = -16*Delta^2 (positive sign is (-1)^3 * det = +16*Delta^2)

    # Disphenoid (isosceles tetrahedron) 5x5 Cayley-Menger determinant
    CM_disp = sp.Matrix([
        [0, 1, 1, 1, 1],
        [1, 0, a**2, b**2, c**2],
        [1, a**2, 0, c**2, b**2],
        [1, b**2, c**2, 0, a**2],
        [1, c**2, b**2, a**2, 0],
    ])
    u, v, w = b**2 + c**2 - a**2, c**2 + a**2 - b**2, a**2 + b**2 - c**2
    assert sp.expand(CM_disp.det() - 4 * u * v * w) == 0

    # Cubic AM-GM exact SOS identity
    X, Y, Z = sp.symbols("X Y Z", nonnegative=True)
    amgm3_rhs = (
        (X + Y + Z) * ((X - Y) ** 2 + (Y - Z) ** 2 + (Z - X) ** 2)
        + 6 * (Z * (X - Y) ** 2 + X * (Y - Z) ** 2 + Y * (Z - X) ** 2)
    )
    assert sp.expand(2 * ((X + Y + Z) ** 3 - 27 * X * Y * Z) - amgm3_rhs) == 0

    # Orthocentric tetrahedron 5x5 Cayley-Menger determinant
    K_o, l1, l2, l3, s = sp.symbols("K_o l1 l2 l3 s", positive=True)
    CM_ortho = sp.Matrix([
        [0, 1, 1, 1, 1],
        [1, 0, l1, l2, l3],
        [1, l1, 0, K_o - l3, K_o - l2],
        [1, l2, K_o - l3, 0, K_o - l1],
        [1, l3, K_o - l2, K_o - l1, 0],
    ])
    ortho_formula = 2 * (4 * l1 * l2 * l3 - K_o * (l1 + l2 + l3) ** 2 + 2 * K_o**2 * (l1 + l2 + l3) - K_o**3)
    assert sp.expand(CM_ortho.det() - ortho_formula) == 0
    assert sp.expand(ortho_formula.subs({l1: s**2, l2: s**2, l3: s**2, K_o: 2 * s**2}) - 4 * s**6) == 0

    # Parametric disphenoid family (q, q, p), 0 < p^2 < 2*q^2
    p, q = sp.symbols("p q", positive=True)
    A2_tau = p**2 * (4 * q**2 - p**2)
    V72_tau = p**4 * (2 * q**2 - p**2)
    assert sp.expand(A2_tau**3 - 27 * V72_tau**2 - 4 * p**6 * (p - q) ** 2 * (p + q) ** 2 * (16 * q**2 - 7 * p**2)) == 0

    return {
        "cayley_menger_2d_3d_disphenoid_exact": True,
        "cubic_amgm_sos_exact": True,
        "orthocentric_cayley_menger_exact": True,
        "disphenoid_tau_factorization_exact": True,
    }


def verify_section6_gram_and_negative_type() -> dict[str, Any]:
    """Section 6: Cayley-Menger-to-Gram bridge (n=1,2,3) and all-N Schoenberg-Menger negative type."""
    for n in (1, 2, 3):
        G = sp.Matrix(n, n, lambda i, j: sp.Symbol(f"g{min(i, j) + 1}{max(i, j) + 1}"))
        CM = sp.zeros(n + 2, n + 2)
        for i in range(1, n + 2):
            CM[0, i] = 1
            CM[i, 0] = 1
        for i in range(1, n + 1):
            CM[1, i + 1] = G[i - 1, i - 1]
            CM[i + 1, 1] = G[i - 1, i - 1]
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                if i != j:
                    CM[i + 1, j + 1] = G[i - 1, i - 1] + G[j - 1, j - 1] - 2 * G[i - 1, j - 1]
        assert sp.expand(CM.det() - (-1) ** (n + 1) * 2**n * G.det()) == 0

    # All-N Schoenberg-Menger negative-type identity for N = 2..6
    for N in range(2, 7):
        xs = sp.symbols(f"sx1:{N + 1}", real=True)
        ws = list(sp.symbols(f"sw1:{N}", real=True))
        ws.append(-sum(ws))  # sum(ws) == 0 identically
        lhs = sum(ws[i] * ws[j] * (xs[i] - xs[j]) ** 2 for i in range(N) for j in range(N))
        rhs = -2 * sum(ws[i] * xs[i] for i in range(N)) ** 2
        assert sp.expand(lhs - rhs) == 0

    # All-N circumradius-to-edge-sum bound concrete exact verification (Theorem 25, N=4 disc of radius^2 = 25)
    disc_pts = [(3, 4), (-3, 4), (-4, -3), (5, 0)]
    cx, cy, R2 = 0, 0, 25
    assert all((px - cx) ** 2 + (py - cy) ** 2 <= R2 for px, py in disc_pts)
    N_d = len(disc_pts)
    pair_sum = sum(
        (disc_pts[i][0] - disc_pts[j][0]) ** 2 + (disc_pts[i][1] - disc_pts[j][1]) ** 2
        for i in range(N_d)
        for j in range(i + 1, N_d)
    )
    Sx_d = sum(p[0] for p in disc_pts)
    Sy_d = sum(p[1] for p in disc_pts)
    assert pair_sum + (N_d * cx - Sx_d) ** 2 + (N_d * cy - Sy_d) ** 2 == N_d**2 * R2

    return {
        "cayley_menger_gram_dims_verified": [1, 2, 3],
        "negative_type_N_range": [2, 3, 4, 5, 6],
        "circumradius_bound_exact": True,
    }


def main() -> None:
    results = {
        "ast_audit": audit_zero_float_ast(),
        "section2_blundon_gerretsen_kooi": verify_section2_blundon_gerretsen_kooi(),
        "section3_neuberg_pedoe_and_centroid": verify_section3_neuberg_pedoe_and_centroid(),
        "section4_brahmagupta_bretschneider_parameshvara": verify_section4_brahmagupta_bretschneider_parameshvara(),
        "section5_cayley_menger_disphenoid_orthocentric": verify_section5_cayley_menger_disphenoid_orthocentric(),
        "section6_gram_and_negative_type": verify_section6_gram_and_negative_type(),
    }
    for section, payload in results.items():
        print(f"[PASS] {section}: {payload}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
