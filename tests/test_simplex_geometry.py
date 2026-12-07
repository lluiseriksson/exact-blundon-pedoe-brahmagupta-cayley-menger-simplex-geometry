"""Exact zero-float pytest suite for Blundon-Gerretsen-Pedoe, Brahmagupta-Bretschneider-Parameshvara,
and Cayley-Menger Metric Simplex Geometry.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    for target in (
        ROOT.joinpath("scripts", "verify_zero_float.py"),
        ROOT.joinpath("tests", "test_simplex_geometry.py"),
    ):
        res = vzf.audit_zero_float_ast(target)
        assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
        assert res["violations"] == 0


def test_blundon_gerretsen_kooi_ravi_grid() -> None:
    res = vzf.verify_section2_blundon_gerretsen_kooi()
    assert res["blundon_discriminant_square_exact"] is True
    assert res["five_level_hierarchy_exact"] is True

    # Exhaustive integer Ravi-variable grid x, y, z in {1, 2, 3, 4, 5}
    for x, y, z in itertools.product(range(1, 6), repeat=3):
        a, b, c = y + z, z + x, x + y
        s = x + y + z
        # Euler-Chapple: abc >= 8*xyz
        assert a * b * c >= 8 * x * y * z
        # Gerretsen lower: s^3 >= 4*abc - 5*xyz
        assert s**3 >= 4 * a * b * c - 5 * x * y * z
        # Gerretsen upper cleared:
        assert a**2 * b**2 * c**2 + 4 * a * b * c * x * y * z + 12 * x**2 * y**2 * z**2 >= 4 * s**3 * x * y * z
        # Blundon discriminant cleared >= 0, vanishing iff isosceles
        bl = (
            -4 * s**6 * x * y * z
            + (a * b * c) ** 2 * s**3
            + 20 * a * b * c * s**3 * x * y * z
            - 8 * s**3 * x**2 * y**2 * z**2
            - 4 * (a * b * c + x * y * z) ** 3
        )
        assert bl == s**3 * ((x - y) * (y - z) * (z - x)) ** 2
        assert (bl == 0) == (x == y or y == z or z == x)


def test_neuberg_pedoe_and_centroid_exact() -> None:
    res = vzf.verify_section3_neuberg_pedoe_and_centroid()
    assert res["neuberg_pedoe_2sq_sos_exact"] is True

    # Concrete integer triangle pair: (3,4,5) vs (5,12,13)
    # T1: (0,0), (4,0), (0,3) -> c1=4, p1=0, q1=3
    # T2: (0,0), (12,0), (0,5) -> c2=12, p2=0, q2=5
    a1sq, b1sq, c1sq = 25, 9, 16
    a2sq, b2sq, c2sq = 169, 25, 144
    H = a1sq * (-a2sq + b2sq + c2sq) + b1sq * (a2sq - b2sq + c2sq) + c1sq * (a2sq + b2sq - c2sq)
    gap = H - 4 * 4 * 3 * 12 * 5
    assert gap == 2 * (4 * 0 - 12 * 0) ** 2 + 2 * (4 * 5 - 12 * 3) ** 2 == 512


def test_brahmagupta_bretschneider_parameshvara_exact() -> None:
    res = vzf.verify_section4_brahmagupta_bretschneider_parameshvara()
    assert res["parameshvara_stereographic_exact"] is True

    # Concrete stereographic cyclic quadrilateral t = (-2, 0, 1, 3) on unit circle
    t1, t2, t3, t4 = -2, 0, 1, 3
    w1, w2, w3, w4 = 1 + t1**2, 1 + t2**2, 1 + t3**2, 1 + t4**2
    K2_num = -4 * (t1 - t3) * (t2 - t4) * (t1 * t2 * t3 - t1 * t2 * t4 + t1 * t3 * t4 + t1 - t2 * t3 * t4 - t2 + t3 - t4)
    f1 = w4 * (t2 - t1) * (t3 - t2) + w2 * (t4 - t3) * (t4 - t1)
    f2 = (t2 - t1) * (t4 - t3) + (t3 - t2) * (t4 - t1)
    f3 = w3 * (t2 - t1) * (t4 - t1) + w1 * (t3 - t2) * (t4 - t3)
    assert 4 * K2_num**2 == 64 * f1 * f2 * f3 > 0


def test_cayley_menger_disphenoid_orthocentric_exact() -> None:
    res = vzf.verify_section5_cayley_menger_disphenoid_orthocentric()
    assert res["disphenoid_tau_factorization_exact"] is True

    # Concrete acute-face disphenoid (a,b,c) = (5, 6, 7): u=60, v=38, w=12 -> 72*V^2 = 27360, V^2 = 380
    u, v, w = 6**2 + 7**2 - 5**2, 7**2 + 5**2 - 6**2, 5**2 + 6**2 - 7**2
    assert (u, v, w) == (60, 38, 12)
    A2 = u * v + v * w + w * u
    V72 = u * v * w
    assert A2**3 > 27 * V72**2


def test_gram_bridge_and_negative_type_exact() -> None:
    res = vzf.verify_section6_gram_and_negative_type()
    assert res["cayley_menger_gram_dims_verified"] == [1, 2, 3]

    # Concrete zero-sum weight negative-type test on 4 points
    xs = [1, 4, 9, 16]
    ws = [2, -5, 1, 2]
    assert sum(ws) == 0
    quad = sum(ws[i] * ws[j] * (xs[i] - xs[j]) ** 2 for i in range(4) for j in range(4))
    assert quad == -2 * sum(ws[i] * xs[i] for i in range(4)) ** 2 <= 0
