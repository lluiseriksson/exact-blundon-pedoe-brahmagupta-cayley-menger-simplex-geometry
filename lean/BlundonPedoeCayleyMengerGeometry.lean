/-!
# Exact Blundon-Gerretsen-Pedoe, Brahmagupta-Bretschneider-Parameshvara,
# and Cayley-Menger Metric Simplex Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`,
core axioms only) of 26 exact division-free integer SOS, cleared-denominator, and
determinant deficit theorems across five classical geometric pillars:

- Section 2 (Theorems 1-7): Euler-Chapple, Schur degree-3, Gerretsen lower/upper dual Schur,
  Blundon fundamental cubic discriminant square, and the exact 5-level R-r-s hierarchy with Kooi.
- Section 3 (Theorems 8-12): Heron-Ravi & coordinate identities, 2-square Neuberg-Pedoe SOS,
  equilateral Pedoe slice (quartic Weitzenbock SOS), and all-N planar centroid-moment law.
- Section 4 (Theorems 13-17): Brahmagupta-Bretschneider-Ptolemy master identity, complex
  Ptolemy planar deficit, stereographic circle equality, Parameshvara circumradius identity,
  and 4-variable cyclic quadrilateral isoperimetric SOS.
- Section 5 (Theorems 18-22): Explicit 4x4 and 5x5 Cayley-Menger determinants (Heron 2D,
  Tartaglia-Euler disphenoid 3D, orthocentric tetrahedron), exact cubic AM-GM SOS, and
  cleared disphenoid isoperimetric theorem (`A_tot^6 >= 139968 * V^4`).
- Section 6 (Theorems 23-26): Explicit Cayley-Menger-to-Gram bridge (`n = 1, 2, 3`),
  all-N Schoenberg-Menger Euclidean distance negative-type law, all-N circumradius-to-edge-sum
  bound, and the parametric 1-parameter disphenoid family `(q, q, p)` with unique regular minimum.
-/

namespace BlundonPedoeCayleyMengerGeometry

-- ============================================================================
-- SECTION 1: Core Exact Integer & Finite-Sum Primitives
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_int {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hsq : x ^ 2 = x * x := by grind
      rw [hsq]
      by_cases hlt : 0 < x
      · exact Int.mul_pos hlt hlt
      · have hneg : 0 < -x := by omega
        have hm : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have heq : (-x) * (-x) = x * x := by grind
        omega
    omega

private theorem pos_pow_int (a : Int) (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pos_pow_int a ha k
    have hstep : a ^ (k + 1) = a ^ k * a := by grind
    rw [hstep]
    exact Int.mul_pos ih ha

private theorem pow4_nonneg_int (x : Int) : 0 ≤ x ^ 4 := by
  have h : x ^ 4 = (x ^ 2) ^ 2 := by grind
  rw [h]
  exact sq_nonneg_int (x ^ 2)

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 1-indexed double sum over strict pairs `1 ≤ i < j ≤ n`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

private theorem sum1_le {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := sum1_le n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

private theorem sum1_add (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, sum1, sum1_add f g n]; omega

private theorem sum1_const (c : Int) : ∀ n : Nat, sum1 (fun _ => c) n = (n : Int) * c
  | 0 => by simp [sum1]
  | n + 1 => by
    rw [sum1, sum1_const c n]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]; grind

private theorem sumPairs_sq_diff_identity (x : Nat → Int) :
    ∀ n : Nat, sumPairs (fun i j => (x i - x j) ^ 2) n = (n : Int) * sum1 (fun i => x i ^ 2) n - (sum1 x n) ^ 2
  | 0 => by simp [sumPairs, sum1]
  | n + 1 => by
    rw [sumPairs, sum1, sum1, sumPairs_sq_diff_identity x n]
    have hline : sum1 (fun i => (x i - x (n + 1)) ^ 2) n
        = sum1 (fun i => x i ^ 2) n - 2 * x (n + 1) * sum1 x n + (n : Int) * x (n + 1) ^ 2 := by
      have hgen : ∀ (c : Int) (m : Nat),
          sum1 (fun i => (x i - c) ^ 2) m = sum1 (fun i => x i ^ 2) m - 2 * c * sum1 x m + (m : Int) * c ^ 2 := by
        intro c m
        induction m with
        | zero => simp [sum1]
        | succ t iht =>
          rw [sum1, sum1, sum1, iht]
          have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [hcast]; grind
      exact hgen (x (n + 1)) n
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hline, hcast]; grind

-- ============================================================================
-- SECTION 2: Blundon-Gerretsen-Kooi-Euler R-r-s Triangle Envelope (Theorems 1-7)
-- ============================================================================

/-- Symmetric degree-3 Schur polynomial `u(u-v)(u-w) + v(v-w)(v-u) + w(w-u)(w-v)`. -/
def schur3 (u v w : Int) : Int :=
  u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v)

private theorem schur3_nonneg_ordered {a b c : Int} (hcb : c ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) :
    0 ≤ schur3 a b c := by
  have hid : schur3 a b c = (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
    simp only [schur3]; grind
  have ht1 : 0 ≤ (a - b) ^ 2 * (a + b - c) := Int.mul_nonneg (sq_nonneg_int _) (by omega)
  have ht2 : 0 ≤ c * (a - c) * (b - c) := Int.mul_nonneg (Int.mul_nonneg hc (by omega)) (by omega)
  omega

/-- **Theorem 1** (`euler_chapple_ravi_sos`):
    Exact Euler (1765) / Chapple (1746) `R ≥ 2r` inequality in Ravi variables `(x, y, z)`
    (`a = y + z`, `b = z + x`, `c = x + y`):
    `a*b*c - 8*x*y*z = x*(y - z)^2 + y*(z - x)^2 + z*(x - y)^2 ≥ 0`,
    with exact biconditional equality iff `x = y ∧ y = z` (equilateral triangle) for `x, y, z > 0`. -/
theorem euler_chapple_ravi_sos (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let a := y + z;
    let b := z + x;
    let c := x + y;
    a * b * c - 8 * x * y * z = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ∧
    8 * x * y * z ≤ a * b * c ∧
    (a * b * c = 8 * x * y * z ↔ x = y ∧ y = z) := by
  dsimp only
  have hid : (y + z) * (z + x) * (x + y) - 8 * x * y * z
      = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by grind
  have h1 : 0 ≤ x * (y - z) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h2 : 0 ≤ y * (z - x) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h3 : 0 ≤ z * (x - y) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hz1 : x * (y - z) ^ 2 = 0 := by omega
    have hz3 : z * (x - y) ^ 2 = 0 := by omega
    have hyz : (y - z) ^ 2 = 0 := by
      by_cases h0 : (y - z) ^ 2 = 0
      · exact h0
      · have hpos : 0 < (y - z) ^ 2 := by
          have := sq_nonneg_int (y - z); omega
        have := Int.mul_pos hx hpos; omega
    have hxy : (x - y) ^ 2 = 0 := by
      by_cases h0 : (x - y) ^ 2 = 0
      · exact h0
      · have hpos : 0 < (x - y) ^ 2 := by
          have := sq_nonneg_int (x - y); omega
        have := Int.mul_pos hz hpos; omega
    have e1 := sq_eq_zero_int hyz
    have e2 := sq_eq_zero_int hxy
    omega
  · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 2** (`schur_degree_three_nonneg`):
    Exact division-free proof of Schur's degree-3 inequality `schur3 u v w ≥ 0`
    for all nonnegative integers `u, v, w ≥ 0`. -/
theorem schur_degree_three_nonneg (u v w : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ schur3 u v w := by
  have hsymm_uv : schur3 u v w = schur3 v u w := by simp only [schur3]; grind
  have hsymm_vw : schur3 u v w = schur3 u w v := by simp only [schur3]; grind
  have hsymm_uw : schur3 u v w = schur3 w v u := by simp only [schur3]; grind
  have hcyc1 : schur3 u v w = schur3 v w u := by simp only [schur3]; grind
  have hcyc2 : schur3 u v w = schur3 w u v := by simp only [schur3]; grind
  by_cases huv : v ≤ u
  · by_cases hvw : w ≤ v
    · exact schur3_nonneg_ordered hvw huv hw
    · by_cases huw : w ≤ u
      · rw [hsymm_vw]; exact schur3_nonneg_ordered (by omega) huw hv
      · rw [hcyc2]; exact schur3_nonneg_ordered huv (by omega) hv
  · by_cases huw : w ≤ u
    · rw [hsymm_uv]; exact schur3_nonneg_ordered huw (by omega) hw
    · by_cases hvw : w ≤ v
      · rw [hcyc1]; exact schur3_nonneg_ordered (by omega) hvw hu
      · rw [hsymm_uw]; exact schur3_nonneg_ordered (by omega) (by omega) hu

/-- **Theorem 3** (`gerretsen_lower_schur_identity`):
    Exact Gerretsen (1953) lower triangle inequality `s^2 ≥ 16*R*r - 5*r^2` in Ravi variables
    (cleared by `s = x + y + z`): `s^3 - (4*a*b*c - 5*x*y*z) = schur3 x y z ≥ 0`. -/
theorem gerretsen_lower_schur_identity (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a := y + z;
    let b := z + x;
    let c := x + y;
    let s := x + y + z;
    s ^ 3 - (4 * a * b * c - 5 * x * y * z) = schur3 x y z ∧
    4 * a * b * c - 5 * x * y * z ≤ s ^ 3 := by
  dsimp only
  have hid : (x + y + z) ^ 3 - (4 * (y + z) * (z + x) * (x + y) - 5 * x * y * z) = schur3 x y z := by
    simp only [schur3]; grind
  have hnn := schur_degree_three_nonneg x y z hx hy hz
  exact ⟨hid, by omega⟩

/-- **Theorem 4** (`gerretsen_upper_dual_schur_sos`):
    Exact dual Schur-SOS identity for Gerretsen's (1953) upper bound `s^2 ≤ 4*R^2 + 4*R*r + 3*r^2`
    in Ravi variables (cleared by `4*s*x*y*z`):
    `a^2*b^2*c^2 + 4*a*b*c*x*y*z + 12*x^2*y^2*z^2 - 4*s^3*x*y*z
     = x^4*(y - z)^2 + y^4*(z - x)^2 + z^4*(x - y)^2 + 2 * schur3 (x*y) (y*z) (z*x) ≥ 0`. -/
theorem gerretsen_upper_dual_schur_sos (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a := y + z;
    let b := z + x;
    let c := x + y;
    let s := x + y + z;
    a ^ 2 * b ^ 2 * c ^ 2 + 4 * a * b * c * x * y * z + 12 * x ^ 2 * y ^ 2 * z ^ 2 - 4 * s ^ 3 * x * y * z
      = x ^ 4 * (y - z) ^ 2 + y ^ 4 * (z - x) ^ 2 + z ^ 4 * (x - y) ^ 2 + 2 * schur3 (x * y) (y * z) (z * x) ∧
    4 * s ^ 3 * x * y * z ≤ a ^ 2 * b ^ 2 * c ^ 2 + 4 * a * b * c * x * y * z + 12 * x ^ 2 * y ^ 2 * z ^ 2 := by
  dsimp only
  have hid : (y + z) ^ 2 * (z + x) ^ 2 * (x + y) ^ 2 + 4 * (y + z) * (z + x) * (x + y) * x * y * z
        + 12 * x ^ 2 * y ^ 2 * z ^ 2 - 4 * (x + y + z) ^ 3 * x * y * z
      = x ^ 4 * (y - z) ^ 2 + y ^ 4 * (z - x) ^ 2 + z ^ 4 * (x - y) ^ 2
        + 2 * schur3 (x * y) (y * z) (z * x) := by
    simp only [schur3]; grind
  have h1 : 0 ≤ x ^ 4 * (y - z) ^ 2 := Int.mul_nonneg (pow4_nonneg_int x) (sq_nonneg_int _)
  have h2 : 0 ≤ y ^ 4 * (z - x) ^ 2 := Int.mul_nonneg (pow4_nonneg_int y) (sq_nonneg_int _)
  have h3 : 0 ≤ z ^ 4 * (x - y) ^ 2 := Int.mul_nonneg (pow4_nonneg_int z) (sq_nonneg_int _)
  have hsch := schur_degree_three_nonneg (x * y) (y * z) (z * x)
      (Int.mul_nonneg hx hy) (Int.mul_nonneg hy hz) (Int.mul_nonneg hz hx)
  exact ⟨hid, by omega⟩

/-- **Theorem 5** (`blundon_fundamental_discriminant_square`):
    Exact cleared Blundon (1965) fundamental cubic discriminant identity in Ravi variables
    (clearing `-s^4 + 2*(2*R^2 + 10*R*r - r^2)*s^2 - r*(4*R + r)^3` by `4*s^2*x*y*z`):
    `-4*s^6*x*y*z + (a*b*c)^2*s^3 + 20*a*b*c*s^3*x*y*z - 8*s^3*x^2*y^2*z^2 - 4*(a*b*c + x*y*z)^3
     = s^3 * ((x - y)*(y - z)*(z - x))^2 ≥ 0`,
    certifying BOTH sharp Blundon bounds simultaneously, with equality iff the triangle is isosceles. -/
theorem blundon_fundamental_discriminant_square (x y z : Int) (hs : 0 < x + y + z) :
    let a := y + z;
    let b := z + x;
    let c := x + y;
    let s := x + y + z;
    let B := -4 * s ^ 6 * x * y * z + (a * b * c) ^ 2 * s ^ 3 + 20 * a * b * c * s ^ 3 * x * y * z
        - 8 * s ^ 3 * x ^ 2 * y ^ 2 * z ^ 2 - 4 * (a * b * c + x * y * z) ^ 3;
    B = s ^ 3 * ((x - y) * (y - z) * (z - x)) ^ 2 ∧
    0 ≤ B ∧
    (B = 0 ↔ x = y ∨ y = z ∨ z = x) := by
  dsimp only
  have hid : -4 * (x + y + z) ^ 6 * x * y * z + ((y + z) * (z + x) * (x + y)) ^ 2 * (x + y + z) ^ 3
        + 20 * (y + z) * (z + x) * (x + y) * (x + y + z) ^ 3 * x * y * z
        - 8 * (x + y + z) ^ 3 * x ^ 2 * y ^ 2 * z ^ 2
        - 4 * ((y + z) * (z + x) * (x + y) + x * y * z) ^ 3
      = (x + y + z) ^ 3 * ((x - y) * (y - z) * (z - x)) ^ 2 := by grind
  have hs3 : 0 < (x + y + z) ^ 3 := pos_pow_int (x + y + z) hs 3
  have hsq : 0 ≤ ((x - y) * (y - z) * (z - x)) ^ 2 := sq_nonneg_int _
  have hnn : 0 ≤ (x + y + z) ^ 3 * ((x - y) * (y - z) * (z - x)) ^ 2 := Int.mul_nonneg (by omega) hsq
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hprod0 : (x + y + z) ^ 3 * ((x - y) * (y - z) * (z - x)) ^ 2 = 0 := by omega
    have hsq0 : ((x - y) * (y - z) * (z - x)) ^ 2 = 0 := by
      by_cases h0 : ((x - y) * (y - z) * (z - x)) ^ 2 = 0
      · exact h0
      · have := Int.mul_pos hs3 (by omega : 0 < ((x - y) * (y - z) * (z - x)) ^ 2); omega
    have hmul0 : (x - y) * (y - z) * (z - x) = 0 := sq_eq_zero_int hsq0
    by_cases h1 : x = y
    · exact Or.inl h1
    · by_cases h2 : y = z
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : z = x
        · exact Or.inr (Or.inr h3)
        · have hne : (x - y) * (y - z) * (z - x) ≠ 0 :=
            Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega)
          exact absurd hmul0 hne
  · intro hor
    rcases hor with rfl | rfl | rfl <;> grind

/-- **Theorem 6** (`blundon_lower_beats_gerretsen_lower`):
    Exact cleared perfect-square dominance of Blundon's lower bound over Gerretsen's lower bound
    for `R ≥ 2*r > 0`:
    (i) `(2*(R - 2*r)*(R - r))^2 - 4*R*(R - 2*r)^3 = (2*r*(R - 2*r))^2 ≥ 0` (strict whenever `R > 2*r`);
    (ii) Unsquared sign preservation: `2*r ≤ R → 0 ≤ 2*(R - 2*r)*(R - r)`. -/
theorem blundon_lower_beats_gerretsen_lower (R r : Int) (hr : 0 < r) :
    (2 * (R - 2 * r) * (R - r)) ^ 2 - 4 * R * (R - 2 * r) ^ 3 = (2 * r * (R - 2 * r)) ^ 2 ∧
    4 * R * (R - 2 * r) ^ 3 ≤ (2 * (R - 2 * r) * (R - r)) ^ 2 ∧
    (2 * r < R → 4 * R * (R - 2 * r) ^ 3 < (2 * (R - 2 * r) * (R - r)) ^ 2) ∧
    (2 * r ≤ R → 0 ≤ 2 * (R - 2 * r) * (R - r)) := by
  have hid : (2 * (R - 2 * r) * (R - r)) ^ 2 - 4 * R * (R - 2 * r) ^ 3 = (2 * r * (R - 2 * r)) ^ 2 := by grind
  have hnn : 0 ≤ (2 * r * (R - 2 * r)) ^ 2 := sq_nonneg_int _
  refine ⟨hid, by omega, ?_, ?_⟩
  · intro hlt
    have hpos : 0 < 2 * r * (R - 2 * r) := Int.mul_pos (by omega) (by omega)
    have hsq : 0 < (2 * r * (R - 2 * r)) ^ 2 := pos_pow_int _ hpos 2
    omega
  · intro hle
    exact Int.mul_nonneg (by omega) (by omega)

/-- **Theorem 7** (`kooi_sandwich_between_blundon_and_gerretsen`):
    Simultaneous exact cleared dominance gaps and unsquared sign preservation completing the
    5-level `R-r-s` envelope for `R ≥ 2*r > 0`:
    (i) Denominator positivity `0 < 2*R - r` and Kooi beats Gerretsen upper:
        `2*(2*R - r)*(4*R^2 + 4*R*r + 3*r^2) - R*(4*R + r)^2 = 3*r^2*(R - 2*r) ≥ 0`;
    (ii) Exact unsquared Blundon-Kooi sign certificate:
         `R*(4*R + r)^2 - 2*(2*R - r)*(2*R^2 + 10*R*r - r^2)
          = (R - 2*r)*(8*(R - 2*r)^2 + 20*r*(R - 2*r) + 9*r^2) ≥ 0`;
    (iii) Blundon (1965) upper beats Kooi (1958) via a degree-6 perfect square:
          `(R*(4*R + r)^2 - 2*(2*R - r)*(2*R^2 + 10*R*r - r^2))^2 - 16*(2*R - r)^2*R*(R - 2*r)^3
           = (r*(R - 2*r)*(4*R + r))^2 ≥ 0`. -/
theorem kooi_sandwich_between_blundon_and_gerretsen (R r : Int) (hr : 0 < r) (hE : 2 * r ≤ R) :
    0 < 2 * R - r ∧
    2 * (2 * R - r) * (4 * R ^ 2 + 4 * R * r + 3 * r ^ 2) - R * (4 * R + r) ^ 2 = 3 * r ^ 2 * (R - 2 * r) ∧
    R * (4 * R + r) ^ 2 ≤ 2 * (2 * R - r) * (4 * R ^ 2 + 4 * R * r + 3 * r ^ 2) ∧
    R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2)
      = (R - 2 * r) * (8 * (R - 2 * r) ^ 2 + 20 * r * (R - 2 * r) + 9 * r ^ 2) ∧
    0 ≤ R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2) ∧
    (R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2)) ^ 2
        - 16 * (2 * R - r) ^ 2 * R * (R - 2 * r) ^ 3
      = (r * (R - 2 * r) * (4 * R + r)) ^ 2 ∧
    16 * (2 * R - r) ^ 2 * R * (R - 2 * r) ^ 3
      ≤ (R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2)) ^ 2 := by
  have hden : 0 < 2 * R - r := by omega
  have hid1 : 2 * (2 * R - r) * (4 * R ^ 2 + 4 * R * r + 3 * r ^ 2) - R * (4 * R + r) ^ 2
      = 3 * r ^ 2 * (R - 2 * r) := by grind
  have hnn1 : 0 ≤ 3 * r ^ 2 * (R - 2 * r) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) (by omega)
  have hid_num : R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2)
      = (R - 2 * r) * (8 * (R - 2 * r) ^ 2 + 20 * r * (R - 2 * r) + 9 * r ^ 2) := by grind
  have hq1 : 0 ≤ 8 * (R - 2 * r) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have hq2 : 0 ≤ 20 * r * (R - 2 * r) := Int.mul_nonneg (by omega) (by omega)
  have hq3 : 0 ≤ 9 * r ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have hnn_num : 0 ≤ (R - 2 * r) * (8 * (R - 2 * r) ^ 2 + 20 * r * (R - 2 * r) + 9 * r ^ 2) :=
    Int.mul_nonneg (by omega) (by omega)
  have hid2 : (R * (4 * R + r) ^ 2 - 2 * (2 * R - r) * (2 * R ^ 2 + 10 * R * r - r ^ 2)) ^ 2
        - 16 * (2 * R - r) ^ 2 * R * (R - 2 * r) ^ 3
      = (r * (R - 2 * r) * (4 * R + r)) ^ 2 := by grind
  have hnn2 : 0 ≤ (r * (R - 2 * r) * (4 * R + r)) ^ 2 := sq_nonneg_int _
  exact ⟨hden, hid1, by omega, hid_num, by omega, hid2, by omega⟩

-- ============================================================================
-- SECTION 3: Neuberg-Pedoe Two-Triangle & Planar Centroid SOS (Theorems 8-12)
-- ============================================================================

/-- Heron quadratic form `16 * Δ^2 = 2a^2 b^2 + 2b^2 c^2 + 2c^2 a^2 - a^4 - b^4 - c^4`
    written in squared side lengths `A = a^2, B = b^2, C = c^2`. -/
def heronSq (A B C : Int) : Int :=
  2 * A * B + 2 * B * C + 2 * C * A - A ^ 2 - B ^ 2 - C ^ 2

/-- Neuberg-Pedoe bilinear invariant `A₁(-A₂+B₂+C₂) + B₁(A₂-B₂+C₂) + C₁(A₂+B₂-C₂)`
    in squared side lengths `A_i = a_i^2, B_i = b_i^2, C_i = c_i^2`. -/
def pedoeForm (A₁ B₁ C₁ A₂ B₂ C₂ : Int) : Int :=
  A₁ * (-A₂ + B₂ + C₂) + B₁ * (A₂ - B₂ + C₂) + C₁ * (A₂ + B₂ - C₂)

/-- **Theorem 8** (`heron_ravi_factorization`):
    Exact dual factorizations of Heron's form `16 * Δ^2`:
    (i) In Ravi variables `(x, y, z)`: `heronSq (y+z)^2 (z+x)^2 (x+y)^2 = 16*(x + y + z)*x*y*z`;
    (ii) In squared-side dot-product variables `u = B + C - A`, `v = C + A - B`, `w = A + B - C`:
         `heronSq A B C = u*v + v*w + w*u`. -/
theorem heron_ravi_factorization (x y z A B C : Int) :
    heronSq ((y + z) ^ 2) ((z + x) ^ 2) ((x + y) ^ 2) = 16 * (x + y + z) * x * y * z ∧
    heronSq A B C = (B + C - A) * (C + A - B) + (C + A - B) * (A + B - C) + (A + B - C) * (B + C - A) := by
  simp only [heronSq]
  exact ⟨by grind, by grind⟩

/-- **Theorem 9** (`heron_coordinate_shoelace_identity`):
    Exact planar coordinate identity for a triangle with vertices `(0, 0)`, `(c, 0)`, `(p, q)`:
    `heronSq ((p - c)^2 + q^2) (p^2 + q^2) (c^2) = 4 * c^2 * q^2`. -/
theorem heron_coordinate_shoelace_identity (c p q : Int) :
    heronSq ((p - c) ^ 2 + q ^ 2) (p ^ 2 + q ^ 2) (c ^ 2) = 4 * c ^ 2 * q ^ 2 := by
  simp only [heronSq]; grind

/-- **Theorem 10** (`neuberg_pedoe_two_square_sos`):
    Exact coordinate 2-square SOS identity for the Neuberg-Pedoe (1891/1942) two-triangle inequality
    for triangles `T₁ = ((0,0), (c₁,0), (p₁,q₁))` and `T₂ = ((0,0), (c₂,0), (p₂,q₂))`:
    `pedoeForm(T₁, T₂) - 4*c₁*q₁*c₂*q₂ = 2*(c₁*p₂ - c₂*p₁)^2 + 2*(c₁*q₂ - c₂*q₁)^2 ≥ 0`,
    with exact biconditional equality iff `c₁*p₂ = c₂*p₁ ∧ c₁*q₂ = c₂*q₁` (direct similarity!). -/
theorem neuberg_pedoe_two_square_sos (c₁ p₁ q₁ c₂ p₂ q₂ : Int) :
    let H := pedoeForm ((p₁ - c₁) ^ 2 + q₁ ^ 2) (p₁ ^ 2 + q₁ ^ 2) (c₁ ^ 2)
                       ((p₂ - c₂) ^ 2 + q₂ ^ 2) (p₂ ^ 2 + q₂ ^ 2) (c₂ ^ 2);
    H - 4 * c₁ * q₁ * c₂ * q₂ = 2 * (c₁ * p₂ - c₂ * p₁) ^ 2 + 2 * (c₁ * q₂ - c₂ * q₁) ^ 2 ∧
    4 * c₁ * q₁ * c₂ * q₂ ≤ H ∧
    (H = 4 * c₁ * q₁ * c₂ * q₂ ↔ c₁ * p₂ = c₂ * p₁ ∧ c₁ * q₂ = c₂ * q₁) := by
  dsimp only
  have hid : pedoeForm ((p₁ - c₁) ^ 2 + q₁ ^ 2) (p₁ ^ 2 + q₁ ^ 2) (c₁ ^ 2)
                       ((p₂ - c₂) ^ 2 + q₂ ^ 2) (p₂ ^ 2 + q₂ ^ 2) (c₂ ^ 2)
        - 4 * c₁ * q₁ * c₂ * q₂
      = 2 * (c₁ * p₂ - c₂ * p₁) ^ 2 + 2 * (c₁ * q₂ - c₂ * q₁) ^ 2 := by
    simp only [pedoeForm]; grind
  have h1 : 0 ≤ (c₁ * p₂ - c₂ * p₁) ^ 2 := sq_nonneg_int _
  have h2 : 0 ≤ (c₁ * q₂ - c₂ * q₁) ^ 2 := sq_nonneg_int _
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hs1 : (c₁ * p₂ - c₂ * p₁) ^ 2 = 0 := by omega
    have hs2 : (c₁ * q₂ - c₂ * q₁) ^ 2 = 0 := by omega
    have e1 := sq_eq_zero_int hs1
    have e2 := sq_eq_zero_int hs2
    omega
  · rintro ⟨h1e, h2e⟩
    have z1 : c₁ * p₂ - c₂ * p₁ = 0 := by omega
    have z2 : c₁ * q₂ - c₂ * q₁ = 0 := by omega
    rw [z1, z2] at hid; grind

/-- **Theorem 11** (`neuberg_pedoe_squared_side_nonneg`):
    Exact equilateral specialization of Neuberg-Pedoe (`A₂ = B₂ = C₂ = L^2`):
    `pedoeForm(A, B, C, L^2, L^2, L^2)^2 - heronSq(A, B, C) * heronSq(L^2, L^2, L^2)
     = 2 * L^4 * ((A - B)^2 + (B - C)^2 + (C - A)^2) ≥ 0`,
    yielding the exact quartic Weitzenbock SOS deficit in squared side lengths. -/
theorem neuberg_pedoe_squared_side_nonneg (A B C L : Int) :
    pedoeForm A B C (L ^ 2) (L ^ 2) (L ^ 2) ^ 2 - heronSq A B C * heronSq (L ^ 2) (L ^ 2) (L ^ 2)
      = 2 * L ^ 4 * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) ∧
    heronSq A B C * heronSq (L ^ 2) (L ^ 2) (L ^ 2) ≤ pedoeForm A B C (L ^ 2) (L ^ 2) (L ^ 2) ^ 2 := by
  have hid : pedoeForm A B C (L ^ 2) (L ^ 2) (L ^ 2) ^ 2 - heronSq A B C * heronSq (L ^ 2) (L ^ 2) (L ^ 2)
      = 2 * L ^ 4 * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) := by
    simp only [pedoeForm, heronSq]; grind
  have hL4 : 0 ≤ L ^ 4 := by
    have : L ^ 4 = (L ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg_int _
  have hsum : 0 ≤ (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2 := by
    have h1 := sq_nonneg_int (A - B)
    have h2 := sq_nonneg_int (B - C)
    have h3 := sq_nonneg_int (C - A)
    omega
  have hnn : 0 ≤ 2 * L ^ 4 * ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) :=
    Int.mul_nonneg (by omega) hsum
  exact ⟨hid, by omega⟩

/-- **Theorem 12** (`all_N_median_apollonius_centroid_identity`):
    Exact all-`N` planar Leibniz-Apollonius centroid-moment identity for any `N` points
    `(x_i, y_i) ∈ Z^2` and reference point `(P, Q) ∈ Z^2`:
    `N * ∑ ((x_i - P)^2 + (y_i - Q)^2)
     = (N*P - S_x)^2 + (N*Q - S_y)^2 + ∑_{i < j} ((x_i - x_j)^2 + (y_i - y_j)^2)`,
    proving the centroid uniquely minimizes the total squared distance sum. -/
theorem all_N_median_apollonius_centroid_identity (x y : Nat → Int) (P Q : Int) (N : Nat) :
    let Sx := sum1 x N;
    let Sy := sum1 y N;
    (N : Int) * sum1 (fun i => (x i - P) ^ 2 + (y i - Q) ^ 2) N
      = ((N : Int) * P - Sx) ^ 2 + ((N : Int) * Q - Sy) ^ 2
        + sumPairs (fun i j => (x i - x j) ^ 2 + (y i - y j) ^ 2) N ∧
    sumPairs (fun i j => (x i - x j) ^ 2 + (y i - y j) ^ 2) N
      ≤ (N : Int) * sum1 (fun i => (x i - P) ^ 2 + (y i - Q) ^ 2) N := by
  dsimp only
  have h1d : ∀ (u : Nat → Int) (c : Int) (m : Nat),
      (m : Int) * sum1 (fun i => (u i - c) ^ 2) m
        = ((m : Int) * c - sum1 u m) ^ 2 + sumPairs (fun i j => (u i - u j) ^ 2) m := by
    intro u c m
    have hp := sumPairs_sq_diff_identity u m
    have hexp : sum1 (fun i => (u i - c) ^ 2) m
        = sum1 (fun i => u i ^ 2) m - 2 * c * sum1 u m + (m : Int) * c ^ 2 := by
      clear hp
      induction m with
      | zero => simp [sum1]
      | succ r ihr =>
        rw [sum1, sum1, sum1, ihr]
        have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
        rw [hcast]; grind
    rw [hp, hexp]; grind
  have hx := h1d x P N
  have hy := h1d y Q N
  have hadd1 : sum1 (fun i => (x i - P) ^ 2 + (y i - Q) ^ 2) N
      = sum1 (fun i => (x i - P) ^ 2) N + sum1 (fun i => (y i - Q) ^ 2) N := sum1_add _ _ N
  have hadd2 : sumPairs (fun i j => (x i - x j) ^ 2 + (y i - y j) ^ 2) N
      = sumPairs (fun i j => (x i - x j) ^ 2) N + sumPairs (fun i j => (y i - y j) ^ 2) N := by
    clear hx hy hadd1 h1d
    induction N with
    | zero => simp [sumPairs]
    | succ r ihr => rw [sumPairs, sumPairs, sumPairs, sum1_add, ihr]; omega
  have hid : (N : Int) * sum1 (fun i => (x i - P) ^ 2 + (y i - Q) ^ 2) N
      = ((N : Int) * P - sum1 x N) ^ 2 + ((N : Int) * Q - sum1 y N) ^ 2
        + sumPairs (fun i j => (x i - x j) ^ 2 + (y i - y j) ^ 2) N := by
    rw [hadd1, hadd2]; grind
  have hsq1 : 0 ≤ ((N : Int) * P - sum1 x N) ^ 2 := sq_nonneg_int _
  have hsq2 : 0 ≤ ((N : Int) * Q - sum1 y N) ^ 2 := sq_nonneg_int _
  exact ⟨hid, by omega⟩

-- ============================================================================
-- SECTION 4: Brahmagupta-Bretschneider-Parameshvara-Ptolemy (Theorems 13-17)
-- ============================================================================

/-- **Theorem 13** (`brahmagupta_bretschneider_ptolemy_master_identity`):
    Exact universal quadrilateral identity linking Brahmagupta (628 AD), Bretschneider (1842),
    and Ptolemy (c. 150 AD) without trigonometry or square roots:
    `(a+b+c-d)*(a+b-c+d)*(a-b+c+d)*(-a+b+c+d) - (4*p^2*q^2 - (b^2 + d^2 - a^2 - c^2)^2)
     = 4 * ((a*c + b*d)^2 - p^2*q^2)`,
    proving the Brahmagupta-over-Bretschneider area excess equals 4 times the Ptolemy deficit. -/
theorem brahmagupta_bretschneider_ptolemy_master_identity (a b c d p q : Int) :
    (a + b + c - d) * (a + b - c + d) * (a - b + c + d) * (-a + b + c + d)
        - (4 * p ^ 2 * q ^ 2 - (b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2) ^ 2)
      = 4 * ((a * c + b * d) ^ 2 - p ^ 2 * q ^ 2) := by
  grind

/-- **Theorem 14** (`ptolemy_complex_identity_and_deficit`):
    Exact planar-coordinate complex Ptolemy identity `(z₁-z₃)(z₂-z₄) = (z₁-z₂)(z₃-z₄) + (z₁-z₄)(z₂-z₃)`
    and cleared squared Ptolemy deficit: writing `u = (z₁-z₂)(z₃-z₄)` and `v = (z₁-z₄)(z₂-z₃)`,
    (i) `Re(w) = Re(u) + Re(v)` and `Im(w) = Im(u) + Im(v)` for `w = (z₁-z₃)(z₂-z₄)`;
    (ii) `4*|u|^2*|v|^2 - (|w|^2 - |u|^2 - |v|^2)^2 = 4*(Im(u * conj(v)))^2 ≥ 0`,
         certifying `|w| ≤ |u| + |v|` with equality when `Im(u * conj(v)) = 0` and `Re(u * conj(v)) ≥ 0` (concyclicity/collinearity). -/
theorem ptolemy_complex_identity_and_deficit (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : Int) :
    let ur := (x₁ - x₂) * (x₃ - x₄) - (y₁ - y₂) * (y₃ - y₄);
    let ui := (x₁ - x₂) * (y₃ - y₄) + (y₁ - y₂) * (x₃ - x₄);
    let vr := (x₁ - x₄) * (x₂ - x₃) - (y₁ - y₄) * (y₂ - y₃);
    let vi := (x₁ - x₄) * (y₂ - y₃) + (y₁ - y₄) * (x₂ - x₃);
    let wr := (x₁ - x₃) * (x₂ - x₄) - (y₁ - y₃) * (y₂ - y₄);
    let wi := (x₁ - x₃) * (y₂ - y₄) + (y₁ - y₃) * (x₂ - x₄);
    wr = ur + vr ∧
    wi = ui + vi ∧
    4 * (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2) - ((wr ^ 2 + wi ^ 2) - (ur ^ 2 + ui ^ 2) - (vr ^ 2 + vi ^ 2)) ^ 2
      = 4 * (ui * vr - ur * vi) ^ 2 ∧
    ((wr ^ 2 + wi ^ 2) - (ur ^ 2 + ui ^ 2) - (vr ^ 2 + vi ^ 2)) ^ 2
      ≤ 4 * (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2) := by
  dsimp only
  have hr : (x₁ - x₃) * (x₂ - x₄) - (y₁ - y₃) * (y₂ - y₄)
      = ((x₁ - x₂) * (x₃ - x₄) - (y₁ - y₂) * (y₃ - y₄))
        + ((x₁ - x₄) * (x₂ - x₃) - (y₁ - y₄) * (y₂ - y₃)) := by grind
  have hi : (x₁ - x₃) * (y₂ - y₄) + (y₁ - y₃) * (x₂ - x₄)
      = ((x₁ - x₂) * (y₃ - y₄) + (y₁ - y₂) * (x₃ - x₄))
        + ((x₁ - x₄) * (y₂ - y₃) + (y₁ - y₄) * (x₂ - x₃)) := by grind
  have hlag : ∀ ur ui vr vi : Int,
      4 * (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2)
        - (((ur + vr) ^ 2 + (ui + vi) ^ 2) - (ur ^ 2 + ui ^ 2) - (vr ^ 2 + vi ^ 2)) ^ 2
      = 4 * (ui * vr - ur * vi) ^ 2 := by
    intro ur ui vr vi; grind
  have hdef := hlag
      ((x₁ - x₂) * (x₃ - x₄) - (y₁ - y₂) * (y₃ - y₄))
      ((x₁ - x₂) * (y₃ - y₄) + (y₁ - y₂) * (x₃ - x₄))
      ((x₁ - x₄) * (x₂ - x₃) - (y₁ - y₄) * (y₂ - y₃))
      ((x₁ - x₄) * (y₂ - y₃) + (y₁ - y₄) * (x₂ - x₃))
  rw [← hr, ← hi] at hdef
  have hsq : 0 ≤ 4 * (((x₁ - x₂) * (y₃ - y₄) + (y₁ - y₂) * (x₃ - x₄))
      * ((x₁ - x₄) * (x₂ - x₃) - (y₁ - y₄) * (y₂ - y₃))
      - ((x₁ - x₂) * (x₃ - x₄) - (y₁ - y₂) * (y₃ - y₄))
      * ((x₁ - x₄) * (y₂ - y₃) + (y₁ - y₄) * (x₂ - x₃))) ^ 2 :=
    Int.mul_nonneg (by omega) (sq_nonneg_int _)
  exact ⟨hr, hi, hdef, by omega⟩

/-- **Theorem 15** (`ptolemy_rational_circle_equality`):
    Exact rational stereographic Ptolemy equality on the unit circle `z_k = ((1 - t_k^2), 2*t_k) / (1 + t_k^2)`:
    (i) Chord-parameter Ptolemy identity `(t₃ - t₁)*(t₄ - t₂) = (t₂ - t₁)*(t₄ - t₃) + (t₃ - t₂)*(t₄ - t₁)`;
    (ii) Exact vanishing of the cleared Ptolemy cross-imaginary defect on four circle points. -/
theorem ptolemy_rational_circle_equality (t₁ t₂ t₃ t₄ : Int) :
    (t₃ - t₁) * (t₄ - t₂) = (t₂ - t₁) * (t₄ - t₃) + (t₃ - t₂) * (t₄ - t₁) ∧
    (let w₁ := 1 + t₁ ^ 2; let w₂ := 1 + t₂ ^ 2; let w₃ := 1 + t₃ ^ 2; let w₄ := 1 + t₄ ^ 2;
     let x₁ := (1 - t₁ ^ 2) * w₂ * w₃ * w₄; let y₁ := 2 * t₁ * w₂ * w₃ * w₄;
     let x₂ := (1 - t₂ ^ 2) * w₁ * w₃ * w₄; let y₂ := 2 * t₂ * w₁ * w₃ * w₄;
     let x₃ := (1 - t₃ ^ 2) * w₁ * w₂ * w₄; let y₃ := 2 * t₃ * w₁ * w₂ * w₄;
     let x₄ := (1 - t₄ ^ 2) * w₁ * w₂ * w₃; let y₄ := 2 * t₄ * w₁ * w₂ * w₃;
     let ur := (x₁ - x₂) * (x₃ - x₄) - (y₁ - y₂) * (y₃ - y₄);
     let ui := (x₁ - x₂) * (y₃ - y₄) + (y₁ - y₂) * (x₃ - x₄);
     let vr := (x₁ - x₄) * (x₂ - x₃) - (y₁ - y₄) * (y₂ - y₃);
     let vi := (x₁ - x₄) * (y₂ - y₃) + (y₁ - y₄) * (x₂ - x₃);
     ui * vr - ur * vi = 0) := by
  constructor
  · grind
  · dsimp only
    have hx12 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - (1 - t₂ ^ 2) * (1 + t₁ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        = (-2 * (t₁ - t₂) * (t₁ + t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2)) := by grind
    have hy12 : 2 * t₁ * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - 2 * t₂ * (1 + t₁ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        = (2 * (t₁ - t₂) * (1 - t₁ * t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2)) := by grind
    have hx34 : (1 - t₃ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₄ ^ 2)
        - (1 - t₄ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)
        = (-2 * (t₃ - t₄) * (t₃ + t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by grind
    have hy34 : 2 * t₃ * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₄ ^ 2)
        - 2 * t₄ * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)
        = (2 * (t₃ - t₄) * (1 - t₃ * t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by grind
    have hx14 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - (1 - t₄ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)
        = (-2 * (t₁ - t₄) * (t₁ + t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) := by grind
    have hy14 : 2 * t₁ * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - 2 * t₄ * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)
        = (2 * (t₁ - t₄) * (1 - t₁ * t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) := by grind
    have hx23 : (1 - t₂ ^ 2) * (1 + t₁ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - (1 - t₃ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₄ ^ 2)
        = (-2 * (t₂ - t₃) * (t₂ + t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)) := by grind
    have hy23 : 2 * t₂ * (1 + t₁ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
        - 2 * t₃ * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₄ ^ 2)
        = (2 * (t₂ - t₃) * (1 - t₂ * t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)) := by grind
    rw [hx12, hy12, hx34, hy34, hx14, hy14, hx23, hy23]
    clear hx12 hy12 hx34 hy34 hx14 hy14 hx23 hy23
    let W := (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
    let P := t₁ * t₂ + t₁ * t₃ + t₁ * t₄ + t₂ * t₃ + t₂ * t₄ + t₃ * t₄ - 1 - t₁ * t₂ * t₃ * t₄
    let Q := t₁ * t₂ * t₃ + t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₂ * t₃ * t₄ - t₁ - t₂ - t₃ - t₄
    have hur : (-2 * (t₁ - t₂) * (t₁ + t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2))
          * ((-2 * (t₃ - t₄) * (t₃ + t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))
        - (2 * (t₁ - t₂) * (1 - t₁ * t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2))
          * ((2 * (t₃ - t₄) * (1 - t₃ * t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))
        = 4 * (t₁ - t₂) * (t₃ - t₄) * W * P := by
      have hp : (t₁ + t₂) * (t₃ + t₄) - (1 - t₁ * t₂) * (1 - t₃ * t₄) = P := by grind
      have hw : ((1 + t₃ ^ 2) * (1 + t₄ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) = W := by grind
      grind
    have hui : (-2 * (t₁ - t₂) * (t₁ + t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2))
          * ((2 * (t₃ - t₄) * (1 - t₃ * t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))
        + (2 * (t₁ - t₂) * (1 - t₁ * t₂)) * ((1 + t₃ ^ 2) * (1 + t₄ ^ 2))
          * ((-2 * (t₃ - t₄) * (t₃ + t₄)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))
        = 4 * (t₁ - t₂) * (t₃ - t₄) * W * Q := by
      have hq : -(t₁ + t₂) * (1 - t₃ * t₄) - (1 - t₁ * t₂) * (t₃ + t₄) = Q := by grind
      have hw : ((1 + t₃ ^ 2) * (1 + t₄ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) = W := by grind
      grind
    have hvr : (-2 * (t₁ - t₄) * (t₁ + t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2))
          * ((-2 * (t₂ - t₃) * (t₂ + t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)))
        - (2 * (t₁ - t₄) * (1 - t₁ * t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2))
          * ((2 * (t₂ - t₃) * (1 - t₂ * t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)))
        = 4 * (t₁ - t₄) * (t₂ - t₃) * W * P := by
      have hp : (t₁ + t₄) * (t₂ + t₃) - (1 - t₁ * t₄) * (1 - t₂ * t₃) = P := by grind
      have hw : ((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)) = W := by grind
      grind
    have hvi : (-2 * (t₁ - t₄) * (t₁ + t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2))
          * ((2 * (t₂ - t₃) * (1 - t₂ * t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)))
        + (2 * (t₁ - t₄) * (1 - t₁ * t₄)) * ((1 + t₂ ^ 2) * (1 + t₃ ^ 2))
          * ((-2 * (t₂ - t₃) * (t₂ + t₃)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)))
        = 4 * (t₁ - t₄) * (t₂ - t₃) * W * Q := by
      have hq : -(t₁ + t₄) * (1 - t₂ * t₃) - (1 - t₁ * t₄) * (t₂ + t₃) = Q := by grind
      have hw : ((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₄ ^ 2)) = W := by grind
      grind
    rw [hur, hui, hvr, hvi]
    have hcancel : ∀ s₁ s₂ p q : Int, (s₁ * q) * (s₂ * p) - (s₁ * p) * (s₂ * q) = 0 := by
      intro s₁ s₂ p q; grind
    exact hcancel (4 * (t₁ - t₂) * (t₃ - t₄) * W) (4 * (t₁ - t₄) * (t₂ - t₃) * W) P Q

/-- **Theorem 16** (`parameshvara_cyclic_circumradius_identity`):
    Exact cleared Parameshvara (c. 1430) circumradius identity `16*K^2*R^2 = (ab+cd)(ac+bd)(ad+bc)`
    on the unit circle (`R = 1`) in rational stereographic parameters `(t₁, t₂, t₃, t₄)`, bridged
    directly from the cleared shoelace double-area `K2_shoelace` of the four unit-circle vertices
    `z_k = ((1 - t_k^2), 2*t_k) / (1 + t_k^2)`:
    (i) `K2_shoelace = K2_num`;
    (ii) `4 * K2_shoelace^2 = 64 * f₁ * f₂ * f₃` (cleared by `(w₁*w₂*w₃*w₄)^2`). -/
theorem parameshvara_cyclic_circumradius_identity (t₁ t₂ t₃ t₄ : Int) :
    let w₁ := 1 + t₁ ^ 2; let w₂ := 1 + t₂ ^ 2; let w₃ := 1 + t₃ ^ 2; let w₄ := 1 + t₄ ^ 2;
    let K2_shoelace :=
        ((1 - t₁ ^ 2) * (2 * t₂) - (2 * t₁) * (1 - t₂ ^ 2)) * w₃ * w₄
        + ((1 - t₂ ^ 2) * (2 * t₃) - (2 * t₂) * (1 - t₃ ^ 2)) * w₄ * w₁
        + ((1 - t₃ ^ 2) * (2 * t₄) - (2 * t₃) * (1 - t₄ ^ 2)) * w₁ * w₂
        + ((1 - t₄ ^ 2) * (2 * t₁) - (2 * t₄) * (1 - t₁ ^ 2)) * w₂ * w₃;
    let K2_num := -4 * (t₁ - t₃) * (t₂ - t₄)
        * (t₁ * t₂ * t₃ - t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₁ - t₂ * t₃ * t₄ - t₂ + t₃ - t₄);
    let f₁ := w₄ * (t₂ - t₁) * (t₃ - t₂) + w₂ * (t₄ - t₃) * (t₄ - t₁);
    let f₂ := (t₂ - t₁) * (t₄ - t₃) + (t₃ - t₂) * (t₄ - t₁);
    let f₃ := w₃ * (t₂ - t₁) * (t₄ - t₁) + w₁ * (t₃ - t₂) * (t₄ - t₃);
    K2_shoelace = K2_num ∧
    4 * K2_shoelace ^ 2 = 64 * f₁ * f₂ * f₃ := by
  dsimp only
  have hshoe :
      ((1 - t₁ ^ 2) * (2 * t₂) - (2 * t₁) * (1 - t₂ ^ 2)) * (1 + t₃ ^ 2) * (1 + t₄ ^ 2)
      + ((1 - t₂ ^ 2) * (2 * t₃) - (2 * t₂) * (1 - t₃ ^ 2)) * (1 + t₄ ^ 2) * (1 + t₁ ^ 2)
      + ((1 - t₃ ^ 2) * (2 * t₄) - (2 * t₃) * (1 - t₄ ^ 2)) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2)
      + ((1 - t₄ ^ 2) * (2 * t₁) - (2 * t₄) * (1 - t₁ ^ 2)) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)
      = -4 * (t₁ - t₃) * (t₂ - t₄)
          * (t₁ * t₂ * t₃ - t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₁ - t₂ * t₃ * t₄ - t₂ + t₃ - t₄) := by grind
  have hf1 : (1 + t₄ ^ 2) * (t₂ - t₁) * (t₃ - t₂) + (1 + t₂ ^ 2) * (t₄ - t₃) * (t₄ - t₁)
      = (t₂ - t₄) * (t₁ * t₂ * t₃ - t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₁ - t₂ * t₃ * t₄ - t₂ + t₃ - t₄) := by grind
  have hf2 : (t₂ - t₁) * (t₄ - t₃) + (t₃ - t₂) * (t₄ - t₁) = (t₃ - t₁) * (t₄ - t₂) := by grind
  have hf3 : (1 + t₃ ^ 2) * (t₂ - t₁) * (t₄ - t₁) + (1 + t₁ ^ 2) * (t₃ - t₂) * (t₄ - t₃)
      = (t₁ - t₃) * (t₁ * t₂ * t₃ - t₁ * t₂ * t₄ + t₁ * t₃ * t₄ + t₁ - t₂ * t₃ * t₄ - t₂ + t₃ - t₄) := by grind
  refine ⟨hshoe, ?_⟩
  rw [hshoe, hf1, hf2, hf3]; grind

/-- **Theorem 17** (`cyclic_quadrilateral_isoperimetric_square_max`):
    Exact 4-variable cyclic quadrilateral isoperimetric SOS deficit (setting `X_i = 2*(s - side_i) ≥ 0`
    so `∑ X_i = 2*(a+b+c+d)` and `∏ X_i = 16*K^2`):
    `(X₁ + X₂ + X₃ + X₄)^4 - 256*X₁*X₂*X₃*X₄
     = (X₁ + X₂ - X₃ - X₄)^2 * ((X₁ + X₂ + X₃ + X₄)^2 + 4*(X₁ + X₂)*(X₃ + X₄))
       + 16*(X₁ - X₂)^2*(X₃ + X₄)^2 + 64*X₁*X₂*(X₃ - X₄)^2 ≥ 0`,
    certifying `16*K ≤ (a + b + c + d)^2` with exact biconditional equality iff `X₁ = X₂ ∧ X₂ = X₃ ∧ X₃ = X₄`. -/
theorem cyclic_quadrilateral_isoperimetric_square_max (X₁ X₂ X₃ X₄ : Int)
    (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂) (h3 : 0 ≤ X₃) (h4 : 0 ≤ X₄) :
    (X₁ + X₂ + X₃ + X₄) ^ 4 - 256 * X₁ * X₂ * X₃ * X₄
      = (X₁ + X₂ - X₃ - X₄) ^ 2 * ((X₁ + X₂ + X₃ + X₄) ^ 2 + 4 * (X₁ + X₂) * (X₃ + X₄))
        + 16 * (X₁ - X₂) ^ 2 * (X₃ + X₄) ^ 2
        + 64 * X₁ * X₂ * (X₃ - X₄) ^ 2 ∧
    256 * X₁ * X₂ * X₃ * X₄ ≤ (X₁ + X₂ + X₃ + X₄) ^ 4 ∧
    ((X₁ + X₂ + X₃ + X₄) ^ 4 = 256 * X₁ * X₂ * X₃ * X₄ ↔ X₁ = X₂ ∧ X₂ = X₃ ∧ X₃ = X₄) := by
  have hid : (X₁ + X₂ + X₃ + X₄) ^ 4 - 256 * X₁ * X₂ * X₃ * X₄
      = (X₁ + X₂ - X₃ - X₄) ^ 2 * ((X₁ + X₂ + X₃ + X₄) ^ 2 + 4 * (X₁ + X₂) * (X₃ + X₄))
        + 16 * (X₁ - X₂) ^ 2 * (X₃ + X₄) ^ 2
        + 64 * X₁ * X₂ * (X₃ - X₄) ^ 2 := by grind
  have ht1 : 0 ≤ (X₁ + X₂ - X₃ - X₄) ^ 2 * ((X₁ + X₂ + X₃ + X₄) ^ 2 + 4 * (X₁ + X₂) * (X₃ + X₄)) :=
    Int.mul_nonneg (sq_nonneg_int _) (by
      have ha := sq_nonneg_int (X₁ + X₂ + X₃ + X₄)
      have hb := Int.mul_nonneg (by omega : 0 ≤ 4 * (X₁ + X₂)) (by omega : 0 ≤ X₃ + X₄)
      omega)
  have ht2 : 0 ≤ 16 * (X₁ - X₂) ^ 2 * (X₃ + X₄) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) (sq_nonneg_int _)
  have ht3 : 0 ≤ 64 * X₁ * X₂ * (X₃ - X₄) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2) (sq_nonneg_int _)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hz1 : (X₁ + X₂ - X₃ - X₄) ^ 2 * ((X₁ + X₂ + X₃ + X₄) ^ 2 + 4 * (X₁ + X₂) * (X₃ + X₄)) = 0 := by omega
    have hz2 : 16 * (X₁ - X₂) ^ 2 * (X₃ + X₄) ^ 2 = 0 := by omega
    have hz3 : 64 * X₁ * X₂ * (X₃ - X₄) ^ 2 = 0 := by omega
    by_cases hsum0 : X₁ + X₂ + X₃ + X₄ = 0
    · omega
    · have hsum_pos : 0 < X₁ + X₂ + X₃ + X₄ := by omega
      have hfac_pos : 0 < (X₁ + X₂ + X₃ + X₄) ^ 2 + 4 * (X₁ + X₂) * (X₃ + X₄) := by
        have ha : 0 < (X₁ + X₂ + X₃ + X₄) ^ 2 := pos_pow_int _ hsum_pos 2
        have hb := Int.mul_nonneg (by omega : 0 ≤ 4 * (X₁ + X₂)) (by omega : 0 ≤ X₃ + X₄)
        omega
      have hsq1 : (X₁ + X₂ - X₃ - X₄) ^ 2 = 0 := by
        by_cases h0 : (X₁ + X₂ - X₃ - X₄) ^ 2 = 0
        · exact h0
        · have hpos : 0 < (X₁ + X₂ - X₃ - X₄) ^ 2 := by have := sq_nonneg_int (X₁ + X₂ - X₃ - X₄); omega
          have := Int.mul_pos hpos hfac_pos; omega
      have hbal : X₁ + X₂ = X₃ + X₄ := by
        have e := sq_eq_zero_int hsq1; omega
      have h34_pos : 0 < X₃ + X₄ := by omega
      have h34_sq : 0 < (X₃ + X₄) ^ 2 := pos_pow_int _ h34_pos 2
      have hsq2 : (X₁ - X₂) ^ 2 = 0 := by
        by_cases h0 : (X₁ - X₂) ^ 2 = 0
        · exact h0
        · have hpos : 0 < 16 * (X₁ - X₂) ^ 2 := by
            have hp : 0 < (X₁ - X₂) ^ 2 := by have := sq_nonneg_int (X₁ - X₂); omega
            omega
          have := Int.mul_pos hpos h34_sq; omega
      have h12 : X₁ = X₂ := by have e := sq_eq_zero_int hsq2; omega
      have h1_pos : 0 < X₁ := by omega
      have h2_pos : 0 < X₂ := by omega
      have h64_pos : 0 < 64 * X₁ * X₂ := Int.mul_pos (by omega) h2_pos
      have hsq3 : (X₃ - X₄) ^ 2 = 0 := by
        by_cases h0 : (X₃ - X₄) ^ 2 = 0
        · exact h0
        · have hpos : 0 < (X₃ - X₄) ^ 2 := by have := sq_nonneg_int (X₃ - X₄); omega
          have := Int.mul_pos h64_pos hpos; omega
      have h34 : X₃ = X₄ := by have e := sq_eq_zero_int hsq3; omega
      omega
  · rintro ⟨rfl, rfl, rfl⟩; grind

-- ============================================================================
-- SECTION 5: Cayley-Menger 2D/3D Determinants, Disphenoid Isoperimetric
-- & Orthocentric Tetrahedron Geometry (Theorems 18-22)
-- ============================================================================

/-- Explicit `2 × 2` determinant on `Int`. -/
def det2 (a b c d : Int) : Int :=
  a * d - b * c

/-- Explicit `3 × 3` determinant on `Int` by first-row cofactor expansion. -/
def det3 (m : Nat → Nat → Int) : Int :=
  m 0 0 * det2 (m 1 1) (m 1 2) (m 2 1) (m 2 2)
  - m 0 1 * det2 (m 1 0) (m 1 2) (m 2 0) (m 2 2)
  + m 0 2 * det2 (m 1 0) (m 1 1) (m 2 0) (m 2 1)

/-- Minor submatrix obtained by deleting row `0` and column `c`. -/
def minor0 (m : Nat → Nat → Int) (c : Nat) (i j : Nat) : Int :=
  m (i + 1) (if j < c then j else j + 1)

/-- Explicit `4 × 4` determinant on `Int` by first-row cofactor expansion. -/
def det4 (m : Nat → Nat → Int) : Int :=
  m 0 0 * det3 (minor0 m 0)
  - m 0 1 * det3 (minor0 m 1)
  + m 0 2 * det3 (minor0 m 2)
  - m 0 3 * det3 (minor0 m 3)

/-- Explicit `5 × 5` determinant on `Int` by first-row cofactor expansion. -/
def det5 (m : Nat → Nat → Int) : Int :=
  m 0 0 * det4 (minor0 m 0)
  - m 0 1 * det4 (minor0 m 1)
  + m 0 2 * det4 (minor0 m 2)
  - m 0 3 * det4 (minor0 m 3)
  + m 0 4 * det4 (minor0 m 4)

/-- `4 × 4` Cayley-Menger matrix for triangle with squared edge lengths `A, B, C`. -/
def cm2Mat (A B C : Int) (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 0
  | 0, _ => 1
  | _, 0 => 1
  | 1, 2 => C | 2, 1 => C
  | 1, 3 => B | 3, 1 => B
  | 2, 3 => A | 3, 2 => A
  | _, _ => 0

/-- `5 × 5` Cayley-Menger matrix for a tetrahedron with squared edge lengths
    `d01, d02, d03` (at vertex 0) and opposite edges `d23, d13, d12`. -/
def cm3Mat (d01 d02 d03 d23 d13 d12 : Int) (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 0
  | 0, _ => 1
  | _, 0 => 1
  | 1, 2 => d01 | 2, 1 => d01
  | 1, 3 => d02 | 3, 1 => d02
  | 1, 4 => d03 | 4, 1 => d03
  | 2, 3 => d12 | 3, 2 => d12
  | 2, 4 => d13 | 4, 2 => d13
  | 3, 4 => d23 | 4, 3 => d23
  | _, _ => 0

/-- **Theorem 18** (`cayley_menger_2d_heron_determinant`):
    Exact `4 × 4` Cayley-Menger determinant for a 2-simplex (triangle) with squared edges `A, B, C`:
    `-det4 (cm2Mat A B C) = heronSq A B C = 2*A*B + 2*B*C + 2*C*A - A^2 - B^2 - C^2 = 16*Δ^2`. -/
theorem cayley_menger_2d_heron_determinant (A B C : Int) :
    -det4 (cm2Mat A B C) = heronSq A B C := by
  simp only [det4, det3, det2, minor0, cm2Mat, heronSq]
  grind

/-- **Theorem 19** (`cayley_menger_3d_disphenoid_volume`):
    Exact `5 × 5` Tartaglia-Euler-Cayley-Menger determinant for any disphenoid (isosceles tetrahedron)
    with opposite squared edges `(A, B, C)`:
    `det5 (cm3Mat A B C A B C) = 4*(B + C - A)*(C + A - B)*(A + B - C) = 288*V^2`,
    certifying `72*V^2 = u*v*w` where `u = B + C - A`, `v = C + A - B`, `w = A + B - C`. -/
theorem cayley_menger_3d_disphenoid_volume (A B C : Int) :
    det5 (cm3Mat A B C A B C) = 4 * (B + C - A) * (C + A - B) * (A + B - C) := by
  simp only [det5, det4, det3, det2, minor0, cm3Mat]
  grind

/-- **Theorem 20** (`cubic_amgm_exact_sos_deficit`):
    Exact 3-variable cubic AM-GM SOS identity:
    `2*((X + Y + Z)^3 - 27*X*Y*Z)
     = (X + Y + Z)*((X - Y)^2 + (Y - Z)^2 + (Z - X)^2)
       + 6*(Z*(X - Y)^2 + X*(Y - Z)^2 + Y*(Z - X)^2) ≥ 0`
    for all `X, Y, Z ≥ 0`, with exact biconditional equality iff `X = Y ∧ Y = Z` whenever `0 < X + Y + Z`. -/
theorem cubic_amgm_exact_sos_deficit (X Y Z : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    2 * ((X + Y + Z) ^ 3 - 27 * X * Y * Z)
      = (X + Y + Z) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2)
        + 6 * (Z * (X - Y) ^ 2 + X * (Y - Z) ^ 2 + Y * (Z - X) ^ 2) ∧
    27 * X * Y * Z ≤ (X + Y + Z) ^ 3 ∧
    (0 < X + Y + Z → ((X + Y + Z) ^ 3 = 27 * X * Y * Z ↔ X = Y ∧ Y = Z)) := by
  have hid : 2 * ((X + Y + Z) ^ 3 - 27 * X * Y * Z)
      = (X + Y + Z) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2)
        + 6 * (Z * (X - Y) ^ 2 + X * (Y - Z) ^ 2 + Y * (Z - X) ^ 2) := by grind
  have hsq1 := sq_nonneg_int (X - Y)
  have hsq2 := sq_nonneg_int (Y - Z)
  have hsq3 := sq_nonneg_int (Z - X)
  have ht1 : 0 ≤ (X + Y + Z) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) :=
    Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ Z * (X - Y) ^ 2 := Int.mul_nonneg hZ hsq1
  have ht3 : 0 ≤ X * (Y - Z) ^ 2 := Int.mul_nonneg hX hsq2
  have ht4 : 0 ≤ Y * (Z - X) ^ 2 := Int.mul_nonneg hY hsq3
  refine ⟨hid, by omega, ?_⟩
  intro hpos
  constructor
  · intro heq
    have hprod0 : (X + Y + Z) * ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) = 0 := by omega
    have hsum0 : (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2 = 0 := by
      by_cases h0 : (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2 = 0
      · exact h0
      · have := Int.mul_pos hpos (by omega : 0 < (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2); omega
    have e1 := sq_eq_zero_int (by omega : (X - Y) ^ 2 = 0)
    have e2 := sq_eq_zero_int (by omega : (Y - Z) ^ 2 = 0)
    omega
  · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 21** (`disphenoid_isoperimetric_deficit`):
    Exact cleared disphenoid isoperimetric inequality (`A_tot^6 ≥ 139968 * V^4`, i.e.
    `A_tot^3 ≥ 216*sqrt(3)*V^2`) for any acute-face disphenoid with `u = B+C-A > 0`,
    `v = C+A-B > 0`, `w = A+B-C > 0` (`A_tot^2 = u*v + v*w + w*u`, `72*V^2 = u*v*w`):
    `27 * (u*v*w)^2 ≤ (u*v + v*w + w*u)^3`, with equality iff `u = v ∧ v = w` (regular tetrahedron!). -/
theorem disphenoid_isoperimetric_deficit (u v w : Int) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    27 * (u * v * w) ^ 2 ≤ (u * v + v * w + w * u) ^ 3 ∧
    ((u * v + v * w + w * u) ^ 3 = 27 * (u * v * w) ^ 2 ↔ u = v ∧ v = w) := by
  have huv : 0 < u * v := Int.mul_pos hu hv
  have hvw : 0 < v * w := Int.mul_pos hv hw
  have hwu : 0 < w * u := Int.mul_pos hw hu
  have hc := cubic_amgm_exact_sos_deficit (u * v) (v * w) (w * u) (by omega) (by omega) (by omega)
  have hprod : 27 * (u * v) * (v * w) * (w * u) = 27 * (u * v * w) ^ 2 := by grind
  have hle : 27 * (u * v * w) ^ 2 ≤ (u * v + v * w + w * u) ^ 3 := by
    have h2 := hc.2.1; rw [hprod] at h2; exact h2
  refine ⟨hle, ?_⟩
  have hiff := hc.2.2 (by omega)
  rw [hprod] at hiff
  constructor
  · intro heq
    have ⟨h1, h2⟩ := hiff.mp heq
    have huw : u = w := by
      by_cases h : u = w
      · exact h
      · have : (u - w) * v = 0 := by grind
        have hne : (u - w) * v ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
        exact absurd this hne
    have hvu : v = u := by
      by_cases h : v = u
      · exact h
      · have : (v - u) * w = 0 := by grind
        have hne : (v - u) * w ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
        exact absurd this hne
    omega
  · rintro ⟨rfl, rfl⟩; grind

/-- **Theorem 22** (`orthocentric_tetrahedron_cayley_menger`):
    Exact `5 × 5` Cayley-Menger determinant for any orthocentric tetrahedron
    (`d01 + d23 = d02 + d13 = d03 + d12 = K` in squared edge lengths):
    (i) `det5 (cm3Mat l₁ l₂ l₃ (K - l₁) (K - l₂) (K - l₃))
         = 2*(4*l₁*l₂*l₃ - K*(l₁ + l₂ + l₃)^2 + 2*K^2*(l₁ + l₂ + l₃) - K^3)`;
    (ii) Regular tetrahedron specialization `l₁ = l₂ = l₃ = S`, `K = 2*S`: `288*V^2 = 4*S^3` (`V^2 = S^3/72`). -/
theorem orthocentric_tetrahedron_cayley_menger (K l₁ l₂ l₃ S : Int) :
    det5 (cm3Mat l₁ l₂ l₃ (K - l₁) (K - l₂) (K - l₃))
      = 2 * (4 * l₁ * l₂ * l₃ - K * (l₁ + l₂ + l₃) ^ 2 + 2 * K ^ 2 * (l₁ + l₂ + l₃) - K ^ 3) ∧
    det5 (cm3Mat S S S (2 * S - S) (2 * S - S) (2 * S - S)) = 4 * S ^ 3 := by
  have hgen : ∀ K' a b c : Int,
      det5 (cm3Mat a b c (K' - a) (K' - b) (K' - c))
        = 2 * (4 * a * b * c - K' * (a + b + c) ^ 2 + 2 * K' ^ 2 * (a + b + c) - K' ^ 3) := by
    intro K' a b c
    simp only [det5, det4, det3, det2, minor0, cm3Mat]; grind
  refine ⟨hgen K l₁ l₂ l₃, ?_⟩
  rw [hgen (2 * S) S S S]; grind

-- ============================================================================
-- SECTION 6: Gram-Cayley-Menger Bridge, Negative Type & Parametric Disphenoid
-- (Theorems 23-26)
-- ============================================================================

/-- Symmetric `3 × 3` Gram matrix from entries `g11, g22, g33, g12, g13, g23`. -/
def gram3Mat (g11 g22 g33 g12 g13 g23 : Int) (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => g11 | 0, 1 => g12 | 0, 2 => g13
  | 1, 0 => g12 | 1, 1 => g22 | 1, 2 => g23
  | 2, 0 => g13 | 2, 1 => g23 | 2, 2 => g33
  | _, _ => 0

/-- `3 × 3` Cayley-Menger matrix for a 1-simplex of squared length `d01`. -/
def cm1Mat (d01 : Int) (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 0
  | 0, _ => 1
  | _, 0 => 1
  | 1, 2 => d01 | 2, 1 => d01
  | _, _ => 0

/-- **Theorem 23** (`cayley_menger_gram_bridge_1d_2d_3d`):
    Exact Cayley-Menger-to-Gram determinant bridge `det(CM_n) = (-1)^(n+1) * 2^n * det(G_n)`
    for `n = 1` (segment), `n = 2` (triangle), and `n = 3` (tetrahedron) from inner products
    `g_ij = <v_i, v_j>` (`d0i = g_ii`, `dij = g_ii + g_jj - 2*g_ij`):
    (i) `det3 (cm1Mat g11) = 2 * g11`;
    (ii) `det4 (cm2Mat (g11 + g22 - 2*g12) g22 g11) = -4 * det2 g11 g12 g12 g22`;
    (iii) `det5 (cm3Mat g11 g22 g33 (g22 + g33 - 2*g23) (g11 + g33 - 2*g13) (g11 + g22 - 2*g12))
           = 8 * det3 (gram3Mat g11 g22 g33 g12 g13 g23)`. -/
theorem cayley_menger_gram_bridge_1d_2d_3d (g11 g22 g33 g12 g13 g23 : Int) :
    det3 (cm1Mat g11) = 2 * g11 ∧
    det4 (cm2Mat (g11 + g22 - 2 * g12) g22 g11) = -4 * det2 g11 g12 g12 g22 ∧
    det5 (cm3Mat g11 g22 g33 (g22 + g33 - 2 * g23) (g11 + g33 - 2 * g13) (g11 + g22 - 2 * g12))
      = 8 * det3 (gram3Mat g11 g22 g33 g12 g13 g23) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [det3, det2, cm1Mat]; grind
  · simp only [det4, det3, det2, minor0, cm2Mat]; grind
  · simp only [det5, det4, det3, det2, minor0, cm3Mat, gram3Mat]; grind

/-- **Theorem 24** (`all_N_euclidean_distance_matrix_negative_type`):
    Exact all-`N` Schoenberg-Menger negative-type quadratic-form identity for any `N` coordinates
    `x : Nat → Int` and any zero-sum weight vector `w : Nat → Int` (`sum1 w N = 0`):
    `∑_{i=1}^N ∑_{j=1}^N w_i * w_j * (x_i - x_j)^2 = -2 * (∑_{i=1}^N w_i * x_i)^2 ≤ 0`,
    proving every 1D Euclidean distance matrix (and hence every Euclidean distance matrix by coordinate
    summation) is conditionally negative semidefinite on the zero-sum hyperplane. -/
theorem all_N_euclidean_distance_matrix_negative_type (x w : Nat → Int) (N : Nat)
    (hsum0 : sum1 w N = 0) :
    sum1 (fun i => sum1 (fun j => w i * w j * (x i - x j) ^ 2) N) N
      = -2 * (sum1 (fun i => w i * x i) N) ^ 2 ∧
    sum1 (fun i => sum1 (fun j => w i * w j * (x i - x j) ^ 2) N) N ≤ 0 := by
  have hexp : ∀ n : Nat,
      sum1 (fun i => sum1 (fun j => w i * w j * (x i - x j) ^ 2) N) n
        = sum1 (fun i => w i * x i ^ 2) n * sum1 w N
          - 2 * sum1 (fun i => w i * x i) n * sum1 (fun j => w j * x j) N
          + sum1 w n * sum1 (fun j => w j * x j ^ 2) N := by
    intro n
    induction n with
    | zero => simp [sum1]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sum1, ihr]
      have hrow : ∀ m : Nat,
          sum1 (fun j => w (r + 1) * w j * (x (r + 1) - x j) ^ 2) m
            = w (r + 1) * x (r + 1) ^ 2 * sum1 w m
              - 2 * (w (r + 1) * x (r + 1)) * sum1 (fun j => w j * x j) m
              + w (r + 1) * sum1 (fun j => w j * x j ^ 2) m := by
        intro m
        induction m with
        | zero => simp [sum1]
        | succ t iht => rw [sum1, sum1, sum1, sum1, iht]; grind
      rw [hrow N]; grind
  have hN := hexp N
  rw [hsum0] at hN
  have hid : sum1 (fun i => sum1 (fun j => w i * w j * (x i - x j) ^ 2) N) N
      = -2 * (sum1 (fun i => w i * x i) N) ^ 2 := by grind
  have hsq : 0 ≤ (sum1 (fun i => w i * x i) N) ^ 2 := sq_nonneg_int _
  exact ⟨hid, by omega⟩

/-- **Theorem 25** (`all_N_simplex_barycentric_circumradius_bound`):
    Exact all-`N` circumradius-to-pairwise-edge-sum inequality: if `N` planar points `(x_i, y_i)`
    lie inside a disc of squared radius `R2` centered at `(cx, cy)`
    (`(x_i - cx)^2 + (y_i - cy)^2 ≤ R2` for all `1 ≤ i ≤ N`), then
    `sumPairs ((x_i - x_j)^2 + (y_i - y_j)^2) N + (N*cx - S_x)^2 + (N*cy - S_y)^2 ≤ N^2 * R2`. -/
theorem all_N_simplex_barycentric_circumradius_bound (x y : Nat → Int) (cx cy R2 : Int) (N : Nat)
    (hin : ∀ i, 1 ≤ i → i ≤ N → (x i - cx) ^ 2 + (y i - cy) ^ 2 ≤ R2) :
    sumPairs (fun i j => (x i - x j) ^ 2 + (y i - y j) ^ 2) N
      + ((N : Int) * cx - sum1 x N) ^ 2 + ((N : Int) * cy - sum1 y N) ^ 2
      ≤ (N : Int) ^ 2 * R2 := by
  have hid := (all_N_median_apollonius_centroid_identity x y cx cy N).1
  have hsum_le : sum1 (fun i => (x i - cx) ^ 2 + (y i - cy) ^ 2) N ≤ (N : Int) * R2 := by
    rw [← sum1_const R2 N]
    exact sum1_le N hin
  have hmul : (N : Int) * sum1 (fun i => (x i - cx) ^ 2 + (y i - cy) ^ 2) N ≤ (N : Int) * ((N : Int) * R2) :=
    Int.mul_le_mul_of_nonneg_left hsum_le (by omega)
  have hN2 : (N : Int) * ((N : Int) * R2) = (N : Int) ^ 2 * R2 := by grind
  omega

/-- **Theorem 26** (`disphenoid_tau_family_regular_minimum`):
    Exact parametric 1-parameter disphenoid family with opposite edges `(q, q, p)` (`τ = p/q ∈ (0, sqrt(2))`,
    i.e. `0 < p`, `0 < q`, `p^2 < 2*q^2`), where `A_tot^2 = p^2*(4*q^2 - p^2)` and
    `72*V^2 = p^4*(2*q^2 - p^2)`:
    (i) Exact cleared isoperimetric excess factorization:
        `(p^2*(4*q^2 - p^2))^3 - 27*(p^4*(2*q^2 - p^2))^2 = 4*p^6*(p - q)^2*(p + q)^2*(16*q^2 - 7*p^2) ≥ 0`;
    (ii) Unique global minimum at the regular tetrahedron `p = q` (`τ = 1`):
         `(p^2*(4*q^2 - p^2))^3 = 27*(p^4*(2*q^2 - p^2))^2 ↔ p = q`. -/
theorem disphenoid_tau_family_regular_minimum (p q : Int) (hp : 0 < p) (hq : 0 < q)
    (hdom : p ^ 2 < 2 * q ^ 2) :
    let A2 := p ^ 2 * (4 * q ^ 2 - p ^ 2);
    let V72 := p ^ 4 * (2 * q ^ 2 - p ^ 2);
    A2 ^ 3 - 27 * V72 ^ 2 = 4 * p ^ 6 * (p - q) ^ 2 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2) ∧
    27 * V72 ^ 2 ≤ A2 ^ 3 ∧
    (A2 ^ 3 = 27 * V72 ^ 2 ↔ p = q) := by
  dsimp only
  have hid : (p ^ 2 * (4 * q ^ 2 - p ^ 2)) ^ 3 - 27 * (p ^ 4 * (2 * q ^ 2 - p ^ 2)) ^ 2
      = 4 * p ^ 6 * (p - q) ^ 2 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2) := by grind
  have hp6 : 0 < p ^ 6 := pos_pow_int p hp 6
  have hpq2 : 0 < (p + q) ^ 2 := pos_pow_int (p + q) (by omega) 2
  have hq2 : 0 < q ^ 2 := pos_pow_int q hq 2
  have hfac_pos : 0 < 16 * q ^ 2 - 7 * p ^ 2 := by omega
  have hcoeff : 0 < 4 * p ^ 6 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hp6) hpq2) hfac_pos
  have hrew : 4 * p ^ 6 * (p - q) ^ 2 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2)
      = (4 * p ^ 6 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2)) * (p - q) ^ 2 := by grind
  have hnn : 0 ≤ (4 * p ^ 6 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2)) * (p - q) ^ 2 :=
    Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hprod0 : (4 * p ^ 6 * (p + q) ^ 2 * (16 * q ^ 2 - 7 * p ^ 2)) * (p - q) ^ 2 = 0 := by omega
    have hsq0 : (p - q) ^ 2 = 0 := by
      by_cases h0 : (p - q) ^ 2 = 0
      · exact h0
      · have hpos : 0 < (p - q) ^ 2 := by have := sq_nonneg_int (p - q); omega
        have := Int.mul_pos hcoeff hpos; omega
    have e := sq_eq_zero_int hsq0
    omega
  · intro heq; subst heq; grind

end BlundonPedoeCayleyMengerGeometry
