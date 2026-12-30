import Mathlib

/-!
# DuplicationCoreV6 — Core lemmas for deterministic `8^s · poly(s, L, B)` duplication

This file formalizes the three non-trivial core lemmas of the deterministic theta
duplication theorem (`theta.tex`, pp. 3–6):

1. `bfs_near_minimizer_strict_descent` — exact parallelogram identity, midpoint descent,
   and distinctness mod `2mℤ^s` of points with excess `< m^2 / 2` (with the `z_±` identity).
2. `pivot_lemma_quad_s2` — Gaussian Fourier coefficient decay, cube tail bound, Lagrange
   interpolation, contour remainder, small-value measure bound, and Walsh isolation.
3. `blaschke_harnack_stability` — Blaschke-factor and product lower bounds, Harnack factor
   `13` on `|z| ≤ 3/4 < 7/8`, and the exact quantitative inverse bound (Eq. 6).

No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/

namespace DbSp2sP1.DuplicationCoreV6

open scoped BigOperators
open MeasureTheory Filter Metric Set
open Polynomial Finset

noncomputable section

/-! ## Part 1: BFS near-minimizer strict descent via the parallelogram identity -/

section QuadraticForms

variable {s : ℕ}

/-- The quadratic form `Q_Y(x) = xᵀ Y x = ∑ i, ∑ j, x i * Y i j * x j`. -/
def quadForm (Y : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * Y i j * x j

/-- The real embedding of an integer vector. -/
def ofInt (k : Fin s → ℤ) : Fin s → ℝ := fun i => (k i : ℝ)

/-- Points in the coset `Λ_a = a/2 + ℤ^s`. -/
def cosetPoint (a k : Fin s → ℤ) : Fin s → ℝ :=
  fun i => (a i : ℝ) / 2 + (k i : ℝ)

/-- Coordinatewise half of a real vector. -/
def halfVec (x : Fin s → ℝ) : Fin s → ℝ := fun i => x i / 2

/-- Midpoint `(x + y)/2` of two real vectors. -/
def midpoint (x y : Fin s → ℝ) : Fin s → ℝ := halfVec (x + y)

lemma quadForm_smul (Y : Matrix (Fin s) (Fin s) ℝ) (c : ℝ) (v : Fin s → ℝ) :
    quadForm Y (c • v) = c ^ 2 * quadForm Y v := by
  unfold quadForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact parallelogram identity for the quadratic form `Q_Y(x) = xᵀ Y x`. -/
lemma quadForm_parallelogram (Y : Matrix (Fin s) (Fin s) ℝ) (u v : Fin s → ℝ) :
    quadForm Y (u + v) + quadForm Y (u - v) = 2 * quadForm Y u + 2 * quadForm Y v := by
  have hterm : ∀ i : Fin s,
      (∑ j : Fin s, (u + v) i * Y i j * (u + v) j) +
        (∑ j : Fin s, (u - v) i * Y i j * (u - v) j) =
      2 * (∑ j : Fin s, u i * Y i j * u j) +
        2 * (∑ j : Fin s, v i * Y i j * v j) := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  calc quadForm Y (u + v) + quadForm Y (u - v)
      = ∑ i : Fin s, ((∑ j : Fin s, (u + v) i * Y i j * (u + v) j) +
          (∑ j : Fin s, (u - v) i * Y i j * (u - v) j)) := by
            unfold quadForm
            rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin s, (2 * (∑ j : Fin s, u i * Y i j * u j) +
          2 * (∑ j : Fin s, v i * Y i j * v j)) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = 2 * (∑ i : Fin s, ∑ j : Fin s, u i * Y i j * u j) +
        2 * (∑ i : Fin s, ∑ j : Fin s, v i * Y i j * v j) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]

/-- Midpoint decomposition identity:
`Q(x - t) + Q(y - t) = 2 Q(midpoint x y - t) + 2 Q(halfVec (x - y))`. -/
lemma midpoint_sum_identity (Y : Matrix (Fin s) (Fin s) ℝ) (t x y : Fin s → ℝ) :
    quadForm Y (x - t) + quadForm Y (y - t) =
      2 * quadForm Y (midpoint x y - t) + 2 * quadForm Y (halfVec (x - y)) := by
  have hx : x - t = (midpoint x y - t) + halfVec (x - y) := by
    ext i
    simp only [midpoint, halfVec, Pi.add_apply, Pi.sub_apply]
    ring
  have hy : y - t = (midpoint x y - t) - halfVec (x - y) := by
    ext i
    simp only [midpoint, halfVec, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hx, hy, quadForm_parallelogram]

/-- `IsSubTwoMul p q m v` means `p - q = 2m v` coordinatewise. -/
def IsSubTwoMul (p q : Fin s → ℤ) (m : ℕ) (v : Fin s → ℤ) : Prop :=
  ∀ i, p i - q i = 2 * (m : ℤ) * v i

/-- Difference of two coset points is the real embedding of the index difference. -/
lemma cosetPoint_sub (a p q : Fin s → ℤ) :
    cosetPoint a p - cosetPoint a q = ofInt (fun i => p i - q i) := by
  ext i
  simp only [Pi.sub_apply, cosetPoint, ofInt]
  push_cast
  ring

/-- The midpoint of two coset points whose indices differ by `2m v` is again in `Λ_a`. -/
lemma midpoint_mem_coset (a p q v : Fin s → ℤ) (m : ℕ)
    (hsub : IsSubTwoMul p q m v) :
    midpoint (cosetPoint a p) (cosetPoint a q) =
      cosetPoint a (fun i => q i + (m : ℤ) * v i) := by
  ext i
  have hi : p i = q i + 2 * (m : ℤ) * v i := by linarith [hsub i]
  simp only [midpoint, halfVec, Pi.add_apply, cosetPoint]
  rw [hi]
  push_cast
  ring

/-- Exact midpoint descent identity in coset coordinates. -/
lemma midpoint_sum_identity_coset (Y : Matrix (Fin s) (Fin s) ℝ) (t : Fin s → ℝ)
    (a p q v : Fin s → ℤ) (m : ℕ) (hsub : IsSubTwoMul p q m v) :
    quadForm Y (cosetPoint a p - t) + quadForm Y (cosetPoint a q - t) =
      2 * quadForm Y (midpoint (cosetPoint a p) (cosetPoint a q) - t)
        + 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
  have hxy : cosetPoint a p - cosetPoint a q = (2 * (m : ℝ)) • ofInt v := by
    ext i
    have hi := hsub i
    have hi' : (p i : ℝ) - (q i : ℝ) = 2 * (m : ℝ) * (v i : ℝ) := by
      exact_mod_cast hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cosetPoint, ofInt]
    linarith
  have hhalf : halfVec (cosetPoint a p - cosetPoint a q) = (m : ℝ) • ofInt v := by
    rw [hxy]
    ext i
    simp only [halfVec, Pi.smul_apply, smul_eq_mul]
    ring
  have h := midpoint_sum_identity Y t (cosetPoint a p) (cosetPoint a q)
  rw [h, hhalf, quadForm_smul]
  ring

/-- Excess `D_a(x) = Q(x - t) - d` above a lower bound `d` for the distance. -/
def excess (Y : Matrix (Fin s) (Fin s) ℝ) (t : Fin s → ℝ) (d : ℝ) (x : Fin s → ℝ) : ℝ :=
  quadForm Y (x - t) - d

/-- Main BFS near-minimizer strict descent lemma (general `m ≥ 1`). -/
theorem bfs_near_minimizer_strict_descent
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (a : Fin s → ℤ) (t : Fin s → ℝ) (d lam : ℝ)
    (hlam_nonneg : 0 ≤ lam)
    (hlam_ge : Real.sqrt 3 / 2 ≤ lam)
    (hlam : ∀ k : Fin s → ℤ, k ≠ 0 → lam ≤ quadForm Y (ofInt k))
    (p q v : Fin s → ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hv : v ≠ 0) (hsub : IsSubTwoMul p q m v)
    (hd : ∀ k : Fin s → ℤ, d ≤ quadForm Y (cosetPoint a k - t)) :
    let x := cosetPoint a p
    let y := cosetPoint a q
    let z := midpoint x y
    (∃ k : Fin s → ℤ, z = cosetPoint a k) ∧
    quadForm Y (z - t) =
        (quadForm Y (x - t) + quadForm Y (y - t)) / 2
          - (m : ℝ) ^ 2 * quadForm Y (ofInt v) ∧
    quadForm Y (z - t) <
        (quadForm Y (x - t) + quadForm Y (y - t)) / 2 - 3 / 16 ∧
    quadForm Y (z - t) ≤
        max (quadForm Y (x - t)) (quadForm Y (y - t))
          - (m : ℝ) ^ 2 * Real.sqrt 3 / 2 ∧
    (quadForm Y (x - t) + quadForm Y (y - t)) / 2 - quadForm Y (z - t) ≥
        (m : ℝ) ^ 2 * lam / 4 ∧
    2 * d + (m : ℝ) ^ 2 * Real.sqrt 3 / 2 ≤
        quadForm Y (x - t) + quadForm Y (y - t) ∧
    excess Y t d x + excess Y t d y =
        2 * excess Y t d z + 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
  intro x y z
  have hzmem : z = cosetPoint a (fun i => q i + (m : ℤ) * v i) :=
    midpoint_mem_coset a p q v m hsub
  have hz : ∃ k : Fin s → ℤ, z = cosetPoint a k := ⟨_, hzmem⟩
  have hQv := hlam v hv
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hident := midpoint_sum_identity_coset Y t a p q v m hsub
  have hdecomp :
      quadForm Y (z - t) =
        (quadForm Y (x - t) + quadForm Y (y - t)) / 2
          - (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
    change quadForm Y (z - t) =
      (quadForm Y (cosetPoint a p - t) + quadForm Y (cosetPoint a q - t)) / 2
        - (m : ℝ) ^ 2 * quadForm Y (ofInt v)
    linarith
  have hsqrt3_gt : (3 / 16 : ℝ) < Real.sqrt 3 / 2 := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have hsq : (9 / 256 : ℝ) < (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h3]
      norm_num
    nlinarith [Real.sqrt_nonneg 3, hsq]
  have hlt3 : quadForm Y (z - t) <
      (quadForm Y (x - t) + quadForm Y (y - t)) / 2 - 3 / 16 := by
    rw [hdecomp]
    have hmQ : (3 / 16 : ℝ) < (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
      have hge : (0 : ℝ) ≤ quadForm Y (ofInt v) := le_trans hlam_nonneg hQv
      have hmQ1 : (3 / 16 : ℝ) < quadForm Y (ofInt v) := lt_of_lt_of_le hsqrt3_gt (le_trans hlam_ge hQv)
      nlinarith
    linarith
  have hlemax : quadForm Y (z - t) ≤
      max (quadForm Y (x - t)) (quadForm Y (y - t)) - (m : ℝ) ^ 2 * Real.sqrt 3 / 2 := by
    rw [hdecomp]
    have hmax : (quadForm Y (x - t) + quadForm Y (y - t)) / 2 ≤
        max (quadForm Y (x - t)) (quadForm Y (y - t)) := by
      have h1 := le_max_left (quadForm Y (x - t)) (quadForm Y (y - t))
      have h2 := le_max_right (quadForm Y (x - t)) (quadForm Y (y - t))
      linarith
    have hdrop : (m : ℝ) ^ 2 * Real.sqrt 3 / 2 ≤ (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
      have h1 : Real.sqrt 3 / 2 ≤ quadForm Y (ofInt v) := le_trans hlam_ge hQv
      have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
      nlinarith
    linarith
  have hdrop4 : (quadForm Y (x - t) + quadForm Y (y - t)) / 2 - quadForm Y (z - t) ≥
      (m : ℝ) ^ 2 * lam / 4 := by
    have h1 : (quadForm Y (x - t) + quadForm Y (y - t)) / 2 - quadForm Y (z - t) =
        (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by linarith
    rw [h1]
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * lam := mul_nonneg (sq_nonneg _) hlam_nonneg
    have h3 : (m : ℝ) ^ 2 * lam ≤ (m : ℝ) ^ 2 * quadForm Y (ofInt v) :=
      mul_le_mul_of_nonneg_left hQv (sq_nonneg _)
    linarith
  have hdsqrt : 2 * d + (m : ℝ) ^ 2 * Real.sqrt 3 / 2 ≤
      quadForm Y (x - t) + quadForm Y (y - t) := by
    have hdk : d ≤ quadForm Y (z - t) := by
      rw [hzmem]
      exact hd _
    have hstrong : 2 * d + (m : ℝ) ^ 2 * Real.sqrt 3 ≤
        quadForm Y (x - t) + quadForm Y (y - t) := by
      have hzle : 2 * d ≤ 2 * quadForm Y (z - t) := by linarith
      have hQ2 : (m : ℝ) ^ 2 * Real.sqrt 3 ≤ 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
        have h1 : Real.sqrt 3 / 2 ≤ quadForm Y (ofInt v) := le_trans hlam_ge hQv
        nlinarith
      linarith
    have hposm : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
    have hsqrt3_pos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hex :
      excess Y t d x + excess Y t d y =
        2 * excess Y t d z + 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
    simp only [excess]
    linarith [hident]
  exact ⟨hz, hdecomp, hlt3, hlemax, hdrop4, hdsqrt, hex⟩

/-- Uniqueness modulo `2mℤ^s` of near-minimizers with excess `≤ m^2 / 2`
(ties included). -/
theorem near_minimizer_unique_mod_two_mul
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (a : Fin s → ℤ) (t : Fin s → ℝ) (d : ℝ)
    (hlam : ∀ k : Fin s → ℤ, k ≠ 0 → Real.sqrt 3 / 2 ≤ quadForm Y (ofInt k))
    (p q v : Fin s → ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hv : v ≠ 0) (hsub : IsSubTwoMul p q m v)
    (hd : ∀ k : Fin s → ℤ, d ≤ quadForm Y (cosetPoint a k - t))
    (hDp : excess Y t d (cosetPoint a p) ≤ (m : ℝ) ^ 2 / 2)
    (hDq : excess Y t d (cosetPoint a q) ≤ (m : ℝ) ^ 2 / 2) :
    False := by
  have hdes := bfs_near_minimizer_strict_descent Y a t d (Real.sqrt 3 / 2)
    (by positivity) le_rfl hlam p q v m hm hv hsub hd
  obtain ⟨hmem, -, -, -, -, -, hex⟩ := hdes
  obtain ⟨k, hk⟩ := hmem
  have hdk : d ≤ quadForm Y (cosetPoint a k - t) := hd k
  have hz_nonneg : 0 ≤ excess Y t d (cosetPoint a k) := by
    simp only [excess]; linarith
  have hex' : excess Y t d (cosetPoint a p) + excess Y t d (cosetPoint a q) =
      2 * excess Y t d (cosetPoint a k) + 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
    have hmid : midpoint (cosetPoint a p) (cosetPoint a q) = cosetPoint a k := hk
    rw [← hmid]
    exact hex
  have hQv : Real.sqrt 3 / 2 ≤ quadForm Y (ofInt v) := hlam v hv
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2pos : 0 < (m : ℝ) ^ 2 := by positivity
  have hhalf_lt : (1 / 2 : ℝ) < quadForm Y (ofInt v) := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
      nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]
    linarith
  have hlow : (m : ℝ) ^ 2 < 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
    nlinarith
  have hsum_le : excess Y t d (cosetPoint a p) + excess Y t d (cosetPoint a q) ≤
      (m : ℝ) ^ 2 := by linarith
  have hz_term : 0 ≤ 2 * excess Y t d (cosetPoint a k) := by linarith
  linarith

/-- Strict descent toward an exact minimizer: if `x_*` is a closest point in `Λ_a` and
`x - x_* = 2m v` with `v ≠ 0`, the midpoint `z = (x + x_*)/2` lies in `Λ_a` and satisfies
`Q(z - t) < Q(x - t)`. -/
theorem midpoint_strict_descent_toward_minimizer
    (Y : Matrix (Fin s) (Fin s) ℝ)
    (a : Fin s → ℤ) (t : Fin s → ℝ)
    (hlam : ∀ k : Fin s → ℤ, k ≠ 0 → Real.sqrt 3 / 2 ≤ quadForm Y (ofInt k))
    (p pstar v : Fin s → ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hv : v ≠ 0) (hsub : IsSubTwoMul p pstar m v)
    (hmin : quadForm Y (cosetPoint a pstar - t) ≤ quadForm Y (cosetPoint a p - t)) :
    let z := midpoint (cosetPoint a p) (cosetPoint a pstar)
    (∃ k : Fin s → ℤ, z = cosetPoint a k) ∧
    quadForm Y (z - t) < quadForm Y (cosetPoint a p - t) := by
  intro z
  have hzmem := midpoint_mem_coset a p pstar v m hsub
  have hident := midpoint_sum_identity_coset Y t a p pstar v m hsub
  have hQv := hlam v hv
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQpos : 0 < quadForm Y (ofInt v) := lt_of_lt_of_le (by positivity) hQv
  have hm2pos : 0 < (m : ℝ) ^ 2 := by positivity
  have hpos : 0 < (m : ℝ) ^ 2 * quadForm Y (ofInt v) := mul_pos hm2pos hQpos
  refine ⟨⟨_, hzmem⟩, ?_⟩
  have hzval : 2 * quadForm Y (z - t) =
      quadForm Y (cosetPoint a p - t) + quadForm Y (cosetPoint a pstar - t)
        - 2 * (m : ℝ) ^ 2 * quadForm Y (ofInt v) := by
    linarith
  linarith

/-- The `z_± = (x + y ± v)/2` descent identity for `v ∈ 2ℤ^s` with `x - y ≡ v (mod 4ℤ^s)`. -/
theorem zPlus_zMinus_descent
    (Y : Matrix (Fin s) (Fin s) ℝ) (t : Fin s → ℝ)
    (a p q r w : Fin s → ℤ)
    (hmod : ∀ i, p i - q i = 2 * r i + 4 * w i) :
    let v : Fin s → ℝ := ofInt (fun i => 2 * r i)
    let x := cosetPoint a p
    let y := cosetPoint a q
    let zPlus := halfVec (x + y + v)
    let zMinus := halfVec (x + y - v)
    (zPlus = cosetPoint a (fun i => q i + 2 * r i + 2 * w i) ∧
     zMinus = cosetPoint a (fun i => q i + 2 * w i) ∧
     zPlus - zMinus = v ∧
     quadForm Y (zPlus - t) + quadForm Y (zMinus - t) =
        quadForm Y (x - t) + quadForm Y (y - t)
          - (quadForm Y (x - y) - quadForm Y v) / 2 ∧
     (quadForm Y v ≤ quadForm Y (x - y) →
        quadForm Y (zPlus - t) + quadForm Y (zMinus - t) ≤
          quadForm Y (x - t) + quadForm Y (y - t))) := by
  intro v x y zPlus zMinus
  have hzPlus : zPlus = cosetPoint a (fun i => q i + 2 * r i + 2 * w i) := by
    ext i
    have hi := hmod i
    have hpi : p i = q i + 2 * r i + 4 * w i := by linarith
    simp only [zPlus, x, y, halfVec, Pi.add_apply, Pi.sub_apply, v, ofInt, cosetPoint]
    rw [hpi]
    push_cast
    ring
  have hzMinus : zMinus = cosetPoint a (fun i => q i + 2 * w i) := by
    ext i
    have hi := hmod i
    have hpi : p i = q i + 2 * r i + 4 * w i := by linarith
    simp only [zMinus, x, y, halfVec, Pi.add_apply, Pi.sub_apply, v, ofInt, cosetPoint]
    rw [hpi]
    push_cast
    ring
  have hdiff : zPlus - zMinus = v := by
    ext i
    simp only [zPlus, zMinus, halfVec, Pi.sub_apply, Pi.add_apply]
    ring
  have hident : quadForm Y (zPlus - t) + quadForm Y (zMinus - t) =
      quadForm Y (x - t) + quadForm Y (y - t)
        - (quadForm Y (x - y) - quadForm Y v) / 2 := by
    have hplus : zPlus - t = (midpoint x y - t) + halfVec v := by
      ext i
      simp only [zPlus, halfVec, midpoint, Pi.add_apply, Pi.sub_apply]
      ring
    have hminus : zMinus - t = (midpoint x y - t) - halfVec v := by
      ext i
      simp only [zMinus, halfVec, midpoint, Pi.add_apply, Pi.sub_apply]
      ring
    have hpar := quadForm_parallelogram Y (midpoint x y - t) (halfVec v)
    have hvhalf : quadForm Y (halfVec v) = (1 / 4 : ℝ) * quadForm Y v := by
      have hv2 : halfVec v = (1 / 2 : ℝ) • v := by
        ext i
        simp only [halfVec, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hv2, quadForm_smul]
      norm_num
    have hxydiff : quadForm Y (halfVec (x - y)) = (1 / 4 : ℝ) * quadForm Y (x - y) := by
      have h : halfVec (x - y) = (1 / 2 : ℝ) • (x - y) := by
        ext i
        simp only [halfVec, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h, quadForm_smul]
      norm_num
    have hmid := midpoint_sum_identity Y t x y
    rw [hplus, hminus, hpar, hvhalf]
    linarith
  have hmono : quadForm Y v ≤ quadForm Y (x - y) →
      quadForm Y (zPlus - t) + quadForm Y (zMinus - t) ≤
        quadForm Y (x - t) + quadForm Y (y - t) := by
    intro hle
    rw [hident]
    linarith
  exact ⟨hzPlus, hzMinus, hdiff, hident, hmono⟩

end QuadraticForms


variable {d : ℕ}

def polyC (x : Fin d → ℝ) (i : Fin d) : ℂ[X] :=
  Polynomial.X - Polynomial.C (x i : ℂ)

def polyQ (x : Fin d → ℝ) : ℂ[X] :=
  ∏ i : Fin d, polyC x i

def polyQbar (x : Fin d → ℝ) (i : Fin d) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, polyC x j

def lagZero (x : Fin d → ℝ) (i : Fin d) : ℂ :=
  (Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) i).eval 0

def polyS (x : Fin d → ℝ) : ℂ[X] :=
  ∑ i : Fin d, Polynomial.C (lagZero x i) * polyQbar x i

lemma monic_polyC (x : Fin d → ℝ) (i : Fin d) : (polyC x i).Monic := by
  unfold polyC
  exact Polynomial.monic_X_sub_C _

lemma natDegree_polyC (x : Fin d → ℝ) (i : Fin d) : (polyC x i).natDegree = 1 := by
  unfold polyC
  simp

lemma polyQ_monic (x : Fin d → ℝ) : (polyQ x).Monic := by
  unfold polyQ
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_polyC x i)

lemma natDegree_polyQ (x : Fin d → ℝ) : (polyQ x).natDegree = d := by
  unfold polyQ
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_polyC x i)]
  simp [natDegree_polyC]

lemma polyQbar_monic (x : Fin d → ℝ) (i : Fin d) : (polyQbar x i).Monic := by
  unfold polyQbar
  exact Polynomial.monic_prod_of_monic _ _ (fun j _ => monic_polyC x j)

lemma natDegree_polyQbar (x : Fin d → ℝ) (i : Fin d) :
    (polyQbar x i).natDegree = d - 1 := by
  unfold polyQbar
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => monic_polyC x j)]
  simp [natDegree_polyC, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

lemma coeff_pred_polyQbar (x : Fin d → ℝ) (i : Fin d) :
    (polyQbar x i).coeff (d - 1) = 1 := by
  rw [← natDegree_polyQbar x i, ← Polynomial.leadingCoeff, (polyQbar_monic x i).leadingCoeff]

lemma lagZero_mul_prod (x : Fin d → ℝ) (i : Fin d)
    (hx_inj : Function.Injective (fun j : Fin d => (x j : ℂ))) :
    lagZero x i * ∏ j ∈ Finset.univ.erase i, ((x i : ℂ) - (x j : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (0 - (x j : ℂ)) := by
  unfold lagZero
  rw [Lagrange.basis, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hne : (x i : ℂ) - (x j : ℂ) ≠ 0 := by
    intro h
    exact hji (hx_inj (sub_eq_zero.mp h)).symm
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  field_simp [hne]

lemma eval_polyQbar_eq_zero_of_ne (x : Fin d → ℝ) {i k : Fin d} (hki : k ≠ i) :
    (polyQbar x i).eval (x k : ℂ) = 0 := by
  unfold polyQbar
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (f := fun j => (polyC x j).eval (x k : ℂ))
    (i := k) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (by simp [polyC])

lemma eval_polyQbar_self (x : Fin d → ℝ) (i : Fin d) :
    (polyQbar x i).eval (x i : ℂ) = ∏ j ∈ Finset.univ.erase i, ((x i : ℂ) - (x j : ℂ)) := by
  unfold polyQbar
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [polyC]

lemma eval_polyS_at_node (x : Fin d → ℝ) (k : Fin d)
    (hx_inj : Function.Injective (fun j : Fin d => (x j : ℂ))) :
    (polyS x).eval (x k : ℂ) = ∏ j ∈ Finset.univ.erase k, (0 - (x j : ℂ)) := by
  unfold polyS
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [eval_polyQbar_self]
    exact lagZero_mul_prod x k hx_inj
  · intro i _ hik
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [eval_polyQbar_eq_zero_of_ne x (i := i) (k := k) hik.symm]
    ring
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

lemma eval_polyQ_zero (x : Fin d → ℝ) :
    (polyQ x).eval 0 = ∏ i : Fin d, (0 - (x i : ℂ)) := by
  unfold polyQ
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [polyC]

lemma eval_polyQ_node (x : Fin d → ℝ) (k : Fin d) :
    (polyQ x).eval (x k : ℂ) = 0 := by
  unfold polyQ
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (f := fun j => (polyC x j).eval (x k : ℂ))
    (i := k) (Finset.mem_univ k) (by simp [polyC])

lemma polyQbar_eval_eq (x : Fin d → ℝ) (i : Fin d) (ζ : ℂ) :
    (polyQ x).eval ζ = (ζ - (x i : ℂ)) * (polyQbar x i).eval ζ := by
  unfold polyQ polyQbar
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (polyC x j).eval ζ) (Finset.mem_univ i)]
  simp [polyC]



lemma coeff_finset_sum {ι : Type*} (s : Finset ι) [DecidableEq ι] (f : ι → ℂ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma polyS_natDegree_le (x : Fin d → ℝ) : (polyS x).natDegree ≤ d - 1 := by
  unfold polyS
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc (Polynomial.C (lagZero x i) * polyQbar x i).natDegree
      ≤ (polyQbar x i).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ = d - 1 := natDegree_polyQbar x i

lemma polyS_coeff_pred (x : Fin d → ℝ) (hd : 0 < d)
    (hx_inj : Function.Injective (fun j : Fin d => (x j : ℂ))) :
    (polyS x).coeff (d - 1) = 1 := by
  unfold polyS
  rw [coeff_finset_sum]
  have hterm : ∀ i : Fin d,
      (Polynomial.C (lagZero x i) * polyQbar x i).coeff (d - 1) = lagZero x i := by
    intro i
    rw [Polynomial.coeff_C_mul, coeff_pred_polyQbar, mul_one]
  simp_rw [hterm]
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum := Lagrange.sum_basis (s := Finset.univ) (v := fun j : Fin d => (x j : ℂ))
    hx_inj.injOn (Finset.univ_nonempty (α := Fin d))
  have h := congrArg (fun p : ℂ[X] => p.eval 0) hsum
  simpa [Polynomial.eval_finsetSum, lagZero] using h

lemma polyS_eval_eq_sum_div (x : Fin d → ℝ) (ζ : ℂ) (hζ : ∀ i, ζ ≠ (x i : ℂ)) :
    (polyS x).eval ζ =
      ∑ i : Fin d, lagZero x i * ((polyQ x).eval ζ / (ζ - (x i : ℂ))) := by
  unfold polyS
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  have hq := polyQbar_eval_eq x i ζ
  have hne : ζ - (x i : ℂ) ≠ 0 := sub_ne_zero.mpr (hζ i)
  rw [eq_div_iff hne]
  rw [hq]
  ring

lemma polyQ_main_identity (x : Fin d → ℝ) (hd : 0 < d)
    (hx_inj : Function.Injective (fun j : Fin d => (x j : ℂ))) :
    polyQ x - Polynomial.X * polyS x - Polynomial.C ((polyQ x).eval 0) = 0 := by
  let F : ℂ[X] := polyQ x - Polynomial.X * polyS x - Polynomial.C ((polyQ x).eval 0)
  have hQcoeff_d : (polyQ x).coeff d = 1 := by
    have h := (polyQ_monic x).coeff_natDegree
    rwa [natDegree_polyQ x] at h
  have hScoeff : (polyS x).coeff (d - 1) = 1 := polyS_coeff_pred x hd hx_inj
  have hXS_natDegree : (Polynomial.X * polyS x).natDegree ≤ d := by
    calc (Polynomial.X * polyS x).natDegree
        ≤ Polynomial.X.natDegree + (polyS x).natDegree := Polynomial.natDegree_mul_le
      _ = 1 + (polyS x).natDegree := by simp
      _ ≤ 1 + (d - 1) := Nat.add_le_add_left (polyS_natDegree_le x) 1
      _ = d := by omega
  have hFcoeff : ∀ N : ℕ, d - 1 < N → F.coeff N = 0 := by
    intro N hN
    have hNd : d ≤ N := by omega
    rcases eq_or_lt_of_le hNd with h_eq | h_gt
    · subst h_eq
      have hXS : (Polynomial.X * polyS x).coeff d = 1 := by
        have h := Polynomial.coeff_X_mul (polyS x) (d - 1)
        have hd' : d - 1 + 1 = d := by omega
        rw [hd'] at h
        exact h.trans hScoeff
      have hC : (Polynomial.C ((polyQ x).eval 0)).coeff d = 0 := by
        simp [Polynomial.coeff_C, hd.ne']
      simp only [F, Polynomial.coeff_sub, hQcoeff_d, hXS, hC]
      ring
    · have hN_gt : d < N := h_gt
      have hQ : (polyQ x).coeff N = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [natDegree_polyQ]
        exact hN_gt
      have hXS : (Polynomial.X * polyS x).coeff N = 0 := by
        have h := Polynomial.coeff_X_mul (polyS x) (N - 1)
        have hN' : N - 1 + 1 = N := by omega
        rw [hN'] at h
        rw [h]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hle : (polyS x).natDegree ≤ d - 1 := polyS_natDegree_le x
        omega
      have hC : (Polynomial.C ((polyQ x).eval 0)).coeff N = 0 := by
        simp [Polynomial.coeff_C, (lt_trans hd hN_gt).ne']
      simp only [F, Polynomial.coeff_sub, hQ, hXS, hC]
      ring
  have hFdeg : F.natDegree < d := by
    have hle : F.natDegree ≤ d - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hFcoeff
    omega
  have hFroots : ∀ k : Fin d, F.eval (x k : ℂ) = 0 := by
    intro k
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [eval_polyQ_node, eval_polyS_at_node x k hx_inj, eval_polyQ_zero]
    have hsplit : (∏ i : Fin d, (0 - (x i : ℂ))) =
        (0 - (x k : ℂ)) * ∏ j ∈ Finset.univ.erase k, (0 - (x j : ℂ)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (0 - (x j : ℂ))) (Finset.mem_univ k)]
    rw [hsplit]
    ring
  have hFzero : F = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hx_inj hFroots
    simpa [Fintype.card_fin] using hFdeg
  exact hFzero

lemma lagrange_partial_fraction_identity
    (x : Fin d → ℝ) (hd : 0 < d)
    (hx_inj : Function.Injective (fun j : Fin d => (x j : ℂ)))
    {ζ : ℂ} (hζ : ∀ i, ζ ≠ (x i : ℂ)) (hζ0 : ζ ≠ 0) :
    1 / ζ - ∑ i : Fin d,
      (Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) i).eval 0 / (ζ - (x i : ℂ))
      = (∏ i : Fin d, (0 - (x i : ℂ))) / (ζ * ∏ i : Fin d, (ζ - (x i : ℂ))) := by
  have hid := polyQ_main_identity x hd hx_inj
  have hid_eval := congrArg (fun p : ℂ[X] => p.eval ζ) hid
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero] at hid_eval
  -- hid_eval : eval ζ (polyQ x) - ζ * eval ζ (polyS x) - eval 0 (polyQ x) = 0
  have hsum_div := polyS_eval_eq_sum_div x ζ hζ
  have hQζ : (polyQ x).eval ζ = ∏ i : Fin d, (ζ - (x i : ℂ)) := by
    unfold polyQ
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [polyC]
  have hQ0 : (polyQ x).eval 0 = ∏ i : Fin d, (0 - (x i : ℂ)) := eval_polyQ_zero x
  have hQζ_ne : (polyQ x).eval ζ ≠ 0 := by
    rw [hQζ]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (hζ i)
  have hsum_eq : ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ)) =
      (polyS x).eval ζ / (polyQ x).eval ζ := by
    rw [hsum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [sub_ne_zero.mpr (hζ i), hQζ_ne]
  rw [show (∑ i : Fin d, (Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) i).eval 0 /
      (ζ - (x i : ℂ))) = ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ)) from rfl, hsum_eq]
  rw [← hQ0, ← hQζ]
  have hBA : (polyQ x).eval ζ - ζ * (polyS x).eval ζ = (polyQ x).eval 0 := by
    calc (polyQ x).eval ζ - ζ * (polyS x).eval ζ
        = ((polyQ x).eval ζ - ζ * (polyS x).eval ζ - (polyQ x).eval 0) +
            (polyQ x).eval 0 := by ring
      _ = 0 + (polyQ x).eval 0 := by rw [hid_eval]
      _ = (polyQ x).eval 0 := by ring
  have hfrac : 1 / ζ - (polyS x).eval ζ / (polyQ x).eval ζ =
      ((polyQ x).eval ζ - ζ * (polyS x).eval ζ) / (ζ * (polyQ x).eval ζ) := by
    field_simp [hζ0, hQζ_ne]
  rw [hfrac, hBA]



open MeasureTheory Complex Metric

lemma interpolate_eval_zero_eq_sum (x : Fin d → ℝ) (vals : Fin d → ℂ) :
    (Lagrange.interpolate Finset.univ (fun j : Fin d => (x j : ℂ)) vals).eval 0 =
      ∑ i : Fin d, vals i * lagZero x i := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  rfl

lemma norm_lagrange_partial_fraction_le
    (x : Fin d → ℝ) (hd : 0 < d)
    (hx_inj : Function.Injective (fun i : Fin d => (x i : ℂ)))
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 3) :
    ‖1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ))‖ ≤
      (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := by
  have hζi : ∀ i : Fin d, ζ ≠ (x i : ℂ) := by
    intro i h
    rw [h] at hζ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 i)] at hζ
    linarith [hx1 i]
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h] at hζ; simp at hζ
  have hid := lagrange_partial_fraction_identity x hd hx_inj hζi hζ0
  have hsum_eq : (∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ))) =
      ∑ i : Fin d, (Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) i).eval 0 /
        (ζ - (x i : ℂ)) := rfl
  rw [hsum_eq, hid]
  have hQ0_le : ‖∏ i : Fin d, (0 - (x i : ℂ))‖ ≤ 1 := by
    rw [norm_prod]
    calc ∏ i : Fin d, ‖0 - (x i : ℂ)‖
        ≤ ∏ _i : Fin d, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [show (0 : ℂ) - (x i : ℂ) = -(x i : ℂ) by ring, norm_neg, Complex.norm_real,
            Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hx0 i], hx1 i⟩
      _ = 1 := by simp
  have hQζ_ge : (2 : ℝ) ^ d ≤ ‖∏ i : Fin d, (ζ - (x i : ℂ))‖ := by
    rw [norm_prod]
    calc (2 : ℝ) ^ d = ∏ _i : Fin d, (2 : ℝ) := by simp
      _ ≤ ∏ i : Fin d, ‖ζ - (x i : ℂ)‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => ?_
          have htri : ‖ζ‖ - ‖(x i : ℂ)‖ ≤ ‖ζ - (x i : ℂ)‖ := norm_sub_norm_le _ _
          rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 i)] at htri
          linarith [hx1 i]
  have hQζ_pos : 0 < ‖∏ i : Fin d, (ζ - (x i : ℂ))‖ :=
    lt_of_lt_of_le (by positivity) hQζ_ge
  have hden_pos : 0 < 3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖ := by positivity
  have hden_ge : 3 * (2 : ℝ) ^ d ≤ 3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖ := by
    nlinarith
  have hmain : ‖∏ i : Fin d, (0 - (x i : ℂ))‖ /
      (3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖) ≤ 1 / (3 * (2 : ℝ) ^ d) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hpos : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ d := by positivity
    have h1 : ‖∏ i : Fin d, (0 - (x i : ℂ))‖ * (3 * (2 : ℝ) ^ d) ≤
        1 * (3 * (2 : ℝ) ^ d) := by nlinarith [hQ0_le, hpos]
    have h2 : 1 * (3 * (2 : ℝ) ^ d) ≤ 1 * (3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖) := by
      nlinarith [hden_ge]
    linarith
  have hnorm_eq : ‖(∏ i : Fin d, (0 - (x i : ℂ))) /
      (ζ * ∏ i : Fin d, (ζ - (x i : ℂ)))‖ =
      ‖∏ i : Fin d, (0 - (x i : ℂ))‖ /
        (3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖) := by
    rw [norm_div, norm_mul, hζ]
  rw [hnorm_eq]
  calc ‖∏ i : Fin d, (0 - (x i : ℂ))‖ /
        (3 * ‖∏ i : Fin d, (ζ - (x i : ℂ))‖)
      ≤ 1 / (3 * (2 : ℝ) ^ d) := hmain
    _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := by
        rw [one_div_pow]
        field_simp



open MeasureTheory Complex Metric

theorem lagrange_contour_remainder_le
    (x : Fin d → ℝ) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hsep : ∀ i j : Fin d, i ≠ j → δ ≤ |x i - x j|)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) {H : ℝ}
    (hg_bound : ∀ ζ : ℂ, ‖ζ‖ = 3 → ‖g ζ‖ ≤ (2 : ℝ) ^ H) :
    let p : ℂ[X] := Lagrange.interpolate Finset.univ (fun j : Fin d => (x j : ℂ))
      (fun j => g (x j : ℂ))
    ‖g 0 - p.eval 0‖ ≤ (2 : ℝ) ^ (H - (d : ℝ)) := by
  intro p
  have hx_inj : Function.Injective (fun i : Fin d => (x i : ℂ)) := by
    intro i j hij
    by_contra hne
    have h1 := hsep i j hne
    have h0 : |x i - x j| = 0 := by
      have : x i = x j := Complex.ofReal_injective hij
      rw [this, sub_self, abs_zero]
    linarith
  let K : ℂ := 2 * Real.pi * Complex.I
  have hK_ne : K ≠ 0 := by simpa [K] using Complex.two_pi_I_ne_zero
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall 0 3) :=
    hg.differentiableOn.mono (Set.subset_univ _)
  have hcia0 : ∮ ζ in C(0, 3), (ζ - 0)⁻¹ • g ζ = K • g 0 := by
    have h := hdiff.circleIntegral_sub_inv_smul (c := 0) (R := 3) (w := 0)
      (by simp [Metric.mem_ball])
    simpa [K] using h
  have hciai : ∀ i : Fin d, ∮ ζ in C(0, 3), (ζ - (x i : ℂ))⁻¹ • g ζ =
      K • g (x i : ℂ) := by
    intro i
    have hmem : (x i : ℂ) ∈ Metric.ball 0 3 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hx0 i)]
      linarith [hx1 i]
    have h := hdiff.circleIntegral_sub_inv_smul (c := 0) (R := 3) (w := (x i : ℂ)) hmem
    simpa [K] using h
  let F0 : ℂ → ℂ := fun ζ => ζ⁻¹ * g ζ
  let Fi : Fin d → ℂ → ℂ := fun i ζ => lagZero x i * ((ζ - (x i : ℂ))⁻¹ * g ζ)
  have hF0_cont : ContinuousOn F0 (Metric.sphere 0 3) := by
    refine ContinuousOn.mul ?_ hg.continuous.continuousOn
    apply ContinuousOn.inv₀ continuousOn_id
    intro ζ hζ
    have hnorm : ‖ζ‖ = 3 := by simpa using hζ
    intro h
    have hz : ζ = 0 := by simpa using h
    rw [hz] at hnorm
    simp at hnorm
  have hFi_cont : ∀ i : Fin d, ContinuousOn (Fi i) (Metric.sphere 0 3) := by
    intro i
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.mul ?_ hg.continuous.continuousOn
    apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
    intro ζ hζ
    have hnorm : ‖ζ‖ = 3 := by simpa using hζ
    intro h
    have hz : ζ = (x i : ℂ) := sub_eq_zero.mp h
    rw [hz] at hnorm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 i)] at hnorm
    linarith [hx1 i]
  have hF0_int : CircleIntegrable F0 0 3 :=
    ContinuousOn.circleIntegrable (by norm_num) hF0_cont
  have hFi_int : ∀ i : Fin d, CircleIntegrable (Fi i) 0 3 := by
    intro i
    exact ContinuousOn.circleIntegrable (by norm_num) (hFi_cont i)
  have hsum_int : CircleIntegrable (fun ζ => ∑ i : Fin d, Fi i ζ) 0 3 :=
    CircleIntegrable.fun_sum Finset.univ (fun i _ => hFi_int i)
  have hpoint : ∀ ζ : ℂ,
      g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ))) =
        F0 ζ - ∑ i : Fin d, Fi i ζ := by
    intro ζ
    simp only [F0, Fi, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · rw [one_div, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv]
      ring
  have hint : ∮ ζ in C(0, 3),
      g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ))) =
      K * (g 0 - p.eval 0) := by
    rw [circleIntegral.integral_congr (by norm_num) (fun ζ hζ => hpoint ζ)]
    rw [circleIntegral.integral_sub hF0_int hsum_int]
    rw [circleIntegral.integral_fun_sum (fun i _ => hFi_int i)]
    have hF0_val : ∮ ζ in C(0, 3), F0 ζ = K * g 0 := by
      simpa [F0, smul_eq_mul] using hcia0
    have hFi_val : ∀ i : Fin d,
        ∮ ζ in C(0, 3), Fi i ζ = K * (lagZero x i * g (x i : ℂ)) := by
      intro i
      have hs : ∮ ζ in C(0, 3), Fi i ζ =
          lagZero x i * ∮ ζ in C(0, 3), (ζ - (x i : ℂ))⁻¹ * g ζ := by
        exact circleIntegral.integral_const_mul (lagZero x i)
          (fun ζ => (ζ - (x i : ℂ))⁻¹ * g ζ) 0 3
      have hci' : ∮ ζ in C(0, 3), (ζ - (x i : ℂ))⁻¹ * g ζ = K * g (x i : ℂ) := by
        simpa [smul_eq_mul] using hciai i
      rw [hs, hci']
      ring
    simp_rw [hF0_val, hFi_val]
    have hpval : p.eval 0 = ∑ i : Fin d, g (x i : ℂ) * lagZero x i := by
      unfold p
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      rfl
    rw [hpval, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnorm_K : ‖K‖ = 2 * Real.pi := by
    simp [K, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hbound_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 3,
      ‖g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ)))‖ ≤
        (2 : ℝ) ^ H * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ d) := by
    intro ζ hζ
    have hζnorm : ‖ζ‖ = 3 := by simpa using hζ
    rw [norm_mul]
    exact mul_le_mul (hg_bound ζ hζnorm)
      (norm_lagrange_partial_fraction_le x hd hx_inj hx0 hx1 hζnorm)
      (norm_nonneg _) (Real.rpow_pos_of_pos (by norm_num) H).le
  have hcirc_bound : ‖∮ ζ in C(0, 3),
      g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ)))‖ ≤
      2 * Real.pi * 3 * ((2 : ℝ) ^ H * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ d)) :=
    circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) hbound_sphere
  have hgoal_eq : g 0 - p.eval 0 =
      K⁻¹ • ∮ ζ in C(0, 3),
        g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ))) := by
    rw [hint, smul_eq_mul]
    field_simp [hK_ne]
  rw [hgoal_eq, norm_smul, norm_inv, hnorm_K]
  calc (2 * Real.pi)⁻¹ *
        ‖∮ ζ in C(0, 3), g ζ * (1 / ζ - ∑ i : Fin d, lagZero x i / (ζ - (x i : ℂ)))‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.pi * 3 * ((2 : ℝ) ^ H * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ d))) := by
        exact mul_le_mul_of_nonneg_left hcirc_bound (by positivity)
    _ = (2 : ℝ) ^ H * (1 / 2 : ℝ) ^ d := by
        field_simp [Real.pi_ne_zero]
    _ = (2 : ℝ) ^ (H - (d : ℝ)) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        field_simp
        rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))]


/-! ## Part 2: Pivot lower bound core (Gaussian decay, interpolation, isolation) -/

section PivotCore

lemma two_rpow_add (a b : ℝ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  Real.rpow_add (by norm_num : (0 : ℝ) < 2) a b

lemma two_rpow_le_of_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h

lemma two_rpow_pos (a : ℝ) : 0 < (2 : ℝ) ^ a :=
  Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a

/-- Nonzero lattice frequencies have squared norm at least `1`. -/
lemma lattice_normSq_ge_one {s : ℕ} {m : Fin s → ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ ∑ j : Fin s, ((m j : ℝ) ^ 2) := by
  have hne : ∃ j : Fin s, m j ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  obtain ⟨j, hj⟩ := hne
  have hjabs : (1 : ℤ) ≤ |m j| := by
    have : (0 : ℤ) < |m j| := abs_pos.mpr hj
    omega
  have hcast : (1 : ℤ) ≤ (m j) ^ 2 := by
    have := sq_abs (m j)
    nlinarith
  have hjreal : (1 : ℝ) ≤ (m j : ℝ) ^ 2 := by exact_mod_cast hcast
  calc (1 : ℝ) ≤ (m j : ℝ) ^ 2 := hjreal
    _ ≤ ∑ i : Fin s, ((m i : ℝ) ^ 2) :=
        Finset.single_le_sum (fun i _ => sq_nonneg (m i : ℝ)) (Finset.mem_univ j)

/-- Gaussian Fourier coefficient decay: every nonzero mode decays at least as
`exp(-π² A / 2)` when `A ≥ 0`. -/
theorem gaussian_fourier_decay_le {s : ℕ} {m : Fin s → ℤ} (hm : m ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    Real.exp (-2 * Real.pi ^ 2 * A * ∑ j : Fin s, ((m j : ℝ) ^ 2)) ≤
      Real.exp (-Real.pi ^ 2 * A / 2) := by
  apply Real.exp_le_exp.mpr
  have hsq := lattice_normSq_ge_one hm
  let S : ℝ := ∑ j : Fin s, ((m j : ℝ) ^ 2)
  have hpi2 : (0 : ℝ) ≤ Real.pi ^ 2 := sq_nonneg _
  have hprod : 0 ≤ Real.pi ^ 2 * A := mul_nonneg hpi2 hA
  have hS : 0 ≤ 2 * S - 1 := by linarith
  have hmul : 0 ≤ Real.pi ^ 2 * A * (2 * S - 1) := mul_nonneg hprod hS
  have hAeq : Real.pi ^ 2 * A * (2 * S - 1) = 2 * Real.pi ^ 2 * A * S - Real.pi ^ 2 * A := by ring
  have h1 : Real.pi ^ 2 * A ≤ 2 * Real.pi ^ 2 * A * S := by linarith [hmul, hAeq]
  have h2 : Real.pi ^ 2 * A / 2 ≤ Real.pi ^ 2 * A := by linarith [hprod]
  have h3 : Real.pi ^ 2 * A / 2 ≤ 2 * Real.pi ^ 2 * A * S := le_trans h2 h1
  nlinarith [h3]

/-- Finite-sum dual-torus / Parseval averaging bound: if the constant Fourier
coefficient has modulus `1`, the remaining coefficients have total mass `≤ M`,
and every nonconstant mode integral has modulus `≤ E`, then
`|∑ c_m I_m| ≥ 1 - M E`. -/
theorem gaussian_average_lower_bound
    {s : ℕ} (S : Finset (Fin s → ℤ)) (h0 : (0 : Fin s → ℤ) ∈ S)
    (c I : (Fin s → ℤ) → ℂ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hc0 : ‖c 0‖ = 1) (hI0 : I 0 = 1)
    (hsum : ∑ m ∈ S, ‖c m‖ ≤ M)
    (hI : ∀ m ∈ S, m ≠ 0 → ‖I m‖ ≤ E) :
    1 - M * E ≤ ‖∑ m ∈ S, c m * I m‖ := by
  let T := S.erase 0
  have hsplit : ∑ m ∈ S, c m * I m = c 0 * I 0 + ∑ m ∈ T, c m * I m := by
    rw [← Finset.add_sum_erase S (fun m => c m * I m) h0]
  rw [hsplit, hI0, mul_one]
  have hTbound : ‖∑ m ∈ T, c m * I m‖ ≤ M * E := by
    calc ‖∑ m ∈ T, c m * I m‖ ≤ ∑ m ∈ T, ‖c m * I m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ T, ‖c m‖ * E := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hI m (Finset.mem_of_mem_erase hm) hm0) (norm_nonneg _)
      _ = (∑ m ∈ T, ‖c m‖) * E := by rw [Finset.sum_mul]
      _ ≤ M * E := by
          have hsub : ∑ m ∈ T, ‖c m‖ ≤ ∑ m ∈ S, ‖c m‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro x _ hxT
            exact norm_nonneg _
          exact mul_le_mul_of_nonneg_right (le_trans hsub hsum) hE
  have htri : ‖c 0‖ - ‖∑ m ∈ T, c m * I m‖ ≤ ‖c 0 + ∑ m ∈ T, c m * I m‖ := by
    have h2 : ‖c 0‖ ≤ ‖c 0 + ∑ m ∈ T, c m * I m‖ + ‖∑ m ∈ T, c m * I m‖ := by
      calc ‖c 0‖ = ‖(c 0 + ∑ m ∈ T, c m * I m) - ∑ m ∈ T, c m * I m‖ := by ring_nf
        _ ≤ ‖c 0 + ∑ m ∈ T, c m * I m‖ + ‖∑ m ∈ T, c m * I m‖ := norm_sub_le _ _
    linarith
  calc 1 - M * E = ‖c 0‖ - M * E := by rw [hc0]
    _ ≤ ‖c 0‖ - ‖∑ m ∈ T, c m * I m‖ := by linarith [hTbound]
    _ ≤ ‖c 0 + ∑ m ∈ T, c m * I m‖ := htri

/-- Cube tail bound: `M` times a Gaussian tail of measure `≤ 2 s exp(-8A)` is
at most `2 s M exp(-8A)`. -/
theorem cube_tail_bound {s : ℕ} {A M tail : ℝ} (hM : 0 ≤ M)
    (htail : tail ≤ 2 * (s : ℝ) * Real.exp (-8 * A)) :
    M * tail ≤ 2 * (s : ℝ) * M * Real.exp (-8 * A) := by
  nlinarith

/-- Existence of a good point in the cube `[-4A, 4A]^s` once the small-value
alternative is ruled out. -/
theorem exists_good_point_cube {s : ℕ} {A : ℝ} {f : (Fin s → ℝ) → ℂ}
    (hnot : ¬ ∀ q : Fin s → ℝ, (∀ j, |q j| ≤ 4 * A) → ‖f q‖ < (1 / 2 : ℝ)) :
    ∃ q : Fin s → ℝ, (∀ j, |q j| ≤ 4 * A) ∧ (1 / 2 : ℝ) ≤ ‖f q‖ := by
  push Not at hnot
  exact hnot

/-- Lagrange basis at `0`: `|L_i(0)| ≤ (1/δ)^{d-1}` for nodes in `[0,1]`
separated by at least `δ > 0`. -/
lemma lagZero_norm_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) {δ : ℝ} (hδ : 0 < δ)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|) :
    ‖lagZero x i‖ ≤ (1 / δ) ^ (d - 1) := by
  rw [show lagZero x i = ∏ j ∈ Finset.univ.erase i,
      (-((x j : ℂ) / ((x i : ℂ) - (x j : ℂ)))) by
    unfold lagZero
    rw [Lagrange.basis, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
    ring]
  rw [norm_prod]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖(-((x j : ℂ) / ((x i : ℂ) - (x j : ℂ))))‖ ≤ 1 / δ := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [norm_neg, norm_div]
    have hden : ‖(x i : ℂ) - (x j : ℂ)‖ = |x i - x j| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hden, Complex.norm_real, Real.norm_eq_abs]
    have hxabs : |x j| ≤ 1 := abs_le.mpr ⟨by linarith [hx0 j], hx1 j⟩
    have hsep' : δ ≤ |x i - x j| := by
      rw [abs_sub_comm]; exact hsep j i hji
    have hpos : 0 < |x i - x j| := lt_of_lt_of_le hδ hsep'
    rw [div_le_div_iff₀ hpos hδ]
    nlinarith
  calc ∏ j ∈ Finset.univ.erase i, ‖(-((x j : ℂ) / ((x i : ℂ) - (x j : ℂ))))‖
      ≤ ∏ j ∈ Finset.univ.erase i, (1 / δ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
    _ = (1 / δ) ^ (Finset.univ.erase i).card := by rw [Finset.prod_const]
    _ = (1 / δ) ^ (d - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp

/-- Lagrange interpolation at `0`: if `|p(x_i)| ≤ η` at `d` separated nodes in
`[0,1]`, then `|p(0)| ≤ d · (1/δ)^{d-1} · η`. -/
lemma lagrange_interpolation_eval_zero_bound {d : ℕ} (x : Fin d → ℝ) (vals : Fin d → ℂ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|)
    (hvals : ∀ j, ‖vals j‖ ≤ η) :
    ‖(Lagrange.interpolate Finset.univ (fun j : Fin d => (x j : ℂ)) vals).eval 0‖ ≤
      (d : ℝ) * (1 / δ) ^ (d - 1) * η := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  calc ‖∑ j ∈ Finset.univ, (Polynomial.C (vals j) *
        Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) j).eval 0‖
      ≤ ∑ j ∈ Finset.univ, ‖(Polynomial.C (vals j) *
        Lagrange.basis Finset.univ (fun j : Fin d => (x j : ℂ)) j).eval 0‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ, η * (1 / δ) ^ (d - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
        exact mul_le_mul (hvals j) (lagZero_norm_le x j hδ hx0 hx1 hsep)
          (norm_nonneg _) hη
    _ = (d : ℝ) * (1 / δ) ^ (d - 1) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        ring

/-- Contradiction measure bound for the small-value set: if the greedy
selection principle supplies `d` well-separated small-value nodes, then the
Lagrange/contour bound forces the small-value set to have measure `≤ ε`. -/
theorem smallValueSet_measure_le
    {d : ℕ} (hd : 0 < d) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {H Q0 ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ ζ : ℂ, ‖ζ‖ = 3 → ‖g ζ‖ ≤ (2 : ℝ) ^ H)
    (h0 : (1 / 2 : ℝ) ≤ ‖g 0‖)
    (hparam : (d : ℝ) * (1 / (ε / (2 * (d : ℝ)))) ^ (d - 1) * (2 : ℝ) ^ (-Q0)
        + (2 : ℝ) ^ (H - (d : ℝ)) < 1 / 2)
    (hselect : ∀ S : Set ℝ, S ⊆ Set.Icc (0 : ℝ) 1 → ε < (volume : Measure ℝ).real S →
      ∃ x : Fin d → ℝ, (∀ i, x i ∈ S) ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ i j, i ≠ j → ε / (2 * (d : ℝ)) ≤ |x i - x j|) :
    (volume : Measure ℝ).real
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖g (t : ℂ)‖ < (2 : ℝ) ^ (-Q0)} ≤ ε := by
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖g (t : ℂ)‖ < (2 : ℝ) ^ (-Q0)}
  have hSsub : S ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ht.1
  obtain ⟨x, hxS, hxI, hxsep⟩ := hselect S hSsub hgt
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hxI i).1
  have hx1 : ∀ i, x i ≤ 1 := fun i => (hxI i).2
  have hδ : 0 < ε / (2 * (d : ℝ)) := by positivity
  have hsep : ∀ i j : Fin d, i ≠ j → ε / (2 * (d : ℝ)) ≤ |x i - x j| := hxsep
  let p : ℂ[X] := Lagrange.interpolate Finset.univ (fun j : Fin d => (x j : ℂ))
      (fun j => g (x j : ℂ))
  have hvals : ∀ i, ‖g (x i : ℂ)‖ ≤ (2 : ℝ) ^ (-Q0) := fun i => le_of_lt (hxS i).2
  have hη : (0 : ℝ) ≤ (2 : ℝ) ^ (-Q0) := (two_rpow_pos (-Q0)).le
  have hp := lagrange_interpolation_eval_zero_bound x (fun i => g (x i : ℂ)) hδ hη hx0 hx1 hsep hvals
  have hrem := lagrange_contour_remainder_le x hd hδ hx0 hx1 hsep g hg hbound
  have htri : ‖g 0‖ ≤ ‖p.eval 0‖ + ‖g 0 - p.eval 0‖ := by
    calc ‖g 0‖ = ‖p.eval 0 + (g 0 - p.eval 0)‖ := by ring_nf
      _ ≤ ‖p.eval 0‖ + ‖g 0 - p.eval 0‖ := norm_add_le _ _
  have hlt : ‖g 0‖ < (1 / 2 : ℝ) := by
    have hle : ‖g 0‖ ≤ (d : ℝ) * (1 / (ε / (2 * (d : ℝ)))) ^ (d - 1) * (2 : ℝ) ^ (-Q0)
        + (2 : ℝ) ^ (H - (d : ℝ)) := by
      linarith [hp, hrem, htri]
    linarith [hle, hparam]
  linarith

/-- Walsh isolation: in a finite sum with `2^s` characters of unit modulus and
translated factors bounded by `2^A`, isolation `2^{-2Q_0}` forces some component
with modulus at least `2^{-(2Q_0 + A)}`. -/
theorem walsh_isolation_lower_bound
    {ι : Type*} [Fintype ι] {s : ℕ} (hcard : Fintype.card ι = 2 ^ s)
    (x y eps : ι → ℂ) (heps : ∀ i, ‖eps i‖ = 1)
    {A Q0 : ℝ} (hA : 0 ≤ A)
    (hy : ∀ i, ‖y i‖ ≤ (2 : ℝ) ^ A)
    (hiso : (2 : ℝ) ^ (-(2 * Q0)) ≤
      (2 : ℝ) ^ (-(s : ℝ)) * ‖∑ i : ι, eps i * x i * y i‖) :
    ∃ b : ι, (2 : ℝ) ^ (-(2 * Q0 + A)) ≤ ‖x b‖ := by
  by_contra hcon
  push Not at hcon
  let B : ℝ := (2 : ℝ) ^ (-(2 * Q0 + A))
  have hBpos : 0 < B := two_rpow_pos _
  have hne : Nonempty ι := by
    have hpos : 0 < Fintype.card ι := by
      rw [hcard]
      exact pow_pos (by norm_num : (0 : ℕ) < 2) s
    exact Fintype.card_pos_iff.mp hpos
  have hlt_term : ∀ i, ‖x i‖ * ‖y i‖ < B * (2 : ℝ) ^ A := by
    intro i
    have h1 : ‖x i‖ * ‖y i‖ ≤ ‖x i‖ * (2 : ℝ) ^ A :=
      mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)
    have h2 : ‖x i‖ * (2 : ℝ) ^ A < B * (2 : ℝ) ^ A :=
      mul_lt_mul_of_pos_right (hcon i) (two_rpow_pos A)
    exact lt_of_le_of_lt h1 h2
  have hsum_lt : ∑ i : ι, ‖x i‖ * ‖y i‖ < ∑ _i : ι, B * (2 : ℝ) ^ A := by
    refine Finset.sum_lt_sum (fun i _ => le_of_lt (hlt_term i)) ?_
    exact ⟨Classical.choice hne, Finset.mem_univ _, hlt_term _⟩
  have hnorm_le : ‖∑ i : ι, eps i * x i * y i‖ ≤ ∑ i : ι, ‖x i‖ * ‖y i‖ := by
    calc ‖∑ i : ι, eps i * x i * y i‖ ≤ ∑ i : ι, ‖eps i * x i * y i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖x i‖ * ‖y i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul, heps i, one_mul]
  have hBA : B * (2 : ℝ) ^ A = (2 : ℝ) ^ (-(2 * Q0)) := by
    simp only [B]
    rw [← two_rpow_add]
    congr 1
    ring
  have hsum_eq : ∑ _i : ι, B * (2 : ℝ) ^ A =
      (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (-(2 * Q0)) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hBA]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) s]
  have hcancel : (2 : ℝ) ^ (-(s : ℝ)) * (2 : ℝ) ^ (s : ℝ) = 1 := by
    rw [← two_rpow_add]
    have : -(s : ℝ) + (s : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hcontra : (2 : ℝ) ^ (-(s : ℝ)) * ‖∑ i : ι, eps i * x i * y i‖ <
      (2 : ℝ) ^ (-(2 * Q0)) := by
    calc (2 : ℝ) ^ (-(s : ℝ)) * ‖∑ i : ι, eps i * x i * y i‖
        ≤ (2 : ℝ) ^ (-(s : ℝ)) * ∑ i : ι, ‖x i‖ * ‖y i‖ := by
          exact mul_le_mul_of_nonneg_left hnorm_le (two_rpow_pos _).le
      _ < (2 : ℝ) ^ (-(s : ℝ)) * ∑ _i : ι, B * (2 : ℝ) ^ A := by
          exact mul_lt_mul_of_pos_left hsum_lt (two_rpow_pos _)
      _ = (2 : ℝ) ^ (-(s : ℝ)) * ((2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (-(2 * Q0))) := by
          rw [hsum_eq]
      _ = (2 : ℝ) ^ (-(2 * Q0)) := by
          rw [← mul_assoc, hcancel, one_mul]
  linarith

/-- Tightened pivot lower bound (`K = 2Q_0 + A + 4`): Walsh isolation gives a
component with modulus at least `2^{-(2Q_0+A)} = 16 · 2^{-K}`. -/
theorem pivot_lemma_quad_s2
    {ι : Type*} [Fintype ι] {s : ℕ} (hcard : Fintype.card ι = 2 ^ s)
    (F y eps : ι → ℂ) (heps : ∀ i, ‖eps i‖ = 1)
    {A Q0 : ℝ} (hA : 0 ≤ A)
    (hy : ∀ i, ‖y i‖ ≤ (2 : ℝ) ^ A)
    (hiso : (2 : ℝ) ^ (-(2 * Q0)) ≤
      (2 : ℝ) ^ (-(s : ℝ)) * ‖∑ i : ι, eps i * F i * y i‖) :
    ∃ b : ι, (2 : ℝ) ^ (-(2 * Q0 + A + 4)) ≤ ‖F b‖ := by
  obtain ⟨b, hb⟩ := walsh_isolation_lower_bound hcard F y eps heps hA hy hiso
  refine ⟨b, ?_⟩
  have hle : (2 : ℝ) ^ (-(2 * Q0 + A + 4)) ≤ (2 : ℝ) ^ (-(2 * Q0 + A)) := by
    apply two_rpow_le_of_le
    linarith
  exact le_trans hle hb

end PivotCore

/-! ## Part 2b: Walsh–Parseval over `Fin s → ZMod 2` and sharp characterization -/

section WalshParseval

/-- Walsh character `χ_α(x) = (-1)^{∑ i, (α i * x i).val}` on `Fin s → ZMod 2`. -/
def walshChar {s : ℕ} (α x : Fin s → ZMod 2) : ℂ :=
  (-1 : ℂ) ^ (∑ i : Fin s, (α i * x i).val)

lemma walshChar_add {s : ℕ} (α x y : Fin s → ZMod 2) :
    walshChar α (x + y) = walshChar α x * walshChar α y := by
  unfold walshChar
  have hprod : ∀ (f : Fin s → ℕ), (-1 : ℂ) ^ (∑ i, f i) = ∏ i, (-1 : ℂ) ^ f i := by
    intro f
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod (fun i => (α i * ((x + y) i)).val),
      hprod (fun i => (α i * x i).val),
      hprod (fun i => (α i * y i).val),
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, mul_add]
  have hvaladd : (α i * x i + α i * y i).val = ((α i * x i).val + (α i * y i).val) % 2 := by
    rw [ZMod.val_add]
  rw [hvaladd, ← pow_add]
  exact (pow_eq_pow_mod (a := (-1 : ℂ)) (n := 2)
    (m := (α i * x i).val + (α i * y i).val) (by norm_num)).symm

lemma walshChar_conj {s : ℕ} (α x : Fin s → ZMod 2) :
    (starRingEnd ℂ) (walshChar α x) = walshChar α x := by
  unfold walshChar
  simp

lemma walshChar_norm {s : ℕ} (α x : Fin s → ZMod 2) : ‖walshChar α x‖ = 1 := by
  unfold walshChar
  rw [norm_pow]
  simp

lemma sum_zmod2_neg_one_pow_mul (b : ZMod 2) :
    ∑ a : ZMod 2, (-1 : ℂ) ^ (a * b).val = if b = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt := ZMod.val_lt a
    have : a.val = 0 ∨ a.val = 1 := by omega
    rcases this with h0 | h1
    · left; exact (ZMod.val_eq_zero a).mp h0
    · right; exact (ZMod.val_eq_one (by norm_num) a).mp h1
  have hb : b = 0 ∨ b = 1 := by
    have hlt := ZMod.val_lt b
    have : b.val = 0 ∨ b.val = 1 := by omega
    rcases this with h0 | h1
    · left; exact (ZMod.val_eq_zero b).mp h0
    · right; exact (ZMod.val_eq_one (by norm_num) b).mp h1
  rw [huniv, Finset.sum_pair (by norm_num : (0 : ZMod 2) ≠ 1)]
  rcases hb with rfl | rfl
  · simp [ZMod.val_zero]
    norm_num
  · simp [ZMod.val_one]

lemma sum_walshChar {s : ℕ} (b : Fin s → ZMod 2) :
    ∑ α : Fin s → ZMod 2, walshChar α b =
      if b = 0 then ((2 : ℂ) ^ s) else 0 := by
  have hprod : ∀ α : Fin s → ZMod 2,
      walshChar α b = ∏ i : Fin s, (-1 : ℂ) ^ ((α i * b i).val) := by
    intro α
    unfold walshChar
    rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (a : ZMod 2) => (-1 : ℂ) ^ ((a * b i).val))]
  have hfac : ∀ i : Fin s,
      (∑ a : ZMod 2, (-1 : ℂ) ^ ((a * b i).val)) = if b i = 0 then 2 else 0 := by
    intro i
    exact sum_zmod2_neg_one_pow_mul (b i)
  simp_rw [hfac]
  by_cases hb : b = 0
  · subst hb
    simp [Finset.prod_const, Finset.card_univ]
  · simp only [hb, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma card_fin_zmod2 (s : ℕ) : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Unconditional Walsh–Parseval identity over `ι = Fin s → ZMod 2`. -/
theorem walsh_parseval (s : ℕ) (z : (Fin s → ZMod 2) → ℂ) :
    ∑ α : Fin s → ZMod 2,
      ‖∑ x : Fin s → ZMod 2,
        ((-1 : ℂ) ^ (∑ i : Fin s, (α i * x i).val)) * z x‖ ^ 2 =
      (2 : ℝ) ^ s * ∑ x : Fin s → ZMod 2, ‖z x‖ ^ 2 := by
  change ∑ α : Fin s → ZMod 2,
      ‖∑ x : Fin s → ZMod 2, walshChar α x * z x‖ ^ 2 =
      (2 : ℝ) ^ s * ∑ x : Fin s → ZMod 2, ‖z x‖ ^ 2
  let ι := Fin s → ZMod 2
  let W : ι → ℂ := fun α => ∑ x : ι, walshChar α x * z x
  have hcast : ((∑ α : ι, ‖W α‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ s * ∑ x : ι, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
    have hL : ((∑ α : ι, ‖W α‖ ^ 2 : ℝ) : ℂ) =
        ∑ α : ι, W α * (starRingEnd ℂ) (W α) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.mul_conj' (W α)]
      norm_cast
    have hW_conj : ∀ α : ι, W α * (starRingEnd ℂ) (W α) =
        ∑ x : ι, ∑ y : ι,
          walshChar α x * walshChar α y * z x * (starRingEnd ℂ) (z y) := by
      intro α
      have hconj : (starRingEnd ℂ) (W α) =
          ∑ y : ι, walshChar α y * (starRingEnd ℂ) (z y) := by
        dsimp [W]
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, walshChar_conj]
      rw [hconj]
      dsimp [W]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hLexpand : ∑ α : ι, W α * (starRingEnd ℂ) (W α) =
        ∑ x : ι, ∑ y : ι,
          (∑ α : ι, walshChar α x * walshChar α y) * z x * (starRingEnd ℂ) (z y) := by
      simp_rw [hW_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hxy0 : ∀ x y : ι, x + y = 0 ↔ y = x := by
      intro x y
      constructor
      · intro h
        have hy : y = -x := eq_neg_of_add_eq_zero_right h
        have hneg : (-x : ι) = x := by
          funext i
          exact ZMod.neg_eq_self_mod_two (x i)
        rw [hy, hneg]
      · intro h
        rw [h]
        funext i
        show x i + x i = 0
        have hneg := ZMod.neg_eq_self_mod_two (x i)
        calc x i + x i = x i + (-x i) := by rw [hneg]
          _ = 0 := add_neg_cancel _
    have hdiag : ∀ x : ι,
        ∑ y : ι, (∑ α : ι, walshChar α x * walshChar α y) * z x * (starRingEnd ℂ) (z y) =
          ((2 : ℂ) ^ s) * z x * (starRingEnd ℂ) (z x) := by
      intro x
      have hsum1 : ∀ y : ι,
          (∑ α : ι, walshChar α x * walshChar α y) =
            if x + y = 0 then ((2 : ℂ) ^ s) else 0 := by
        intro y
        have hxy : ∑ α : ι, walshChar α x * walshChar α y =
            ∑ α : ι, walshChar α (x + y) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [walshChar_add]
        rw [hxy]
        exact sum_walshChar (x + y)
      simp_rw [hsum1]
      have hcongr : ∀ y : ι,
          (if x + y = 0 then ((2 : ℂ) ^ s) else 0) * z x * (starRingEnd ℂ) (z y) =
            if y = x then ((2 : ℂ) ^ s) * z x * (starRingEnd ℂ) (z y) else 0 := by
        intro y
        by_cases h : y = x
        · have hzero : x + y = 0 := (hxy0 x y).mpr h
          rw [ite_eq_left hzero, ite_eq_left h]
        · have hnz : x + y ≠ 0 := fun hz => h ((hxy0 x y).mp hz)
          rw [ite_eq_right hnz, ite_eq_right h]
          ring
      simp_rw [hcongr]
      rw [Finset.sum_ite_eq' Finset.univ x
        (fun y => ((2 : ℂ) ^ s) * z x * (starRingEnd ℂ) (z y))]
      simp
    calc ((∑ α : ι, ‖W α‖ ^ 2 : ℝ) : ℂ)
        = ∑ α : ι, W α * (starRingEnd ℂ) (W α) := hL
      _ = ∑ x : ι, ∑ y : ι,
          (∑ α : ι, walshChar α x * walshChar α y) * z x * (starRingEnd ℂ) (z y) := hLexpand
      _ = ∑ x : ι, ((2 : ℂ) ^ s) * z x * (starRingEnd ℂ) (z x) := by
          refine Finset.sum_congr rfl fun x _ => hdiag x
      _ = ((2 : ℂ) ^ s) * ∑ x : ι, z x * (starRingEnd ℂ) (z x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = ((2 : ℂ) ^ s) * ∑ x : ι, ((‖z x‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.mul_conj' (z x)]
          norm_cast
      _ = (((2 : ℝ) ^ s * ∑ x : ι, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
  exact Complex.ofReal_inj.mp hcast

/-- Unconditional Parseval isolation: the energy hypothesis alone yields a
Walsh coefficient satisfying the isolation inequality. -/
theorem walsh_isolation_from_energy {s : ℕ}
    (F y : (Fin s → ZMod 2) → ℂ) {A Q0 : ℝ}
    (_hA : 0 ≤ A)
    (_hy : ∀ x, ‖y x‖ ≤ (2 : ℝ) ^ A)
    (henergy : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(4 * Q0)) ≤
      ∑ x : Fin s → ZMod 2, ‖F x * y x‖ ^ 2) :
    ∃ α : Fin s → ZMod 2,
      (2 : ℝ) ^ (-(2 * Q0)) ≤
        (2 : ℝ) ^ (-(s : ℝ)) *
          ‖∑ x : Fin s → ZMod 2, walshChar α x * F x * y x‖ := by
  let ι := Fin s → ZMod 2
  let z : ι → ℂ := fun x => F x * y x
  let W : ι → ℂ := fun α => ∑ x : ι, walshChar α x * F x * y x
  let a : ℝ := (2 : ℝ) ^ (-(2 * Q0))
  let c : ℝ := (2 : ℝ) ^ s
  have ha_pos : 0 < a := two_rpow_pos _
  have hc_pos : 0 < c := by positivity
  have hW_eq : ∀ α : ι, W α = ∑ x : ι, walshChar α x * z x := by
    intro α
    dsimp [W, z]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hsum_eq : ∑ α : ι, ‖W α‖ ^ 2 = c * ∑ x : ι, ‖z x‖ ^ 2 := by
    simp_rw [hW_eq]
    dsimp [c]
    exact walsh_parseval s z
  by_contra hcon
  push Not at hcon
  have hbound : ∀ α : ι, ‖W α‖ < c * a := by
    intro α
    have h1 : (2 : ℝ) ^ (-(s : ℝ)) * ‖W α‖ < a := hcon α
    have h2 := mul_lt_mul_of_pos_left h1 (two_rpow_pos (s : ℝ))
    have hleft : (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (-(s : ℝ)) * ‖W α‖) = ‖W α‖ := by
      rw [← mul_assoc, ← two_rpow_add]
      have hs : (s : ℝ) + -(s : ℝ) = 0 := by ring
      rw [hs, Real.rpow_zero, one_mul]
    rw [hleft] at h2
    have hc_eq : c = (2 : ℝ) ^ (s : ℝ) := (Real.rpow_natCast (2 : ℝ) s).symm
    rwa [← hc_eq] at h2
  have hsum_lt : ∑ α : ι, ‖W α‖ ^ 2 < ∑ _α : ι, (c * a) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro α _
      have hpos : 0 ≤ ‖W α‖ := norm_nonneg _
      have hba : 0 ≤ c * a := (mul_pos hc_pos ha_pos).le
      nlinarith [hbound α]
    · refine ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
      have hpos : 0 ≤ ‖W (fun _ => 0)‖ := norm_nonneg _
      have hba : 0 ≤ c * a := (mul_pos hc_pos ha_pos).le
      nlinarith [hbound (fun _ => 0)]
  have hcard : Fintype.card ι = 2 ^ s := card_fin_zmod2 s
  have hcardcast : ((2 ^ s : ℕ) : ℝ) = c := by
    dsimp [c]
    push_cast
    rfl
  have ha2 : a ^ 2 = (2 : ℝ) ^ (-(4 * Q0)) := by
    dsimp [a]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * Q0))) 2]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hrhs : ∑ _α : ι, (c * a) ^ 2 = c * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(4 * Q0))) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [hcardcast, mul_pow, ha2]
    dsimp [c]
    rw [← pow_mul]
    congr 2
    ring
  have hlt_energy : ∑ α : ι, ‖W α‖ ^ 2 < c * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(4 * Q0))) := by
    rw [← hrhs]
    exact hsum_lt
  have hgeo : c * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(4 * Q0))) ≤ ∑ α : ι, ‖W α‖ ^ 2 := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left henergy (by positivity)
  linarith

/-- Unconditional Walsh isolation lower bound: no `hiso` hypothesis is needed. -/
theorem walsh_isolation_lower_bound_unconditional {s : ℕ}
    (F y : (Fin s → ZMod 2) → ℂ) {A Q0 : ℝ} (hA : 0 ≤ A)
    (hy : ∀ x, ‖y x‖ ≤ (2 : ℝ) ^ A)
    (henergy : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(4 * Q0)) ≤
      ∑ x : Fin s → ZMod 2, ‖F x * y x‖ ^ 2) :
    ∃ b : Fin s → ZMod 2, (2 : ℝ) ^ (-(2 * Q0 + A)) ≤ ‖F b‖ := by
  obtain ⟨α, hα⟩ := walsh_isolation_from_energy F y hA hy henergy
  have hcard : Fintype.card (Fin s → ZMod 2) = 2 ^ s := card_fin_zmod2 s
  have heps : ∀ x : Fin s → ZMod 2, ‖walshChar α x‖ = 1 := fun x => walshChar_norm α x
  exact walsh_isolation_lower_bound hcard F y (walshChar α) heps hA hy hα

/-- Sharp counterexample: for `F ≡ 0` the isolation conclusion fails, so a
nonzero lower-energy premise is necessary. -/
theorem walsh_isolation_needs_nonzero
    {ι : Type*} [Fintype ι] {F : ι → ℂ} {A Q0 : ℝ} (hF : F = 0) :
    ¬ ∃ b : ι, (2 : ℝ) ^ (-(2 * Q0 + A)) ≤ ‖F b‖ := by
  subst hF
  rintro ⟨b, hb⟩
  simp at hb
  have hpos : 0 < (2 : ℝ) ^ (-(2 * Q0 + A)) := two_rpow_pos _
  have hpos' : 0 < (2 : ℝ) ^ (-A + -(2 * Q0)) := by
    convert hpos using 2
    ring
  linarith

end WalshParseval

/-! ## Part 3: Blaschke–Harnack stability (Eq. 6) -/

section BlaschkeHarnack

/-- Unit-disk Blaschke factor `B_w(z) = (z - w) / (1 - conj(w) z)`. -/
def blaschkeFactor (w z : ℂ) : ℂ :=
  (z - w) / (1 - (starRingEnd ℂ) w * z)

/-- Single Blaschke-factor lower bound: if `|w| < 1`, `|z| < 1`, and
`||z| - |w|| ≥ δ_z > 0`, then `|B_w(z)| ≥ δ_z / 2`. -/
theorem blaschkeFactor_norm_ge {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    {δz : ℝ} (hδz : 0 < δz) (hsep : δz ≤ |‖z‖ - ‖w‖|) :
    δz / 2 ≤ ‖blaschkeFactor w z‖ := by
  have hprod_lt : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
  have hden_ge : 1 - ‖w‖ * ‖z‖ ≤ ‖1 - (starRingEnd ℂ) w * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) w * z)
    simpa [norm_mul, norm_star] using h
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ := lt_of_lt_of_le (by linarith) hden_ge
  have hden_lt : ‖1 - (starRingEnd ℂ) w * z‖ < 2 := by
    have h := norm_sub_le (1 : ℂ) ((starRingEnd ℂ) w * z)
    have h' : ‖1 - (starRingEnd ℂ) w * z‖ ≤ 1 + ‖w‖ * ‖z‖ := by
      simpa [norm_mul, norm_star] using h
    linarith
  have hden_ne : 1 - (starRingEnd ℂ) w * z ≠ 0 := norm_pos_iff.mp hden_pos
  have hnum : δz ≤ ‖z - w‖ := le_trans hsep (abs_norm_sub_norm_le z w)
  rw [blaschkeFactor, norm_div]
  have h1 : δz / 2 ≤ δz / ‖1 - (starRingEnd ℂ) w * z‖ := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    nlinarith [hδz, hden_lt]
  have h2 : δz / ‖1 - (starRingEnd ℂ) w * z‖ ≤
      ‖z - w‖ / ‖1 - (starRingEnd ℂ) w * z‖ :=
    div_le_div_of_nonneg_right hnum hden_pos.le
  exact le_trans h1 h2

/-- Product lower bound over `N_0` zeros when the moduli are separated from
`|z|` by `h / (4 (N_0 + 1))`. -/
theorem blaschkeProduct_norm_ge {N0 : ℕ} {h : ℝ} (hh : 0 < h)
    (w : Fin N0 → ℂ) (hw : ∀ k, ‖w k‖ < 1) {z : ℂ} (hz : ‖z‖ < 1)
    (hsep : ∀ k : Fin N0, h / (4 * ((N0 : ℝ) + 1)) ≤ |‖z‖ - ‖w k‖|) :
    (h / (8 * ((N0 : ℝ) + 1))) ^ N0 ≤
      ∏ k : Fin N0, ‖blaschkeFactor (w k) z‖ := by
  have hδz : 0 < h / (4 * ((N0 : ℝ) + 1)) := by positivity
  have hterm : ∀ k : Fin N0,
      h / (8 * ((N0 : ℝ) + 1)) ≤ ‖blaschkeFactor (w k) z‖ := by
    intro k
    have hk := blaschkeFactor_norm_ge (hw k) hz hδz (hsep k)
    have heq : h / (4 * ((N0 : ℝ) + 1)) / 2 = h / (8 * ((N0 : ℝ) + 1)) := by field_simp; ring
    rwa [heq] at hk
  calc (h / (8 * ((N0 : ℝ) + 1))) ^ N0
      = ∏ _k : Fin N0, (h / (8 * ((N0 : ℝ) + 1))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ k : Fin N0, ‖blaschkeFactor (w k) z‖ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => hterm k)

/-- Explicit algebraic Harnack factor: for `0 ≤ r ≤ 3/4` and `R ≥ 7/8`,
`(1 + r/R)/(1 - r/R) ≤ 13`. -/
theorem harnack_factor_le_thirteen {r R : ℝ} (hr : 0 ≤ r) (hr3 : r ≤ 3 / 4)
    (hR : 7 / 8 ≤ R) :
    (1 + r / R) / (1 - r / R) ≤ 13 := by
  have hRpos : 0 < R := by linarith
  have hden : 0 < 1 - r / R := by
    rw [sub_pos, div_lt_one hRpos]
    linarith
  have hrR : r / R ≤ 6 / 7 := by
    rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 7)]
    nlinarith
  rw [div_le_iff₀ hden]
  nlinarith [hrR]

/-- The exact value of the Harnack factor at `r_0 = 3/4, R_0 = 7/8` is `13`. -/
theorem harnack_factor_at_three_quarters :
    (1 + (3 / 4 : ℝ) / (7 / 8)) / (1 - (3 / 4 : ℝ) / (7 / 8)) = 13 := by
  norm_num

/-- Harnack lower bound for a zero-free function with `|f_*(0)| ≥ 2^{-K}` and
`|f_*| ≤ M = 2^A` on `|z| ≤ 7/8`: on `|z| ≤ 3/4`, `|f_*| ≥ 2^{A - 13(A+K)}`. -/
theorem harnack_zero_free_lower_bound {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {fstar : ℂ → ℂ} {z : ℂ}
    (hf0 : (2 : ℝ) ^ (-K) ≤ ‖fstar 0‖)
    (hfpos : 0 < ‖fstar z‖)
    (hHarnack : Real.log ((2 : ℝ) ^ A / ‖fstar z‖) ≤
      13 * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖)) :
    (2 : ℝ) ^ (A - 13 * (A + K)) ≤ ‖fstar z‖ := by
  have hf0pos : 0 < ‖fstar 0‖ := lt_of_lt_of_le (two_rpow_pos (-K)) hf0
  have hMpos : 0 < (2 : ℝ) ^ A := two_rpow_pos A
  have hquot_pos : 0 < (2 : ℝ) ^ A / ‖fstar 0‖ := div_pos hMpos hf0pos
  have hquot_zpos : 0 < (2 : ℝ) ^ A / ‖fstar z‖ := div_pos hMpos hfpos
  have hexp := Real.exp_le_exp.mpr hHarnack
  rw [Real.exp_log hquot_zpos] at hexp
  have hexp13 : Real.exp (13 * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖)) =
      ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 := by
    rw [show (13 : ℝ) * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖) =
        ((13 : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖) by norm_num]
    rw [Real.exp_nat_mul, Real.exp_log hquot_pos]
  rw [hexp13] at hexp
  have hquot_le : (2 : ℝ) ^ A / ‖fstar 0‖ ≤ (2 : ℝ) ^ (A + K) := by
    rw [div_le_iff₀ hf0pos]
    have h1 : (2 : ℝ) ^ (A + K) * (2 : ℝ) ^ (-K) = (2 : ℝ) ^ A := by
      rw [← two_rpow_add]
      congr 1
      ring
    calc (2 : ℝ) ^ A = (2 : ℝ) ^ (A + K) * (2 : ℝ) ^ (-K) := h1.symm
      _ ≤ (2 : ℝ) ^ (A + K) * ‖fstar 0‖ :=
          mul_le_mul_of_nonneg_left hf0 (two_rpow_pos (A + K)).le
  have hpow_le : ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 ≤ (2 : ℝ) ^ (13 * (A + K)) := by
    calc ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 ≤ ((2 : ℝ) ^ (A + K)) ^ 13 :=
          pow_le_pow_left₀ (by positivity) hquot_le 13
      _ = (2 : ℝ) ^ (13 * (A + K)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (A + K)) 13]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
  have hquot_zle : (2 : ℝ) ^ A / ‖fstar z‖ ≤ (2 : ℝ) ^ (13 * (A + K)) := le_trans hexp hpow_le
  have hMle : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (13 * (A + K)) * ‖fstar z‖ := by
    have h := (div_le_iff₀ hfpos).mp hquot_zle
    simpa [mul_comm] using h
  have hfinal : (2 : ℝ) ^ A / (2 : ℝ) ^ (13 * (A + K)) ≤ ‖fstar z‖ := by
    rw [div_le_iff₀ (two_rpow_pos (13 * (A + K)))]
    simpa [mul_comm] using hMle
  have hsub : (2 : ℝ) ^ A / (2 : ℝ) ^ (13 * (A + K)) =
      (2 : ℝ) ^ (A - 13 * (A + K)) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  rwa [hsub] at hfinal

/-! ### Classical Harnack inequality from the Poisson integral formula -/

/-- Pointwise upper bound for the Poisson kernel at the origin:
`P_w(z) ≤ (R + r)/(R - r)` for `|z| = R > r = |w|`. -/
lemma poissonKernel_le {w z : ℂ} {R r : ℝ}
    (hz : ‖z‖ = R) (hw : ‖w‖ = r) (hr : r < R) :
    poissonKernel 0 w z ≤ (R + r) / (R - r) := by
  have hrmem : z ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hz
  have hwmem : w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h := re_herglotzRieszKernel_le (c := (0 : ℂ)) (w := w) (R := R) (z := z) hrmem hwmem
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simpa [herglotzRieszKernel_def, Function.comp_apply, hw] using h

/-- Pointwise lower bound for the Poisson kernel at the origin:
`(R - r)/(R + r) ≤ P_w(z)` for `|z| = R > r = |w|`. -/
lemma poissonKernel_ge {w z : ℂ} {R r : ℝ}
    (hz : ‖z‖ = R) (hw : ‖w‖ = r) (hr : r < R) :
    (R - r) / (R + r) ≤ poissonKernel 0 w z := by
  have hrmem : z ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hz
  have hwmem : w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h := le_re_herglotzRieszKernel (c := (0 : ℂ)) (w := w) (R := R) (z := z) hrmem hwmem
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simpa [herglotzRieszKernel_def, Function.comp_apply, hw] using h

/-- Combined pointwise Poisson kernel bounds. -/
lemma poissonKernel_bounds {w z : ℂ} {R r : ℝ}
    (hz : ‖z‖ = R) (hw : ‖w‖ = r) (hr : r < R) :
    (R - r) / (R + r) ≤ poissonKernel 0 w z ∧
      poissonKernel 0 w z ≤ (R + r) / (R - r) :=
  ⟨poissonKernel_ge hz hw hr, poissonKernel_le hz hw hr⟩

/-- Classical Harnack upper inequality from Mathlib's Poisson integral formula. -/
theorem harnack_upper_of_harmonicOnNhd
    {u : ℂ → ℝ} {R : ℝ} {w : ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) R))
    (hnonneg : ∀ z ∈ Metric.sphere (0 : ℂ) R, 0 ≤ u z)
    (hw : w ∈ Metric.ball (0 : ℂ) R) :
    u w ≤ ((R + ‖w‖) / (R - ‖w‖)) * u 0 := by
  have hR : 0 < R := by
    have h1 : dist w 0 < R := by simpa [Metric.mem_ball] using hw
    rw [dist_zero_right] at h1
    linarith [norm_nonneg w]
  have hRle : 0 ≤ R := hR.le
  have hu_sphere : ContinuousOn u (Metric.sphere (0 : ℂ) R) :=
    hu.continuousOn.mono sphere_subset_closedBall
  have hu_int : CircleIntegrable u 0 R := hu_sphere.circleIntegrable hRle
  have hw_not : w ∉ Metric.sphere (0 : ℂ) |R| := by
    intro hwm
    have hnorm : ‖w‖ = |R| := by
      rw [Metric.mem_sphere, dist_zero_right] at hwm
      exact hwm
    rw [abs_of_pos hR] at hnorm
    have h2 : dist w 0 < R := by simpa [Metric.mem_ball] using hw
    rw [dist_zero_right] at h2
    linarith
  have hpk_cont : ContinuousOn (poissonKernel (0 : ℂ) w) (Metric.sphere (0 : ℂ) |R|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (c := (0 : ℂ)) hw_not)
  have hpk_int : CircleIntegrable (poissonKernel (0 : ℂ) w • u) 0 R :=
    hu_int.continuousOn_smul hpk_cont
  have hconst_int : CircleIntegrable (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R :=
    hu_int.const_smul
  have hpoint : ∀ z ∈ Metric.sphere (0 : ℂ) |R|,
      (poissonKernel (0 : ℂ) w • u) z ≤ (((R + ‖w‖) / (R - ‖w‖)) • u) z := by
    intro z hz
    have hzR : z ∈ Metric.sphere (0 : ℂ) R := by
      rw [abs_of_pos hR] at hz
      exact hz
    have hnormz : ‖z‖ = R := by
      rw [Metric.mem_sphere, dist_zero_right] at hzR
      exact hzR
    have hnormw : ‖w‖ < R := by
      have h2 : dist w 0 < R := by simpa [Metric.mem_ball] using hw
      rwa [dist_zero_right] at h2
    have hker := poissonKernel_le (w := w) (z := z) (R := R) (r := ‖w‖)
      hnormz rfl hnormw
    have hle := mul_le_mul_of_nonneg_right hker (hnonneg z hzR)
    simpa [Pi.smul_apply, smul_eq_mul] using hle
  have hmono := Real.circleAverage_mono hpk_int hconst_int hpoint
  have hpois : Real.circleAverage (poissonKernel (0 : ℂ) w • u) 0 R = u w :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hu hw
  have hmean : Real.circleAverage u 0 R = u 0 := by
    have hu' : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) |R|) := by
      simpa [abs_of_pos hR] using hu
    simpa using (InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := u) (c := (0:ℂ)) (R := R) hu')
  have hsmul : Real.circleAverage (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R =
      ((R + ‖w‖) / (R - ‖w‖)) * Real.circleAverage u 0 R := by
    simpa [smul_eq_mul] using
      (Real.circleAverage_smul (f := u) (a := (R + ‖w‖) / (R - ‖w‖)) (c := (0:ℂ)) (R := R))
  calc u w = Real.circleAverage (poissonKernel (0 : ℂ) w • u) 0 R := hpois.symm
    _ ≤ Real.circleAverage (((R + ‖w‖) / (R - ‖w‖)) • u) 0 R := hmono
    _ = ((R + ‖w‖) / (R - ‖w‖)) * Real.circleAverage u 0 R := hsmul
    _ = ((R + ‖w‖) / (R - ‖w‖)) * u 0 := by rw [hmean]

/-- Harnack lower bound for a zero-free function, now deduced from the classical
Harnack upper inequality instead of a raw `hHarnack` hypothesis. -/
theorem harnack_zero_free_lower_bound_from_harmonic
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {fstar : ℂ → ℂ} {w : ℂ}
    (hf0 : (2 : ℝ) ^ (-K) ≤ ‖fstar 0‖)
    (hfpos : 0 < ‖fstar w‖)
    (hw : ‖w‖ ≤ 3 / 4)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 8), ‖fstar z‖ ≤ (2 : ℝ) ^ A)
    (hharm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ((2 : ℝ) ^ A / ‖fstar z‖))
      (Metric.closedBall (0 : ℂ) (7 / 8))) :
    (2 : ℝ) ^ (A - 13 * (A + K)) ≤ ‖fstar w‖ := by
  let u : ℂ → ℝ := fun z => Real.log ((2 : ℝ) ^ A / ‖fstar z‖)
  have hf0pos : 0 < ‖fstar 0‖ := lt_of_lt_of_le (two_rpow_pos (-K)) hf0
  have hball : w ∈ Metric.ball (0 : ℂ) (7 / 8) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg w]
  have hnonneg : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 8), 0 ≤ u z := by
    intro z hz
    have hle : ‖fstar z‖ ≤ (2 : ℝ) ^ A := hbound z hz
    by_cases hzero : ‖fstar z‖ = 0
    · simp [u, hzero]
    · have hposz : 0 < ‖fstar z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hge : 1 ≤ (2 : ℝ) ^ A / ‖fstar z‖ := by
        rw [one_le_div hposz]
        exact hle
      exact Real.log_nonneg hge
  have hupper := harnack_upper_of_harmonicOnNhd (u := u) (R := 7 / 8) (w := w)
    hharm hnonneg hball
  have hfactor_le : ((7 / 8 : ℝ) + ‖w‖) / ((7 / 8 : ℝ) - ‖w‖) ≤ 13 := by
    have h := harnack_factor_le_thirteen (r := ‖w‖) (R := 7 / 8) (norm_nonneg w) hw (by norm_num)
    have heq : ((7 / 8 : ℝ) + ‖w‖) / ((7 / 8 : ℝ) - ‖w‖) =
        (1 + ‖w‖ / (7 / 8)) / (1 - ‖w‖ / (7 / 8)) := by
      field_simp
    rwa [heq]
  have hquot_pos : 0 < (2 : ℝ) ^ A / ‖fstar 0‖ := div_pos (two_rpow_pos A) hf0pos
  have hquot_wpos : 0 < (2 : ℝ) ^ A / ‖fstar w‖ := div_pos (two_rpow_pos A) hfpos
  have hmain : ∀ (_hlog : Real.log ((2 : ℝ) ^ A / ‖fstar w‖) ≤
      13 * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖)),
      (2 : ℝ) ^ (A - 13 * (A + K)) ≤ ‖fstar w‖ := by
    intro hlog
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hquot_wpos] at hexp
    have hexp13 : Real.exp (13 * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖)) =
        ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 := by
      rw [show (13 : ℝ) * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖) =
          ((13 : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ A / ‖fstar 0‖) by norm_num]
      rw [Real.exp_nat_mul, Real.exp_log hquot_pos]
    rw [hexp13] at hexp
    have hquot_le : (2 : ℝ) ^ A / ‖fstar 0‖ ≤ (2 : ℝ) ^ (A + K) := by
      rw [div_le_iff₀ hf0pos]
      have h1 : (2 : ℝ) ^ (A + K) * (2 : ℝ) ^ (-K) = (2 : ℝ) ^ A := by
        rw [← two_rpow_add]
        congr 1
        ring
      calc (2 : ℝ) ^ A = (2 : ℝ) ^ (A + K) * (2 : ℝ) ^ (-K) := h1.symm
        _ ≤ (2 : ℝ) ^ (A + K) * ‖fstar 0‖ :=
            mul_le_mul_of_nonneg_left hf0 (two_rpow_pos (A + K)).le
    have hpow_le : ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 ≤ (2 : ℝ) ^ (13 * (A + K)) := by
      calc ((2 : ℝ) ^ A / ‖fstar 0‖) ^ 13 ≤ ((2 : ℝ) ^ (A + K)) ^ 13 :=
            pow_le_pow_left₀ (by positivity) hquot_le 13
        _ = (2 : ℝ) ^ (13 * (A + K)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (A + K)) 13]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
    have hquot_zle : (2 : ℝ) ^ A / ‖fstar w‖ ≤ (2 : ℝ) ^ (13 * (A + K)) :=
      le_trans hexp hpow_le
    have hMle : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (13 * (A + K)) * ‖fstar w‖ := by
      have h := (div_le_iff₀ hfpos).mp hquot_zle
      simpa [mul_comm] using h
    have hfinal : (2 : ℝ) ^ A / (2 : ℝ) ^ (13 * (A + K)) ≤ ‖fstar w‖ := by
      rw [div_le_iff₀ (two_rpow_pos (13 * (A + K)))]
      simpa [mul_comm] using hMle
    have hsub : (2 : ℝ) ^ A / (2 : ℝ) ^ (13 * (A + K)) =
        (2 : ℝ) ^ (A - 13 * (A + K)) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    rwa [hsub] at hfinal
  by_cases h0 : 0 ≤ u 0
  · have huw : u w ≤ 13 * u 0 :=
      le_trans hupper (mul_le_mul_of_nonneg_right hfactor_le h0)
    apply hmain
    simpa [u] using huw
  · have h0neg : u 0 < 0 := lt_of_not_ge h0
    have hwlt : ‖w‖ < 7 / 8 := by linarith [norm_nonneg w]
    have hfactor_ge1 : 1 ≤ ((7 / 8 : ℝ) + ‖w‖) / ((7 / 8 : ℝ) - ‖w‖) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 7 / 8 - ‖w‖)]
      linarith [norm_nonneg w]
    have huw0 : u w ≤ u 0 := by
      have h1 : ((7 / 8 : ℝ) + ‖w‖) / ((7 / 8 : ℝ) - ‖w‖) * u 0 ≤ u 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfactor_ge1) h0neg.le
        nlinarith
      exact le_trans hupper h1
    have hexp := Real.exp_le_exp.mpr huw0
    rw [Real.exp_log hquot_wpos] at hexp
    have hu0exp : Real.exp (u 0) = (2 : ℝ) ^ A / ‖fstar 0‖ := by
      dsimp [u]
      exact Real.exp_log hquot_pos
    rw [hu0exp] at hexp
    have hq0_lt_one : (2 : ℝ) ^ A / ‖fstar 0‖ < 1 := by
      have hlog0 : Real.log ((2 : ℝ) ^ A / ‖fstar 0‖) < 0 := by
        dsimp [u] at h0neg
        exact h0neg
      exact (Real.log_neg_iff hquot_pos).mp hlog0
    have hqw_lt_one : (2 : ℝ) ^ A / ‖fstar w‖ < 1 := lt_of_le_of_lt hexp hq0_lt_one
    have hMlt : (2 : ℝ) ^ A < ‖fstar w‖ := (div_lt_one hfpos).mp hqw_lt_one
    have hleA : (2 : ℝ) ^ (A - 13 * (A + K)) ≤ (2 : ℝ) ^ A := by
      apply two_rpow_le_of_le
      nlinarith
    exact le_trans hleA (le_of_lt hMlt)

/-- Combining the Blaschke product lower bound with the Harnack bound yields
`|f(z)| ≥ 2^{-Z}` on the chosen circle. -/
theorem blaschke_harnack_lower_bound
    {N0 : ℕ} {h : ℝ} (hh : 0 < h) (w : Fin N0 → ℂ) (hw : ∀ k, ‖w k‖ < 1)
    {A K Z : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {fstar : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (hstar : (2 : ℝ) ^ (A - 13 * (A + K)) ≤ ‖fstar z‖)
    (hsep : ∀ k : Fin N0, h / (4 * ((N0 : ℝ) + 1)) ≤ |‖z‖ - ‖w k‖|)
    (hZineq : (2 : ℝ) ^ (-Z) ≤
      (2 : ℝ) ^ (A - 13 * (A + K)) * (h / (8 * ((N0 : ℝ) + 1))) ^ N0) :
    (2 : ℝ) ^ (-Z) ≤
      ‖fstar z * ∏ k : Fin N0, blaschkeFactor (w k) z‖ := by
  have hprod := blaschkeProduct_norm_ge hh w hw hz hsep
  rw [norm_mul, norm_prod]
  exact le_trans hZineq (mul_le_mul hstar hprod (by positivity) (norm_nonneg _))

/-- Eq. 6 quantitative inverse bound (exponent form): with the intermediate
circle bounds `B_1 ≤ 2^{2A+K+3Z+4} δ` and
`B_2 ≤ 2^{4A+K+5Z+4} δ`, the maximum is at most
`2^{6Z+5A+2K+10} δ`. -/
theorem eq6_quantitative_inverse_bound
    {A K Z δ B1 B2 : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hB1 : B1 ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 4) * δ)
    (hB2 : B2 ≤ (2 : ℝ) ^ (4 * A + K + 5 * Z + 4) * δ) :
    max B1 B2 ≤ (2 : ℝ) ^ (6 * Z + 5 * A + 2 * K + 10) * δ := by
  have h1 : (2 : ℝ) ^ (2 * A + K + 3 * Z + 4) * δ ≤
      (2 : ℝ) ^ (6 * Z + 5 * A + 2 * K + 10) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    apply two_rpow_le_of_le
    nlinarith
  have h2 : (2 : ℝ) ^ (4 * A + K + 5 * Z + 4) * δ ≤
      (2 : ℝ) ^ (6 * Z + 5 * A + 2 * K + 10) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    apply two_rpow_le_of_le
    nlinarith
  exact max_le (le_trans hB1 h1) (le_trans hB2 h2)

/-- Blaschke–Harnack stability (Eq. 6): main culminating quantitative bound. -/
theorem blaschke_harnack_stability
    {A K Z δ B1 B2 : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hB1 : B1 ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 4) * δ)
    (hB2 : B2 ≤ (2 : ℝ) ^ (4 * A + K + 5 * Z + 4) * δ) :
    max B1 B2 ≤ (2 : ℝ) ^ (6 * Z + 5 * A + 2 * K + 10) * δ :=
  eq6_quantitative_inverse_bound hA hK hZ hδ hB1 hB2

/-! ### Eq. 6 intermediate-circle bounds from residual perturbations -/

/-- Exact algebraic identity for the linear residual:
if `G * g = H * f`, then `G * (q - c * g) = (G * q - H * p) + H * (p - c * f)`. -/
lemma residual_algebraic_identity
    (G H f g p q c : ℂ) (hg : G * g = H * f) :
    G * (q - c * g) = (G * q - H * p) + H * (p - c * f) := by
  have h1 : H * (p - c * f) = H * p - c * (H * f) := by ring
  rw [h1, ← hg]
  ring

/-- Fundamental Theorem of Calculus / mean-value bound along the radial segment
`[0, w]`: a holomorphic function with derivative bounded by `C` on the closed ball
moves by at most `C ‖w‖`. -/
lemma radial_segment_norm_sub_le
    {g : ℂ → ℂ} {R C : ℝ} {w : ℂ}
    (hR : 0 < R) (hw : w ∈ Metric.closedBall (0 : ℂ) R)
    (hgd : ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ g z)
    (hC : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv g z‖ ≤ C) :
    ‖g w - g 0‖ ≤ C * ‖w‖ := by
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact hR.le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := g) (s := Metric.closedBall (0 : ℂ) R) (x := (0 : ℂ)) (y := w) (C := C)
    hgd hC (convex_closedBall (0 : ℂ) R) h0 hw
  simpa using h

/-- Exact Wronskian quotient identity:
`(p/f)' = ((2G p' - G' p) f - (2G f' - G' f) p) / (2 G f²)`. -/
lemma deriv_div_wronskian_identity
    {f G p : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hp : DifferentiableAt ℂ p z)
    (hfz : f z ≠ 0) (hGz : G z ≠ 0) :
    deriv (fun x => p x / f x) z =
      ((2 * G z * deriv p z - deriv G z * p z) * f z -
        (2 * G z * deriv f z - deriv G z * f z) * p z) /
        (2 * G z * (f z) ^ 2) := by
  rw [deriv_fun_div hp hf hfz]
  rw [div_eq_div_iff (pow_ne_zero 2 hfz)
    (mul_ne_zero (mul_ne_zero two_ne_zero hGz) (pow_ne_zero 2 hfz))]
  ring

/-- Simplified Wronskian quotient formula when `2G f' - G'f = 0`. -/
lemma deriv_div_of_wronskian_zero
    {f G p : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hp : DifferentiableAt ℂ p z)
    (hfz : f z ≠ 0) (hGz : G z ≠ 0)
    (hWf : 2 * G z * deriv f z - deriv G z * f z = 0) :
    deriv (fun x => p x / f x) z =
      (2 * G z * deriv p z - deriv G z * p z) / (2 * G z * f z) := by
  rw [deriv_div_wronskian_identity hf hp hfz hGz, hWf, zero_mul, sub_zero]
  field_simp [hfz, hGz]

/-- Sharp `B1` residual bound (with exponent `+3`), obtained by integrating the
Wronskian quotient identity along the radial segment `[0, w]` and multiplying by
`‖f w‖ ≤ 2^A`. -/
theorem eq6_residual_B1_bound_sharp
    {f G p : ℂ → ℂ} {R Z A K δ : ℝ} {w c : ℂ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (_hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) R)
    (hf_diff : Differentiable ℂ f)
    (_hG_diff : Differentiable ℂ G)
    (hp_diff : Differentiable ℂ p)
    (hWf : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      2 * G z * deriv f z - deriv G z * f z = 0)
    (hc : p 0 = c * f 0)
    (hf_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-Z) ≤ ‖f z‖)
    (hG_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-(2 * Z)) ≤ ‖G z‖)
    (hf_high : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ (2 : ℝ) ^ A)
    (hres : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖2 * G z * deriv p z - deriv G z * p z‖ ≤ δ) :
    ‖p w - c * f w‖ ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ := by
  let g : ℂ → ℂ := fun z => p z / f z
  have hf_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f z ≠ 0 := by
    intro z hz
    have hpos : 0 < (2 : ℝ) ^ (-Z) := two_rpow_pos (-Z)
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos (hf_low z hz))
  have hG_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, G z ≠ 0 := by
    intro z hz
    have hpos : 0 < (2 : ℝ) ^ (-(2 * Z)) := two_rpow_pos (-(2 * Z))
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos (hG_low z hz))
  have hg_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ g z := by
    intro z hz
    exact (hp_diff z).div (hf_diff z) (hf_ne z hz)
  have hderiv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      deriv g z = (2 * G z * deriv p z - deriv G z * p z) / (2 * G z * f z) := by
    intro z hz
    exact deriv_div_of_wronskian_zero (hf := hf_diff z) (hp := hp_diff z)
      (hf_ne z hz) (hG_ne z hz) (hWf z hz)
  have hderiv_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖deriv g z‖ ≤ (2 : ℝ) ^ (3 * Z - 1) * δ := by
    intro z hz
    have hfz_pos : 0 < ‖f z‖ := by
      have hpos : 0 < (2 : ℝ) ^ (-Z) := two_rpow_pos (-Z)
      exact lt_of_lt_of_le hpos (hf_low z hz)
    have hGz_pos : 0 < ‖G z‖ := by
      have hpos : 0 < (2 : ℝ) ^ (-(2 * Z)) := two_rpow_pos (-(2 * Z))
      exact lt_of_lt_of_le hpos (hG_low z hz)
    have hden_pos : 0 < 2 * ‖G z‖ * ‖f z‖ := by positivity
    have hden_ge : (2 : ℝ) ^ (1 - 3 * Z) ≤ 2 * ‖G z‖ * ‖f z‖ := by
      have hprod : (2 : ℝ) ^ (-(2 * Z)) * (2 : ℝ) ^ (-Z) ≤ ‖G z‖ * ‖f z‖ :=
        mul_le_mul (hG_low z hz) (hf_low z hz) (two_rpow_pos (-Z)).le (norm_nonneg _)
      have h2 : 2 * ((2 : ℝ) ^ (-(2 * Z)) * (2 : ℝ) ^ (-Z)) ≤
          2 * (‖G z‖ * ‖f z‖) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      have heq : 2 * ((2 : ℝ) ^ (-(2 * Z)) * (2 : ℝ) ^ (-Z)) = (2 : ℝ) ^ (1 - 3 * Z) := by
        calc 2 * ((2 : ℝ) ^ (-(2 * Z)) * (2 : ℝ) ^ (-Z))
            = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (-(2 * Z)) * (2 : ℝ) ^ (-Z)) := by
                rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * Z) + -Z) := by rw [← two_rpow_add]
          _ = (2 : ℝ) ^ ((1 : ℝ) + (-(2 * Z) + -Z)) := by rw [← two_rpow_add]
          _ = (2 : ℝ) ^ (1 - 3 * Z) := by congr 1; ring
      nlinarith [h2, heq]
    have hden_norm : ‖(2 : ℂ) * G z * f z‖ = 2 * ‖G z‖ * ‖f z‖ := by
      rw [norm_mul, norm_mul]
      norm_num
    rw [hderiv_eq z hz, norm_div, hden_norm]
    have h1 : ‖2 * G z * deriv p z - deriv G z * p z‖ / (2 * ‖G z‖ * ‖f z‖) ≤
        δ / (2 * ‖G z‖ * ‖f z‖) :=
      div_le_div_of_nonneg_right (hres z hz) hden_pos.le
    have h2 : δ / (2 * ‖G z‖ * ‖f z‖) ≤ δ / (2 : ℝ) ^ (1 - 3 * Z) := by
      exact div_le_div_of_nonneg_left hδ (two_rpow_pos (1 - 3 * Z)) hden_ge
    have h3 : δ / (2 : ℝ) ^ (1 - 3 * Z) = (2 : ℝ) ^ (3 * Z - 1) * δ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(1 - 3 * Z) = 3 * Z - 1 := by ring
      rw [hexp]
      ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hseg := radial_segment_norm_sub_le (g := g) (R := R)
    (C := (2 : ℝ) ^ (3 * Z - 1) * δ) hR hw hg_diff hderiv_bound
  have hw_norm_le : ‖w‖ ≤ 1 := by
    have hwR : ‖w‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact hw
    linarith
  have hfactor_nonneg : 0 ≤ (2 : ℝ) ^ (3 * Z - 1) * δ :=
    mul_nonneg (two_rpow_pos _).le hδ
  have hseg_le : ‖g w - g 0‖ ≤ (2 : ℝ) ^ (3 * Z - 1) * δ := by
    calc ‖g w - g 0‖ ≤ (2 : ℝ) ^ (3 * Z - 1) * δ * ‖w‖ := hseg
      _ ≤ (2 : ℝ) ^ (3 * Z - 1) * δ * 1 :=
          mul_le_mul_of_nonneg_left hw_norm_le hfactor_nonneg
      _ = (2 : ℝ) ^ (3 * Z - 1) * δ := by ring
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact hR.le
  have hf0_ne : f 0 ≠ 0 := hf_ne 0 h0mem
  have hg0 : g 0 = c := by
    dsimp [g]
    rw [hc]
    field_simp [hf0_ne]
  have hdiff : p w - c * f w = f w * (g w - g 0) := by
    rw [hg0]
    dsimp [g]
    field_simp [hf_ne w hw]
  rw [hdiff, norm_mul]
  calc ‖f w‖ * ‖g w - g 0‖ ≤ (2 : ℝ) ^ A * ((2 : ℝ) ^ (3 * Z - 1) * δ) :=
        mul_le_mul (hf_high w hw) hseg_le (norm_nonneg _) (two_rpow_pos A).le
    _ = (2 : ℝ) ^ (A + (3 * Z - 1)) * δ := by
        rw [← mul_assoc, ← two_rpow_add]
    _ ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        apply two_rpow_le_of_le
        nlinarith

/-- Requested `B1` intermediate-circle bound from the Wronskian residual. -/
theorem eq6_residual_B1_bound
    {f G p : ℂ → ℂ} {R Z A K δ : ℝ} {w c : ℂ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) R)
    (hf_diff : Differentiable ℂ f)
    (hG_diff : Differentiable ℂ G)
    (hp_diff : Differentiable ℂ p)
    (hWf : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      2 * G z * deriv f z - deriv G z * f z = 0)
    (hc : p 0 = c * f 0)
    (hf_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-Z) ≤ ‖f z‖)
    (hG_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-(2 * Z)) ≤ ‖G z‖)
    (hf_high : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ (2 : ℝ) ^ A)
    (hres : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖2 * G z * deriv p z - deriv G z * p z‖ ≤ δ) :
    ‖p w - c * f w‖ ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 4) * δ := by
  refine le_trans (eq6_residual_B1_bound_sharp hR hR1 hA hK hZ hδ hw hf_diff hG_diff
    hp_diff hWf hc hf_low hG_low hf_high hres) ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  apply two_rpow_le_of_le
  linarith

/-- Pointwise `B2` residual bound: algebraic residual `G q - H p` plus the sharp
`B1` bound yields `‖q - c g‖ ≤ 2^{4A+K+5Z+4} δ`. -/
theorem eq6_residual_B2_bound
    {G H f g p q c : ℂ} {A K Z δ : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hGg : G * g = H * f)
    (hres : ‖G * q - H * p‖ ≤ δ)
    (hH : ‖H‖ ≤ (2 : ℝ) ^ A)
    (hG_low : (2 : ℝ) ^ (-(2 * Z)) ≤ ‖G‖)
    (hB1 : ‖p - c * f‖ ≤ (2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) :
    ‖q - c * g‖ ≤ (2 : ℝ) ^ (4 * A + K + 5 * Z + 4) * δ := by
  let E : ℝ := 3 * A + K + 3 * Z + 3
  have hGpos : 0 < ‖G‖ := lt_of_lt_of_le (two_rpow_pos (-(2 * Z))) hG_low
  have hident := residual_algebraic_identity G H f g p q c hGg
  have hnorm_rhs : ‖(G * q - H * p) + H * (p - c * f)‖ ≤
      δ + (2 : ℝ) ^ A * ((2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) := by
    calc ‖(G * q - H * p) + H * (p - c * f)‖
        ≤ ‖G * q - H * p‖ + ‖H * (p - c * f)‖ := norm_add_le _ _
      _ ≤ δ + ‖H‖ * ‖p - c * f‖ := by
          gcongr
          rw [norm_mul]
      _ ≤ δ + (2 : ℝ) ^ A * ((2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) := by
          gcongr
  have hprod_le : ‖G‖ * ‖q - c * g‖ ≤
      δ + (2 : ℝ) ^ A * ((2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) := by
    calc ‖G‖ * ‖q - c * g‖ = ‖G * (q - c * g)‖ := by rw [norm_mul]
      _ = ‖(G * q - H * p) + H * (p - c * f)‖ := by rw [hident]
      _ ≤ _ := hnorm_rhs
  have hsum_le : δ + (2 : ℝ) ^ A * ((2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) ≤
      (2 : ℝ) ^ (E + 1) * δ := by
    have hpow : (2 : ℝ) ^ A * ((2 : ℝ) ^ (2 * A + K + 3 * Z + 3) * δ) =
        (2 : ℝ) ^ E * δ := by
      rw [← mul_assoc, ← two_rpow_add]
      congr 1
      dsimp [E]
      ring
    rw [hpow]
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ E := by
      have h := two_rpow_le_of_le (show (0 : ℝ) ≤ E by dsimp [E]; linarith)
      simpa using h
    have h2 : (2 : ℝ) ^ (E + 1) = 2 * (2 : ℝ) ^ E := by
      rw [two_rpow_add]
      norm_num
      exact mul_comm _ _
    rw [h2]
    have hcoef : (1 + (2 : ℝ) ^ E) * δ ≤ (2 * (2 : ℝ) ^ E) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      linarith
    calc δ + (2 : ℝ) ^ E * δ = (1 + (2 : ℝ) ^ E) * δ := by ring
      _ ≤ (2 * (2 : ℝ) ^ E) * δ := hcoef
  have hprod_le' : ‖G‖ * ‖q - c * g‖ ≤ (2 : ℝ) ^ (E + 1) * δ :=
    le_trans hprod_le hsum_le
  have hdiv : ‖q - c * g‖ ≤ ((2 : ℝ) ^ (E + 1) * δ) / ‖G‖ := by
    rw [le_div_iff₀ hGpos]
    calc ‖q - c * g‖ * ‖G‖ = ‖G‖ * ‖q - c * g‖ := by ring
      _ ≤ (2 : ℝ) ^ (E + 1) * δ := hprod_le'
  have hGinv : ((2 : ℝ) ^ (E + 1) * δ) / ‖G‖ ≤ (2 : ℝ) ^ (E + 1 + 2 * Z) * δ := by
    have hfac_nonneg : 0 ≤ (2 : ℝ) ^ (E + 1 + 2 * Z) * δ :=
      mul_nonneg (two_rpow_pos _).le hδ
    rw [div_le_iff₀ hGpos]
    have hpow : (2 : ℝ) ^ (E + 1 + 2 * Z) * (2 : ℝ) ^ (-(2 * Z)) = (2 : ℝ) ^ (E + 1) := by
      rw [← two_rpow_add]
      congr 1
      ring
    calc (2 : ℝ) ^ (E + 1) * δ
        = (2 : ℝ) ^ (E + 1 + 2 * Z) * (2 : ℝ) ^ (-(2 * Z)) * δ := by rw [hpow]
      _ = (2 : ℝ) ^ (E + 1 + 2 * Z) * δ * (2 : ℝ) ^ (-(2 * Z)) := by ring
      _ ≤ (2 : ℝ) ^ (E + 1 + 2 * Z) * δ * ‖G‖ :=
          mul_le_mul_of_nonneg_left hG_low hfac_nonneg
  calc ‖q - c * g‖ ≤ ((2 : ℝ) ^ (E + 1) * δ) / ‖G‖ := hdiv
    _ ≤ (2 : ℝ) ^ (E + 1 + 2 * Z) * δ := hGinv
    _ ≤ (2 : ℝ) ^ (4 * A + K + 5 * Z + 4) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        apply two_rpow_le_of_le
        dsimp [E]
        nlinarith

/-- Eq. 6 with both intermediate-circle bounds replaced by residual hypotheses. -/
theorem blaschke_harnack_stability_from_residuals
    {f G H p q g : ℂ → ℂ} {R Z A K δ : ℝ} {w c : ℂ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) R)
    (hf_diff : Differentiable ℂ f)
    (hG_diff : Differentiable ℂ G)
    (_hH_diff : Differentiable ℂ H)
    (hp_diff : Differentiable ℂ p)
    (_hq_diff : Differentiable ℂ q)
    (hWf : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      2 * G z * deriv f z - deriv G z * f z = 0)
    (hc : p 0 = c * f 0)
    (hf_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-Z) ≤ ‖f z‖)
    (hG_low : ∀ z ∈ Metric.closedBall (0 : ℂ) R, (2 : ℝ) ^ (-(2 * Z)) ≤ ‖G z‖)
    (hf_high : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ (2 : ℝ) ^ A)
    (hH_high : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖H z‖ ≤ (2 : ℝ) ^ A)
    (hres1 : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖2 * G z * deriv p z - deriv G z * p z‖ ≤ δ)
    (hres2 : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G z * q z - H z * p z‖ ≤ δ)
    (hGg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, G z * g z = H z * f z) :
    max (‖p w - c * f w‖) (‖q w - c * g w‖) ≤
      (2 : ℝ) ^ (6 * Z + 5 * A + 2 * K + 10) * δ := by
  have hB1sharp := eq6_residual_B1_bound_sharp hR hR1 hA hK hZ hδ hw hf_diff hG_diff
    hp_diff hWf hc hf_low hG_low hf_high hres1
  have hB1 := eq6_residual_B1_bound hR hR1 hA hK hZ hδ hw hf_diff hG_diff
    hp_diff hWf hc hf_low hG_low hf_high hres1
  have hB2 := eq6_residual_B2_bound (A := A) (K := K) (Z := Z) (δ := δ)
    hA hK hZ hδ (hGg w hw) (hres2 w hw) (hH_high w hw) (hG_low w hw) hB1sharp
  exact blaschke_harnack_stability hA hK hZ hδ hB1 hB2

end BlaschkeHarnack

end

end DbSp2sP1.DuplicationCoreV6
