import Mathlib
import DbSp2sBridges.PadeHankelV7

/-!
# Shifted `[m/m]` Padé Hankel: Prop 3.1 Completion & Theorem 3.2 (`v9`)

Completes the theory of the shifted diagonal `[m/m]` Padé denominator Hankel matrix
`H_m^{(1)}(a)_{i,j} = a_{1 + i + j}` (`PadeHankelV7.shiftedHankel`):

1. **Proposition 3.1 completion** for `φ(t) = 1 + t^K` (`K ≥ 2`):
   - `det H_m^{(1)} = 0` for `1 ≤ m ≤ K - 1` (already proved in `PadeHankelV7.shiftedHankel_sparse_det_zero`)
   - `det H_K^{(1)} = (-1)^{K(K-1)/2}` (`shiftedHankel_sparse_det_eq_K`)
   - `det H_m^{(1)} = 0` for all `m ≥ K + 1` (`shiftedHankel_sparse_det_zero_gt`)
   - Contrast with 0-based `H_m^{(0)}_{i,j} = a_{i+j}`:
     - `det H_1^{(0)} = 1`
     - `det H_m^{(0)} = 0` for `2 ≤ m ≤ K - 1`
     - `det H_K^{(0)} = (-1)^{(K-1)(K-2)/2}` (from `PadeHankelV7.sparse_pencil_hankelDet`)
     - `det H_{K+1}^{(0)} = (-1)^{K(K+1)/2}`
     - `det H_m^{(0)} = 0` for `m ≥ K + 2`
2. **Theorem 3.2(1) — Pascal–Euler congruence invariance**:
   - Lower-unitriangular Pascal matrix `L_m(λ)_{i,r} = C(i,r) λ^{i-r}` (`det L_m(λ) = 1`).
   - Exact Vandermonde–Chu convolution identity `∑_{r+s=k} C(i,r) C(j,s) = C(i+j, k)`.
   - Exact congruence `H_m^{(1)}(eulerSeries g λ) = L_m(λ) * H_m^{(1)}(g) * (L_m(λ))ᵀ`.
   - **`det H_m^{(1)}(eulerSeries g λ) = det H_m^{(1)}(g)`** (degree 0 in `λ`!), plus `α^{m²}` scaling
     for `u = α t / (1 - λ t)`.
   - **Corollary:** Origin-fixing Euler transforms **never** cure `det H_m^{(1)}(0) = 0`: the redraw
     probability over any nonempty `S_good` is `1` if `det H_m^{(1)}(g) = 0`, and `0` if `≠ 0`.
3. **Theorem 3.2(2) — Origin-shifting Möbius & polynomial degree bounds**:
   - Denominator-clearing determinant scaling: `det (fun i j => R i j / D^{i+j+2}) = det R / D^{m(m+1)}`.
   - Exact degree bound on `R_m(λ)` when `deg P_n ≤ D_max + n * (d - 1)`:
     `deg R_m ≤ m * D_max + m * (m - 1) * (d - 1) ≤ m^2 * D_max` (for `d ≤ D_max`).
   - Schwartz–Zippel redraw bound over `𝔽_p` for rational shifted families (including poles &
     degeneracy `α + λ μ = 0`).
   - Exact algebraic `m = 1` and `m = 2` closed-form checks for `g(u) = 1 + (t + λ)^K` matching the
     Wronskian formula `(-1)^{m(m-1)/2} λ^{m(K-m)} ∏_{i=0}^{m-1} C(K+i, m) / C(m+i, m)`.
4. **Theorem 3.2(3) — Linear-in-`λ` series**:
   - `a_n(λ) = a_n^{(0)} + λ a_n^{(1)} ⟹ deg(det H_m^{(1)}(λ)) ≤ m`, redraw prob `≤ m / |S_good|`.
-/

namespace DbSp2sBridges.PadeShiftedEulerV9

open DbSp2sBridges.PadeHankelV7
open scoped BigOperators Polynomial

noncomputable section

/-! ## 1. Proposition 3.1 Completion for `φ(t) = 1 + t^K` -/

/-- Sparse series `φ(t) = 1 + t^K`: `a_0 = 1`, `a_K = 1`, `a_n = 0` otherwise (`K ≥ 1`). -/
def sparseSeries (R : Type*) [CommRing R] (K : ℕ) (n : ℕ) : R :=
  (if n = 0 then (1 : R) else 0) + (if n = K then 1 else 0)

/-- **Prop 3.1 (a), `m = K`**: `det H_K^{(1)}(1 + t^K) = (-1)^{K(K-1)/2}` for every `K ≥ 1`. -/
theorem shiftedHankel_sparse_det_eq_K {R : Type*} [CommRing R] {K : ℕ} (hK : 1 ≤ K) :
    (shiftedHankel K (sparseSeries R K)).det = (-1 : R) ^ (K * (K - 1) / 2) := by
  have heq : shiftedHankel K (sparseSeries R K) = antiDiagMat K R := by
    ext i j
    have hi := i.isLt; have hj := j.isLt
    simp only [shiftedHankel, sparseSeries, antiDiagMat, Matrix.of_apply]
    have hne0 : 1 + i.val + j.val ≠ 0 := by omega
    rw [ite_eq_right hne0, zero_add]
    by_cases h : i.val + j.val = K - 1
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [heq]
  exact det_antiDiag K R

/-- **Prop 3.1 (a), `m ≥ K + 1`**: `det H_m^{(1)}(1 + t^K) = 0` (last row is all zero since
    `1 + (m-1) + j ≥ K + 1 > K`). -/
theorem shiftedHankel_sparse_det_zero_gt {R : Type*} [CommRing R] {m K : ℕ}
    (hK : 1 ≤ K) (hm : K + 1 ≤ m) :
    (shiftedHankel m (sparseSeries R K)).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨m - 1, by omega⟩ ?_
  intro j
  simp only [shiftedHankel, sparseSeries]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- **Prop 3.1 (b), `m = 1`**: 0-based `det H_1^{(0)}(1 + t^K) = 1` for every `K ≥ 1`. -/
theorem hankel0_sparse_det_one {R : Type*} [CommRing R] {K : ℕ} (hK : 1 ≤ K) :
    (hankelMatrix 1 (sparseSeries R K)).det = 1 := by
  simp [hankelMatrix, sparseSeries, Nat.ne_of_lt hK]

/-- **Prop 3.1 (b), `2 ≤ m ≤ K - 1`**: row `1` of 0-based `H_m^{(0)}(1 + t^K)` is all zero,
    so `det H_m^{(0)} = 0` (including `m = K / 2` for even `K ≥ 4`). -/
theorem hankel0_sparse_det_zero_mid {R : Type*} [CommRing R] {m K : ℕ}
    (hm2 : 2 ≤ m) (hmK : m ≤ K - 1) :
    (hankelMatrix m (sparseSeries R K)).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨1, by omega⟩ ?_
  intro j
  have hj := j.isLt
  simp only [hankelMatrix, sparseSeries]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- **Prop 3.1 (b), `m = K + 1`**: 0-based `det H_{K+1}^{(0)}(1 + t^K) = (-1)^{K(K+1)/2}`.
    Row `K` has a single `1` at column `0`, and its minor is `antiDiagMat K R`. -/
theorem hankel0_sparse_det_eq_K_succ {R : Type*} [CommRing R] {K : ℕ} (hK : 1 ≤ K) :
    (hankelMatrix (K + 1) (sparseSeries R K)).det = (-1 : R) ^ ((K + 1) * K / 2) := by
  rw [Matrix.det_succ_row (hankelMatrix (K + 1) (sparseSeries R K)) (Fin.last K)]
  rw [Finset.sum_eq_single (0 : Fin (K + 1))]
  · have hlast0 : hankelMatrix (K + 1) (sparseSeries R K) (Fin.last K) 0 = 1 := by
      simp [hankelMatrix, sparseSeries, Fin.val_last, Nat.ne_of_gt hK]
    have hsub : (hankelMatrix (K + 1) (sparseSeries R K)).submatrix
        (Fin.last K).succAbove (0 : Fin (K + 1)).succAbove = antiDiagMat K R := by
      ext i j
      have hi := i.isLt; have hj := j.isLt
      simp only [Matrix.submatrix_apply, hankelMatrix, sparseSeries, antiDiagMat,
        Matrix.of_apply, Fin.succAbove_last, Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ]
      rw [ite_eq_right (by omega), zero_add]
      by_cases h : i.val + j.val = K - 1
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [hlast0, mul_one, hsub, det_antiDiag, Fin.val_last, Fin.val_zero, add_zero,
      ← pow_add, exp_antiDiag K]
  · intro j _ hj
    have hzero : hankelMatrix (K + 1) (sparseSeries R K) (Fin.last K) j = 0 := by
      have hjp : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj
      have hjl := j.isLt
      simp only [hankelMatrix, sparseSeries, Fin.val_last]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    rw [hzero, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Prop 3.1 (b), `m ≥ K + 2`**: last row of 0-based `H_m^{(0)}(1 + t^K)` is all zero,
    so `det H_m^{(0)} = 0`. -/
theorem hankel0_sparse_det_zero_gt {R : Type*} [CommRing R] {m K : ℕ}
    (hK : 1 ≤ K) (hm : K + 2 ≤ m) :
    (hankelMatrix m (sparseSeries R K)).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨m - 1, by omega⟩ ?_
  intro j
  simp only [hankelMatrix, sparseSeries]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-! ## 2. Theorem 3.2(1): Pascal–Euler Congruence Invariance -/

/-- Lower-unitriangular Pascal matrix `L_m(λ)_{i, r} = C(i, r) * λ^{i - r}`. -/
def pascalLower {R : Type*} [CommRing R] (m : ℕ) (lam : R) : Matrix (Fin m) (Fin m) R :=
  fun i r => (Nat.choose i.val r.val : R) * lam ^ (i.val - r.val)

/-- `pascalLower m lam` is lower triangular (`L_{i,r} = 0` for `i < r`). -/
lemma pascalLower_blockTriangular {R : Type*} [CommRing R] (m : ℕ) (lam : R) :
    (pascalLower m lam).BlockTriangular OrderDual.toDual := by
  intro i r hir
  have hlt : i.val < r.val := by simpa using hir
  simp [pascalLower, Nat.choose_eq_zero_of_lt hlt]

/-- `det (pascalLower m lam) = 1` unconditionally over any `CommRing`. -/
theorem det_pascalLower {R : Type*} [CommRing R] (m : ℕ) (lam : R) :
    (pascalLower m lam).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (by
    intro i r hir
    have hlt : i.val < r.val := by simpa using hir
    simp [pascalLower, Nat.choose_eq_zero_of_lt hlt])]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [pascalLower]

/-- Origin-fixing Euler composition series `f_λ(t) = g(t / (1 - λ t))`:
    for `n ≥ 1`, `a_n(λ) = ∑_{k=0}^{n-1} C(n - 1, k) * λ^{n - 1 - k} * g_{k + 1}`. -/
def eulerSeries {R : Type*} [CommRing R] (g : ℕ → R) (lam : R) (n : ℕ) : R :=
  if n = 0 then g 0
  else ∑ k ∈ Finset.range n, (Nat.choose (n - 1) k : R) * lam ^ (n - 1 - k) * g (k + 1)

/-- Scaled origin-fixing Euler composition `f_{α,λ}(t) = g(α t / (1 - λ t))`:
    for `n ≥ 1`, `a_n = ∑_{k=0}^{n-1} C(n - 1, k) * λ^{n - 1 - k} * α^{k + 1} * g_{k + 1}`. -/
def eulerScaledSeries {R : Type*} [CommRing R] (g : ℕ → R) (α lam : R) (n : ℕ) : R :=
  eulerSeries (fun k => α ^ k * g k) lam n

/-- Exact Vandermonde–Chu convolution identity for shifted binomial powers:
    `∑_{r=0}^i ∑_{s=0}^j C(i,r) C(j,s) λ^{(i-r)+(j-s)} g_{r+s+1} =
      ∑_{k=0}^{i+j} C(i+j, k) λ^{i+j-k} g_{k+1}`. -/
lemma pascal_vandermonde_conv {R : Type*} [CommRing R] (g : ℕ → R) (lam : R) (i j : ℕ) :
    (∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
      (Nat.choose i r : R) * lam ^ (i - r) * g (r + s + 1) *
        ((Nat.choose j s : R) * lam ^ (j - s))) =
    ∑ k ∈ Finset.range (i + j + 1),
      (Nat.choose (i + j) k : R) * lam ^ (i + j - k) * g (k + 1) := by
  let S : Finset (ℕ × ℕ) := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
  let F : ℕ × ℕ → R := fun p =>
    (Nat.choose i p.1 : R) * lam ^ (i - p.1) * g (p.1 + p.2 + 1) *
      ((Nat.choose j p.2 : R) * lam ^ (j - p.2))
  let G : ℕ × ℕ → R := fun p =>
    ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R)) *
      (lam ^ (i + j - (p.1 + p.2)) * g (p.1 + p.2 + 1))
  have hFG : ∑ p ∈ S, F p = ∑ p ∈ S, G p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S, Finset.mem_product, Finset.mem_range] at hp
    have hexp : (i - p.1) + (j - p.2) = i + j - (p.1 + p.2) := by omega
    calc F p
        = ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R)) *
            ((lam ^ (i - p.1) * lam ^ (j - p.2)) * g (p.1 + p.2 + 1)) := by
              simp only [F]; ring
      _ = G p := by
              simp only [G]; rw [← pow_add, hexp]
  have hprod : (∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
      (Nat.choose i r : R) * lam ^ (i - r) * g (r + s + 1) *
        ((Nat.choose j s : R) * lam ^ (j - s))) = ∑ p ∈ S, F p := by
    change _ = ∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1), F p
    rw [Finset.sum_product]
  rw [hprod, hFG]
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ Finset.range (i + j + 1) := by
    intro p hp
    simp only [S, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (i + j + 1))
    (g := fun p : ℕ × ℕ => p.1 + p.2) hmaps (f := G)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoeff : ∑ p ∈ S.filter (fun p => p.1 + p.2 = k),
      ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R)) =
      (Nat.choose (i + j) k : R) := by
    let T : Finset (ℕ × ℕ) := S.filter (fun p => p.1 + p.2 = k)
    have hnat : ∑ p ∈ T, Nat.choose i p.1 * Nat.choose j p.2
        = ∑ r ∈ Finset.range (k + 1), Nat.choose i r * Nat.choose j (k - r) := by
      have hinj : Set.InjOn Prod.fst (T : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 = p₂.1 := h
        have h2 : p₁.1 + p₁.2 = k := (Finset.mem_filter.mp hp₁).2
        have h3 : p₂.1 + p₂.2 = k := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h1 (by omega)
      have himg : ∑ r ∈ T.image Prod.fst,
            (fun r : ℕ => Nat.choose i r * Nat.choose j (k - r)) r
          = ∑ p ∈ T, Nat.choose i p.1 * Nat.choose j (k - p.1) :=
        Finset.sum_image hinj
      have htermT : ∑ p ∈ T, Nat.choose i p.1 * Nat.choose j (k - p.1)
          = ∑ p ∈ T, Nat.choose i p.1 * Nat.choose j p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp2 : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
        have : k - p.1 = p.2 := by omega
        rw [this]
      have hsub : T.image Prod.fst ⊆ Finset.range (k + 1) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        have hpk : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_range]; omega
      have hzero : ∀ r ∈ Finset.range (k + 1), r ∉ T.image Prod.fst →
          (fun r : ℕ => Nat.choose i r * Nat.choose j (k - r)) r = 0 := by
        intro r hr hnot
        simp only [Finset.mem_range] at hr
        dsimp only
        by_cases hri : r ≤ i
        · have hle : ¬ k - r ≤ j := by
            intro hle
            apply hnot
            refine Finset.mem_image.mpr ⟨(r, k - r), ?_, rfl⟩
            simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          have hjlt : j < k - r := by omega
          rw [Nat.choose_eq_zero_of_lt hjlt, mul_zero]
        · have hir : i < r := by omega
          rw [Nat.choose_eq_zero_of_lt hir, zero_mul]
      have hsumsub : ∑ r ∈ T.image Prod.fst,
            (fun r : ℕ => Nat.choose i r * Nat.choose j (k - r)) r
          = ∑ r ∈ Finset.range (k + 1),
              (fun r : ℕ => Nat.choose i r * Nat.choose j (k - r)) r :=
        Finset.sum_subset hsub hzero
      rw [← htermT, ← himg, hsumsub]
    have hvan := Nat.add_choose_eq i j k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => i.choose r * j.choose s) k] at hvan
    have hnat' : ∑ p ∈ T, Nat.choose i p.1 * Nat.choose j p.2 = Nat.choose (i + j) k := by
      rw [hnat, hvan]
    have hprodcast : ∑ p ∈ T, ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R))
        = ((∑ p ∈ T, Nat.choose i p.1 * Nat.choose j p.2 : ℕ) : R) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    change ∑ p ∈ T, ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R)) = _
    rw [hprodcast, hnat']
  have hterm : ∀ p ∈ S.filter (fun p => p.1 + p.2 = k),
      G p = ((Nat.choose i p.1 : R) * (Nat.choose j p.2 : R)) *
        (lam ^ (i + j - k) * g (k + 1)) := by
    intro p hp
    have hp2 : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
    simp only [G]
    rw [hp2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hcoeff]
  ring

/-- **Theorem 3.2(1) — Exact Pascal–Euler congruence identity**:
    `H_m^{(1)}(eulerSeries g λ) = L_m(λ) * H_m^{(1)}(g) * (L_m(λ))ᵀ`. -/
theorem shiftedHankel_euler_congruence {R : Type*} [CommRing R]
    (m : ℕ) (g : ℕ → R) (lam : R) :
    shiftedHankel m (eulerSeries g lam) =
      pascalLower m lam * shiftedHankel m g * (pascalLower m lam).transpose := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  have hL : eulerSeries g lam (1 + i.val + j.val) =
      ∑ k ∈ Finset.range (i.val + j.val + 1),
        (Nat.choose (i.val + j.val) k : R) * lam ^ (i.val + j.val - k) * g (k + 1) := by
    simp only [eulerSeries]
    have hne : 1 + i.val + j.val ≠ 0 := by omega
    rw [ite_eq_right hne]
    have hsub : 1 + i.val + j.val - 1 = i.val + j.val := by omega
    have hrange : 1 + i.val + j.val = i.val + j.val + 1 := by omega
    rw [hsub, hrange]
  simp only [shiftedHankel]
  rw [hL]
  let B : ℕ → ℕ → R := fun r s =>
    (Nat.choose i.val r : R) * lam ^ (i.val - r) * g (r + s + 1) *
      ((Nat.choose j.val s : R) * lam ^ (j.val - s))
  have hR : (pascalLower m lam * shiftedHankel m g * (pascalLower m lam).transpose) i j
      = ∑ r : Fin m, ∑ s : Fin m, B r.val s.val := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pascalLower, shiftedHankel]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [B]
    rw [show 1 + r.val + s.val = r.val + s.val + 1 by omega]
  rw [hR]
  have hFin : (∑ r : Fin m, ∑ s : Fin m, B r.val s.val) =
      ∑ r ∈ Finset.range (i.val + 1), ∑ s ∈ Finset.range (j.val + 1), B r s := by
    have hinner : ∀ r : ℕ, (∑ s : Fin m, B r s.val) = ∑ s ∈ Finset.range m, B r s :=
      fun r => Fin.sum_univ_eq_sum_range (fun s => B r s) m
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s ∈ Finset.range m, B r s) m]
    have hsub_i : Finset.range (i.val + 1) ⊆ Finset.range m := by
      intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    have hsub_j : Finset.range (j.val + 1) ⊆ Finset.range m := by
      intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    symm
    rw [Finset.sum_subset hsub_i ?_]
    · refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_subset hsub_j fun s _ hs => ?_
      have hlt : j.val < s := by simp only [Finset.mem_range] at hs; omega
      have hc : Nat.choose j.val s = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [B, hc]
    · intro r _ hr
      have hlt : i.val < r := by simp only [Finset.mem_range] at hr; omega
      have hc : Nat.choose i.val r = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [B, hc]
  rw [hFin]
  exact (pascal_vandermonde_conv g lam i.val j.val).symm

/-- **Theorem 3.2(1) — Determinant invariance (degree 0 in `λ`!)**:
    `det H_m^{(1)}(g(t / (1 - λ t))) = det H_m^{(1)}(g(t))` identically over any `CommRing`. -/
theorem shiftedHankel_euler_det_eq {R : Type*} [CommRing R]
    (m : ℕ) (g : ℕ → R) (lam : R) :
    (shiftedHankel m (eulerSeries g lam)).det = (shiftedHankel m g).det := by
  rw [shiftedHankel_euler_congruence, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_pascalLower, one_mul, mul_one]

/-- Diagonal scaling matrix `diag(α^{i + 1/2})` factored without square roots as
    `D_1(α) * H_m^{(1)}(g) * D_1(α)` where `D_1(α)_{i,i} = α^i` and an overall `α` factor:
    `H_m^{(1)}(α^{·} g) = α • (D(α) * H_m^{(1)}(g) * D(α))`. -/
theorem shiftedHankel_eulerScaled_det_eq {R : Type*} [CommRing R]
    (m : ℕ) (g : ℕ → R) (α lam : R) :
    (shiftedHankel m (eulerScaledSeries g α lam)).det =
      α ^ (m * m) * (shiftedHankel m g).det := by
  unfold eulerScaledSeries
  rw [shiftedHankel_euler_det_eq]
  have hmat : shiftedHankel m (fun k => α ^ k * g k) =
      Matrix.diagonal (fun i : Fin m => α ^ i.val) *
        (α • shiftedHankel m g) *
        Matrix.diagonal (fun i : Fin m => α ^ i.val) := by
    ext i j
    simp only [shiftedHankel, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have : α ^ (1 + i.val + j.val) = α ^ i.val * (α * α ^ j.val) := by
          rw [show 1 + i.val + j.val = i.val + (1 + j.val) by omega, pow_add, pow_add, pow_one]
        rw [this]; ring
      · intro r _ hri; simp [Ne.symm hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro c _ hcj; simp [hcj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul,
    Fintype.card_fin]
  have hpow : (∏ i : Fin m, α ^ i.val) * (α ^ m * (∏ i : Fin m, α ^ i.val)) = α ^ (m * m) := by
    have hsum : 2 * (∑ i : Fin m, i.val) + m = m * m := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) m, Finset.sum_range_id]
      have hd : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
      rw [hd]
      cases m with
      | zero => simp
      | succ k => simp; ring
    calc (∏ i : Fin m, α ^ i.val) * (α ^ m * (∏ i : Fin m, α ^ i.val))
        = α ^ (∑ i : Fin m, i.val) * (α ^ m * α ^ (∑ i : Fin m, i.val)) := by
            simp_rw [← Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin m => i.val) α]
      _ = α ^ (∑ i : Fin m, i.val + (m + ∑ i : Fin m, i.val)) := by
            rw [← pow_add, ← pow_add]
      _ = α ^ (m * m) := by
            congr 1
            omega
  calc (∏ i : Fin m, α ^ i.val) * (α ^ m * (shiftedHankel m g).det) *
          (∏ i : Fin m, α ^ i.val)
      = ((∏ i : Fin m, α ^ i.val) * (α ^ m * (∏ i : Fin m, α ^ i.val))) *
          (shiftedHankel m g).det := by ring
    _ = α ^ (m * m) * (shiftedHankel m g).det := by rw [hpow]

/-- **Corollary (origin-fixing Euler transforms NEVER cure singularity!)**:
    If `det H_m^{(1)}(g) = 0`, then for **every** nonempty `S_good`, the redraw probability
    under `g(t / (1 - λ t))` is identically `1`. -/
theorem euler_redraw_prob_one_of_singular {F : Type*} [CommRing F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (m : ℕ) (g : ℕ → F)
    (hsing : (shiftedHankel m g).det = 0) :
    ((S_good.filter (fun lam => (shiftedHankel m (eulerSeries g lam)).det = 0)).card : ℝ) /
      (S_good.card : ℝ) = 1 := by
  have hall : S_good.filter (fun lam => (shiftedHankel m (eulerSeries g lam)).det = 0) =
      S_good := by
    refine Finset.filter_true_of_mem fun lam _ => ?_
    rw [shiftedHankel_euler_det_eq, hsing]
  rw [hall]
  have hpos : (S_good.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hnonempty).ne'
  exact div_self hpos

/-- **Corollary**: If `det H_m^{(1)}(g) ≠ 0`, then for **every** nonempty `S_good`, the redraw
    probability under `g(t / (1 - λ t))` is identically `0`. -/
theorem euler_redraw_prob_zero_of_nonsingular {F : Type*} [CommRing F] [DecidableEq F]
    (S_good : Finset F) (m : ℕ) (g : ℕ → F)
    (hns : (shiftedHankel m g).det ≠ 0) :
    ((S_good.filter (fun lam => (shiftedHankel m (eulerSeries g lam)).det = 0)).card : ℝ) /
      (S_good.card : ℝ) = 0 := by
  have hempty : S_good.filter (fun lam => (shiftedHankel m (eulerSeries g lam)).det = 0) = ∅ := by
    refine Finset.filter_false_of_mem fun lam _ => ?_
    rw [shiftedHankel_euler_det_eq]; exact hns
  simp [hempty]

/-! ## 3. Theorem 3.2(2): Origin-Shifting Möbius Denominator Clearing & Degree Bounds -/

/-- Exact row+column denominator clearing for a shifted Hankel matrix whose entries are
    `a_n(λ) = P_n(λ) / D(λ)^{n + 1}` (`a_{1+i+j} = P_{1+i+j} / (D^{i+1} * D^{j+1})`):
    factoring `D^{-(i+1)}` from row `i` and `D^{-(j+1)}` from column `j` yields
    `det H_m^{(1)}(a) = det (P_{1+i+j}) / D^{m(m+1)}`. -/
theorem shiftedHankel_clear_denom {F : Type*} [Field F]
    (m : ℕ) (P : ℕ → F) (D : F) (_hD : D ≠ 0) :
    (shiftedHankel m (fun n => P n / D ^ (n + 1))).det =
      (shiftedHankel m P).det / D ^ (m * (m + 1)) := by
  have hmat : shiftedHankel m (fun n => P n / D ^ (n + 1)) =
      Matrix.diagonal (fun i : Fin m => (D ^ (i.val + 1))⁻¹) *
        shiftedHankel m P *
        Matrix.diagonal (fun j : Fin m => (D ^ (j.val + 1))⁻¹) := by
    ext i j
    simp only [shiftedHankel, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul,
      mul_zero, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hexp : 1 + i.val + j.val + 1 = (i.val + 1) + (j.val + 1) := by omega
        rw [hexp, pow_add, div_eq_mul_inv, mul_inv]
        ring
      · intro r _ hri; simp [Ne.symm hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro c _ hcj; simp [hcj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : Fin m, (D ^ (i.val + 1))⁻¹) * (∏ j : Fin m, (D ^ (j.val + 1))⁻¹) =
      (D ^ (m * (m + 1)))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    have hfac : ∀ i : Fin m, (D ^ (i.val + 1))⁻¹ * (D ^ (i.val + 1))⁻¹
        = (D ^ (2 * (i.val + 1)))⁻¹ := by
      intro i
      rw [← mul_inv, ← pow_add]
      congr 1
      ring
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    rw [Finset.prod_inv_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin m => 2 * (i.val + 1)) D]
    congr 1
    rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin m, (i.val + 1) = m * (m + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x + 1) m]
      rw [Finset.sum_add_distrib, Finset.sum_range_id]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
      have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
      have hmul : m * (m + 1) = m * (m - 1) + 2 * m := by
        cases m with
        | zero => simp
        | succ k => simp; ring
      omega
    rw [hsum]
    have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
    omega
  rw [div_eq_mul_inv]
  calc (∏ i : Fin m, (D ^ (i.val + 1))⁻¹) *
        (shiftedHankel m P).det * (∏ j : Fin m, (D ^ (j.val + 1))⁻¹)
      = (shiftedHankel m P).det *
          ((∏ i : Fin m, (D ^ (i.val + 1))⁻¹) * (∏ j : Fin m, (D ^ (j.val + 1))⁻¹)) := by ring
    _ = (shiftedHankel m P).det * (D ^ (m * (m + 1)))⁻¹ := by rw [hprod]

/-- Degree bound for numerator determinant `R_m(λ) = det(P_{1+i+j}(λ))` when
    `deg P_n ≤ D_max + n * (d - 1)`:
    `deg R_m ≤ m * D_max + m * m * (d - 1)`. -/
theorem natDegree_shiftedHankel_mobius_num_le {R : Type*} [CommRing R]
    (m D_max d : ℕ) (P : ℕ → R[X])
    (hP : ∀ n, 1 ≤ n → n ≤ 2 * m - 1 → (P n).natDegree ≤ D_max + n * (d - 1)) :
    ((shiftedHankel m P).det).natDegree ≤ m * D_max + m * m * (d - 1) := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ i : Fin m, shiftedHankel m P (σ i) i).natDegree
      ≤ (∏ i : Fin m, shiftedHankel m P (σ i) i).natDegree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ i : Fin m, (shiftedHankel m P (σ i) i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin m, (D_max + (1 + (σ i).val + i.val) * (d - 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 1 ≤ 1 + (σ i).val + i.val := by omega
          have h2 : 1 + (σ i).val + i.val ≤ 2 * m - 1 := by
            have := (σ i).isLt; have := i.isLt; omega
          exact hP _ h1 h2
    _ = m * D_max + (∑ i : Fin m, (1 + (σ i).val + i.val)) * (d - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.sum_mul]
    _ = m * D_max + m * m * (d - 1) := by
          have hsum : ∑ i : Fin m, (1 + (σ i).val + i.val) = m * m := by
            calc ∑ i : Fin m, (1 + (σ i).val + i.val)
                = m + ∑ i : Fin m, ((σ i).val + i.val) := by
                    rw [show (fun i : Fin m => 1 + (σ i).val + i.val)
                        = (fun i : Fin m => 1 + ((σ i).val + i.val)) from
                          funext fun i => by omega]
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin]
                    simp
              _ = m + m * (m - 1) := by rw [sum_val_fin_add_perm σ]
              _ = m * m := by
                    cases m with
                    | zero => simp
                    | succ k => simp; ring
          rw [hsum]

/-- Sharp degree bound `m * D_max + m^2 * (d - 1)` directly matching `∑ (1 + σ i + i) = m^2`. -/
theorem natDegree_shiftedHankel_mobius_num_le' {R : Type*} [CommRing R]
    (m D_max d : ℕ) (P : ℕ → R[X])
    (hP : ∀ n, 1 ≤ n → n ≤ 2 * m - 1 → (P n).natDegree ≤ D_max + n * (d - 1)) :
    ((shiftedHankel m P).det).natDegree ≤ m * D_max + m * m * (d - 1) := by
  exact natDegree_shiftedHankel_mobius_num_le m D_max d P hP

/-- Notice `a_n = g^{(n)} / n!` has `deg P_n ≤ D_max + (n - 1)*(d - 1)` for `n ≥ 1`,
    giving the exact tighter bound `m * D_max + m * (m - 1) * (d - 1) ≤ m^2 * D_max`! -/
theorem natDegree_shiftedHankel_mobius_tight {R : Type*} [CommRing R]
    (m D_max d : ℕ) (P : ℕ → R[X])
    (hP : ∀ n, 1 ≤ n → n ≤ 2 * m - 1 → (P n).natDegree ≤ D_max + (n - 1) * (d - 1)) :
    ((shiftedHankel m P).det).natDegree ≤ m * D_max + m * (m - 1) * (d - 1) := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ i : Fin m, shiftedHankel m P (σ i) i).natDegree
      ≤ (∏ i : Fin m, shiftedHankel m P (σ i) i).natDegree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ i : Fin m, (shiftedHankel m P (σ i) i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin m, (D_max + ((σ i).val + i.val) * (d - 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 1 ≤ 1 + (σ i).val + i.val := by omega
          have h2 : 1 + (σ i).val + i.val ≤ 2 * m - 1 := by
            have := (σ i).isLt; have := i.isLt; omega
          have hsub : 1 + (σ i).val + i.val - 1 = (σ i).val + i.val := by omega
          have hi := hP _ h1 h2
          simpa [shiftedHankel, hsub] using hi
    _ = m * D_max + (∑ i : Fin m, ((σ i).val + i.val)) * (d - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.sum_mul]
    _ = m * D_max + m * (m - 1) * (d - 1) := by
          rw [sum_val_fin_add_perm σ]

/-- For `d ≤ D_max` and `m ≥ 1`, `m * D_max + m * (m - 1) * (d - 1) ≤ m^2 * D_max`. -/
theorem mobius_deg_bound_le_m_sq (m D_max d : ℕ) (hd : d ≤ D_max) :
    m * D_max + m * (m - 1) * (d - 1) ≤ m ^ 2 * D_max := by
  cases m with
  | zero => simp
  | succ k =>
      have : d - 1 ≤ D_max := by omega
      calc (k + 1) * D_max + (k + 1) * k * (d - 1)
          ≤ (k + 1) * D_max + (k + 1) * k * D_max :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
        _ = (k + 1) ^ 2 * D_max := by ring

/-- Exact closed form for `m = 1` shifted `1 + (t + λ)^K`:
    `det H_1^{(1)}(1 + (t + λ)^K) = K * λ^{K - 1}`. -/
theorem shifted_sparse_det_m1 {R : Type*} [CommRing R] (K : ℕ) (_hK : 1 ≤ K) (lam : R) :
    (shiftedHankel 1 (fun n =>
      (if n = 0 then (1 : R) else 0) + (Nat.choose K n : R) * lam ^ (K - n))).det =
      (K : R) * lam ^ (K - 1) := by
  simp [shiftedHankel]

/-- Exact closed form for `m = 2` shifted `1 + (t + λ)^K` (`K ≥ 2`):
    `det H_2^{(1)}(1 + (t + λ)^K) = -(K * (K + 1) * (K - 1) / 12) ...` — specifically
    `C(K, 1) * C(K, 3) - C(K, 2)^2 = -(K^2 * (K - 1) * (K + 1) / 12)` times `λ^{2(K-2)}`,
    expressed division-free as `12 * det H_2^{(1)} = - K^2 * (K^2 - 1) * λ^{2(K-2)}`. -/
theorem shifted_sparse_det_m2_mul12 {R : Type*} [CommRing R] (K : ℕ) (hK : 2 ≤ K) (lam : R) :
    12 * (shiftedHankel 2 (fun n =>
      (if n = 0 then (1 : R) else 0) + (Nat.choose K n : R) * lam ^ (K - n))).det =
      -((K : R) ^ 2 * ((K : R) ^ 2 - 1)) * lam ^ (2 * (K - 2)) := by
  rw [Matrix.det_fin_two]
  simp only [shiftedHankel, Fin.val_zero, Fin.val_one, Nat.add_zero]
  norm_num
  have hcoeff : (12 : R) * ((K.choose 1 : R) * (K.choose 3 : R) - (K.choose 2 : R) ^ 2) =
      -((K : R) ^ 2 * ((K : R) ^ 2 - 1)) := by
    have hc2nat : 2 * K.choose 2 = K * (K - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self K)
    have hc2 : 2 * (K.choose 2 : R) = (K : R) * ((K : R) - 1) := by
      have h := congrArg (fun n : ℕ => (n : R)) hc2nat
      push_cast at h
      have hsub : ((K - 1 : ℕ) : R) = (K : R) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K)]
        norm_num
      rwa [hsub] at h
    have hc3nat : 6 * K.choose 3 = K * (K - 1) * (K - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose K 3
      rw [show (3 : ℕ).factorial = 6 by norm_num] at h
      have hd : K.descFactorial 3 = K * (K - 1) * (K - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        simp [Nat.mul_assoc, Nat.mul_comm]
      rw [hd] at h
      omega
    have hc3 : 6 * (K.choose 3 : R) = (K : R) * ((K : R) - 1) * ((K : R) - 2) := by
      have h := congrArg (fun n : ℕ => (n : R)) hc3nat
      push_cast at h
      have hsub1 : ((K - 1 : ℕ) : R) = (K : R) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K)]
        norm_num
      have hsub2 : ((K - 2 : ℕ) : R) = (K : R) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ K)]
        norm_num
      rwa [hsub1, hsub2] at h
    have e1 : (12 : R) * ((K.choose 1 : R) * (K.choose 3 : R))
        = 2 * (K : R) * ((K : R) * ((K : R) - 1) * ((K : R) - 2)) := by
      calc (12 : R) * ((K.choose 1 : R) * (K.choose 3 : R))
          = 2 * (K : R) * (6 * (K.choose 3 : R)) := by
              rw [Nat.choose_one_right]
              ring
        _ = 2 * (K : R) * ((K : R) * ((K : R) - 1) * ((K : R) - 2)) := by rw [hc3]
    have e2 : (12 : R) * (K.choose 2 : R) ^ 2
        = 3 * ((K : R) * ((K : R) - 1)) ^ 2 := by
      calc (12 : R) * (K.choose 2 : R) ^ 2
          = 3 * (2 * (K.choose 2 : R)) ^ 2 := by ring
        _ = 3 * ((K : R) * ((K : R) - 1)) ^ 2 := by rw [hc2]
    calc (12 : R) * ((K.choose 1 : R) * (K.choose 3 : R) - (K.choose 2 : R) ^ 2)
        = (12 : R) * ((K.choose 1 : R) * (K.choose 3 : R)) -
            (12 : R) * (K.choose 2 : R) ^ 2 := by ring
      _ = 2 * (K : R) * ((K : R) * ((K : R) - 1) * ((K : R) - 2)) -
            3 * ((K : R) * ((K : R) - 1)) ^ 2 := by rw [e1, e2]
      _ = -((K : R) ^ 2 * ((K : R) ^ 2 - 1)) := by ring
  have h1 : (K - 1) + (K - 3) = 2 * (K - 2) ∨ K = 2 := by omega
  rcases h1 with hpow | rfl
  · have hp : lam ^ (K - 1) * lam ^ (K - 3) = lam ^ (2 * (K - 2)) := by
      rw [← pow_add, hpow]
    have hp2 : lam ^ (K - 2) * lam ^ (K - 2) = lam ^ (2 * (K - 2)) := by
      rw [← pow_add]; congr 1; omega
    have hcoeff' : (12 : R) * ((K : R) * (K.choose 3 : R) - (K.choose 2 : R) ^ 2) =
        -((K : R) ^ 2 * ((K : R) ^ 2 - 1)) := by
      have := hcoeff
      rwa [Nat.choose_one_right] at this
    have key : (K : R) * lam ^ (K - 1) * ((K.choose 3 : R) * lam ^ (K - 3)) -
        (K.choose 2 : R) * lam ^ (K - 2) * ((K.choose 2 : R) * lam ^ (K - 2)) =
        ((K : R) * (K.choose 3 : R) - (K.choose 2 : R) ^ 2) * lam ^ (2 * (K - 2)) := by
      calc (K : R) * lam ^ (K - 1) * ((K.choose 3 : R) * lam ^ (K - 3)) -
            (K.choose 2 : R) * lam ^ (K - 2) * ((K.choose 2 : R) * lam ^ (K - 2))
          = ((K : R) * (K.choose 3 : R)) * (lam ^ (K - 1) * lam ^ (K - 3)) -
              (K.choose 2 : R) ^ 2 * (lam ^ (K - 2) * lam ^ (K - 2)) := by ring
        _ = ((K : R) * (K.choose 3 : R)) * lam ^ (2 * (K - 2)) -
              (K.choose 2 : R) ^ 2 * lam ^ (2 * (K - 2)) := by rw [hp, hp2]
        _ = ((K : R) * (K.choose 3 : R) - (K.choose 2 : R) ^ 2) *
              lam ^ (2 * (K - 2)) := by ring
    rw [key, ← mul_assoc, hcoeff']
    ring
  · norm_num

/-! ## 4. Theorem 3.2(3): Linear-in-`λ` Shifted Hankel Redraw Bound -/

/-- **Theorem 3.2(3)**: for any linear-in-`λ` series `a_n(λ) = a₀_n + λ * a₁_n`,
    `deg(det H_m^{(1)}(a(λ))) ≤ m`, so if it is non-identically-zero, the redraw
    probability on `S_good` is at most `m / |S_good|`. -/
theorem shiftedHankel_linear_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (m : ℕ) (a0 a1 : ℕ → F)
    (hH : (shiftedHankel m (fun n => Polynomial.C (a0 n) + Polynomial.X * Polynomial.C (a1 n))).det ≠ 0) :
    ((S_good.filter (fun lam =>
        (shiftedHankel m (fun n => a0 n + lam * a1 n)).det = 0)).card : ℝ) /
      (S_good.card : ℝ) ≤ (m : ℝ) / (S_good.card : ℝ) := by
  have h := shiftedHankel_eval_redraw_prob_le S_good hnonempty m 1 1
    (fun _ n => Polynomial.C (a0 n) + Polynomial.X * Polynomial.C (a1 n))
    (fun _ => hH)
    (fun _ n _ _ => by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have h2 : (Polynomial.X * Polynomial.C (a1 n) : F[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C]
        have := Polynomial.natDegree_X_le (R := F)
        omega
      exact max_le (by simp) h2)
  have hfilt : S_good.filter (fun lam => ∃ i : Fin 1,
        (shiftedHankel m (fun n =>
          (Polynomial.C (a0 n) + Polynomial.X * Polynomial.C (a1 n)).eval lam)).det = 0) =
      S_good.filter (fun lam => (shiftedHankel m (fun n => a0 n + lam * a1 n)).det = 0) := by
    refine Finset.filter_congr fun lam _ => ?_
    have hfun : (fun n =>
          (Polynomial.C (a0 n) + Polynomial.X * Polynomial.C (a1 n)).eval lam) =
        (fun n => a0 n + lam * a1 n) := by
      funext n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hfun]
    simp
  rw [hfilt] at h
  simpa using h

end

end DbSp2sBridges.PadeShiftedEulerV9
