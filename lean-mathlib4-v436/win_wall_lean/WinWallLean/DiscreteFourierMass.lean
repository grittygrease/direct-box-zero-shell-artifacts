import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Discrete Fourier Support and `L¹` Mass on `(ℤ/Mℤ)^D`

For a box `[0, B)^D ⊂ (ℤ/Mℤ)^D` (`1 ≤ B < M`, `D ≥ 1`), this module establishes:

1. Discrete character orthogonality, DFT inversion, Plancherel, and Parseval over `(ℤ/Mℤ)^D`.
2. **Support lower bound (`card_support_dftMD_ge`):** every nonzero function `w` on `(ℤ/Mℤ)^D`
   supported on `[0, B)^D` has `|supp (dftMD w)| ≥ (M - B + 1)^D`, proved by induction on `D`
   via the coordinate-degree bound for univariate polynomials on primitive `M`-th roots of unity.
3. **Subgrid counterexample (`subgridWitness_hits_all_two_by_two`):** for `M = 3, B = 2, D = 2`,
   the 3-point set `{(0, 1), (1, 0), (2, 2)} ⊂ (ℤ/3ℤ)²` intersects all nine `2 × 2` product
   subgrids while `(3 - 2 + 1)² = 4`, showing that the combinatorial subgrid-hitting bound is
   strictly weaker than the root-count bound.
4. **Discrete `L¹`-mass lower bound (`dftMD_l1_ge_lambda_pow_sub`):** with
   `λ_B = (1/M) ∑_{k ∈ ℤ/Mℤ} |∑_{u < B} e_M(-ku)|`, every `w` supported on `[0, B)^D` satisfying
   `‖w u - 1‖ ≤ ε` for all `u ∈ [0, B)^D` obeys
   `(1/M^D) ∑_ξ ‖dftMD w ξ‖ ≥ λ_B^D - ε B^{D/2}`.
-/

namespace WinWallLean.DiscreteFourierMass

open scoped BigOperators ComplexConjugate

/-! ## 1. Discrete Parseval, Plancherel, and Inversion over `(ℤ/Mℤ)^D` -/

/-- The `D`-dimensional character `χ_ξ(x) = exp(2πi (∑_j x_j ξ_j) / M)` on `(ℤ/Mℤ)^D`. -/
noncomputable def zmodChar (M D : ℕ) (ξ x : Fin D → ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j : Fin D, ((x j).val : ℂ) * ((ξ j).val : ℂ)) / (M : ℂ)))

/-- Product factorization of the `(ℤ/Mℤ)^D` character. -/
theorem zmodChar_eq_prod {M D : ℕ} (ξ x : Fin D → ZMod M) :
    zmodChar M D ξ x = ∏ j : Fin D,
      Complex.exp (2 * Real.pi * Complex.I * ((x j).val : ℂ) * ((ξ j).val : ℂ) / (M : ℂ)) := by
  unfold zmodChar
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Conjugate of `zmodChar`. -/
theorem conj_zmodChar {M D : ℕ} (ξ x : Fin D → ZMod M) :
    conj (zmodChar M D ξ x) =
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((∑ j : Fin D, ((x j).val : ℂ) * ((ξ j).val : ℂ)) / (M : ℂ)))) := by
  unfold zmodChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_sum, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, map_ofNat]
  ring

/-- 1D character orthogonality over `ZMod M`. -/
theorem zmod_char_orth_1D {M : ℕ} [NeZero M] (u v : ZMod M) :
    (∑ k : ZMod M,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((u.val : ℂ) - (v.val : ℂ)) / (M : ℂ))) =
      if u = v then (M : ℂ) else 0 := by
  have hM : 0 < M := NeZero.pos M
  have hsum_range : (∑ k : ZMod M,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((u.val : ℂ) - (v.val : ℂ)) / (M : ℂ))) =
    ∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((u.val : ℂ) - (v.val : ℂ)) / (M : ℂ)) := by
    refine Finset.sum_bij (fun k _ => k.val)
      (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
      (fun a _ b _ h => ZMod.val_injective M h)
      (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun _ _ => rfl)
  rw [hsum_range]
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) M :=
    Complex.isPrimitiveRoot_exp M (ne_of_gt hM)
  set r : ℂ := (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ ((u.val : ℤ) - (v.val : ℤ))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((u.val : ℂ) - (v.val : ℂ)) / (M : ℂ)) =
        r ^ j := by
    intro j
    dsimp only [r]
    rw [← zpow_natCast, ← zpow_mul, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv; simp [r]
  · simp only [huv, ↓reduceIte]
    have hval_ne : u.val ≠ v.val := fun h => huv (ZMod.val_injective M h)
    have hr_ne_one : r ≠ 1 := by
      intro hr1
      have hdiv : (M : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ)) := (hprim.zpow_eq_one_iff_dvd _).mp hr1
      have hu := ZMod.val_lt u
      have hv := ZMod.val_lt v
      have hlt : ((u.val : ℤ) - (v.val : ℤ)).natAbs < M := by
        by_cases hle : v.val ≤ u.val
        · have hs : (u.val : ℤ) - (v.val : ℤ) = ((u.val - v.val : ℕ) : ℤ) := by omega
          rw [hs, Int.natAbs_natCast]; omega
        · have hs : (u.val : ℤ) - (v.val : ℤ) = -((v.val - u.val : ℕ) : ℤ) := by omega
          rw [hs, Int.natAbs_neg, Int.natAbs_natCast]; omega
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
      omega
    have hr_pow : r ^ M = 1 := by
      generalize hζ : Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) = ζ at hprim ⊢
      have hr_eq : r = ζ ^ ((u.val : ℤ) - (v.val : ℤ)) := by simp [r, hζ]
      rw [hr_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hprim.pow_eq_one, one_zpow]
    rw [geom_sum_eq hr_ne_one M, hr_pow, sub_self, zero_div]

/-- `D`-dimensional character orthogonality over `(ℤ/Mℤ)^D`. -/
theorem zmod_char_orth_MD {M D : ℕ} [NeZero M] (x y : Fin D → ZMod M) :
    (∑ ξ : Fin D → ZMod M, zmodChar M D ξ x * conj (zmodChar M D ξ y)) =
      if x = y then (M : ℂ) ^ D else 0 := by
  have hterm : ∀ ξ : Fin D → ZMod M,
      zmodChar M D ξ x * conj (zmodChar M D ξ y) =
        ∏ j : Fin D,
          Complex.exp (2 * Real.pi * Complex.I * ((ξ j).val : ℂ) *
            (((x j).val : ℂ) - ((y j).val : ℂ)) / (M : ℂ)) := by
    intro ξ
    rw [conj_zmodChar, zmodChar, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [← sub_eq_add_neg, ← mul_sub, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin D) (k : ZMod M) =>
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (((x j).val : ℂ) - ((y j).val : ℂ)) / (M : ℂ)))]
  simp_rw [zmod_char_orth_1D]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin D, x j₀ ≠ y j₀ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Discrete Fourier transform on `(ℤ/Mℤ)^D`. -/
noncomputable def dftMD (M D : ℕ) [NeZero M] (f : (Fin D → ZMod M) → ℂ) (ξ : Fin D → ZMod M) : ℂ :=
  ∑ x : Fin D → ZMod M, f x * zmodChar M D ξ x

/-- Inverse discrete Fourier transform on `(ℤ/Mℤ)^D`. -/
noncomputable def idftMD (M D : ℕ) [NeZero M] (g : (Fin D → ZMod M) → ℂ) (x : Fin D → ZMod M) : ℂ :=
  ((M : ℂ) ^ D)⁻¹ * ∑ ξ : Fin D → ZMod M, g ξ * conj (zmodChar M D ξ x)

/-- Exact DFT inversion formula on `(ℤ/Mℤ)^D`. -/
theorem idftMD_dftMD {M D : ℕ} [NeZero M] (f : (Fin D → ZMod M) → ℂ) :
    idftMD M D (dftMD M D f) = f := by
  ext y
  unfold idftMD dftMD
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin D → ZMod M,
      (∑ ξ : Fin D → ZMod M, f x * zmodChar M D ξ x * conj (zmodChar M D ξ y)) =
        f x * (if x = y then (M : ℂ) ^ D else 0) := by
    intro x
    rw [← zmod_char_orth_MD x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hMne : (M : ℂ) ^ D ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [mul_comm (f y), inv_mul_cancel_left₀ hMne]

/-- Exact discrete Plancherel inner-product identity over `(ℤ/Mℤ)^D`. -/
theorem plancherel_zmodMD {M D : ℕ} [NeZero M] (f g : (Fin D → ZMod M) → ℂ) :
    (∑ ξ : Fin D → ZMod M, dftMD M D f ξ * conj (dftMD M D g ξ)) =
      (M : ℂ) ^ D * ∑ x : Fin D → ZMod M, f x * conj (g x) := by
  unfold dftMD
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc (∑ x : Fin D → ZMod M, ∑ ξ : Fin D → ZMod M, ∑ y : Fin D → ZMod M,
          f x * zmodChar M D ξ x * (conj (g y) * conj (zmodChar M D ξ y)))
      = ∑ x : Fin D → ZMod M, ∑ y : Fin D → ZMod M,
          f x * conj (g y) * ∑ ξ : Fin D → ZMod M, zmodChar M D ξ x * conj (zmodChar M D ξ y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ => by ring
    _ = ∑ x : Fin D → ZMod M, ∑ y : Fin D → ZMod M,
          f x * conj (g y) * (if x = y then (M : ℂ) ^ D else 0) := by
          simp_rw [zmod_char_orth_MD]
    _ = ∑ x : Fin D → ZMod M, (M : ℂ) ^ D * (f x * conj (g x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

/-- Exact discrete Parseval norm identity over `(ℤ/Mℤ)^D`:
    `∑ ξ, ‖dftMD M D f ξ‖² = M^D * ∑ x, ‖f x‖²`. -/
theorem parseval_zmodMD {M D : ℕ} [NeZero M] (f : (Fin D → ZMod M) → ℂ) :
    (∑ ξ : Fin D → ZMod M, ‖dftMD M D f ξ‖ ^ 2) =
      (M : ℝ) ^ D * ∑ x : Fin D → ZMod M, ‖f x‖ ^ 2 := by
  have h := congr_arg Complex.re (plancherel_zmodMD f f)
  have hmul_conj : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hr : ((M : ℂ) ^ D * ∑ x : Fin D → ZMod M, f x * conj (f x)).re =
      (M : ℝ) ^ D * ∑ x : Fin D → ZMod M, ‖f x‖ ^ 2 := by
    rw [show (M : ℂ) ^ D = ((M ^ D : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_sum]
    simp_rw [hmul_conj]
  rw [Complex.re_sum] at h
  simp_rw [hmul_conj] at h
  exact h.trans hr

/-! ## 2. Sharp-Box Support Lower Bound via Multivariate Polynomial Root Counting -/

/-- The 1D discrete Fourier transform on `ZMod M`. -/
noncomputable def dft1D (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ u : ZMod M, f u *
    Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (ξ.val : ℂ) / (M : ℂ))

/-- The discrete box `[0, B)^D ⊂ (ℤ/Mℤ)^D` defined via canonical representatives `< B`. -/
def inBox (M D B : ℕ) (u : Fin D → ZMod M) : Prop :=
  ∀ j : Fin D, (u j).val < B

instance (M D B : ℕ) : DecidablePred (inBox M D B) := fun u => by
  unfold inBox
  exact Fintype.decidableForallFintype

/-- 1D support lower bound: a nonzero function on `ZMod M` supported on `{u | u.val < B}`
    (`1 ≤ B ≤ M`) has at least `M - B + 1` nonzero DFT coefficients. -/
theorem card_support_dft1D_ge {M B : ℕ} [NeZero M] (hB1 : 1 ≤ B) (hBM : B ≤ M)
    (f : ZMod M → ℂ) (hne : ∃ u : ZMod M, f u ≠ 0)
    (hsupp : ∀ u : ZMod M, B ≤ u.val → f u = 0) :
    M - B + 1 ≤ (Finset.univ.filter fun ξ : ZMod M => dft1D M f ξ ≠ 0).card := by
  classical
  have hM : 0 < M := NeZero.pos M
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (ne_of_gt hM)
  let P : Polynomial ℂ :=
    ∑ n ∈ Finset.range B, Polynomial.C (f (n : ZMod M)) * Polynomial.X ^ n
  have hcoeff : ∀ n : ℕ, P.coeff n = if n < B then f (n : ZMod M) else 0 := by
    intro n
    change (Polynomial.lcoeff ℂ n) (∑ k ∈ Finset.range B, Polynomial.C (f (k : ZMod M)) * Polynomial.X ^ k) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hPne : P ≠ 0 := by
    rcases hne with ⟨u, hu⟩
    have hult : u.val < B := by
      by_contra h
      exact hu (hsupp u (Nat.le_of_not_lt h))
    intro hP0
    have hc : P.coeff u.val = 0 := by simp [hP0]
    rw [hcoeff u.val, ite_eq_left hult, ZMod.natCast_zmod_val] at hc
    exact hu hc
  have hPdeg : P.natDegree ≤ B - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun n hn => ?_
    have hnlt : n < B := Finset.mem_range.mp hn
    exact (Polynomial.natDegree_C_mul_X_pow_le _ n).trans (by omega)
  have hdft_eq : ∀ ξ : ZMod M, dft1D M f ξ = P.eval (ζ ^ ξ.val) := by
    intro ξ
    have hsum_range : dft1D M f ξ =
        ∑ n ∈ Finset.range M, f (n : ZMod M) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ξ.val : ℂ) / (M : ℂ)) := by
      unfold dft1D
      refine Finset.sum_bij (fun u _ => u.val)
        (fun u _ => Finset.mem_range.mpr (ZMod.val_lt u))
        (fun a _ b _ h => ZMod.val_injective M h)
        (fun n hn => ⟨(n : ZMod M), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        (fun u _ => by rw [ZMod.natCast_zmod_val])
    rw [hsum_range]
    have htrim : ∑ n ∈ Finset.range M, f (n : ZMod M) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ξ.val : ℂ) / (M : ℂ)) =
      ∑ n ∈ Finset.range B, f (n : ZMod M) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ξ.val : ℂ) / (M : ℂ)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hBM) fun n hnM hnB => ?_
      have hBn : B ≤ n := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnB)
      have hnltM : n < M := Finset.mem_range.mp hnM
      have hzero : f (n : ZMod M) = 0 := hsupp (n : ZMod M) (by rwa [ZMod.val_natCast_of_lt hnltM])
      simp [hzero]
    rw [htrim]
    change ∑ n ∈ Finset.range B, _ = Polynomial.evalRingHom (ζ ^ ξ.val) P
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change f (n : ZMod M) * _ = Polynomial.eval (ζ ^ ξ.val) (Polynomial.C (f (n : ZMod M)) * Polynomial.X ^ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    dsimp only [ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hinj : Function.Injective (fun ξ : ZMod M => ζ ^ ξ.val) := by
    intro a b hab
    have hpow : ∀ x y : ℕ, x < M → y < M → ζ ^ x = ζ ^ y → x = y := by
      intro x y hx hy hxy
      exact hprim.pow_inj hx hy hxy
    exact ZMod.val_injective M (hpow a.val b.val (ZMod.val_lt a) (ZMod.val_lt b) hab)
  let Z : Finset (ZMod M) := Finset.univ.filter fun ξ : ZMod M => dft1D M f ξ = 0
  have hZcard : Z.card ≤ B - 1 := by
    have hmaps : ∀ ξ ∈ Z, ζ ^ ξ.val ∈ P.roots.toFinset := by
      intro ξ hξ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def, ← hdft_eq]
      exact (Finset.mem_filter.mp hξ).2
    calc Z.card
        = (Z.image fun ξ : ZMod M => ζ ^ ξ.val).card :=
          (Finset.card_image_of_injective Z hinj).symm
      _ ≤ P.roots.toFinset.card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ B - 1 := hPdeg
  have hpart : (Finset.univ.filter fun ξ : ZMod M => dft1D M f ξ ≠ 0).card + Z.card = M := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod M))) (p := fun ξ => dft1D M f ξ ≠ 0)
    simpa [Z, ZMod.card] using this
  omega

/-- Coordinate-splitting factorization of `dftMD` into a 1D DFT over the zeroth coordinate
    applied to the `D`-dimensional DFT over the remaining coordinates. -/
theorem dftMD_succ_eq_dft1D {M D : ℕ} [NeZero M] (w : (Fin (D + 1) → ZMod M) → ℂ)
    (ξ₀ : ZMod M) (ξ' : Fin D → ZMod M) :
    dftMD M (D + 1) w (Fin.cons ξ₀ ξ') =
      dft1D M (fun u₀ => dftMD M D (fun u' => w (Fin.cons u₀ u')) ξ') ξ₀ := by
  unfold dftMD dft1D
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (D + 1) => ZMod M))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [Fin.consEquiv_apply, mul_assoc]
  congr 1
  rw [zmodChar_eq_prod, zmodChar_eq_prod, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm]
  congr 2
  ring

/-- **Sharp-box discrete Fourier support lower bound:**
    For `1 ≤ B < M` and any `D : ℕ`, every nonzero function `w : (ℤ/Mℤ)^D → ℂ` supported on
    `[0, B)^D` has at least `(M - B + 1)^D` nonzero DFT coefficients. -/
theorem card_support_dftMD_ge {M B : ℕ} [NeZero M] (hB1 : 1 ≤ B) (hBM : B ≤ M) :
    ∀ {D : ℕ} (w : (Fin D → ZMod M) → ℂ),
      (∃ u, w u ≠ 0) →
      (∀ u, ¬inBox M D B u → w u = 0) →
      (M - B + 1) ^ D ≤ (Finset.univ.filter fun ξ : Fin D → ZMod M => dftMD M D w ξ ≠ 0).card
  | 0, w, ⟨u₀, hu₀⟩, _ => by
      have hdft : dftMD M 0 w u₀ = w u₀ := by
        unfold dftMD
        have huniq : ∀ x : Fin 0 → ZMod M, x = u₀ := fun x => Subsingleton.elim x u₀
        rw [Finset.sum_eq_single u₀ (fun x _ hx => (hx (huniq x)).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [zmodChar]
      have hmem : u₀ ∈ Finset.univ.filter fun ξ : Fin 0 → ZMod M => dftMD M 0 w ξ ≠ 0 := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rwa [hdft]⟩
      simpa using Finset.card_pos.mpr ⟨u₀, hmem⟩
  | D + 1, w, ⟨u, hu⟩, hsupp => by
      classical
      let u₀ : ZMod M := u 0
      let u' : Fin D → ZMod M := Fin.tail u
      have hcons_u : Fin.cons u₀ u' = u := Fin.cons_self_tail u
      let wSlice : (Fin D → ZMod M) → ℂ := fun v' => w (Fin.cons u₀ v')
      have hwSlice_ne : ∃ v', wSlice v' ≠ 0 := ⟨u', by simpa [wSlice, hcons_u] using hu⟩
      have hwSlice_supp : ∀ v', ¬inBox M D B v' → wSlice v' = 0 := by
        intro v' hv'
        apply hsupp (Fin.cons u₀ v')
        intro hbox
        apply hv'
        intro j
        simpa [Fin.cons_succ] using hbox j.succ
      let S : Finset (Fin D → ZMod M) :=
        Finset.univ.filter fun ξ' => dftMD M D wSlice ξ' ≠ 0
      have hS_card : (M - B + 1) ^ D ≤ S.card :=
        card_support_dftMD_ge hB1 hBM wSlice hwSlice_ne hwSlice_supp
      let T : (Fin D → ZMod M) → Finset (ZMod M) := fun ξ' =>
        Finset.univ.filter fun ξ₀ =>
          dft1D M (fun t => dftMD M D (fun v' => w (Fin.cons t v')) ξ') ξ₀ ≠ 0
      have hT_card : ∀ ξ' ∈ S, M - B + 1 ≤ (T ξ').card := by
        intro ξ' hξ'
        refine card_support_dft1D_ge hB1 hBM _ ?_ ?_
        · exact ⟨u₀, (Finset.mem_filter.mp hξ').2⟩
        · intro t ht
          have ht_zero : ∀ v', w (Fin.cons t v') = 0 := by
            intro v'
            apply hsupp (Fin.cons t v')
            intro hbox
            have h0 := hbox 0
            simp only [Fin.cons_zero] at h0
            omega
          simp [dftMD, ht_zero]
      let emb : (Σ _ : Fin D → ZMod M, ZMod M) → (Fin (D + 1) → ZMod M) :=
        fun p => Fin.cons p.2 p.1
      have hemb_inj : Function.Injective emb := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        have hb : b1 = b2 := by
          have := congr_fun h 0
          simpa [emb] using this
        have ha : a1 = a2 := by
          funext j
          have := congr_fun h j.succ
          simpa [emb] using this
        cases ha; cases hb; rfl
      have hsub : (S.sigma T).image emb ⊆
          Finset.univ.filter fun ξ : Fin (D + 1) → ZMod M => dftMD M (D + 1) w ξ ≠ 0 := by
        intro ξ hξ
        rcases Finset.mem_image.mp hξ with ⟨⟨ξ', ξ₀⟩, hmem, rfl⟩
        rw [Finset.mem_sigma] at hmem
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [show emb ⟨ξ', ξ₀⟩ = Fin.cons ξ₀ ξ' from rfl, dftMD_succ_eq_dft1D]
        exact (Finset.mem_filter.mp hmem.2).2
      calc (M - B + 1) ^ (D + 1)
          = (M - B + 1) ^ D * (M - B + 1) := pow_succ _ _
        _ ≤ S.card * (M - B + 1) := Nat.mul_le_mul_right _ hS_card
        _ = ∑ _ξ' ∈ S, (M - B + 1) := by simp
        _ ≤ ∑ ξ' ∈ S, (T ξ').card := Finset.sum_le_sum hT_card
        _ = (S.sigma T).card := (Finset.card_sigma S T).symm
        _ = ((S.sigma T).image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
        _ ≤ (Finset.univ.filter fun ξ => dftMD M (D + 1) w ξ ≠ 0).card :=
            Finset.card_le_card hsub

/-! ## 3. Counterexample to the Product-Subgrid Bound (`M = 3, B = 2, D = 2`) -/

/-- Three-point subset `{(0, 1), (1, 0), (2, 2)}` of `(ℤ/3ℤ)²`. -/
def subgridWitness : Finset (Fin 2 → ZMod 3) :=
  {![0, 1], ![1, 0], ![2, 2]}

theorem subgridWitness_card : subgridWitness.card = 3 := by decide

theorem subgridWitness_card_lt_support_bound :
    subgridWitness.card < (3 - 2 + 1) ^ 2 := by decide

/-- `subgridWitness` meets every `2 × 2` product subgrid `A × B ⊆ (ℤ/3ℤ)²`, showing the
    subgrid-hitting lower bound (`3`) is strictly weaker than `(M - B + 1)^D = 4`. -/
theorem subgridWitness_hits_all_two_by_two (A B : Finset (ZMod 3))
    (hA : A.card = 2) (hB : B.card = 2) :
    ∃ p ∈ subgridWitness, p 0 ∈ A ∧ p 1 ∈ B := by
  have hcomplA : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card, hA]
  have hcomplB : (Finset.univ \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, ZMod.card, hB]
  rcases Finset.card_eq_one.mp hcomplA with ⟨a, ha⟩
  rcases Finset.card_eq_one.mp hcomplB with ⟨b, hb⟩
  have hmemA : ∀ x : ZMod 3, x ≠ a → x ∈ A := fun x hx => by
    by_contra hxA
    have : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
    rw [ha, Finset.mem_singleton] at this
    exact hx this
  have hmemB : ∀ y : ZMod 3, y ≠ b → y ∈ B := fun y hy => by
    by_contra hyB
    have : y ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB⟩
    rw [hb, Finset.mem_singleton] at this
    exact hy this
  have hhit : ∀ x y : ZMod 3, ∃ p ∈ subgridWitness, p 0 ≠ x ∧ p 1 ≠ y := by decide
  rcases hhit a b with ⟨p, hp, h0, h1⟩
  exact ⟨p, hp, hmemA (p 0) h0, hmemB (p 1) h1⟩

/-! ## 4. Discrete `L¹`-Mass Lower Bound (`W ≥ λ_B^D - ε B^{D/2}`) -/

/-- Indicator function of `[0, B)^D` in `(ℤ/Mℤ)^D`. -/
def boxIndicator (M D B : ℕ) (u : Fin D → ZMod M) : ℂ :=
  if inBox M D B u then 1 else 0

/-- One-dimensional discrete Dirichlet `L¹` constant
    `λ_B = (1/M) ∑_{k ∈ ℤ/Mℤ} |∑_{u < B} exp(-2πi k u / M)|`. -/
noncomputable def dirichletLambda (M B : ℕ) [NeZero M] : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : ZMod M,
    ‖∑ u ∈ Finset.range B,
      Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (k.val : ℂ) / (M : ℂ)))‖

/-- Norm equality relating `dirichletLambda` to the 1D DFT of the interval indicator. -/
theorem dirichletLambda_eq_dft1D_norm {M B : ℕ} [NeZero M] (hBM : B ≤ M) :
    dirichletLambda M B =
      (M : ℝ)⁻¹ * ∑ k : ZMod M, ‖dft1D M (fun u => if u.val < B then 1 else 0) k‖ := by
  unfold dirichletLambda
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconj : (∑ u ∈ Finset.range B,
      Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (k.val : ℂ) / (M : ℂ)))) =
      conj (dft1D M (fun u => if u.val < B then 1 else 0) k) := by
    unfold dft1D
    rw [map_sum]
    have hsum_range : ∑ u : ZMod M,
        conj ((if u.val < B then (1 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (k.val : ℂ) / (M : ℂ))) =
      ∑ u ∈ Finset.range M,
        conj ((if u < B then (1 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (k.val : ℂ) / (M : ℂ))) := by
      refine Finset.sum_bij (fun u _ => u.val)
        (fun u _ => Finset.mem_range.mpr (ZMod.val_lt u))
        (fun a _ b _ h => ZMod.val_injective M h)
        (fun n hn => ⟨(n : ZMod M), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        (fun _ _ => rfl)
    rw [hsum_range]
    symm
    have htrim : ∑ u ∈ Finset.range M,
        conj ((if u < B then (1 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (k.val : ℂ) / (M : ℂ))) =
      ∑ u ∈ Finset.range B,
        conj ((if u < B then (1 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (k.val : ℂ) / (M : ℂ))) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hBM) fun n _ hnB => ?_
      have hge : ¬(n < B) := by simpa [Finset.mem_range] using hnB
      simp [hge]
    rw [htrim]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huB : u < B := Finset.mem_range.mp hu
    simp only [huB, ↓reduceIte, one_mul, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, map_ofNat]
    ring
  rw [hconj, RCLike.norm_conj]

/-- Tensor factorization of the normalized DFT `L¹` norm of `boxIndicator`. -/
theorem dftMD_boxIndicator_l1_eq_pow {M D B : ℕ} [NeZero M] (hBM : B ≤ M) :
    ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D (boxIndicator M D B) ξ‖ =
      (dirichletLambda M B) ^ D := by
  have hfac : ∀ ξ : Fin D → ZMod M,
      dftMD M D (boxIndicator M D B) ξ =
        ∏ j : Fin D, dft1D M (fun u => if u.val < B then 1 else 0) (ξ j) := by
    intro ξ
    unfold dftMD boxIndicator dft1D
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zmodChar_eq_prod]
    by_cases hx : inBox M D B x
    · rw [ite_eq_left hx, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [ite_eq_left (hx j), one_mul]
    · rw [ite_eq_right hx, zero_mul]
      unfold inBox at hx
      push_neg at hx
      rcases hx with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.not_lt.mpr hj₀])
  simp_rw [hfac, Complex.norm_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin D) (k : ZMod M) =>
    ‖dft1D M (fun u => if u.val < B then 1 else 0) k‖)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow, ← dirichletLambda_eq_dft1D_norm hBM]

/-- **Discrete `L¹`-mass lower bound:**
    If `w : (ℤ/Mℤ)^D → ℂ` is supported on `[0, B)^D` (`B ≤ M`) and satisfies `‖w u - 1‖ ≤ ε`
    (`ε ≥ 0`) for every `u ∈ [0, B)^D`, then
    `(1/M^D) ∑_ξ ‖dftMD w ξ‖ ≥ λ_B^D - ε √(B^D)`. -/
theorem dftMD_l1_ge_lambda_pow_sub {M D B : ℕ} [NeZero M] (hBM : B ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (w : (Fin D → ZMod M) → ℂ)
    (hsupp : ∀ u, ¬inBox M D B u → w u = 0)
    (happrox : ∀ u, inBox M D B u → ‖w u - 1‖ ≤ ε) :
    (dirichletLambda M B) ^ D - ε * Real.sqrt ((B : ℝ) ^ D) ≤
      ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D w ξ‖ := by
  let f : (Fin D → ZMod M) → ℂ := boxIndicator M D B
  let e : (Fin D → ZMod M) → ℂ := fun u => w u - f u
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hMDpos : (0 : ℝ) < (M : ℝ) ^ D := pow_pos hMpos D
  have he_norm_sq : ∑ u : Fin D → ZMod M, ‖e u‖ ^ 2 ≤ (B : ℝ) ^ D * ε ^ 2 := by
    let box : Finset (Fin D → ZMod M) := Finset.univ.filter (inBox M D B)
    have hsum_box : ∑ u : Fin D → ZMod M, ‖e u‖ ^ 2 = ∑ u ∈ box, ‖e u‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ box) fun u _ hu => ?_
      have hnot : ¬inBox M D B u := by simpa [box] using hu
      simp [e, f, boxIndicator, hnot, hsupp u hnot]
    have hbox_card : box.card = B ^ D := by
      have heq : box = Fintype.piFinset fun _ : Fin D =>
          Finset.univ.filter fun x : ZMod M => x.val < B := by
        ext u
        simp [box, inBox, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      have hcard_eq : (Finset.univ.filter fun x : ZMod M => x.val < B).card = B := by
        have himg : (Finset.univ.filter fun x : ZMod M => x.val < B).image ZMod.val =
            Finset.range B := by
          ext n
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hn
            exact ⟨(n : ZMod M), by rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hn hBM)]; exact hn,
              ZMod.val_natCast_of_lt (lt_of_lt_of_le hn hBM)⟩
        exact (Finset.card_image_of_injective _ (ZMod.val_injective M)).symm.trans
          ((congrArg Finset.card himg).trans (Finset.card_range B))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact congrArg (· ^ D) hcard_eq
    rw [hsum_box]
    calc ∑ u ∈ box, ‖e u‖ ^ 2
        ≤ ∑ _u ∈ box, ε ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem : inBox M D B u := (Finset.mem_filter.mp hu).2
          have hle : ‖e u‖ ≤ ε := by simpa [e, f, boxIndicator, hmem] using happrox u hmem
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (box.card : ℝ) * ε ^ 2 := by simp
      _ = (B : ℝ) ^ D * ε ^ 2 := by rw [hbox_card]; push_cast; rfl
  have hparseval : ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ^ 2 ≤
      (M : ℝ) ^ D * ((B : ℝ) ^ D * ε ^ 2) := by
    rw [parseval_zmodMD e]
    exact mul_le_mul_of_nonneg_left he_norm_sq hMDpos.le
  have hcs : (∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖) ^ 2 ≤
      (M : ℝ) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ^ 2 := by
    have hcard : ((Finset.univ : Finset (Fin D → ZMod M)).card : ℝ) = (M : ℝ) ^ D := by
      simp [ZMod.card]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D → ZMod M))
      (fun _ => (1 : ℝ)) (fun ξ => ‖dftMD M D e ξ‖)
    simpa [hcard] using h
  have herr_sum_le : ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ≤
      (M : ℝ) ^ D * (ε * Real.sqrt ((B : ℝ) ^ D)) := by
    have hsq : (∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖) ^ 2 ≤
        ((M : ℝ) ^ D * (ε * Real.sqrt ((B : ℝ) ^ D))) ^ 2 := by
      have hBnn : (0 : ℝ) ≤ (B : ℝ) ^ D := by positivity
      calc (∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖) ^ 2
          ≤ (M : ℝ) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ^ 2 := hcs
        _ ≤ (M : ℝ) ^ D * ((M : ℝ) ^ D * ((B : ℝ) ^ D * ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hparseval hMDpos.le
        _ = ((M : ℝ) ^ D) ^ 2 * (ε ^ 2 * (Real.sqrt ((B : ℝ) ^ D)) ^ 2) := by
            rw [Real.sq_sqrt hBnn]; ring
        _ = ((M : ℝ) ^ D * (ε * Real.sqrt ((B : ℝ) ^ D))) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hlin : ∀ ξ : Fin D → ZMod M, dftMD M D w ξ = dftMD M D f ξ + dftMD M D e ξ := by
    intro ξ
    unfold dftMD
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by simp [e]; ring
  have htri : ∑ ξ : Fin D → ZMod M, ‖dftMD M D f ξ‖ -
      ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ≤
      ∑ ξ : Fin D → ZMod M, ‖dftMD M D w ξ‖ := by
    have h : ∑ ξ : Fin D → ZMod M, ‖dftMD M D f ξ‖ ≤
        ∑ ξ : Fin D → ZMod M, (‖dftMD M D w ξ‖ + ‖dftMD M D e ξ‖) := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      have heq : dftMD M D f ξ = dftMD M D w ξ - dftMD M D e ξ := by
        rw [hlin ξ]; ring
      rw [heq]
      exact norm_sub_le _ _
    rw [Finset.sum_add_distrib] at h
    linarith
  have hscale : ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ≤
      ε * Real.sqrt ((B : ℝ) ^ D) := by
    rw [inv_pow]
    calc ((M : ℝ) ^ D)⁻¹ * ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖
        ≤ ((M : ℝ) ^ D)⁻¹ * ((M : ℝ) ^ D * (ε * Real.sqrt ((B : ℝ) ^ D))) :=
          mul_le_mul_of_nonneg_left herr_sum_le (by positivity)
      _ = ε * Real.sqrt ((B : ℝ) ^ D) := inv_mul_cancel_left₀ (ne_of_gt hMDpos) _
  have hmain : ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D f ξ‖ -
      ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D e ξ‖ ≤
      ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D w ξ‖ := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left htri (by positivity)
  rw [dftMD_boxIndicator_l1_eq_pow hBM] at hmain
  linarith

/-- Equivalent `rpow` form of `dftMD_l1_ge_lambda_pow_sub` using `(B : ℝ) ^ ((D : ℝ) / 2)`. -/
theorem dftMD_l1_ge_lambda_pow_sub_rpow {M D B : ℕ} [NeZero M] (hBM : B ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (w : (Fin D → ZMod M) → ℂ)
    (hsupp : ∀ u, ¬inBox M D B u → w u = 0)
    (happrox : ∀ u, inBox M D B u → ‖w u - 1‖ ≤ ε) :
    (dirichletLambda M B) ^ D - ε * (B : ℝ) ^ ((D : ℝ) / 2) ≤
      ((M : ℝ)⁻¹) ^ D * ∑ ξ : Fin D → ZMod M, ‖dftMD M D w ξ‖ := by
  have hB : Real.sqrt ((B : ℝ) ^ D) = (B : ℝ) ^ ((D : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (B : ℝ) D, ← Real.rpow_mul (Nat.cast_nonneg B)]
    ring_nf
  rw [← hB]
  exact dftMD_l1_ge_lambda_pow_sub hBM hε w hsupp happrox

end WinWallLean.DiscreteFourierMass
