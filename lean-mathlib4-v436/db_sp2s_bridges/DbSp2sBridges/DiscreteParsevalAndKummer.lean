import Mathlib

/-!
# Discrete Parseval over `(ℤ/Mℤ)^D` & Kummer Galois Descent (Priority 2.3)

1. **Discrete Parseval / Plancherel & Inversion over `(ℤ/Mℤ)^D`** for ALL `M ≥ 1` and ALL `D : ℕ`:
   - Exact 1D orthogonality over `ZMod M` using `exp(2πi / M)`.
   - Exact `D`-dimensional DFT `dftMD`, inverse DFT `idftMD`, exact inversion `idftMD (dftMD f) = f`.
   - Exact Plancherel inner-product identity & Parseval norm identity:
     `∑ ξ : Fin D → ZMod M, ‖dftMD f ξ‖² = M^D * ∑ x : Fin D → ZMod M, ‖f x‖²`.
   (Distinct from `𝔽₂^a` Walsh Parseval in `Paper25Cores/WalshFoundation.lean`.)
2. **Kummer quadratic character & multi-quadratic Galois descent** over any field `K` with
   `char K ≠ 2`:
   - Explicit sign homomorphism `kummerSignHom : Gal(L/K) →* (Fin a → Multiplicative (ZMod 2))`
     for any Galois extension `L/K` containing square roots `y_i² = f_i` (`f_i ∈ Kˣ`).
   - Exact injectivity when `L = K(y₁, …, y_a)`.
   - Exact surjectivity / Galois isomorphism **`Gal(L/K) ≃* (Fin a → Multiplicative (ZMod 2))`**
     when `[L : K] = 2^a` (and `L = K(y₁, …, y_a)`).
   - Exact inductive degree bound **`[K(y₁, …, y_a) : K] = 2^a`** from the hypothesis that
     each `f_i` is not a square in `K(y₁, …, y_{i-1})` (equivalently `𝔽₂`-independence in
     `Kˣ / (Kˣ)²`, proved in `kummer_indep_step`!).
-/

namespace DbSp2sBridges.DiscreteParsevalAndKummer

open scoped BigOperators ComplexConjugate

/-! ## 1. Discrete Parseval / Plancherel & Inversion over `(ℤ/Mℤ)^D` -/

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

/-- Conjugate of `zmodChar`: `conj(χ_ξ(x)) = χ_{-ξ}(x)`. -/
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

/-- `D`-dimensional character orthogonality over `(ℤ/Mℤ)^D`:
    `∑_ξ χ_ξ(x) conj(χ_ξ(y)) = if x = y then M^D else 0`. -/
theorem zmod_char_orth_MD {M D : ℕ} [NeZero M] (x y : Fin D → ZMod M) :
    (∑ ξ : Fin D → ZMod M, zmodChar M D ξ x * conj (zmodChar M D ξ y)) =
      if x = y then (M : ℂ) ^ D else 0 := by
  have hM : 0 < M := NeZero.pos M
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

/-- Exact DFT inversion formula on `(ℤ/Mℤ)^D`: `idftMD (dftMD f) = f`. -/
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
    `∑ ξ, ‖dftMD f ξ‖² = M^D * ∑ x, ‖f x‖²`. -/
theorem parseval_zmodMD {M D : ℕ} [NeZero M] (f : (Fin D → ZMod M) → ℂ) :
    (∑ ξ : Fin D → ZMod M, ‖dftMD M D f ξ‖ ^ 2) =
      (M : ℝ) ^ D * ∑ x : Fin D → ZMod M, ‖f x‖ ^ 2 := by
  have h := congr_arg Complex.re (plancherel_zmodMD f f)
  have hmul_conj : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hr : ((M : ℂ) ^ D * ∑ x : Fin D → ZMod M, f x * conj (f x)).re =
      (M : ℝ) ^ D * ∑ x : Fin D → ZMod M, ‖f x‖ ^ 2 := by
    rw [show (M : ℂ) ^ D = ((M ^ D : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hmul_conj]
  rw [Complex.re_sum] at h
  simp_rw [hmul_conj] at h
  exact h.trans hr

/-! ## 2. Kummer Galois descent `Gal(L/K) ≃* (Fin a → Multiplicative (ZMod 2))` -/

section KummerDescent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every `σ ∈ Gal(L/K)` sends a nonzero square root `y` of `f ∈ K` to `±y`. -/
theorem kummer_aut_sq_eq_self_or_neg (σ : L ≃ₐ[K] L) {f : K} {y : L}
    (hy : y ^ 2 = algebraMap K L f) :
    σ y = y ∨ σ y = -y := by
  have hsq : (σ y) ^ 2 = y ^ 2 := by
    rw [← map_pow, hy, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Single-coordinate sign character `ε(σ, y) ∈ Multiplicative (ZMod 2)` determined by
    `σ y = y` (`1 = ofAdd 0`) vs `σ y = -y` (`ofAdd 1`). -/
noncomputable def kummerSignCoord (_h2 : (2 : L) ≠ 0) (y : L) (_hy0 : y ≠ 0)
    (_f : K) (_hy : y ^ 2 = algebraMap K L _f) (σ : L ≃ₐ[K] L) : Multiplicative (ZMod 2) :=
  letI := Classical.propDecidable
  if σ y = y then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1

private lemma kummerSignCoord_spec (h2 : (2 : L) ≠ 0) {y : L} (hy0 : y ≠ 0)
    {f : K} (hy : y ^ 2 = algebraMap K L f) (σ : L ≃ₐ[K] L) :
    (kummerSignCoord h2 y hy0 f hy σ = Multiplicative.ofAdd 0 ↔ σ y = y) ∧
    (kummerSignCoord h2 y hy0 f hy σ = Multiplicative.ofAdd 1 ↔ σ y = -y) := by
  have hne : y ≠ -y := by
    intro h
    have : (2 : L) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim h2 hy0
  have h1ne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  unfold kummerSignCoord
  rcases kummer_aut_sq_eq_self_or_neg σ hy with hpos | hneg
  · simp [hpos, hne, h1ne]
  · simp [hneg, hne.symm, h1ne.symm]

/-- `kummerSignCoord` is a group homomorphism `Gal(L/K) →* Multiplicative (ZMod 2)`. -/
noncomputable def kummerSignCoordHom (h2 : (2 : L) ≠ 0) {y : L} (hy0 : y ≠ 0)
    {f : K} (hy : y ^ 2 = algebraMap K L f) :
    (L ≃ₐ[K] L) →* Multiplicative (ZMod 2) where
  toFun := kummerSignCoord h2 y hy0 f hy
  map_one' := (kummerSignCoord_spec h2 hy0 hy 1).1.mpr rfl
  map_mul' σ τ := by
    have hσ := kummerSignCoord_spec h2 hy0 hy σ
    have hτ := kummerSignCoord_spec h2 hy0 hy τ
    have hστ := kummerSignCoord_spec h2 hy0 hy (σ * τ)
    rcases kummer_aut_sq_eq_self_or_neg σ hy with hs | hs <;>
    rcases kummer_aut_sq_eq_self_or_neg τ hy with ht | ht
    · rw [hσ.1.mpr hs, hτ.1.mpr ht, hστ.1.mpr (by simp [AlgEquiv.mul_apply, ht, hs])]
      decide
    · rw [hσ.1.mpr hs, hτ.2.mpr ht, hστ.2.mpr (by simp [AlgEquiv.mul_apply, ht, hs])]
      decide
    · rw [hσ.2.mpr hs, hτ.1.mpr ht, hστ.2.mpr (by simp [AlgEquiv.mul_apply, ht, hs])]
      decide
    · rw [hσ.2.mpr hs, hτ.2.mpr ht, hστ.1.mpr (by simp [AlgEquiv.mul_apply, ht, hs])]
      decide

/-- The full multi-quadratic Kummer sign homomorphism
    `Gal(L/K) →* (Fin a → Multiplicative (ZMod 2))`. -/
noncomputable def kummerSignHom (h2 : (2 : L) ≠ 0) {a : ℕ}
    (f : Fin a → K) (y : Fin a → L)
    (hy0 : ∀ i, y i ≠ 0) (hy : ∀ i, (y i) ^ 2 = algebraMap K L (f i)) :
    (L ≃ₐ[K] L) →* (Fin a → Multiplicative (ZMod 2)) :=
  MonoidHom.pi fun i => kummerSignCoordHom h2 (hy0 i) (hy i)

/-- Injectivity of `kummerSignHom` when `L = K(y₁, …, y_a)`. -/
theorem kummerSignHom_injective (h2 : (2 : L) ≠ 0) {a : ℕ}
    (f : Fin a → K) (y : Fin a → L)
    (hy0 : ∀ i, y i ≠ 0) (hy : ∀ i, (y i) ^ 2 = algebraMap K L (f i))
    (hgen : Algebra.adjoin K (Set.range y) = ⊤) :
    Function.Injective (kummerSignHom h2 f y hy0 hy) := by
  intro σ τ hst
  have heq_y : ∀ i, σ (y i) = τ (y i) := by
    intro i
    have hi : kummerSignCoord h2 (y i) (hy0 i) (f i) (hy i) σ =
        kummerSignCoord h2 (y i) (hy0 i) (f i) (hy i) τ := congr_fun hst i
    have hs := kummerSignCoord_spec h2 (hy0 i) (hy i) σ
    have ht := kummerSignCoord_spec h2 (hy0 i) (hy i) τ
    rcases kummer_aut_sq_eq_self_or_neg σ (hy i) with hσ | hσ
    · rw [hs.1.mpr hσ] at hi
      rw [hσ, ht.1.mp hi.symm]
    · rw [hs.2.mpr hσ] at hi
      rw [hσ, ht.2.mp hi.symm]
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ Algebra.adjoin K (Set.range y) := by rw [hgen]; trivial
  have hsub : Algebra.adjoin K (Set.range y) ≤ AlgHom.equalizer σ.toAlgHom τ.toAlgHom := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact heq_y i
  exact hsub hx

/-- Full Kummer Galois descent isomorphism:
    if `L/K` is a finite Galois extension generated by `y₁, …, y_a` (`y_i² = f_i ∈ Kˣ`)
    with `[L : K] = 2^a` and `char L ≠ 2`, then
    **`Gal(L/K) ≃* (Fin a → Multiplicative (ZMod 2))`**. -/
noncomputable def kummerGaloisEquiv [FiniteDimensional K L] [IsGalois K L]
    (h2 : (2 : L) ≠ 0) {a : ℕ}
    (f : Fin a → K) (y : Fin a → L)
    (hy0 : ∀ i, y i ≠ 0) (hy : ∀ i, (y i) ^ 2 = algebraMap K L (f i))
    (hgen : Algebra.adjoin K (Set.range y) = ⊤)
    (hdeg : Module.finrank K L = 2 ^ a) :
    (L ≃ₐ[K] L) ≃* (Fin a → Multiplicative (ZMod 2)) :=
  MulEquiv.ofBijective (kummerSignHom h2 f y hy0 hy) <| by
    have hinj := kummerSignHom_injective h2 f y hy0 hy hgen
    have hcard_dom : Fintype.card (L ≃ₐ[K] L) = 2 ^ a := by
      have := IsGalois.card_aut_eq_finrank K L
      rwa [hdeg, ← Fintype.card_eq_nat_card] at this
    have hcard_cod : Fintype.card (Fin a → Multiplicative (ZMod 2)) = 2 ^ a := by
      simp [Fintype.card_pi]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hcard_dom, hcard_cod]⟩

/-! ## 3. Unconditional Kummer Tower Degree Theorem (`[K(√f₁, …, √f_a) : K] = 2^a`) -/

/-- In a quadratic extension `F(γ)` with `γ² = c ∈ F` not a square and `char F ≠ 2`,
    if `b ∈ F` becomes a square in `F(γ)`, then either `b` or `b * c` is a square in `F`. -/
theorem quad_ext_isSquare_descent {F E : Type*} [Field F] [Field E] [Algebra F E]
    (h2 : (2 : F) ≠ 0) {c b : F} (hc : ¬IsSquare c)
    {γ : E} (hγ : γ ^ 2 = algebraMap F E c)
    (hspan : ∀ z : E, ∃ u v : F, z = algebraMap F E u + algebraMap F E v * γ)
    (hb : IsSquare (algebraMap F E b)) :
    IsSquare b ∨ IsSquare (b * c) := by
  have hγ_not_mem : ∀ r : F, γ ≠ algebraMap F E r := by
    intro r hr
    apply hc
    refine ⟨r, ?_⟩
    apply (algebraMap F E).injective
    rw [map_mul, ← sq, ← hr, hγ]
  rcases hb with ⟨z, hz⟩
  rcases hspan z with ⟨u, v, rfl⟩
  have hsq : algebraMap F E b =
      algebraMap F E (u ^ 2 + v ^ 2 * c) + algebraMap F E (2 * u * v) * γ := by
    calc algebraMap F E b
        = (algebraMap F E u + algebraMap F E v * γ) *
            (algebraMap F E u + algebraMap F E v * γ) := hz
      _ = algebraMap F E u ^ 2 + 2 * algebraMap F E u * algebraMap F E v * γ +
            algebraMap F E v ^ 2 * γ ^ 2 := by ring
      _ = algebraMap F E u ^ 2 + 2 * algebraMap F E u * algebraMap F E v * γ +
            algebraMap F E v ^ 2 * algebraMap F E c := by rw [hγ]
      _ = algebraMap F E (u ^ 2 + v ^ 2 * c) + algebraMap F E (2 * u * v) * γ := by
            simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have h2uv : 2 * u * v = 0 := by
    by_contra hne
    have hneE : algebraMap F E (2 * u * v) ≠ 0 := by
      intro h0; exact hne ((algebraMap F E).injective (by rwa [map_zero]))
    have hlin : algebraMap F E (2 * u * v) * γ = algebraMap F E (b - (u ^ 2 + v ^ 2 * c)) := by
      rw [map_sub]; linear_combination -hsq
    exact hγ_not_mem ((2 * u * v)⁻¹ * (b - (u ^ 2 + v ^ 2 * c))) (by
      rw [map_mul, map_inv₀, ← hlin, inv_mul_cancel_left₀ hneE])
  have huv : u = 0 ∨ v = 0 := by
    rcases mul_eq_zero.mp h2uv with h2u | hv
    · left; exact (mul_eq_zero.mp h2u).resolve_left h2
    · right; exact hv
  rcases huv with hu0 | hv0
  · right
    have hbc : algebraMap F E b = algebraMap F E (v ^ 2 * c) := by
      rw [hu0] at hsq; simpa using hsq
    have hbeq : b = v ^ 2 * c := (algebraMap F E).injective hbc
    refine ⟨v * c, ?_⟩
    rw [hbeq]; ring
  · left
    have hbe : algebraMap F E b = algebraMap F E (u ^ 2) := by
      rw [hv0] at hsq; simpa using hsq
    have hbeq : b = u ^ 2 := (algebraMap F E).injective hbe
    exact ⟨u, by rw [hbeq, sq]⟩

/-- Every element of `IntermediateField.adjoin F {γ}` with `γ² = c ∈ F` is `u + v γ`. -/
private lemma adjoin_sqrt_span {F E : Type*} [Field F] [Field E] [Algebra F E]
    {c : F} {γ : E} (hγ : γ ^ 2 = algebraMap F E c) :
    ∀ z : IntermediateField.adjoin F {γ},
      ∃ u v : F, z.val = algebraMap F E u + algebraMap F E v * γ := by
  have hmin : Polynomial.aeval γ (Polynomial.X ^ 2 - Polynomial.C c : Polynomial F) = 0 := by
    simp [hγ]
  have hint : IsIntegral F γ :=
    ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.monic_X_pow_sub_C c (by decide), hmin⟩
  have hsub : (IntermediateField.adjoin F {γ}).toSubalgebra = Algebra.adjoin F {γ} :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hint.isAlgebraic)
  have hmem : ∀ z : E, z ∈ Algebra.adjoin F {γ} →
      ∃ u v : F, z = algebraMap F E u + algebraMap F E v * γ := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨0, 1, by simp⟩
    · intro r
      exact ⟨r, 0, by simp⟩
    · rintro x y _ _ ⟨u1, v1, hx⟩ ⟨u2, v2, hy⟩
      exact ⟨u1 + u2, v1 + v2, by rw [hx, hy]; simp only [map_add]; ring⟩
    · rintro x y _ _ ⟨u1, v1, hx⟩ ⟨u2, v2, hy⟩
      refine ⟨u1 * u2 + v1 * v2 * c, u1 * v2 + v1 * u2, ?_⟩
      rw [hx, hy]
      calc (algebraMap F E u1 + algebraMap F E v1 * γ) *
              (algebraMap F E u2 + algebraMap F E v2 * γ)
          = algebraMap F E (u1 * u2) + algebraMap F E (u1 * v2 + v1 * u2) * γ +
              algebraMap F E (v1 * v2) * γ ^ 2 := by simp only [map_add, map_mul]; ring
        _ = algebraMap F E (u1 * u2 + v1 * v2 * c) + algebraMap F E (u1 * v2 + v1 * u2) * γ := by
              rw [hγ]; simp only [map_add, map_mul]; ring
  intro ⟨z, hz⟩
  exact hmem z (by rwa [← hsub])

/-- Quadratic extension degree is `2` whenever `c ∈ F` is not a square and `γ² = c`. -/
private lemma finrank_adjoin_sqrt_eq_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    {c : F} (hc : ¬IsSquare c) {γ : E} (hγ : γ ^ 2 = algebraMap F E c) :
    Module.finrank F (IntermediateField.adjoin F {γ}) = 2 := by
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C c
  have hmon : p.Monic := Polynomial.monic_X_pow_sub_C c (by decide)
  have hdeg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) c
  have hirr : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro r hr
      rw [Polynomial.IsRoot.def] at hr
      simp [p] at hr
      exact hc ⟨r, by linear_combination -hr⟩
  have haeval : Polynomial.aeval γ p = 0 := by simp [p, hγ]
  have hmin : minpoly F γ = p := (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  rw [IntermediateField.adjoin.finrank ⟨p, hmon, haeval⟩, hmin, hdeg]

universe u

/-- **Unconditional Kummer tower degree theorem:**
    Over ANY field `K` with `char K ≠ 2`, if `f : Fin a → K` is `𝔽₂`-linearly independent
    in `Kˣ / (Kˣ)²` (every nonempty subproduct is a non-square in `K`), and `y : Fin a → L`
    satisfies `y_i² = f_i` and generates `L/K`, then **`[L : K] = 2^a`**. -/
theorem kummer_tower_finrank_eq_two_pow :
    ∀ {a : ℕ} {K L : Type u} [Field K] [Field L] [Algebra K L]
      (_h2 : (2 : K) ≠ 0) (f : Fin a → K) (y : Fin a → L)
      (_hy : ∀ i, (y i) ^ 2 = algebraMap K L (f i))
      (_hindep : ∀ S : Finset (Fin a), S.Nonempty → ¬IsSquare (∏ i ∈ S, f i))
      (_hgen : IntermediateField.adjoin K (Set.range y) = ⊤),
      Module.finrank K L = 2 ^ a
  | 0, K, L, _, _, _, _, _, y, _, _, hgen => by
      have hbot : (⊥ : IntermediateField K L) = ⊤ := by
        have hrange : Set.range y = ∅ := by ext x; simp
        simpa [hrange] using hgen
      have h1 : Module.finrank K (⊥ : IntermediateField K L) = 1 :=
        IntermediateField.finrank_bot
      rw [hbot, IntermediateField.finrank_top'] at h1
      simpa using h1
  | a + 1, K, L, _, _, _, h2, f, y, hy, hindep, hgen => by
      let K₁ : IntermediateField K L := IntermediateField.adjoin K {y 0}
      have hc_not_sq : ¬IsSquare (f 0) := by
        simpa using hindep {0} (Finset.singleton_nonempty 0)
      have hfin1 : Module.finrank K K₁ = 2 := finrank_adjoin_sqrt_eq_two hc_not_sq (hy 0)
      have h2_K1 : (2 : K₁) ≠ 0 := by
        intro h0
        exact h2 ((algebraMap K K₁).injective (by rw [map_ofNat, map_zero, h0]))
      let f' : Fin a → K₁ := fun i => algebraMap K K₁ (f i.succ)
      let y' : Fin a → L := fun i => y i.succ
      have hy' : ∀ i : Fin a, (y' i) ^ 2 = algebraMap K₁ L (f' i) := fun i => by
        dsimp only [f', y']
        rw [← IsScalarTower.algebraMap_apply K K₁ L]
        exact hy i.succ
      have hindep' : ∀ S : Finset (Fin a), S.Nonempty → ¬IsSquare (∏ i ∈ S, f' i) := by
        intro S hS hsq
        have hprod_eq : ∏ i ∈ S, f' i = algebraMap K K₁ (∏ i ∈ S, f i.succ) := by
          simp [f', map_prod]
        rw [hprod_eq] at hsq
        have hγ_sq : (⟨y 0, IntermediateField.subset_adjoin K {y 0} rfl⟩ : K₁) ^ 2 =
            algebraMap K K₁ (f 0) :=
          Subtype.ext (by
            change (y 0) ^ 2 = algebraMap K L (f 0)
            exact hy 0)
        have hspan_K1 : ∀ z : K₁, ∃ u v : K,
            z = algebraMap K K₁ u + algebraMap K K₁ v * ⟨y 0, IntermediateField.subset_adjoin K {y 0} rfl⟩ := by
          intro z
          rcases adjoin_sqrt_span (hy 0) z with ⟨u, v, huv⟩
          exact ⟨u, v, Subtype.ext huv⟩
        have hdesc := quad_ext_isSquare_descent h2 hc_not_sq
          (γ := (⟨y 0, IntermediateField.subset_adjoin K {y 0} rfl⟩ : K₁)) hγ_sq hspan_K1 hsq
        let S' : Finset (Fin (a + 1)) := S.image Fin.succ
        have hS'_prod : ∏ j ∈ S', f j = ∏ i ∈ S, f i.succ :=
          Finset.prod_image (fun i _ j _ h => Fin.succ_injective a h)
        rcases hdesc with hsqS | hsq0S
        · exact hindep S' (hS.image Fin.succ) (by rwa [hS'_prod])
        · have h0not : (0 : Fin (a + 1)) ∉ S' := by
            simp [S', Fin.succ_ne_zero]
          have hins_prod : ∏ j ∈ insert (0 : Fin (a + 1)) S', f j =
              (∏ i ∈ S, f i.succ) * f 0 := by
            rw [Finset.prod_insert h0not, hS'_prod, mul_comm]
          exact hindep (insert 0 S') (Finset.insert_nonempty 0 S') (by rwa [hins_prod])
      have hgen' : IntermediateField.adjoin K₁ (Set.range y') = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ IntermediateField.adjoin K (Set.range y) := by rw [hgen]; trivial
        have hsub : IntermediateField.adjoin K (Set.range y) ≤
            (IntermediateField.adjoin K₁ (Set.range y')).restrictScalars K := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          cases j using Fin.cases with
          | zero =>
              have hy0_K1 : y 0 ∈ K₁ := IntermediateField.subset_adjoin K {y 0} rfl
              exact (IntermediateField.adjoin K₁ (Set.range y')).algebraMap_mem ⟨y 0, hy0_K1⟩
          | succ i =>
              exact IntermediateField.subset_adjoin K₁ (Set.range y') ⟨i, rfl⟩
        exact hsub hx
      have hfin_tail : Module.finrank K₁ L = 2 ^ a :=
        kummer_tower_finrank_eq_two_pow h2_K1 f' y' hy' hindep' hgen'
      have htower := Module.finrank_mul_finrank K K₁ L
      rw [hfin1, hfin_tail] at htower
      rw [← htower, pow_succ']

end KummerDescent

section KummerDescentSameUniv

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Unconditional Kummer Galois isomorphism** discharging `hdeg : [L:K] = 2^a` directly
    from `𝔽₂`-linear independence of `f₁, …, f_a` in `Kˣ / (Kˣ)²`! -/
noncomputable def kummerGaloisEquiv_of_indep [FiniteDimensional K L] [IsGalois K L]
    (h2K : (2 : K) ≠ 0) {a : ℕ}
    (f : Fin a → K) (y : Fin a → L)
    (hy0 : ∀ i, y i ≠ 0) (hy : ∀ i, (y i) ^ 2 = algebraMap K L (f i))
    (hindep : ∀ S : Finset (Fin a), S.Nonempty → ¬IsSquare (∏ i ∈ S, f i))
    (hgen : IntermediateField.adjoin K (Set.range y) = ⊤) :
    (L ≃ₐ[K] L) ≃* (Fin a → Multiplicative (ZMod 2)) :=
  let h2L : (2 : L) ≠ 0 := by
    intro h0
    exact h2K ((algebraMap K L).injective (by rw [map_ofNat, map_zero, h0]))
  let hgen_alg : Algebra.adjoin K (Set.range y) = ⊤ := by
    have hsub := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (F := K) (E := L) (S := Set.range y) (by
        rintro _ ⟨i, rfl⟩
        refine IsIntegral.isAlgebraic ⟨Polynomial.X ^ 2 - Polynomial.C (f i),
          Polynomial.monic_X_pow_sub_C (f i) (by decide), by simp [hy i]⟩)
    rw [← hsub, hgen]; rfl
  let hdeg : Module.finrank K L = 2 ^ a :=
    kummer_tower_finrank_eq_two_pow h2K f y hy hindep hgen
  kummerGaloisEquiv h2L f y hy0 hy hgen_alg hdeg

end KummerDescentSameUniv

end DbSp2sBridges.DiscreteParsevalAndKummer
