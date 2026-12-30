import ContinuousPhaseDupLean4.ThetaDefs

/-!
# Radix duplication identities for the Siegel theta series

Split the lattice sum `Fin s → ℤ` into residue classes modulo `2 ^ k`,
and record the resulting scaling, normalization and complex-shift forms.
-/

noncomputable section

namespace ContinuousPhaseDupLean4

open Matrix
open scoped BigOperators

/-! ## Radix decomposition -/

private lemma radix_rem_nonneg (k : ℕ) (n : ℤ) : 0 ≤ n % (2 : ℤ) ^ k :=
  Int.emod_nonneg n (pow_ne_zero k (by norm_num))

private lemma radix_rem_lt (k : ℕ) (n : ℤ) : n % (2 : ℤ) ^ k < (2 : ℤ) ^ k :=
  Int.emod_lt_of_pos n (pow_pos (by norm_num) k)

private lemma nat_two_pow_cast_int (k : ℕ) : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by
  rw [Nat.cast_pow]
  norm_num

private lemma radix_fin_lt (k : ℕ) (j : Fin (2 ^ k)) : (j : ℤ) < (2 : ℤ) ^ k := by
  rw [← nat_two_pow_cast_int k]
  exact_mod_cast j.isLt

private lemma radix_div_mod (k : ℕ) (m : ℤ) (j : Fin (2 ^ k)) :
    (((2 : ℤ) ^ k * m + (j : ℤ)) / (2 : ℤ) ^ k = m) ∧
      (((2 : ℤ) ^ k * m + (j : ℤ)) % (2 : ℤ) ^ k = (j : ℤ)) := by
  have hq : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
  exact (Int.ediv_emod_unique (a := (2 : ℤ) ^ k * m + (j : ℤ))
    (b := (2 : ℤ) ^ k) (r := (j : ℤ)) (q := m) hq).mpr
    ⟨by ring, by exact_mod_cast Nat.zero_le j.val, radix_fin_lt k j⟩

/-- Splitting an integer vector into quotient coordinates and remainder coordinates
modulo `2 ^ k`. -/
def radixEquiv (s k : ℕ) :
    (Fin s → ℤ) ≃ (Fin s → ℤ) × (Fin s → Fin (2 ^ k)) :=
  { toFun := fun n =>
      (fun i => n i / (2 : ℤ) ^ k,
       fun i => ⟨(n i % (2 : ℤ) ^ k).toNat, by
          rw [Int.toNat_lt' (pow_pos (by norm_num) k), nat_two_pow_cast_int k]
          exact radix_rem_lt k (n i)⟩)
    invFun := fun p i => (2 : ℤ) ^ k * p.1 i + (p.2 i : ℤ)
    left_inv := by
      intro n
      funext i
      change (2 : ℤ) ^ k * (n i / (2 : ℤ) ^ k) +
          ((n i % (2 : ℤ) ^ k).toNat : ℤ) = n i
      rw [Int.toNat_of_nonneg (radix_rem_nonneg k (n i))]
      exact Int.mul_ediv_add_emod (n i) ((2 : ℤ) ^ k)
    right_inv := by
      rintro ⟨m, r⟩
      apply Prod.ext
      · funext i
        exact (radix_div_mod k (m i) (r i)).1
      · funext i
        apply Fin.ext
        show (((2 : ℤ) ^ k * m i + (r i : ℤ)) % (2 : ℤ) ^ k).toNat = (r i).val
        rw [(radix_div_mod k (m i) (r i)).2]
        simp }

lemma radixEquiv_symm_apply {s k : ℕ}
    (p : (Fin s → ℤ) × (Fin s → Fin (2 ^ k))) (i : Fin s) :
    (radixEquiv s k).symm p i = (2 : ℤ) ^ k * p.1 i + (p.2 i : ℤ) := rfl

lemma radix_decomp {s k : ℕ} (n : Fin s → ℤ) (i : Fin s) :
    n i = (2 : ℤ) ^ k * ((radixEquiv s k n).1 i) + (((radixEquiv s k n).2 i : ℤ)) := by
  have hmod : (((radixEquiv s k n).2 i : ℤ)) = n i % (2 : ℤ) ^ k := by
    change (((n i % (2 : ℤ) ^ k).toNat : ℤ)) = n i % (2 : ℤ) ^ k
    exact Int.toNat_of_nonneg (radix_rem_nonneg k (n i))
  rw [hmod]
  exact (Int.mul_ediv_add_emod (n i) ((2 : ℤ) ^ k)).symm

/-! ## Helper algebra for complex bilinear and quadratic forms -/

private lemma dotC_add_left {s : ℕ} (u₁ u₂ v : Fin s → ℂ) :
    dotC (u₁ + u₂) v = dotC u₁ v + dotC u₂ v := by
  simp [dotC, add_mul, Finset.sum_add_distrib]

private lemma dotC_add_right {s : ℕ} (u v₁ v₂ : Fin s → ℂ) :
    dotC u (v₁ + v₂) = dotC u v₁ + dotC u v₂ := by
  simp [dotC, mul_add, Finset.sum_add_distrib]

private lemma dotC_smul_left {s : ℕ} (a : ℂ) (u v : Fin s → ℂ) :
    dotC (a • u) v = a * dotC u v := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dotC_smul_right {s : ℕ} (a : ℂ) (u v : Fin s → ℂ) :
    dotC u (a • v) = a * dotC u v := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma bilinearC_eq_dotC_mulVec {s : ℕ}
    (Ω : Matrix (Fin s) (Fin s) ℂ) (u v : Fin s → ℂ) :
    bilinearC Ω u v = dotC u (Ω *ᵥ v) := by
  unfold bilinearC dotC
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma quadFormC_two_pow_scale {s : ℕ} (k : ℕ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (v : Fin s → ℂ) :
    quadFormC ((2 : ℂ) ^ (2 * k) • Ω) (fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * v i) =
      quadFormC Ω v := by
  have hq : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ k) ^ 2 := by
    rw [show 2 * k = k + k by omega, pow_add]
    ring
  have hvec : (fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * v i) = ((2 : ℂ) ^ k)⁻¹ • v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul]
  rw [hpow, hvec, quadFormC_smul_matrix, quadFormC_smul_vector]
  calc ((2 : ℂ) ^ k) ^ 2 * (((2 : ℂ) ^ k)⁻¹ ^ 2 * quadFormC Ω v)
      = (((2 : ℂ) ^ k) * ((2 : ℂ) ^ k)⁻¹) ^ 2 * quadFormC Ω v := by ring
    _ = quadFormC Ω v := by rw [mul_inv_cancel₀ hq, one_pow, one_mul]

private lemma mulVec_two_pow_scale {s : ℕ} (k : ℕ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (v : Fin s → ℂ) :
    ((2 : ℂ) ^ (2 * k) • Ω) *ᵥ (fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * v i) =
      fun i => (2 : ℂ) ^ k * (Ω *ᵥ v) i := by
  have hq : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ k) ^ 2 := by
    rw [show 2 * k = k + k by omega, pow_add]
    ring
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h1 : ((1 : ℂ) / (2 : ℂ) ^ k) * v j = ((2 : ℂ) ^ k)⁻¹ * v j := by
    rw [div_eq_mul_inv, one_mul]
  rw [hpow, h1]
  have hqq : ((2 : ℂ) ^ k) ^ 2 * ((2 : ℂ) ^ k)⁻¹ = (2 : ℂ) ^ k := by
    rw [pow_two]
    calc (2 : ℂ) ^ k * (2 : ℂ) ^ k * ((2 : ℂ) ^ k)⁻¹
        = (2 : ℂ) ^ k * ((2 : ℂ) ^ k * ((2 : ℂ) ^ k)⁻¹) := by ring
      _ = (2 : ℂ) ^ k * 1 := by rw [mul_inv_cancel₀ hq]
      _ = (2 : ℂ) ^ k := by ring
  calc ((2 : ℂ) ^ k) ^ 2 * Ω i j * (((2 : ℂ) ^ k)⁻¹ * v j)
      = (((2 : ℂ) ^ k) ^ 2 * ((2 : ℂ) ^ k)⁻¹) * (Ω i j * v j) := by ring
    _ = (2 : ℂ) ^ k * (Ω i j * v j) := by rw [hqq]

/-! ## Pointwise radix identities -/

private lemma thetaTermC_radix_step {s : ℕ} (k : ℕ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (b : Fin s → ℝ)
    (m : Fin s → ℤ) (r : Fin s → Fin (2 ^ k)) :
    thetaTermC 0 (fun i => (b i : ℂ)) Ω ((radixEquiv s k).symm (m, r)) =
      thetaTermC (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
        (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ))
        ((2 : ℂ) ^ (2 * k) • Ω) m := by
  let u : Fin s → ℂ := fun i => ((((radixEquiv s k).symm (m, r) i : ℤ) : ℝ) : ℂ)
  let v : Fin s → ℂ := fun i => ((((m i : ℝ) + (r i : ℝ) / (2 : ℝ) ^ k : ℝ)) : ℂ)
  have hqC : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv_scale : v = fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * u i := by
    funext i
    simp only [v, u]
    rw [radixEquiv_symm_apply (s := s) (k := k) (m, r) i]
    push_cast
    rw [div_eq_mul_inv]
    field_simp [hqC]
  have hQ' : quadFormC ((2 : ℂ) ^ (2 * k) • Ω) v = quadFormC Ω u := by
    rw [hv_scale]
    exact quadFormC_two_pow_scale k Ω u
  have hbq : (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) =
      fun i => (2 : ℂ) ^ k * (b i : ℂ) := by
    funext i
    push_cast
    ring
  have hD : dotC v (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) =
      dotC u (fun i => (b i : ℂ)) := by
    rw [hbq]
    unfold dotC
    apply Finset.sum_congr rfl
    intro i _
    have hvi : v i = ((1 : ℂ) / (2 : ℂ) ^ k) * u i := congrFun hv_scale i
    rw [hvi]
    calc ((1 : ℂ) / (2 : ℂ) ^ k * u i) * ((2 : ℂ) ^ k * (b i : ℂ))
        = (((1 : ℂ) / (2 : ℂ) ^ k) * (2 : ℂ) ^ k) * (u i * (b i : ℂ)) := by ring
      _ = u i * (b i : ℂ) := by
          rw [div_eq_mul_inv, one_mul, inv_mul_cancel₀ hqC, one_mul]
  unfold thetaTermC
  simp only [Pi.zero_apply, add_zero]
  have hExp :
      Real.pi * Complex.I * quadFormC Ω u +
          2 * Real.pi * Complex.I * dotC u (fun i => (b i : ℂ)) =
        Real.pi * Complex.I * quadFormC ((2 : ℂ) ^ (2 * k) • Ω) v +
          2 * Real.pi * Complex.I *
            dotC v (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) := by
    rw [hQ', hD]
  exact congrArg Complex.exp hExp

private lemma thetaTermC_complex_shift_step {s : ℕ} (k : ℕ)
    {Ω : Matrix (Fin s) (Fin s) ℂ} (hΩ : Ωᵀ = Ω)
    (b : Fin s → ℝ) (m : Fin s → ℤ) (r : Fin s → Fin (2 ^ k)) :
    thetaTermC (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
        (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) ((2 : ℂ) ^ (2 * k) • Ω) m =
      Complex.exp (Real.pi * Complex.I * quadFormC Ω (fun i => ((r i : ℝ) : ℂ)) +
          2 * Real.pi * Complex.I * dotC (fun i => ((r i : ℝ) : ℂ)) (fun i => (b i : ℂ))) *
        thetaTermC 0
          (fun i => (2 : ℂ) ^ k * ((Ω *ᵥ (fun j => ((r j : ℝ) : ℂ))) i + (b i : ℂ)))
          ((2 : ℂ) ^ (2 * k) • Ω) m := by
  have hqC : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hΩr : ((2 : ℂ) ^ (2 * k) • Ω)ᵀ = (2 : ℂ) ^ (2 * k) • Ω := by
    rw [Matrix.transpose_smul, hΩ]
  let mC : Fin s → ℂ := fun i => (((m i : ℝ) : ℂ))
  let aC : Fin s → ℂ := fun i => (((r i : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ)
  let vC : Fin s → ℂ := fun i => ((((m i : ℝ) + (r i : ℝ) / (2 : ℝ) ^ k : ℝ)) : ℂ)
  let rC : Fin s → ℂ := fun i => ((r i : ℝ) : ℂ)
  let bC : Fin s → ℂ := fun i => (b i : ℂ)
  have hv : vC = mC + aC := by
    funext i
    simp only [vC, mC, aC, Pi.add_apply]
    push_cast
    ring
  have ha' : aC = fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * rC i := by
    funext i
    simp only [aC, rC]
    push_cast
    rw [div_eq_mul_inv]
    ring
  have hbq : (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) = (2 : ℂ) ^ k • bC := by
    funext i
    simp only [bC, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hQ1 : quadFormC ((2 : ℂ) ^ (2 * k) • Ω) vC =
      quadFormC ((2 : ℂ) ^ (2 * k) • Ω) mC +
        2 * ((2 : ℂ) ^ k * dotC mC (Ω *ᵥ rC)) +
        quadFormC Ω rC := by
    rw [hv, quadFormC_add hΩr mC aC]
    have hbil : bilinearC ((2 : ℂ) ^ (2 * k) • Ω) mC aC =
        (2 : ℂ) ^ k * dotC mC (Ω *ᵥ rC) := by
      rw [bilinearC_eq_dotC_mulVec, ha', mulVec_two_pow_scale]
      have hsm : (fun i => (2 : ℂ) ^ k * (Ω *ᵥ rC) i) = (2 : ℂ) ^ k • (Ω *ᵥ rC) := rfl
      rw [hsm, dotC_smul_right]
    have hQa : quadFormC ((2 : ℂ) ^ (2 * k) • Ω) aC = quadFormC Ω rC := by
      rw [ha']
      exact quadFormC_two_pow_scale k Ω rC
    rw [hbil, hQa]
  have hD1 : dotC vC (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) =
      (2 : ℂ) ^ k * dotC mC bC + dotC rC bC := by
    rw [hv, hbq, dotC_add_left, dotC_smul_right, dotC_smul_right]
    congr 1
    have hdot : dotC aC bC = ((2 : ℂ) ^ k)⁻¹ * dotC rC bC := by
      rw [ha']
      have hsm : (fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * rC i) =
          ((1 : ℂ) / (2 : ℂ) ^ k) • rC := rfl
      rw [hsm, dotC_smul_left, div_eq_mul_inv]
      ring
    rw [hdot, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
  have hDb : dotC mC (fun i => (2 : ℂ) ^ k * ((Ω *ᵥ rC) i + bC i)) =
      (2 : ℂ) ^ k * (dotC mC (Ω *ᵥ rC) + dotC mC bC) := by
    have hsm : (fun i => (2 : ℂ) ^ k * ((Ω *ᵥ rC) i + bC i)) =
        (2 : ℂ) ^ k • ((Ω *ᵥ rC) + bC) := rfl
    rw [hsm, dotC_smul_right, dotC_add_right]
  have hExp :
      Real.pi * Complex.I * quadFormC ((2 : ℂ) ^ (2 * k) • Ω) vC +
          2 * Real.pi * Complex.I *
            dotC vC (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ)) =
        (Real.pi * Complex.I * quadFormC Ω rC +
            2 * Real.pi * Complex.I * dotC rC bC) +
          (Real.pi * Complex.I * quadFormC ((2 : ℂ) ^ (2 * k) • Ω) mC +
            2 * Real.pi * Complex.I *
              dotC mC (fun i => (2 : ℂ) ^ k * ((Ω *ᵥ rC) i + bC i))) := by
    rw [hQ1, hD1, hDb]
    ring
  have hmain :
      Complex.exp (Real.pi * Complex.I * quadFormC ((2 : ℂ) ^ (2 * k) • Ω) vC +
          2 * Real.pi * Complex.I *
            dotC vC (fun i => (((2 : ℝ) ^ k * b i : ℝ) : ℂ))) =
        Complex.exp (Real.pi * Complex.I * quadFormC Ω rC +
            2 * Real.pi * Complex.I * dotC rC bC) *
          Complex.exp (Real.pi * Complex.I * quadFormC ((2 : ℂ) ^ (2 * k) • Ω) mC +
            2 * Real.pi * Complex.I *
              dotC mC (fun i => (2 : ℂ) ^ k * ((Ω *ᵥ rC) i + bC i))) := by
    rw [← Complex.exp_add, hExp]
  unfold thetaTermC
  simp only [Pi.zero_apply, add_zero]
  exact hmain

/-! ## (2) Standard radix splitting -/

theorem theta_radix_split_standard {s k : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y μ) (hμ : 0 < μ) (b : Fin s → ℝ) :
    siegelTheta 0 b (siegelOmega X Y) =
      ∑ r : Fin s → Fin (2 ^ k),
        siegelTheta (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) := by
  classical
  have _hXs : Xᵀ = X := hX
  let F : (Fin s → ℤ) → ℂ := fun n =>
    thetaTermC 0 (fun i => (b i : ℂ)) (siegelOmega X Y) n
  have hsumF : Summable F :=
    summable_siegelTheta (X := X) hY hμ (0 : Fin s → ℝ) b
  have hsumP : Summable (fun p : (Fin s → ℤ) × (Fin s → Fin (2 ^ k)) =>
      F ((radixEquiv s k).symm p)) :=
    hsumF.comp_injective (radixEquiv s k).symm.injective
  have h1 : siegelTheta 0 b (siegelOmega X Y) =
      ∑' p : (Fin s → ℤ) × (Fin s → Fin (2 ^ k)),
        F ((radixEquiv s k).symm p) := by
    change (∑' n : Fin s → ℤ, F n) = _
    exact (Equiv.tsum_eq (radixEquiv s k).symm F).symm
  have h2 : (∑' p : (Fin s → ℤ) × (Fin s → Fin (2 ^ k)),
        F ((radixEquiv s k).symm p)) =
      ∑' m : Fin s → ℤ, ∑' r : Fin s → Fin (2 ^ k),
        F ((radixEquiv s k).symm (m, r)) :=
    Summable.tsum_prod hsumP
  have h3 : (∑' m : Fin s → ℤ, ∑' r : Fin s → Fin (2 ^ k),
        F ((radixEquiv s k).symm (m, r))) =
      ∑' m : Fin s → ℤ, ∑ r : Fin s → Fin (2 ^ k),
        F ((radixEquiv s k).symm (m, r)) := by
    apply tsum_congr
    intro m
    exact tsum_fintype (fun r : Fin s → Fin (2 ^ k) =>
      F ((radixEquiv s k).symm (m, r)))
  have hrow : ∀ r : Fin s → Fin (2 ^ k),
      Summable (fun m : Fin s → ℤ => F ((radixEquiv s k).symm (m, r))) := by
    intro r
    refine hsumF.comp_injective ?_
    intro m1 m2 hm
    have h' : (radixEquiv s k).symm (m1, r) = (radixEquiv s k).symm (m2, r) := hm
    have hp : (m1, r) = (m2, r) := (radixEquiv s k).symm.injective h'
    exact congrArg Prod.fst hp
  have h4 : (∑' m : Fin s → ℤ, ∑ r : Fin s → Fin (2 ^ k),
        F ((radixEquiv s k).symm (m, r))) =
      ∑ r : Fin s → Fin (2 ^ k), ∑' m : Fin s → ℤ,
        F ((radixEquiv s k).symm (m, r)) := by
    have hfin := Summable.tsum_finsetSum
      (f := fun (r : Fin s → Fin (2 ^ k)) (m : Fin s → ℤ) =>
        F ((radixEquiv s k).symm (m, r)))
      (s := Finset.univ) (fun r _ => hrow r)
    simpa using hfin
  have hterm : ∀ r : Fin s → Fin (2 ^ k),
      (∑' m : Fin s → ℤ, F ((radixEquiv s k).symm (m, r))) =
        siegelTheta (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) := by
    intro r
    unfold siegelTheta siegelThetaComplexB
    apply tsum_congr
    intro m
    exact thetaTermC_radix_step k (siegelOmega X Y) b m r
  calc
    siegelTheta 0 b (siegelOmega X Y)
        = ∑' p : (Fin s → ℤ) × (Fin s → Fin (2 ^ k)),
            F ((radixEquiv s k).symm p) := h1
    _ = ∑' m : Fin s → ℤ, ∑' r : Fin s → Fin (2 ^ k),
            F ((radixEquiv s k).symm (m, r)) := h2
    _ = ∑' m : Fin s → ℤ, ∑ r : Fin s → Fin (2 ^ k),
            F ((radixEquiv s k).symm (m, r)) := h3
    _ = ∑ r : Fin s → Fin (2 ^ k), ∑' m : Fin s → ℤ,
            F ((radixEquiv s k).symm (m, r)) := h4
    _ = ∑ r : Fin s → Fin (2 ^ k),
          siegelTheta (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) := by
        apply Finset.sum_congr rfl
        intro r _
        exact hterm r

/-! ## (3) Normalized radix splitting -/

private lemma siegelTheta_radix_norm_identity {s : ℕ} (k : ℕ)
    (Ω : Matrix (Fin s) (Fin s) ℂ) (b : Fin s → ℝ)
    (r : Fin s → Fin (2 ^ k)) :
    siegelTheta (fun i => (r i : ℝ) / (2 : ℝ) ^ k) (fun i => (2 : ℝ) ^ k * b i)
        ((2 : ℂ) ^ (2 * k) • Ω) =
      Complex.exp (Real.pi * Complex.I * quadFormC Ω (fun i => ((r i : ℝ) : ℂ))) *
        siegelThetaNorm (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
          (fun i => (2 : ℝ) ^ k * b i) ((2 : ℂ) ^ (2 * k) • Ω) := by
  have hQ : quadFormC ((2 : ℂ) ^ (2 * k) • Ω)
        (fun i => (((r i : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ)) =
      quadFormC Ω (fun i => ((r i : ℝ) : ℂ)) := by
    have hv : (fun i => (((r i : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ)) =
        fun i => ((1 : ℂ) / (2 : ℂ) ^ k) * ((r i : ℝ) : ℂ) := by
      funext i
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [hv]
    exact quadFormC_two_pow_scale k Ω (fun i => ((r i : ℝ) : ℂ))
  unfold siegelThetaNorm
  rw [hQ]
  have hzero : Real.pi * Complex.I * quadFormC Ω (fun i => ((r i : ℝ) : ℂ)) +
      (-Real.pi * Complex.I * quadFormC Ω (fun i => ((r i : ℝ) : ℂ))) = 0 := by ring
  rw [← mul_assoc, ← Complex.exp_add, hzero, Complex.exp_zero, one_mul]

theorem theta_radix_split_normalized {s k : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y μ) (hμ : 0 < μ) (b : Fin s → ℝ) :
    siegelTheta 0 b (siegelOmega X Y) =
      ∑ r : Fin s → Fin (2 ^ k),
        Complex.exp (Real.pi * Complex.I *
            quadFormC (siegelOmega X Y) (fun i => (r i : ℝ))) *
          siegelThetaNorm (fun i => (r i : ℝ) / (2 : ℝ) ^ k)
            (fun i => (2 : ℝ) ^ k * b i) ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) := by
  rw [theta_radix_split_standard (s := s) (k := k) hX hY hμ b]
  apply Finset.sum_congr rfl
  intro r _
  exact siegelTheta_radix_norm_identity (s := s) k (siegelOmega X Y) b r

/-! ## (4) Complex-shift radix splitting -/

theorem theta_radix_split_complex_shift {s k : ℕ} {X Y : Matrix (Fin s) (Fin s) ℝ} {μ : ℝ}
    (hX : X.IsSymm) (hY : HasMinEigGe Y μ) (hμ : 0 < μ) (b : Fin s → ℝ) :
    siegelTheta 0 b (siegelOmega X Y) =
      ∑ r : Fin s → Fin (2 ^ k),
        Complex.exp (Real.pi * Complex.I * quadFormC (siegelOmega X Y) (fun i => (r i : ℝ)) +
            2 * Real.pi * Complex.I * dotC (fun i => (r i : ℝ)) (fun i => (b i : ℂ))) *
          siegelThetaComplexB 0
            (fun i => (2 : ℂ) ^ k *
              (((siegelOmega X Y) *ᵥ (fun j => ((r j : ℝ) : ℂ))) i + (b i : ℂ)))
            ((2 : ℂ) ^ (2 * k) • siegelOmega X Y) := by
  have hΩ : (siegelOmega X Y)ᵀ = siegelOmega X Y := by
    ext i j
    simp only [Matrix.transpose_apply, siegelOmega, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [hX.apply i j, hY.1.apply i j]
  rw [theta_radix_split_standard (s := s) (k := k) hX hY hμ b]
  apply Finset.sum_congr rfl
  intro r _
  unfold siegelTheta siegelThetaComplexB
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  exact thetaTermC_complex_shift_step (s := s) k hΩ b m r

/-! ## (5) The standard theta series is not the extra-prefactor sum -/

private lemma sum_fin_one_arrow_fin_two (F : (Fin 1 → Fin 2) → ℂ) :
    ∑ r : Fin 1 → Fin 2, F r = F (fun _ => 0) + F (fun _ => 1) := by
  let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
    { toFun := fun f => f 0
      invFun := fun j => fun _ => j
      left_inv := fun f => by funext i; fin_cases i; rfl
      right_inv := fun j => rfl }
  calc ∑ r : Fin 1 → Fin 2, F r
      = ∑ j : Fin 2, F (e.symm j) := (Equiv.sum_comp e.symm F).symm
    _ = F (e.symm 0) + F (e.symm 1) := Fin.sum_univ_two (fun j : Fin 2 => F (e.symm j))
    _ = F (fun _ => 0) + F (fun _ => 1) := rfl

private lemma thetaTermC_half_shift (n : ℤ) :
    thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
      ((2 : ℂ) ^ (2 * 1) •
        siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 => n) =
    Complex.exp (((-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
  have h4 : (2 : ℂ) ^ (2 * 1) = 4 := by norm_num
  have hΩ00 : (siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = Complex.I := by
    simp [siegelOmega]
  have hquad :
      quadFormC ((2 : ℂ) ^ (2 * 1) •
          siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 => ((((n : ℝ) + (1 : ℝ) / 2 : ℝ)) : ℂ)) =
        4 * Complex.I * ((((n : ℝ) + (1 : ℝ) / 2 : ℝ)) : ℂ) ^ 2 := by
    rw [h4]
    simp [quadFormC, bilinearC, Matrix.smul_apply, hΩ00]
    ring
  have hdot : dotC (fun _ : Fin 1 => ((((n : ℝ) + (1 : ℝ) / 2 : ℝ)) : ℂ))
      (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) = 0 := by
    simp [dotC]
  unfold thetaTermC
  rw [hquad, hdot]
  simp only [mul_zero, add_zero]
  congr 1
  have hsq : ((((n : ℝ) + (1 : ℝ) / 2 : ℝ)) : ℂ) ^ 2 =
      (((((n : ℝ) + (1 : ℝ) / 2) ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_pow]
  rw [hsq]
  calc Real.pi * Complex.I * (4 * Complex.I * (((((n : ℝ) + (1 : ℝ) / 2) ^ 2 : ℝ)) : ℂ))
      = ((Real.pi * 4 * ((n : ℝ) + (1 : ℝ) / 2) ^ 2 : ℝ) : ℂ) *
          (Complex.I * Complex.I) := by
        push_cast
        ring
    _ = ((Real.pi * 4 * ((n : ℝ) + (1 : ℝ) / 2) ^ 2 : ℝ) : ℂ) * (-1) := by
        rw [Complex.I_mul_I]
    _ = (((-(Real.pi * (2 * (n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
        push_cast
        ring

theorem standard_theta_extra_prefactor_ne :
    siegelTheta 0 0 (siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠
      ∑ r : Fin 1 → Fin 2,
        Complex.exp (Real.pi * Complex.I *
            quadFormC (siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun i => (r i : ℝ))) *
          siegelTheta (fun i => (r i : ℝ) / 2) 0
            ((2 : ℂ) ^ (2 * 1) •
              siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ)
                (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro h
  let Ω : Matrix (Fin 1) (Fin 1) ℂ :=
    siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let θ : (Fin 1 → Fin 2) → ℂ := fun r =>
    siegelTheta (fun i : Fin 1 => (r i : ℝ) / 2) 0 ((2 : ℂ) ^ (2 * 1) • Ω)
  let P : (Fin 1 → Fin 2) → ℂ := fun r =>
    Complex.exp (Real.pi * Complex.I * quadFormC Ω (fun i : Fin 1 => ((r i : ℝ) : ℂ)))
  change siegelTheta 0 0 Ω = ∑ r : Fin 1 → Fin 2, P r * θ r at h
  have hY : HasMinEigGe (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    constructor
    · simp [Matrix.IsSymm]
    · intro v
      have hq : quadFormR (1 : Matrix (Fin 1) (Fin 1) ℝ) v = (v 0) ^ 2 := by
        simp [quadFormR, bilinearR]
        ring
      rw [hq]
      simp
  have hX : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by simp [Matrix.IsSymm]
  have hstd := theta_radix_split_standard (s := 1) (k := 1)
      (X := (0 : Matrix (Fin 1) (Fin 1) ℝ)) (Y := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (μ := 1) hX hY (by norm_num) (0 : Fin 1 → ℝ)
  have hstd' : siegelTheta 0 0 Ω = ∑ r : Fin 1 → Fin 2, θ r := by
    have hb : (fun i : Fin 1 => (2 : ℝ) ^ 1 * (0 : Fin 1 → ℝ) i) =
        (0 : Fin 1 → ℝ) := by
      funext i
      norm_num
    have h1 : siegelTheta 0 0 Ω =
        ∑ r : Fin 1 → Fin 2,
          siegelTheta (fun i : Fin 1 => (r i : ℝ) / (2 : ℝ) ^ 1)
            (fun i : Fin 1 => (2 : ℝ) ^ 1 * (0 : Fin 1 → ℝ) i)
            ((2 : ℂ) ^ (2 * 1) • siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 : Matrix (Fin 1) (Fin 1) ℝ)) := hstd
    rw [h1, hb]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [θ, Ω, pow_one]
  have hsumθ : siegelTheta 0 0 Ω = θ (fun _ => 0) + θ (fun _ => 1) := by
    rw [hstd']
    exact sum_fin_one_arrow_fin_two θ
  have hsumP : (∑ r : Fin 1 → Fin 2, P r * θ r) =
      P (fun _ => 0) * θ (fun _ => 0) + P (fun _ => 1) * θ (fun _ => 1) :=
    sum_fin_one_arrow_fin_two (fun r => P r * θ r)
  have heq : θ (fun _ => 0) + θ (fun _ => 1) =
      P (fun _ => 0) * θ (fun _ => 0) + P (fun _ => 1) * θ (fun _ => 1) := by
    rw [← hsumθ, h, hsumP]
  have hP0 : P (fun _ : Fin 1 => (0 : Fin 2)) = 1 := by
    have hzero : (fun i : Fin 1 => ((((fun _ : Fin 1 => (0 : Fin 2)) i : ℝ)) : ℂ)) = 0 := by
      funext i
      simp
    simp only [P]
    rw [hzero, quadFormC_zero]
    simp
  have hP1 : P (fun _ : Fin 1 => (1 : Fin 2)) = Complex.exp (-Real.pi) := by
    have hI : quadFormC Ω
        (fun i : Fin 1 => ((((fun _ : Fin 1 => (1 : Fin 2)) i : ℝ)) : ℂ)) = Complex.I := by
      have hΩ00 : Ω 0 0 = Complex.I := by
        simp [Ω, siegelOmega]
      simp [quadFormC, bilinearC, hΩ00]
    simp only [P]
    rw [hI]
    congr 1
    rw [mul_assoc, Complex.I_mul_I]
    ring
  have heq' : θ (fun _ : Fin 1 => (0 : Fin 2)) + θ (fun _ : Fin 1 => (1 : Fin 2)) =
      θ (fun _ : Fin 1 => (0 : Fin 2)) +
        Complex.exp (-Real.pi) * θ (fun _ : Fin 1 => (1 : Fin 2)) := by
    simpa [hP0, hP1] using heq
  have hθ1_eq : θ (fun _ : Fin 1 => (1 : Fin 2)) =
      Complex.exp (-Real.pi) * θ (fun _ : Fin 1 => (1 : Fin 2)) := by
    have hsub := congrArg (fun z : ℂ => z - θ (fun _ : Fin 1 => (0 : Fin 2))) heq'
    simpa using hsub
  have hfactor : (1 - Complex.exp (-Real.pi)) *
      θ (fun _ : Fin 1 => (1 : Fin 2)) = 0 := by
    rw [sub_mul, one_mul, ← hθ1_eq, sub_self]
  have hne1 : (1 : ℂ) - Complex.exp (-Real.pi) ≠ 0 := by
    intro hzero
    have hre : (1 : ℝ) - Real.exp (-Real.pi) = 0 := by
      have h' := congrArg Complex.re hzero
      rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h'
      have hexp : (Complex.exp (-(Real.pi : ℂ))).re = Real.exp (-Real.pi) := by
        rw [← Complex.ofReal_neg, Complex.exp_ofReal_re]
      rw [hexp] at h'
      exact h'
    have hlt : Real.exp (-Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    linarith
  have hθ1_ne : θ (fun _ : Fin 1 => (1 : Fin 2)) ≠ 0 := by
    intro hz
    have hreindex :
        θ (fun _ : Fin 1 => (1 : Fin 2)) =
          ∑' n : ℤ, thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2)
            (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
            ((2 : ℂ) ^ (2 * 1) • Ω) (fun _ : Fin 1 => n) := by
      let eZ : (Fin 1 → ℤ) ≃ ℤ :=
        { toFun := fun m => m 0
          invFun := fun n => fun _ => n
          left_inv := fun m => by funext i; fin_cases i; rfl
          right_inv := fun n => rfl }
      change siegelTheta (fun _ : Fin 1 => (1 : ℝ) / 2) 0
          ((2 : ℂ) ^ (2 * 1) • Ω) = _
      unfold siegelTheta siegelThetaComplexB
      exact (Equiv.tsum_eq eZ.symm (fun m : Fin 1 → ℤ =>
        thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
          ((2 : ℂ) ^ (2 * 1) • Ω) m)).symm
    have hterm : ∀ n : ℤ,
        thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
            ((2 : ℂ) ^ (2 * 1) • Ω) (fun _ : Fin 1 => n) =
          ((Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
      intro n
      change thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2) (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
          ((2 : ℂ) ^ (2 * 1) •
            siegelOmega (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : Fin 1 => n) = _
      rw [thetaTermC_half_shift n, Complex.ofReal_exp]
    have hθeq : θ (fun _ : Fin 1 => (1 : Fin 2)) =
        ((∑' n : ℤ, Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
      rw [hreindex]
      calc (∑' n : ℤ, thetaTermC (fun _ : Fin 1 => (1 : ℝ) / 2)
            (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
            ((2 : ℂ) ^ (2 * 1) • Ω) (fun _ : Fin 1 => n))
          = ∑' n : ℤ, ((Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
              apply tsum_congr
              intro n
              exact hterm n
        _ = ((∑' n : ℤ, Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) :=
              (Complex.ofReal_tsum _).symm
    have hsz : Summable (fun n : ℤ => Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2))) := by
      have hs := summable_gaussian_int (μ := 4) (a := (1 : ℝ) / 2) (by norm_num)
      refine hs.congr (fun n => ?_)
      congr 1
      ring
    have hpos : 0 < ∑' n : ℤ, Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) := by
      refine Summable.tsum_pos hsz (fun n => (Real.exp_pos _).le) 0 ?_
      have h0 : (-(Real.pi * (2 * ((0 : ℤ) : ℝ) + 1) ^ 2)) = -Real.pi := by
        push_cast
        ring
      rw [h0]
      exact Real.exp_pos _
    have hcomplex : ((∑' n : ℤ, Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) ≠ 0 := by
      intro hc
      have h' := congrArg Complex.re hc
      simp only [Complex.ofReal_re, Complex.zero_re] at h'
      linarith
    have hTzero : ((∑' n : ℤ, Real.exp (-(Real.pi * (2 * (n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) = 0 := by
      rw [← hθeq]
      exact hz
    exact hcomplex hTzero
  exact (mul_ne_zero hne1 hθ1_ne) hfactor

end ContinuousPhaseDupLean4
