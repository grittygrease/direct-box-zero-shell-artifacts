import Mathlib

/-!
# Classical Weil Character-Sum Bound for Quadratic Characters over `𝔽_q`

We prove **unconditionally** in pure Lean 4.36.0 + Mathlib4 v4.36.0 (zero `sorry`, zero `axiom`,
zero `native_decide`, zero `maxHeartbeats` overrides) the classical Weil bound:

  `|∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤ (f.natDegree - 1 : ℝ) * Real.sqrt q`

for every odd prime `q` and every squarefree monic polynomial `f : Polynomial (ZMod q)` with
`1 ≤ f.natDegree`.

## Architecture (100% elementary — Stepanov + Finite Euler Product + Pigeonhole)
1. **Elementary pigeonhole power-sum lemma** (`norm_le_of_power_sum_bound`).
2. **Direct small degrees `d = 1` and `d = 2`** (`quadraticChar_sum_deg1`, `quadraticChar_sum_deg2`).
3. **Stepanov's auxiliary-polynomial bound** (`stepanov_count_le`, `stepanov_char_sum_le_odd`,
   and even-degree Möbius reduction `stepanov_char_sum_le_even_of_root`).
4. **Multiplicative polynomial character `polyChar`, resultant = norm, and vanishing `c_n = 0`
   for `n ≥ deg f`** (`polyChar_irred_eq_quadraticChar`, `sum_polyChar_monic_eq_zero_of_ge`).
5. **Finite Euler product logarithmic derivative mod `t^N`** identifying
   `S_n = ∑_{x ∈ F_{q^n}} χ_n(f(x))` with `- ∑_{j=1}^D ω_j^n` where `D = deg L ≤ d - 1`.
6. **Main theorem** (`weil_quadratic_char_sum_bound`).
-/

namespace AntPrimeWeil

open Polynomial BigOperators Finset
open scoped Classical

private noncomputable local instance instFintypeGaloisField (q k : ℕ) [Fact q.Prime] :
    Fintype (GaloisField q k) := Fintype.ofFinite _
private noncomputable local instance instDecEqGaloisField (q k : ℕ) [Fact q.Prime] :
    DecidableEq (GaloisField q k) := Classical.decEq _

/-! ### Section 1: Elementary Pigeonhole Power-Sum Lemma -/

/-- If `z : Fin s → ℂ` satisfies `‖z i‖ = 1` for all `i`, then for any `ε > 0` and `N : ℕ`,
there exists `m ≥ max N 1` such that `‖z i ^ m - 1‖ < ε` for all `i`. -/
private lemma exists_pow_close_one {s : ℕ} (z : Fin s → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, max N 1 ≤ m ∧ ∀ i, ‖z i ^ m - 1‖ < ε := by
  let K : ℕ := max N 1
  let M : ℕ := Nat.ceil (4 / ε) + 1
  have hM_pos : 0 < M := by omega
  have hM_real : (4 : ℝ) / ε < (M : ℝ) := by
    have := Nat.le_ceil (4 / ε)
    have hcast : (Nat.ceil (4 / ε) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast rfl
    linarith
  let bucket (w : ℂ) : Fin (2 * M + 1) × Fin (2 * M + 1) :=
    let bx := min (2 * M) (Int.toNat (Int.floor ((w.re + 1) * (M : ℝ))))
    let by_ := min (2 * M) (Int.toNat (Int.floor ((w.im + 1) * (M : ℝ))))
    (⟨bx, by omega⟩, ⟨by_, by omega⟩)
  have hbucket_close : ∀ w₁ w₂ : ℂ, ‖w₁‖ = 1 → ‖w₂‖ = 1 → bucket w₁ = bucket w₂ →
      ‖w₁ - w₂‖ < ε := by
    intro w₁ w₂ h1 h2 hb
    have hre1_lo : -1 ≤ w₁.re := by linarith [abs_le.mp (le_trans (Complex.abs_re_le_norm w₁) h1.le)]
    have hre1_hi : w₁.re ≤ 1 := by linarith [abs_le.mp (le_trans (Complex.abs_re_le_norm w₁) h1.le)]
    have him1_lo : -1 ≤ w₁.im := by linarith [abs_le.mp (le_trans (Complex.abs_im_le_norm w₁) h1.le)]
    have him1_hi : w₁.im ≤ 1 := by linarith [abs_le.mp (le_trans (Complex.abs_im_le_norm w₁) h1.le)]
    have hre2_lo : -1 ≤ w₂.re := by linarith [abs_le.mp (le_trans (Complex.abs_re_le_norm w₂) h2.le)]
    have hre2_hi : w₂.re ≤ 1 := by linarith [abs_le.mp (le_trans (Complex.abs_re_le_norm w₂) h2.le)]
    have him2_lo : -1 ≤ w₂.im := by linarith [abs_le.mp (le_trans (Complex.abs_im_le_norm w₂) h2.le)]
    have him2_hi : w₂.im ≤ 1 := by linarith [abs_le.mp (le_trans (Complex.abs_im_le_norm w₂) h2.le)]
    have hcoord : ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
        min (2 * M) (Int.toNat ⌊(a + 1) * (M : ℝ)⌋) =
          min (2 * M) (Int.toNat ⌊(b + 1) * (M : ℝ)⌋) →
        |a - b| ≤ 1 / (M : ℝ) := by
      intro a b ha1 ha2 hb1 hb2 heq
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hfa_nn : 0 ≤ ⌊(a + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (by nlinarith)
      have hfb_nn : 0 ≤ ⌊(b + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (by nlinarith)
      have hfa_le : Int.toNat ⌊(a + 1) * (M : ℝ)⌋ ≤ 2 * M := by
        have : ⌊(a + 1) * (M : ℝ)⌋ ≤ (2 * M : ℤ) := Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; nlinarith))
        omega
      have hfb_le : Int.toNat ⌊(b + 1) * (M : ℝ)⌋ ≤ 2 * M := by
        have : ⌊(b + 1) * (M : ℝ)⌋ ≤ (2 * M : ℤ) := Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; nlinarith))
        omega
      rw [Nat.min_eq_right hfa_le, Nat.min_eq_right hfb_le] at heq
      have hf_eq : ⌊(a + 1) * (M : ℝ)⌋ = ⌊(b + 1) * (M : ℝ)⌋ := by omega
      have ha_lo : (⌊(a + 1) * (M : ℝ)⌋ : ℝ) ≤ (a + 1) * (M : ℝ) := Int.floor_le _
      have ha_hi : (a + 1) * (M : ℝ) < (⌊(a + 1) * (M : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hb_lo : (⌊(b + 1) * (M : ℝ)⌋ : ℝ) ≤ (b + 1) * (M : ℝ) := Int.floor_le _
      have hb_hi : (b + 1) * (M : ℝ) < (⌊(b + 1) * (M : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [hf_eq] at ha_lo ha_hi
      have hdiff : |a - b| * (M : ℝ) ≤ 1 := by
        have : |(a + 1) * (M : ℝ) - (b + 1) * (M : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rwa [show (a + 1) * (M : ℝ) - (b + 1) * (M : ℝ) = (a - b) * (M : ℝ) by ring,
          abs_mul, abs_of_pos hM_rpos] at this
      exact (le_div_iff₀ hM_rpos).mpr hdiff
    have hdx := hcoord w₁.re w₂.re hre1_lo hre1_hi hre2_lo hre2_hi
      (congrArg (fun p => p.1.val) hb)
    have hdy := hcoord w₁.im w₂.im him1_lo him1_hi him2_lo him2_hi
      (congrArg (fun p => p.2.val) hb)
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hinv : 2 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_rpos]
      have := (div_lt_iff₀ hε).mp hM_real
      linarith
    calc ‖w₁ - w₂‖ ≤ |(w₁ - w₂).re| + |(w₁ - w₂).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w₁.re - w₂.re| + |w₁.im - w₂.im| := rfl
      _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hdx hdy
      _ = 2 / (M : ℝ) := by ring
      _ < ε := hinv
  let f : Fin (Fintype.card (Fin s → Fin (2 * M + 1) × Fin (2 * M + 1)) + 1) →
      (Fin s → Fin (2 * M + 1) × Fin (2 * M + 1)) :=
    fun t i => bucket (z i ^ (t.val * K))
  have hlt : Fintype.card (Fin s → Fin (2 * M + 1) × Fin (2 * M + 1)) <
      Fintype.card (Fin (Fintype.card (Fin s → Fin (2 * M + 1) × Fin (2 * M + 1)) + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hcase : t₁.val < t₂.val ∨ t₂.val < t₁.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  obtain ⟨a, b, hab, hfab⟩ :
      ∃ a b : Fin (Fintype.card (Fin s → Fin (2 * M + 1) × Fin (2 * M + 1)) + 1),
        a.val < b.val ∧ f a = f b := by
    rcases hcase with h | h
    · exact ⟨t₁, t₂, h, heq⟩
    · exact ⟨t₂, t₁, h, heq.symm⟩
  refine ⟨(b.val - a.val) * K, Nat.le_mul_of_pos_left K (by omega), fun i => ?_⟩
  have hdist : ‖z i ^ (b.val * K) - z i ^ (a.val * K)‖ < ε :=
    hbucket_close _ _ (by simp [hz i]) (by simp [hz i]) (congrFun hfab i).symm
  have hmul : z i ^ (b.val * K) - z i ^ (a.val * K) =
      z i ^ (a.val * K) * (z i ^ ((b.val - a.val) * K) - 1) := by
    rw [mul_sub, mul_one, ← pow_add]
    congr 2
    rw [← add_mul, Nat.add_sub_cancel' hab.le]
  rw [hmul, norm_mul, norm_pow, hz i, one_pow, one_mul] at hdist
  exact hdist

/-- **Elementary power-sum radius lemma**:
if `ω : Fin D → ℂ` and `k ≥ 1`, `R > 0`, `C > 0` satisfy
`‖∑ j, (ω j) ^ (k * m)‖ ≤ C * R ^ (k * m)` for all `m ≥ 1`,
then `‖ω j‖ ≤ R` for every `j`. -/
theorem norm_le_of_power_sum_bound {D k : ℕ} (hk : 1 ≤ k) {ω : Fin D → ℂ} {R C : ℝ}
    (hR : 0 < R) (_hC : 0 < C)
    (hbound : ∀ m : ℕ, 1 ≤ m → ‖∑ j : Fin D, ω j ^ (k * m)‖ ≤ C * R ^ (k * m)) :
    ∀ j : Fin D, ‖ω j‖ ≤ R := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  let z : Fin D → ℂ := fun j => ω j ^ k
  let S : Finset (Fin D) := Finset.univ.filter (fun j => z j ≠ 0)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero k (by
    intro hz0; rw [hz0, norm_zero] at hj₀; linarith)⟩
  have hSne : S.Nonempty := ⟨j₀, hj₀S⟩
  let Mmax : ℝ := S.sup' hSne (fun j => ‖z j‖)
  have hMmax_gt : R ^ k < Mmax := by
    have h1 : ‖z j₀‖ ≤ Mmax := Finset.le_sup' (fun j => ‖z j‖) hj₀S
    have h2 : R ^ k < ‖ω j₀‖ ^ k := pow_lt_pow_left₀ hj₀ hR.le (by omega)
    rw [show ‖z j₀‖ = ‖ω j₀‖ ^ k by simp [z]] at h1
    linarith
  have hMmax_pos : 0 < Mmax := lt_trans (pow_pos hR k) hMmax_gt
  let Top : Finset (Fin D) := S.filter (fun j => ‖z j‖ = Mmax)
  have hTop_ne : Top.Nonempty := by
    obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_sup' hSne (fun j => ‖z j‖)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjeq.symm⟩⟩
  let Low : Finset (Fin D) := S.filter (fun j => ‖z j‖ < Mmax)
  have hLow_ratio : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j ∈ Low, ‖z j‖ / Mmax ≤ ρ := by
    by_cases hL : Low.Nonempty
    · refine ⟨Low.sup' hL (fun j => ‖z j‖ / Mmax), ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hL
        exact le_trans (div_nonneg (norm_nonneg _) hMmax_pos.le)
          (Finset.le_sup' (fun j => ‖z j‖ / Mmax) hj)
      · rw [Finset.sup'_lt_iff]
        intro j hj
        exact (div_lt_one hMmax_pos).mpr (Finset.mem_filter.mp hj).2
      · intro j hj
        exact Finset.le_sup' (fun j => ‖z j‖ / Mmax) hj
    · exact ⟨0, le_rfl, by norm_num, fun j hj => absurd ⟨j, hj⟩ hL⟩
  obtain ⟨ρ, hρ_nn, hρ_lt, hLow_le⟩ := hLow_ratio
  have hR_ratio_nn : 0 ≤ R ^ k / Mmax := div_nonneg (pow_pos hR k).le hMmax_pos.le
  have hR_ratio_lt : R ^ k / Mmax < 1 := (div_lt_one hMmax_pos).mpr hMmax_gt
  have htail_low : Filter.Tendsto (fun m : ℕ => (D : ℝ) * ρ ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul (D : ℝ)
  have htail_rhs : Filter.Tendsto (fun m : ℕ => C * (R ^ k / Mmax) ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR_ratio_nn hR_ratio_lt).const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((htail_low.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
     (htail_rhs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  let u : Fin D → ℂ := fun j => if j ∈ Top then z j / (Mmax : ℂ) else 1
  have hu_norm : ∀ j, ‖u j‖ = 1 := by
    intro j; unfold u; split_ifs with hj
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMmax_pos.le,
        (Finset.mem_filter.mp hj).2, div_self hMmax_pos.ne']
    · simp
  obtain ⟨m, hm_ge, hm_close⟩ := exists_pow_close_one u hu_norm (ε := 1 / 2) (by norm_num) N
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm_ge
  have ⟨hlow_small, hrhs_small⟩ := hN m (le_trans (le_max_left N 1) hm_ge)
  have htop_lb : (1 : ℝ) / 2 ≤ ‖∑ j ∈ Top, (z j / (Mmax : ℂ)) ^ m‖ := by
    have hre_lb : ∀ j ∈ Top, (1 : ℝ) / 2 ≤ ((z j / (Mmax : ℂ)) ^ m).re := by
      intro j hj
      have hcl := hm_close j
      rw [show u j = z j / (Mmax : ℂ) by simp [u, hj]] at hcl
      have habs := le_trans (Complex.abs_re_le_norm _) hcl.le
      have hsub : ((z j / (Mmax : ℂ)) ^ m - 1).re = ((z j / (Mmax : ℂ)) ^ m).re - 1 := by simp
      linarith [(abs_le.mp habs).1]
    have hsum_re : (Top.card : ℝ) * (1 / 2) ≤ (∑ j ∈ Top, (z j / (Mmax : ℂ)) ^ m).re := by
      rw [Complex.re_sum]
      calc (Top.card : ℝ) * (1 / 2) = ∑ _j ∈ Top, ((1 : ℝ) / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Top, ((z j / (Mmax : ℂ)) ^ m).re := Finset.sum_le_sum hre_lb
    have hcard_ge : (1 : ℝ) ≤ (Top.card : ℝ) := by exact_mod_cast hTop_ne.card_pos
    exact le_trans (by linarith) (le_trans hsum_re (Complex.re_le_norm _))
  have hlow_ub : ‖∑ j ∈ Low, (z j / (Mmax : ℂ)) ^ m‖ < (1 : ℝ) / 4 := by
    calc ‖∑ j ∈ Low, (z j / (Mmax : ℂ)) ^ m‖
        ≤ ∑ j ∈ Low, ‖(z j / (Mmax : ℂ)) ^ m‖ := norm_sum_le _ _
      _ = ∑ j ∈ Low, (‖z j‖ / Mmax) ^ m := Finset.sum_congr rfl fun j _ => by
          rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hMmax_pos.le]
      _ ≤ ∑ _j ∈ Low, ρ ^ m := Finset.sum_le_sum fun j hj =>
          pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hMmax_pos.le) (hLow_le j hj) m
      _ = (Low.card : ℝ) * ρ ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ρ ^ m := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show Low.card ≤ D by simpa using Finset.card_le_univ Low))
          (pow_nonneg hρ_nn m)
      _ < (1 : ℝ) / 4 := hlow_small
  have hsplit : ∑ j : Fin D, (z j / (Mmax : ℂ)) ^ m =
      (∑ j ∈ Top, (z j / (Mmax : ℂ)) ^ m) + ∑ j ∈ Low, (z j / (Mmax : ℂ)) ^ m := by
    have hunion : Top ∪ Low = S := by
      ext j; simp only [Top, Low, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hj =>
        (eq_or_lt_of_le (Finset.le_sup' (fun j => ‖z j‖) hj)).elim
          (fun he => Or.inl ⟨hj, he⟩) (fun hl => Or.inr ⟨hj, hl⟩)⟩
    have hdisj : Disjoint Top Low := Finset.disjoint_left.mpr fun j h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    rw [← Finset.sum_union hdisj, hunion]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
    have hz0 : z j = 0 := by
      by_contra hnz; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    simp [hz0, zero_pow (by omega : m ≠ 0)]
  have htotal_ub : ‖∑ j : Fin D, (z j / (Mmax : ℂ)) ^ m‖ < (1 : ℝ) / 4 := by
    have heq : ∑ j : Fin D, (z j / (Mmax : ℂ)) ^ m =
        (∑ j : Fin D, ω j ^ (k * m)) / (Mmax : ℂ) ^ m := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        rw [div_pow, show z j ^ m = ω j ^ (k * m) by simp [z, pow_mul]]
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hMmax_pos.le]
    calc ‖∑ j : Fin D, ω j ^ (k * m)‖ / Mmax ^ m
        ≤ (C * R ^ (k * m)) / Mmax ^ m :=
          div_le_div_of_nonneg_right (hbound m hm1) (pow_pos hMmax_pos m).le
      _ = C * (R ^ k / Mmax) ^ m := by rw [pow_mul, div_pow, mul_div_assoc]
      _ < (1 : ℝ) / 4 := hrhs_small
  have htri : ‖∑ j ∈ Top, (z j / (Mmax : ℂ)) ^ m‖ ≤
      ‖∑ j : Fin D, (z j / (Mmax : ℂ)) ^ m‖ + ‖∑ j ∈ Low, (z j / (Mmax : ℂ)) ^ m‖ := by
    rw [show ∑ j ∈ Top, (z j / (Mmax : ℂ)) ^ m =
        (∑ j : Fin D, (z j / (Mmax : ℂ)) ^ m) - ∑ j ∈ Low, (z j / (Mmax : ℂ)) ^ m by
      rw [hsplit]; ring]
    exact norm_sub_le _ _
  linarith

/-! ### Section 2: Finite-Field Quadratic-Character Helpers & Small Degrees `d = 1, 2` -/

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h
  have hp : (ringChar F).Prime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
    (CharP.ringChar_ne_zero_of_finite F)
  exact hF ((Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hp.ne_one)

private lemma neg_one_ne_one_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : (-1 : F) ≠ 1 := by
  intro h
  exact two_ne_zero_of_ringChar_ne_two hF (by linear_combination -h)

private lemma card_odd_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : Fintype.card F % 2 = 1 := by
  obtain ⟨n, hp, hpn⟩ := FiniteField.card F (ringChar F)
  have hp_odd : ringChar F % 2 = 1 := (hp.eq_two_or_odd).resolve_left hF
  rw [hpn, Nat.pow_mod]
  simp [hp_odd]

private lemma quadraticChar_cast_eq_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    (quadraticChar F a : F) = a ^ ((Fintype.card F - 1) / 2) := by
  set m := (Fintype.card F - 1) / 2
  have hQ_odd : Fintype.card F % 2 = 1 := card_odd_of_ringChar_ne_two hF
  have hm2 : 2 * m = Fintype.card F - 1 := by omega
  have hpm : a ^ m = 1 ∨ a ^ m = -1 := sq_eq_one_iff.mp (by
    rw [← pow_mul, mul_comm, hm2, FiniteField.pow_card_sub_one_eq_one a ha])
  have hsq_iff : quadraticChar F a = 1 ↔ a ^ m = 1 := by
    rw [quadraticChar_one_iff_isSquare ha]
    constructor
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h0; apply ha; rw [hr, h0, zero_mul]
      rw [hr, ← sq, ← pow_mul, hm2, FiniteField.pow_card_sub_one_eq_one r hr0]
    · intro hp1
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      obtain ⟨r, hr⟩ := hg (Units.mk0 a ha)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hdvd : (Fintype.card F - 1 : ℤ) ∣ r * m := by
        have hord_z : (orderOf g : ℤ) = (Fintype.card F : ℤ) - 1 := by
          have := Fintype.card_pos (α := F); omega
        rw [← hord_z]
        refine orderOf_dvd_iff_zpow_eq_one.mpr ?_
        apply Units.ext
        have hval : (g ^ r : Fˣ).val = a := by simpa using congrArg Units.val hr
        simpa [zpow_mul, zpow_natCast, hval] using hp1
      obtain ⟨t, ht⟩ := hdvd
      have hm_pos : 0 < m := by have := Fintype.one_lt_card (α := F); omega
      have h2r : 2 ∣ r := by
        refine ⟨t, ?_⟩
        have hm_z : (Fintype.card F : ℤ) - 1 = 2 * (m : ℤ) := by omega
        have hm_eq : r * (m : ℤ) = (2 * t) * (m : ℤ) := by rw [ht, hm_z]; ring
        exact mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0) hm_eq
      obtain ⟨j, hj⟩ := h2r
      refine ⟨(g ^ j : Fˣ).val, ?_⟩
      have : (g ^ r : Fˣ) = (g ^ j) * (g ^ j) := by rw [← zpow_add, hj]; congr 1; ring
      simpa [hr] using congrArg Units.val this
  rcases quadraticChar_dichotomy ha with h1 | hm1
  · simp [h1, hsq_iff.mp h1]
  · have hne1 : a ^ m ≠ 1 := fun h => by linarith [hsq_iff.mpr h]
    simp [hm1, hpm.resolve_left hne1]

private lemma quadraticChar_eq_one_iff_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} :
    quadraticChar F a = 1 ↔ a ^ ((Fintype.card F - 1) / 2) = 1 := by
  have hm_pos : 0 < (Fintype.card F - 1) / 2 := by
    have := Fintype.one_lt_card (α := F)
    have := card_odd_of_ringChar_ne_two hF
    omega
  by_cases ha : a = 0
  · simp [ha, zero_pow hm_pos.ne']
  · have hcast := quadraticChar_cast_eq_pow hF ha
    have hneg := neg_one_ne_one_of_ringChar_ne_two hF
    rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ← hcast, hneg]

private lemma quadraticChar_eq_neg_one_iff_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} :
    quadraticChar F a = -1 ↔ a ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hm_pos : 0 < (Fintype.card F - 1) / 2 := by
    have := Fintype.one_lt_card (α := F)
    have := card_odd_of_ringChar_ne_two hF
    omega
  by_cases ha : a = 0
  · simp [ha, zero_pow hm_pos.ne']
  · have hcast := quadraticChar_cast_eq_pow hF ha
    have hneg := neg_one_ne_one_of_ringChar_ne_two hF
    rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ← hcast, hneg.symm]

/-- Exact character sum for monic degree `1`: `∑ x : F, quadraticChar F (f.eval x) = 0`. -/
theorem quadraticChar_sum_deg1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {f : F[X]} (hf : f.Monic) (hd : f.natDegree = 1) :
    ∑ x : F, quadraticChar F (f.eval x) = 0 := by
  have hform : f = X + C (f.coeff 0) := by
    ext n; rcases n with _ | _ | n
    · simp
    · simp [show f.coeff 1 = 1 by rw [← hd]; exact hf.leadingCoeff]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 2),
        Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1)]
  rw [hform]
  have hbij : ∑ x : F, quadraticChar F ((X + C (f.coeff 0)).eval x) =
      ∑ y : F, quadraticChar F y := by
    simpa [eval_add, eval_X, eval_C] using
      Equiv.sum_comp (Equiv.addRight (f.coeff 0)) (fun y => quadraticChar F y)
  rw [hbij]; exact quadraticChar_sum_zero hF

/-- For any nonzero `Δ` in a finite field `F` of odd characteristic,
`∑ x : F, quadraticChar F (x^2 - Δ) = -1`. -/
theorem quadraticChar_sum_sq_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {Δ : F} (hΔ : Δ ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 - Δ) = -1 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hF
  have hsum_card : ∑ x : F, (quadraticChar F (x ^ 2 - Δ) + 1) =
      ((Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 2 - Δ)).card : ℤ) := by
    have h1 : ∀ x : F, quadraticChar F (x ^ 2 - Δ) + 1 =
        ((Finset.univ.filter (fun y : F => y ^ 2 = x ^ 2 - Δ)).card : ℤ) := by
      intro x
      have := quadraticChar_card_sqrts hF (x ^ 2 - Δ)
      rw [← this]; congr 2; ext y; simp
    simp_rw [h1]
    norm_cast
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
  have hcard : (Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 2 - Δ)).card =
      Fintype.card F - 1 := by
    have hbij : (Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 2 - Δ)).card =
        (Finset.univ.filter (fun u : F => u ≠ 0)).card := by
      refine Finset.card_bij (fun p _ => p.2 - p.1) ?_ ?_ ?_
      · intro p hp
        have heq : p.2 ^ 2 = p.1 ^ 2 - Δ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
        rw [sub_eq_zero.mp h0] at heq
        exact hΔ (sub_eq_self.mp heq.symm)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : (p₁.2 - p₁.1) * (p₁.2 + p₁.1) = -Δ := by
          linear_combination (Finset.mem_filter.mp hp₁).2
        have h2' : (p₂.2 - p₂.1) * (p₂.2 + p₂.1) = -Δ := by
          linear_combination (Finset.mem_filter.mp hp₂).2
        have hu_ne : p₁.2 - p₁.1 ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at h1; exact hΔ (neg_eq_zero.mp h1.symm)
        have hsum_eq : p₁.2 + p₁.1 = p₂.2 + p₂.1 := by
          rw [← heq] at h2'
          exact mul_left_cancel₀ hu_ne (h1.trans h2'.symm)
        exact Prod.ext (mul_left_cancel₀ h2 (by linear_combination hsum_eq - heq))
          (mul_left_cancel₀ h2 (by linear_combination heq + hsum_eq))
      · intro u hu
        have hu_ne : u ≠ 0 := (Finset.mem_filter.mp hu).2
        let v : F := -Δ / u
        refine ⟨((v - u) / 2, (v + u) / 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by field_simp [h2]; ring⟩
        have huv : u * v = -Δ := mul_div_cancel₀ (-Δ) hu_ne
        field_simp [h2]; linear_combination 4 * huv
    rw [hbij, show Finset.univ.filter (fun u : F => u ≠ 0) = Finset.univ.erase (0 : F) by
      ext u; simp, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard] at hsum_card
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  linarith

/-- Exact character sum for squarefree monic degree `2`: `∑ x : F, χ(f(x)) = -1`. -/
theorem quadraticChar_sum_deg2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : f.natDegree = 2) :
    ∑ x : F, quadraticChar F (f.eval x) = -1 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hF
  let b : F := f.coeff 1
  let c : F := f.coeff 0
  let Δ : F := (b / 2) ^ 2 - c
  have hform : f = (X + C (b / 2)) ^ 2 - C Δ := by
    have hexp : (X + C (b / 2)) ^ 2 - C Δ = X ^ 2 + C b * X + C c := by
      have hC : C (b / 2) * 2 = C b := by
        rw [show (2 : F[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul, div_mul_cancel₀ b h2]
      have hC2 : C (b / 2) ^ 2 - C Δ = C c := by
        rw [← map_pow, ← map_sub]; congr 1; simp [Δ]
      calc (X + C (b / 2)) ^ 2 - C Δ
          = X ^ 2 + X * (C (b / 2) * 2) + (C (b / 2) ^ 2 - C Δ) := by ring
        _ = X ^ 2 + C b * X + C c := by rw [hC, hC2]; ring
    rw [hexp]
    ext n; rcases n with _ | _ | _ | n
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_zero, coeff_C_zero, c]; simp
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; simp [b]
    · simp [show f.coeff 2 = 1 by rw [← hd]; exact hf.leadingCoeff]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hΔ : Δ ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_zero] at hform
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hsf (X + C (b / 2)) (by rw [hform, sq]))
    simp at hdeg
  rw [hform]
  have hbij : ∑ x : F, quadraticChar F (((X + C (b / 2)) ^ 2 - C Δ).eval x) =
      ∑ y : F, quadraticChar F (y ^ 2 - Δ) := by
    simpa [eval_sub, eval_pow, eval_add, eval_X, eval_C] using
      Equiv.sum_comp (Equiv.addRight (b / 2)) (fun y => quadraticChar F (y ^ 2 - Δ))
  rw [hbij]; exact quadraticChar_sum_sq_sub hF hΔ

/-! ### Section 3: Stepanov's Elementary Auxiliary-Polynomial Bound -/

private lemma hasseDeriv_pow_factor {F : Type*} [CommRing F] (f : F[X]) :
    ∀ e b : ℕ, b ≤ e →
      ∃ R : F[X], hasseDeriv b (f ^ e) = f ^ (e - b) * R ∧
        R.natDegree ≤ b * (f.natDegree - 1) := by
  intro e
  induction e with
  | zero =>
    intro b hb
    have : b = 0 := by omega
    subst this
    exact ⟨1, by simp, by simp⟩
  | succ e ih =>
    intro b hb
    rw [pow_succ, hasseDeriv_mul]
    have hterm : ∀ ij ∈ (HasAntidiagonal.antidiagonal b : Finset (ℕ × ℕ)),
        ∃ R : F[X],
          hasseDeriv ij.1 (f ^ e) * hasseDeriv ij.2 f = f ^ (e + 1 - b) * R ∧
            R.natDegree ≤ b * (f.natDegree - 1) := by
      intro ij hij
      have hsum : ij.1 + ij.2 = b := mem_antidiagonal.mp hij
      by_cases h1 : ij.1 ≤ e
      · obtain ⟨R₀, hR₀_eq, hR₀_deg⟩ := ih ij.1 h1
        rw [hR₀_eq]
        by_cases h2 : ij.2 = 0
        · refine ⟨R₀, ?_, le_trans hR₀_deg (Nat.mul_le_mul_right _ (by omega))⟩
          rw [h2, hasseDeriv_zero']
          have hexp : e - ij.1 + 1 = e + 1 - b := by omega
          calc f ^ (e - ij.1) * R₀ * f
              = f ^ (e - ij.1 + 1) * R₀ := by rw [pow_succ]; ring
            _ = f ^ (e + 1 - b) * R₀ := by rw [hexp]
        · refine ⟨f ^ (ij.2 - 1) * R₀ * hasseDeriv ij.2 f, ?_, ?_⟩
          · have hexp : e + 1 - b + (ij.2 - 1) = e - ij.1 := by omega
            calc f ^ (e - ij.1) * R₀ * hasseDeriv ij.2 f
                = f ^ (e + 1 - b + (ij.2 - 1)) * R₀ * hasseDeriv ij.2 f := by rw [hexp]
              _ = f ^ (e + 1 - b) * (f ^ (ij.2 - 1) * R₀ * hasseDeriv ij.2 f) := by
                  rw [pow_add]; ring
          · by_cases hzero : hasseDeriv ij.2 f = 0
            · simp [hzero]
            · have hdeg_d := natDegree_hasseDeriv_le f ij.2
              have hle_d : ij.2 ≤ f.natDegree := by
                by_contra hgt; apply hzero; ext n
                rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega),
                  mul_zero, coeff_zero]
              have hfd1 : 1 ≤ f.natDegree := by omega
              calc (f ^ (ij.2 - 1) * R₀ * hasseDeriv ij.2 f).natDegree
                  ≤ (f ^ (ij.2 - 1)).natDegree + R₀.natDegree +
                      (hasseDeriv ij.2 f).natDegree :=
                    le_trans natDegree_mul_le (Nat.add_le_add_right natDegree_mul_le _)
                _ ≤ (ij.2 - 1) * f.natDegree + ij.1 * (f.natDegree - 1) +
                      (f.natDegree - ij.2) := by
                    gcongr; exact natDegree_pow_le
                _ ≤ b * (f.natDegree - 1) := by
                    zify [hfd1, hle_d, show 1 ≤ ij.2 by omega]; nlinarith
      · have h1eq : ij.1 = e + 1 := by omega
        have h2eq : ij.2 = 0 := by omega
        have hbeq : b = e + 1 := by omega
        rw [h1eq, h2eq, hbeq]
        refine ⟨hasseDeriv (e + 1) (f ^ e) * f, by simp, ?_⟩
        by_cases hzero : hasseDeriv (e + 1) (f ^ e) = 0
        · simp [hzero]
        · have hdeg_e := le_trans (natDegree_hasseDeriv_le (f ^ e) (e + 1))
            (Nat.sub_le_sub_right natDegree_pow_le _)
          have hle_e : e + 1 ≤ e * f.natDegree := by
            by_contra hgt; apply hzero; ext n
            rw [hasseDeriv_coeff,
              coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le (by omega)),
              mul_zero, coeff_zero]
          have hfd1 : 1 ≤ f.natDegree := by
            by_contra h0; rw [show f.natDegree = 0 by omega, mul_zero] at hle_e; omega
          calc (hasseDeriv (e + 1) (f ^ e) * f).natDegree
              ≤ (hasseDeriv (e + 1) (f ^ e)).natDegree + f.natDegree := natDegree_mul_le
            _ ≤ (e * f.natDegree - (e + 1)) + f.natDegree := by gcongr
            _ = (e + 1) * (f.natDegree - 1) := by zify [hfd1, hle_e]; ring
    have hex : ∀ ij : ℕ × ℕ, ∃ R : F[X], ij ∈ (HasAntidiagonal.antidiagonal b : Finset (ℕ × ℕ)) →
        hasseDeriv ij.1 (f ^ e) * hasseDeriv ij.2 f = f ^ (e + 1 - b) * R ∧
          R.natDegree ≤ b * (f.natDegree - 1) := fun ij => by
      by_cases h : ij ∈ (HasAntidiagonal.antidiagonal b : Finset (ℕ × ℕ))
      · obtain ⟨R, h1, h2⟩ := hterm ij h; exact ⟨R, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun hh => absurd hh h⟩
    choose R hReq using hex
    exact ⟨∑ ij ∈ (HasAntidiagonal.antidiagonal b : Finset (ℕ × ℕ)), R ij,
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ij hij => (hReq ij hij).1,
      natDegree_sum_le_of_forall_le _ _ fun ij hij => (hReq ij hij).2⟩


private lemma pow_X_sub_C_dvd_of_hasseDeriv_eq_zero {F : Type*} [CommRing F]
    {Φ : F[X]} {x : F} {M : ℕ} (h : ∀ u < M, (hasseDeriv u Φ).eval x = 0) :
    (X - C x) ^ M ∣ Φ := by
  have hXdvd : X ^ M ∣ taylor x Φ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro u hu; rw [Polynomial.taylor_coeff]; exact h u hu
  obtain ⟨Q, hQ⟩ := hXdvd
  refine ⟨Q.comp (X - C x), ?_⟩
  have hcomp : Φ = (taylor x Φ).comp (X - C x) := by
    rw [Polynomial.taylor_apply]
    simp [Polynomial.comp_assoc, Polynomial.add_comp]
  rw [hcomp, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma hasseDeriv_X_pow_card_mul {F : Type*} [Field F] [Fintype F]
    (j c : ℕ) (hc1 : 1 ≤ c) (hcQ : c < Fintype.card F) :
    hasseDeriv c ((X : F[X]) ^ (j * Fintype.card F)) = 0 := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  ext m
  rw [hasseDeriv_coeff, coeff_X_pow, coeff_zero]
  by_cases heq : m + c = j * Fintype.card F
  · simp only [heq, ite_true, mul_one]
    have hpow : (1 + X : F[X]) ^ Fintype.card F = 1 + X ^ Fintype.card F := by
      rw [hcard]
      simpa using add_pow_char_pow (R := F[X]) (p := ringChar F) (n := n.val) (1 : F[X]) X
    have hpow_j : (1 + X : F[X]) ^ (j * Fintype.card F) = (1 + X ^ Fintype.card F) ^ j := by
      rw [mul_comm, pow_mul, hpow]
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → F[X]),
        (∑ t ∈ s, g t).coeff c = ∑ t ∈ s, (g t).coeff c := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
    have hcoeff_l : ((1 + X : F[X]) ^ (j * Fintype.card F)).coeff c =
        ((j * Fintype.card F).choose c : F) := by
      rw [add_comm, add_pow, hsum_coeff]
      rw [Finset.sum_eq_single c]
      · simp [coeff_X_pow]
      · intro t _ hne; simp [coeff_X_pow, hne.symm]
      · intro hn; exfalso; apply hn; exact Finset.mem_range.mpr (by omega)
    have hcoeff_r : ((1 + X ^ Fintype.card F : F[X]) ^ j).coeff c = 0 := by
      rw [add_comm, add_pow, hsum_coeff]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : c ≠ Fintype.card F * t := by
        cases t with
        | zero => simp; omega
        | succ t => nlinarith
      simp [← pow_mul, coeff_X_pow, hne]
    rw [← hcoeff_l, hpow_j, hcoeff_r]
  · simp [heq]

private lemma stepanov_baseDeg_gap {Q d m M L i₁ j₁ i₂ j₂ : ℕ}
    (hQ_odd : Q % 2 = 1) (hd_odd : d % 2 = 1) (hd_le_Q : d ≤ Q) (hd_lt_Q : d < Q) (hQd_lt : (Q - d) / 2 < Q)
    (hQ_eq : Q = 2 * m + 1) (hL_le : L ≤ (Q - d) / 2 - 1)
    (hi₁ : i₁ < 2) (hi₂ : i₂ < 2)
    (hbase_le : j₁ * Q + (M + i₁ * m) * d ≤ j₂ * Q + (M + i₂ * m) * d)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (j₁ * Q + (M + i₁ * m) * d) + L ≤ j₂ * Q + (M + i₂ * m) * d := by
  have hd2 : d = 2 * ((d - 1) / 2) + 1 := by omega
  have hQ_sub : 2 * ((Q - d) / 2) = Q - d := by omega
  set a : ℕ := (d - 1) / 2
  set b : ℕ := (Q - d) / 2
  have hdm : m * d = a * Q + b := by
    have h2 : 2 * (m * d) = 2 * (a * Q + b) := by
      calc 2 * (m * d) = (2 * m) * d := by ring
        _ = (Q - 1) * d := by rw [show 2 * m = Q - 1 by omega]
        _ = Q * d - d := by rw [Nat.sub_mul, one_mul]
        _ = Q * (2 * a + 1) - d := by rw [← hd2]
        _ = 2 * a * Q + (Q - d) := by
            have : Q * (2 * a + 1) = 2 * a * Q + Q := by ring
            rw [this, Nat.add_sub_assoc hd_le_Q]
        _ = 2 * a * Q + 2 * b := by rw [← hQ_sub]
        _ = 2 * (a * Q + b) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  have hmod_eq : (M + m) * d = M * d + a * Q + b := by
    rw [Nat.add_mul, hdm]; ring
  have hb_pos : 0 < b := by
    have h2 : 2 ≤ Q - d := by
      by_contra hlt
      have h0 : Q - d = 0 ∨ Q - d = 1 := by omega
      rcases h0 with h | h <;> omega
    exact Nat.div_pos h2 (by norm_num)
  have hb_lt : b < Q := hQd_lt
  have hdiff : b ≤ (j₂ * Q + (M + i₂ * m) * d) - (j₁ * Q + (M + i₁ * m) * d) := by
    have hM_le : M * d ≤ (M + m) * d := Nat.mul_le_mul_right d (Nat.le_add_right _ _)
    have hi1c : i₁ = 0 ∨ i₁ = 1 := by omega
    have hi2c : i₂ = 0 ∨ i₂ = 1 := by omega
    rcases hi1c with rfl | rfl <;> rcases hi2c with rfl | rfl
    · have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      simp only [zero_mul, add_zero] at hbase_le ⊢
      have hjlt : j₁ < j₂ := by
        by_contra hge; push Not at hge
        have : j₂ + 1 ≤ j₁ := Nat.lt_of_le_of_ne hge hjne.symm
        have := Nat.mul_le_mul_right Q this
        have : j₂ * Q + Q ≤ j₁ * Q := by linarith
        omega
      have h1 : (j₁ + 1) * Q ≤ j₂ * Q := Nat.mul_le_mul_right Q hjlt
      have h2 : j₁ * Q + Q ≤ j₂ * Q := by linarith
      have h3 : Q ≤ j₂ * Q + M * d - (j₁ * Q + M * d) := by omega
      omega
    · simp only [zero_mul, one_mul, add_zero] at hbase_le ⊢
      have hle : j₁ ≤ j₂ + a := by
        by_contra hgt; push Not at hgt
        have hmul : (j₂ + a + 1) * Q ≤ j₁ * Q := Nat.mul_le_mul_right Q hgt
        have hsum : (j₂ + a + 1) * Q = j₂ * Q + a * Q + Q := by ring
        rw [hmod_eq] at hbase_le; omega
      have hmul : (j₂ + a - j₁) * Q + j₁ * Q = j₂ * Q + a * Q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]; ring
      rw [hmod_eq]; omega
    · simp only [zero_mul, one_mul, add_zero] at hbase_le ⊢
      have hlt : j₁ + a < j₂ := by
        by_contra hge; push Not at hge
        have hmul : j₂ * Q ≤ (j₁ + a) * Q := Nat.mul_le_mul_right Q hge
        have hsum : (j₁ + a) * Q = j₁ * Q + a * Q := by ring
        rw [hmod_eq] at hbase_le; omega
      have hmul : (j₁ + a + 1) * Q ≤ j₂ * Q := Nat.mul_le_mul_right Q hlt
      have hsum : (j₁ + a + 1) * Q = j₁ * Q + a * Q + Q := by ring
      rw [hmod_eq]; omega
    · have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      simp only [one_mul] at hbase_le ⊢
      have hjlt : j₁ < j₂ := by
        by_contra hge; push Not at hge
        have : j₂ + 1 ≤ j₁ := Nat.lt_of_le_of_ne hge hjne.symm
        have := Nat.mul_le_mul_right Q this
        have : j₂ * Q + Q ≤ j₁ * Q := by linarith
        omega
      have h1 : (j₁ + 1) * Q ≤ j₂ * Q := Nat.mul_le_mul_right Q hjlt
      have h2 : j₁ * Q + Q ≤ j₂ * Q := by linarith
      have h3 : Q ≤ j₂ * Q + (M + m) * d - (j₁ * Q + (M + m) * d) := by omega
      omega
  omega

private lemma stepanov_arith_bound {S Q d m sQ : ℕ}
    (hd3 : 3 ≤ d) (hQ_eq : Q = 2 * m + 1) (hsQ_ge : 32 * d ≤ sQ)
    (hsQ_sq_le : sQ * sQ ≤ Q) (hQ_lt_sq : Q < (sQ + 1) * (sQ + 1))
    (hcard : S * (2 * sQ - (16 * d + 12)) ≤
      sQ * Q + d * m + d * (2 * sQ - (16 * d + 12)) + Q / 4) :
    (S : ℝ) ≤ (Q : ℝ) / 2 + (16 * d : ℝ) * Real.sqrt Q := by
  set K : ℕ := 16 * d + 12
  set M : ℕ := 2 * sQ - K
  have hM_pos : 1 ≤ M := by omega
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hsQ_le_sqrt : (sQ : ℝ) ≤ Real.sqrt Q :=
    (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by rw [sq]; exact_mod_cast hsQ_sq_le)
  have hQ_le_sqrt : (Q : ℝ) ≤ ((sQ : ℝ) + 1) ^ 2 := by
    have : Q ≤ (sQ + 1) ^ 2 := by rw [sq]; exact hQ_lt_sq.le
    exact_mod_cast this
  have hsQr : (32 : ℝ) * (d : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_ge
  have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hKr : (K : ℝ) = 16 * (d : ℝ) + 12 := by exact_mod_cast rfl
  have hM_eq_r : (M : ℝ) = 2 * (sQ : ℝ) - (K : ℝ) := by
    have hmk : M + K = 2 * sQ := by simp only [M]; omega
    have : (M : ℝ) + (K : ℝ) = 2 * (sQ : ℝ) := by exact_mod_cast hmk
    linarith
  have h1 : 2 * (S : ℝ) * (M : ℝ) ≤
      (2 * (sQ : ℝ) + (d : ℝ)) * (Q : ℝ) + 2 * (d : ℝ) * (M : ℝ) + (Q : ℝ) / 2 := by
    have hn : (S : ℝ) * (M : ℝ) ≤
        (sQ : ℝ) * (Q : ℝ) + (d : ℝ) * (m : ℝ) + (d : ℝ) * (M : ℝ) + ((Q / 4 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hm_le : 2 * (m : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ Q)
    have hL_le : 4 * ((Q / 4 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.mul_div_le Q 4)
    have hdm : 2 * (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * (Q : ℝ) := by
      calc 2 * (d : ℝ) * (m : ℝ) = (d : ℝ) * (2 * (m : ℝ)) := by ring
        _ ≤ (d : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg d)
    linarith
  have hgap : (K : ℝ) * (Q : ℝ) + (d : ℝ) * (Q : ℝ) + 2 * (d : ℝ) * (M : ℝ) + (Q : ℝ) / 2 ≤
      (32 * d : ℝ) * (M : ℝ) * Real.sqrt Q := by
    have hsQ_pos : (96 : ℝ) ≤ (sQ : ℝ) := by linarith
    have hK_ub : (K : ℝ) ≤ 20 * (d : ℝ) := by linarith
    have hM_lb : (1.3 : ℝ) * (sQ : ℝ) ≤ (M : ℝ) := by linarith
    have hM_ub : (M : ℝ) ≤ 2 * (sQ : ℝ) := by linarith
    have hQ_sq : (Q : ℝ) ≤ (1.03 : ℝ) * (sQ : ℝ) ^ 2 := by
      have hsq1 : ((sQ : ℝ) + 1) ^ 2 = (sQ : ℝ) ^ 2 + 2 * (sQ : ℝ) + 1 := by ring
      have hsq2 : 2 * (sQ : ℝ) + 1 ≤ (0.03 : ℝ) * (sQ : ℝ) ^ 2 := by nlinarith
      linarith
    have hLHS : (K : ℝ) * (Q : ℝ) + (d : ℝ) * (Q : ℝ) + 2 * (d : ℝ) * (M : ℝ) + (Q : ℝ) / 2 ≤
        (23 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 := by
      have ht1 : (K : ℝ) * (Q : ℝ) + (d : ℝ) * (Q : ℝ) ≤ (21 : ℝ) * (d : ℝ) * (Q : ℝ) := by
        have : (K : ℝ) + (d : ℝ) ≤ 21 * (d : ℝ) := by linarith
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg Q)
      have ht2 : (Q : ℝ) / 2 ≤ (0.5 : ℝ) * (d : ℝ) * (Q : ℝ) := by nlinarith
      have ht3 : 2 * (d : ℝ) * (M : ℝ) ≤ (0.1 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 := by nlinarith
      have ht4 : (21.5 : ℝ) * (d : ℝ) * (Q : ℝ) ≤ (22.2 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 := by
        calc (21.5 : ℝ) * (d : ℝ) * (Q : ℝ)
            ≤ (21.5 : ℝ) * (d : ℝ) * ((1.03 : ℝ) * (sQ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hQ_sq (by positivity)
          _ = (22.145 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 := by ring
          _ ≤ (22.2 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 := by
              have : (0 : ℝ) ≤ (d : ℝ) * (sQ : ℝ) ^ 2 := by positivity
              linarith
      linarith
    have hRHS : (23 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 ≤ (32 * d : ℝ) * (M : ℝ) * (sQ : ℝ) := by
      have h1r : (32 * d : ℝ) * ((1.3 : ℝ) * (sQ : ℝ)) * (sQ : ℝ) ≤
          (32 * d : ℝ) * (M : ℝ) * (sQ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_lb (by positivity))
          (Nat.cast_nonneg sQ)
      have h2r : (23 : ℝ) * (d : ℝ) * (sQ : ℝ) ^ 2 ≤
          (32 * d : ℝ) * ((1.3 : ℝ) * (sQ : ℝ)) * (sQ : ℝ) := by
        have : (0 : ℝ) ≤ (d : ℝ) * (sQ : ℝ) ^ 2 := by positivity
        linarith
      exact le_trans h2r h1r
    exact le_trans (le_trans hLHS hRHS) (mul_le_mul_of_nonneg_left hsQ_le_sqrt (by positivity))
  have hreal_bound : 2 * (S : ℝ) * (M : ℝ) ≤
      (M : ℝ) * ((Q : ℝ) + (32 * d : ℝ) * Real.sqrt Q) := by
    have hMK : (M : ℝ) * (Q : ℝ) = 2 * (sQ : ℝ) * (Q : ℝ) - (K : ℝ) * (Q : ℝ) := by
      rw [hM_eq_r]; ring
    have htmp : (2 * (sQ : ℝ) + (d : ℝ)) * (Q : ℝ) + 2 * (d : ℝ) * (M : ℝ) + (Q : ℝ) / 2 ≤
        (M : ℝ) * ((Q : ℝ) + (32 * d : ℝ) * Real.sqrt Q) := by
      rw [mul_add, hMK]; linarith [hgap]
    exact le_trans h1 htmp
  have hdiv := le_of_mul_le_mul_right
    (by linarith : (2 * (S : ℝ)) * (M : ℝ) ≤ ((Q : ℝ) + (32 * d : ℝ) * Real.sqrt Q) * (M : ℝ))
    hM_rpos
  linarith

/-- **Stepanov's Upper Bound**: for any finite field `F` of odd cardinality `Q`, monic `f : F[X]`
of odd degree `d ≥ 3`, and `σ ∈ {1, -1}`,
`#{x ∈ F : f(x)^{(Q-1)/2} = σ} ≤ Q / 2 + 16 * d * √Q`. -/
theorem stepanov_count_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hd_odd : f.natDegree % 2 = 1)
    (hd3 : 3 ≤ f.natDegree) {σ : F} (_hσ : σ = 1 ∨ σ = -1) :
    ((Finset.univ.filter (fun x : F => f.eval x ^ ((Fintype.card F - 1) / 2) = σ)).card : ℝ) ≤
      (Fintype.card F : ℝ) / 2 + (16 * f.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  set Q := Fintype.card F
  set d := f.natDegree
  set m := (Q - 1) / 2
  have hQ_odd : Q % 2 = 1 := card_odd_of_ringChar_ne_two hF
  have hQ_eq : Q = 2 * m + 1 := by omega
  by_cases hQ_small : Q ≤ (32 * d) ^ 2
  · have hcard_le :
        ((Finset.univ.filter (fun x : F => f.eval x ^ m = σ)).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have hsqrt_le : Real.sqrt Q ≤ (32 * d : ℝ) := by
      calc Real.sqrt Q ≤ Real.sqrt ((32 * d : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hQ_small)
        _ = (32 * d : ℝ) := Real.sqrt_sq (by positivity)
    have hQ_le : (Q : ℝ) ≤ (32 * d : ℝ) * Real.sqrt Q := by
      calc (Q : ℝ) = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
        _ ≤ (32 * d : ℝ) * Real.sqrt Q := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    linarith
  push Not at hQ_small
  let sQ : ℕ := Nat.sqrt Q
  have hsQ_sq_le : sQ * sQ ≤ Q := Nat.sqrt_le Q
  have hQ_lt_sq : Q < (sQ + 1) * (sQ + 1) := Nat.lt_succ_sqrt Q
  have hsQ_ge : 32 * d ≤ sQ := by
    have : 32 * d < sQ + 1 := by by_contra h; push Not at h; nlinarith
    omega
  let J : ℕ := sQ
  let L : ℕ := Q / 4
  let K : ℕ := 16 * d + 12
  let M : ℕ := 2 * J - K
  have hM_pos : 1 ≤ M := by omega
  have hL_pos : 1 ≤ L := Nat.div_pos (by nlinarith : 4 ≤ Q) (by norm_num)
  have hM_le_Q : M ≤ Q := le_trans (Nat.sub_le _ _) (by nlinarith : 2 * sQ ≤ Q)
  have hJ_pos : 1 ≤ J := by omega
  have hdisjoint : L + d * M < (Q - d) / 2 := by
    have h1 : 4 * L ≤ Q := Nat.mul_div_le Q 4
    have h2 : M ≤ 2 * sQ := Nat.sub_le _ _
    have h3 : d * M ≤ 2 * d * sQ := by
      calc d * M ≤ d * (2 * sQ) := Nat.mul_le_mul_left d h2
        _ = 2 * d * sQ := by ring
    have h4 : 32 * d * sQ ≤ Q := by
      calc 32 * d * sQ ≤ sQ * sQ := Nat.mul_le_mul_right sQ hsQ_ge
        _ ≤ Q := hsQ_sq_le
    have h5 : 16 * (L + d * M) ≤ 5 * Q := by
      have h16L : 16 * L ≤ 4 * Q := by
        calc 16 * L = 4 * (4 * L) := by ring
          _ ≤ 4 * Q := Nat.mul_le_mul_left 4 h1
      have h16dM : 16 * (d * M) ≤ Q := by
        calc 16 * (d * M) ≤ 16 * (2 * d * sQ) := Nat.mul_le_mul_left 16 h3
          _ = 32 * d * sQ := by ring
          _ ≤ Q := h4
      omega
    have h6 : 16 * d < Q := by calc 16 * d < (32 * d) ^ 2 := by nlinarith
                                _ < Q := hQ_small
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega))
  choose R0 hR0 using fun b : Fin M => hasseDeriv_pow_factor f M b.val (by omega)
  choose R1 hR1 using fun b : Fin M => hasseDeriv_pow_factor f (M + m) b.val (by omega)
  let D_eq : ℕ := J + L + M * d
  let coeffToPoly (v : Fin 2 × Fin J × Fin L → F) (i : Fin 2) (j : Fin J) : F[X] :=
    ∑ l : Fin L, C (v (i, j, l)) * X ^ l.val
  let Fpoly (v : Fin 2 × Fin J × Fin L → F) (u : Fin M) : F[X] :=
    ∑ j : Fin J, X ^ j.val *
      ∑ i : Fin 2, (σ ^ i.val) •
        ∑ a ∈ Finset.range (u.val + 1),
          hasseDeriv a (coeffToPoly v i j) * f ^ a *
            (if i.val = 0 then R0 ⟨u.val - a, by omega⟩ else R1 ⟨u.val - a, by omega⟩)
  let T : (Fin 2 × Fin J × Fin L → F) →ₗ[F] (Fin M × Fin D_eq → F) :=
    { toFun := fun v p => (Fpoly v p.1).coeff p.2.val
      map_add' := fun v₁ v₂ => by
        ext p
        have hc : ∀ i j, coeffToPoly (v₁ + v₂) i j = coeffToPoly v₁ i j + coeffToPoly v₂ i j :=
          fun i j => by simp [coeffToPoly, Finset.sum_add_distrib, add_mul]
        have hf_add : Fpoly (v₁ + v₂) p.1 = Fpoly v₁ p.1 + Fpoly v₂ p.1 := by
          simp only [Fpoly, hc, map_add, add_mul, smul_add, Finset.sum_add_distrib, mul_add]
        simp [hf_add]
      map_smul' := fun c v => by
        ext p
        have hc : ∀ i j, coeffToPoly (c • v) i j = c • coeffToPoly v i j := fun i j => by
          simp only [coeffToPoly, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Polynomial.smul_eq_C_mul, map_mul, mul_assoc]
        have hf_smul : Fpoly (c • v) p.1 = c • Fpoly v p.1 := by
          dsimp only [Fpoly]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_smul_comm]; congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm, ← smul_smul]; congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hc i j, map_smul, smul_mul_assoc, smul_mul_assoc]
        simp [hf_smul] }
  have hfinrank_lt :
      Module.finrank F (Fin M × Fin D_eq → F) <
        Module.finrank F (Fin 2 × Fin J × Fin L → F) := by
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    have hK_eq : 2 * J - M = K := by omega
    have hL_ge : Q - 3 ≤ 4 * L := by omega
    have hdiff : 2 * J * L - M * L = K * L := by rw [← Nat.sub_mul, hK_eq]
    have hKL : M * (J + M * d) < K * L := by
      have hM2 : M ≤ 2 * sQ := Nat.sub_le _ _
      have h1 : M * (J + M * d) ≤ (4 * d + 2) * Q := by
        calc M * (J + M * d) ≤ (2 * sQ) * (sQ + (2 * sQ) * d) :=
              Nat.mul_le_mul hM2 (Nat.add_le_add_left (Nat.mul_le_mul_right d hM2) J)
          _ = (4 * d + 2) * (sQ * sQ) := by ring
          _ ≤ (4 * d + 2) * Q := Nat.mul_le_mul_left _ hsQ_sq_le
      have h2 : (4 * d + 3) * (Q - 3) ≤ K * L := by
        rw [show K * L = (4 * d + 3) * (4 * L) by simp [K]; ring]
        exact Nat.mul_le_mul_left _ hL_ge
      have h3 : 12 * d + 9 < Q := by calc 12 * d + 9 < (32 * d) ^ 2 := by nlinarith
                                      _ < Q := hQ_small
      have h4 : (4 * d + 2) * Q < (4 * d + 3) * (Q - 3) := by zify [show 3 ≤ Q by omega]; nlinarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h4 h2)
    have hML_le : M * L ≤ 2 * J * L := Nat.mul_le_mul_right _ (by omega)
    have hsum : M * (J + L + M * d) = M * L + M * (J + M * d) := by ring
    rw [hsum]
    have h2 : M * L + M * (J + M * d) < M * L + K * L := Nat.add_lt_add_left hKL (M * L)
    have h3 : M * L + K * L = 2 * J * L := by rw [← hdiff, Nat.add_sub_cancel' hML_le]
    rw [h3] at h2; linarith
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfinrank_lt)
  have hdeg_c : ∀ i j, (coeffToPoly v i j).natDegree < L := fun i j => by
    have hle : (coeffToPoly v i j).natDegree ≤ L - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun l _ =>
        le_trans (natDegree_C_mul_le _ _) (by simpa using (show l.val ≤ L - 1 by omega))
    omega
  have hF_zero : ∀ u : Fin M, Fpoly v u = 0 := fun u => by
    have hdeg_F : (Fpoly v u).natDegree < D_eq := by
      have hle : (Fpoly v u).natDegree ≤ D_eq - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun j _ =>
          le_trans natDegree_mul_le (by
            have hxj : (X ^ j.val : F[X]).natDegree ≤ J - 1 := by
              simpa [natDegree_X_pow] using (show j.val ≤ J - 1 by omega)
            have hin : (∑ i : Fin 2, (σ ^ i.val) •
                ∑ a ∈ Finset.range (u.val + 1),
                  hasseDeriv a (coeffToPoly v i j) * f ^ a *
                    (if i.val = 0 then R0 ⟨u.val - a, by omega⟩
                     else R1 ⟨u.val - a, by omega⟩)).natDegree ≤ L - 1 + M * d :=
              natDegree_sum_le_of_forall_le _ _ fun i _ =>
                le_trans (natDegree_smul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun a ha => by
                  have ha_le : a ≤ u.val := by have := Finset.mem_range.mp ha; omega
                  have hci : (coeffToPoly v i j).natDegree ≤ L - 1 := by have := hdeg_c i j; omega
                  have hd_hc := le_trans (natDegree_hasseDeriv_le (coeffToPoly v i j) a)
                    (Nat.sub_le_sub_right hci a)
                  have hd_R : (if i.val = 0 then R0 ⟨u.val - a, by omega⟩
                      else R1 ⟨u.val - a, by omega⟩).natDegree ≤ (u.val - a) * (d - 1) := by
                    split_ifs
                    · exact (hR0 ⟨u.val - a, by omega⟩).2
                    · exact (hR1 ⟨u.val - a, by omega⟩).2
                  refine le_trans natDegree_mul_le
                    (le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_)
                  have hd_fa : (f ^ a).natDegree ≤ a * d := natDegree_pow_le
                  have hR_le : (u.val - a) * (d - 1) ≤ (u.val - a) * d :=
                    Nat.mul_le_mul_left _ (by omega)
                  have hu_le : u.val ≤ M := u.isLt.le
                  calc (hasseDeriv a (coeffToPoly v i j)).natDegree + (f ^ a).natDegree +
                          (if i.val = 0 then R0 ⟨u.val - a, by omega⟩ else R1 ⟨u.val - a, by omega⟩).natDegree
                      ≤ (L - 1 - a) + a * d + (u.val - a) * d :=
                        Nat.add_le_add (Nat.add_le_add hd_hc hd_fa) (le_trans hd_R hR_le)
                    _ ≤ (L - 1) + u.val * d := by
                        have : a * d + (u.val - a) * d = u.val * d := by
                          rw [← Nat.add_mul, Nat.add_sub_cancel' ha_le]
                        omega
                    _ ≤ (L - 1) + M * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hu_le) _)
            have htot : J - 1 + (L - 1 + M * d) ≤ D_eq - 1 := by
              change J - 1 + (L - 1 + M * d) ≤ J + L + M * d - 1; omega
            exact le_trans (Nat.add_le_add hxj hin) htot)
      have : 1 ≤ D_eq := by simp only [D_eq]; omega
      omega
    ext k; rw [coeff_zero]
    by_cases hk : k < D_eq
    · have hker_u : T v = 0 := LinearMap.mem_ker.mp hv_ker
      exact congrFun hker_u (u, ⟨k, hk⟩)
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_F (by omega))
  let Φ : F[X] :=
    ∑ j : Fin J, ∑ i : Fin 2, coeffToPoly v i j * f ^ (M + i.val * m) * X ^ (j.val * Q)
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    apply hv_ne; ext ⟨i₀, j₀, l₀⟩
    by_contra hl₀
    have hc_ne : coeffToPoly v i₀ j₀ ≠ 0 := fun hc0 => by
      have := congrArg (fun p : F[X] => p.coeff l₀.val) hc0
      have hsc : (coeffToPoly v i₀ j₀).coeff l₀.val = v (i₀, j₀, l₀) := by
        change (Polynomial.lcoeff F l₀.val) (∑ l : Fin L, C (v (i₀, j₀, l)) * X ^ l.val) = _
        rw [map_sum, Finset.sum_eq_single l₀]
        · simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
        · intro l _ hne
          simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow,
            show l₀.val ≠ l.val from fun h => hne (Fin.ext h.symm)]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [hsc] at this; exact hl₀ this
    let active : Finset (Fin 2 × Fin J) :=
      Finset.univ.filter (fun ij => coeffToPoly v ij.1 ij.2 ≠ 0)
    have hactive_ne : active.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩⟩
    let baseDeg (ij : Fin 2 × Fin J) : ℕ := ij.2.val * Q + (M + ij.1.val * m) * d
    obtain ⟨ij_max, hmax_mem, hmax_eq⟩ := Finset.exists_max_image active baseDeg hactive_ne
    let t : F[X] := coeffToPoly v ij_max.1 ij_max.2 * f ^ (M + ij_max.1.val * m) *
      X ^ (ij_max.2.val * Q)
    have ht_ne : t ≠ 0 := mul_ne_zero
      (mul_ne_zero (Finset.mem_filter.mp hmax_mem).2 (hf.pow _).ne_zero)
      (pow_ne_zero _ X_ne_zero)
    have ht_deg : baseDeg ij_max ≤ t.natDegree := by
      rw [natDegree_mul (mul_ne_zero (Finset.mem_filter.mp hmax_mem).2 (hf.pow _).ne_zero)
            (pow_ne_zero _ X_ne_zero),
          natDegree_mul (Finset.mem_filter.mp hmax_mem).2 (hf.pow _).ne_zero,
          hf.natDegree_pow, natDegree_X_pow]
      dsimp only [baseDeg, d]; linarith
    have hother_lt : ∀ ij ∈ active, ij ≠ ij_max →
        (coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q)).natDegree <
          baseDeg ij_max := by
      intro ij hij hne_ij
      have hbase_le : baseDeg ij ≤ baseDeg ij_max := hmax_eq ij hij
      have hgap : baseDeg ij + L ≤ baseDeg ij_max :=
        stepanov_baseDeg_gap hQ_odd hd_odd
          (by calc d ≤ (32 * d) ^ 2 := by nlinarith
                _ ≤ Q := hQ_small.le)
          (by calc d < (32 * d) ^ 2 := by nlinarith
                _ < Q := hQ_small)
          (by omega) hQ_eq (by omega) ij.1.isLt ij_max.1.isLt hbase_le
          (fun heq => hne_ij (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))))
      calc (coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q)).natDegree
          ≤ (coeffToPoly v ij.1 ij.2).natDegree + (M + ij.1.val * m) * d + ij.2.val * Q := by
            refine le_trans natDegree_mul_le ?_
            gcongr
            · refine le_trans natDegree_mul_le ?_; gcongr; exact natDegree_pow_le
            · exact natDegree_X_pow_le _
        _ = (coeffToPoly v ij.1 ij.2).natDegree + baseDeg ij := by simp only [baseDeg]; ring
        _ < baseDeg ij_max := by have := hdeg_c ij.1 ij.2; omega
    have hcoeff_zero : Φ.coeff t.natDegree = 0 := by rw [hΦ0, coeff_zero]
    have hsum_eq : Φ = ∑ ij ∈ active,
        coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q) := by
      have h1 : Φ = ∑ ij : Fin 2 × Fin J,
          coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q) := by
        rw [Fintype.sum_prod_type]; simp only [Φ]; exact Finset.sum_comm
      rw [h1]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hna => ?_
      have hc0 : coeffToPoly v ij.1 ij.2 = 0 := by
        by_contra hne; exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [hc0]
    have hcs : (∑ ij ∈ active, coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q)).coeff t.natDegree =
        ∑ ij ∈ active, (coeffToPoly v ij.1 ij.2 * f ^ (M + ij.1.val * m) * X ^ (ij.2.val * Q)).coeff t.natDegree := by
      change (Polynomial.lcoeff F t.natDegree) _ = _; rw [map_sum]; rfl
    rw [hsum_eq, hcs, Finset.sum_eq_single ij_max] at hcoeff_zero
    · exact leadingCoeff_ne_zero.mpr ht_ne hcoeff_zero
    · intro ij hij hne_ij
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hother_lt ij hij hne_ij) ht_deg)
    · intro hn; exact absurd hmax_mem hn
  set Sσ := Finset.univ.filter (fun x : F => f.eval x ^ m = σ)
  have hroot_dvd : ∀ x ∈ Sσ, (X - C x) ^ M ∣ Φ := fun x hx => by
    have hfxm : f.eval x ^ m = σ := (Finset.mem_filter.mp hx).2
    have hxQ : x ^ Q = x := FiniteField.pow_card x
    refine pow_X_sub_C_dvd_of_hasseDeriv_eq_zero fun u hu => ?_
    have hHD : hasseDeriv u Φ =
        ∑ j : Fin J, X ^ (j.val * Q) *
          ∑ i : Fin 2, f ^ (M - u + i.val * m) *
            ∑ a ∈ Finset.range (u + 1),
              hasseDeriv a (coeffToPoly v i j) * f ^ a *
                (if i.val = 0 then R0 ⟨u - a, by omega⟩ else R1 ⟨u - a, by omega⟩) := by
      simp only [Φ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hasseDeriv_mul, Finset.sum_eq_single (u, 0)]
      · simp only [hasseDeriv_zero', mul_comm (X ^ (j.val * Q))]
        rw [hasseDeriv_mul]
        have hbij_u : ∑ pq ∈ (HasAntidiagonal.antidiagonal u : Finset (ℕ × ℕ)),
              hasseDeriv pq.1 (coeffToPoly v i j) * hasseDeriv pq.2 (f ^ (M + i.val * m)) =
            ∑ a ∈ Finset.range (u + 1),
              hasseDeriv a (coeffToPoly v i j) * hasseDeriv (u - a) (f ^ (M + i.val * m)) := by
          symm
          refine Finset.sum_bij (fun a _ => (a, u - a))
            (fun a ha => HasAntidiagonal.mem_antidiagonal.mpr (by
              have := Finset.mem_range.mp ha; omega))
            (fun _ _ _ _ h => congrArg Prod.fst h)
            (fun pq hpq => by
              have hsum := HasAntidiagonal.mem_antidiagonal.mp hpq
              exact ⟨pq.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩)
            (fun _ _ => rfl)
        rw [hbij_u, Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ u := by have := Finset.mem_range.mp ha; omega
        fin_cases i
        · simp only [zero_mul, add_zero, ite_true]
          rw [(hR0 ⟨u - a, by omega⟩).1, show M - (u - a) = (M - u) + a by omega, pow_add]; ring
        · simp only [one_mul, show (1 : ℕ) ≠ 0 by omega, ite_false]
          rw [(hR1 ⟨u - a, by omega⟩).1, show M + m - (u - a) = (M - u + m) + a by omega, pow_add]
          ring
      · intro pq hpq hne
        have hsum : pq.1 + pq.2 = u := HasAntidiagonal.mem_antidiagonal.mp hpq
        have hc_pos : 1 ≤ pq.2 := by
          by_contra h0; apply hne; exact Prod.ext (by omega) (by omega)
        rw [hasseDeriv_X_pow_card_mul j.val pq.2 hc_pos
          (lt_of_le_of_lt (show pq.2 ≤ u by omega) (lt_of_lt_of_le hu hM_le_Q)), mul_zero]
      · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
    rw [hHD, Polynomial.eval_finsetSum]
    have heval : ∑ j : Fin J,
        (X ^ (j.val * Q) * ∑ i : Fin 2, f ^ (M - u + i.val * m) *
          ∑ a ∈ Finset.range (u + 1),
            hasseDeriv a (coeffToPoly v i j) * f ^ a *
              (if i.val = 0 then R0 ⟨u - a, by omega⟩ else R1 ⟨u - a, by omega⟩)).eval x =
        f.eval x ^ (M - u) * (Fpoly v ⟨u, hu⟩).eval x := by
      dsimp only [Fpoly]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [eval_mul, eval_pow, eval_X, Polynomial.eval_finsetSum, eval_smul, smul_eq_mul]
      rw [show x ^ (j.val * Q) = x ^ j.val by rw [mul_comm, pow_mul, hxQ]]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, mul_comm i.val m, pow_mul, hfxm]; ring
    rw [heval, hF_zero ⟨u, hu⟩, eval_zero, mul_zero]
  have hprod_dvd : (∏ x ∈ Sσ, (X - C x) ^ M) ∣ Φ :=
    Finset.prod_dvd_of_coprime
      (fun x _ y _ hne => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow) hroot_dvd
  have hdeg_lb : Sσ.card * M ≤ Φ.natDegree := by
    have hd := Polynomial.natDegree_le_of_dvd hprod_dvd hΦ_ne
    have hpd : (∏ x ∈ Sσ, (X - C x) ^ M).natDegree = Sσ.card * M := by
      rw [Polynomial.natDegree_prod _ _ (fun x _ => pow_ne_zero M (Polynomial.X_sub_C_ne_zero x))]
      simp [Polynomial.natDegree_pow]
    omega
  have hdeg_ub : Φ.natDegree ≤ (J - 1) * Q + (M + m) * d + (L - 1) :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      natDegree_sum_le_of_forall_le _ _ fun i _ => by
        have hc : (coeffToPoly v i j).natDegree ≤ L - 1 := by have := hdeg_c i j; omega
        have hfpow : (f ^ (M + i.val * m)).natDegree ≤ (M + m) * d :=
          le_trans natDegree_pow_le (Nat.mul_le_mul_right d (by fin_cases i <;> simp))
        have hxp : (X ^ (j.val * Q) : F[X]).natDegree ≤ (J - 1) * Q :=
          le_trans (natDegree_X_pow_le _) (Nat.mul_le_mul_right Q (by omega))
        calc (coeffToPoly v i j * f ^ (M + i.val * m) * X ^ (j.val * Q)).natDegree
            ≤ (coeffToPoly v i j).natDegree + (f ^ (M + i.val * m)).natDegree +
                (X ^ (j.val * Q) : F[X]).natDegree :=
              le_trans natDegree_mul_le (Nat.add_le_add_right natDegree_mul_le _)
          _ ≤ (J - 1) * Q + (M + m) * d + (L - 1) := by omega
  have hcard_nat : Sσ.card * M ≤ J * Q + d * m + d * M + L := by
    have hJ1 : (J - 1) * Q ≤ J * Q := Nat.mul_le_mul_right Q (Nat.sub_le J 1)
    have hMm : (M + m) * d = d * M + d * m := by ring
    calc Sσ.card * M ≤ Φ.natDegree := hdeg_lb
      _ ≤ (J - 1) * Q + (M + m) * d + (L - 1) := hdeg_ub
      _ ≤ J * Q + d * m + d * M + L := by omega
  exact stepanov_arith_bound hd3 hQ_eq hsQ_ge hsQ_sq_le hQ_lt_sq hcard_nat

/-- **Stepanov character-sum bound (odd degree `d ≥ 3`)**. -/
theorem stepanov_char_sum_le_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hd_odd : f.natDegree % 2 = 1)
    (hd3 : 3 ≤ f.natDegree) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((32 * f.natDegree + 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  set Q := Fintype.card F
  set m := (Q - 1) / 2
  by_cases hQ_small : Q ≤ f.natDegree ^ 2
  · have htriv : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (Q : ℝ) := by
      calc |∑ x : F, (quadraticChar F (f.eval x) : ℝ)|
          ≤ ∑ x : F, |(quadraticChar F (f.eval x) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : F, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            by_cases h0 : f.eval x = 0
            · simp [h0]
            · rcases quadraticChar_dichotomy h0 with h | h <;> simp [h]
        _ = (Q : ℝ) := by simp [Q]
    have hsqrt_le : Real.sqrt Q ≤ (f.natDegree : ℝ) := by
      calc Real.sqrt Q ≤ Real.sqrt ((f.natDegree : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hQ_small)
        _ = (f.natDegree : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    calc |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (Q : ℝ) := htriv
      _ = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
      _ ≤ (f.natDegree : ℝ) * Real.sqrt Q :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ ≤ ((32 * f.natDegree + 1 : ℕ) : ℝ) * Real.sqrt Q := by
          gcongr; linarith
  push Not at hQ_small
  set S1 := Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)
  set Sm := Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = -1)
  set S0 := Finset.univ.filter (fun x : F => f.eval x = 0)
  have hS1_ub : (S1.card : ℝ) ≤ (Q : ℝ) / 2 + (16 * f.natDegree : ℝ) * Real.sqrt Q := by
    have : S1 = Finset.univ.filter (fun x : F => f.eval x ^ m = 1) := by
      ext x; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; exact quadraticChar_eq_one_iff_pow hF
    rw [this]; exact stepanov_count_le hF hf hd_odd hd3 (Or.inl rfl)
  have hSm_ub : (Sm.card : ℝ) ≤ (Q : ℝ) / 2 + (16 * f.natDegree : ℝ) * Real.sqrt Q := by
    have : Sm = Finset.univ.filter (fun x : F => f.eval x ^ m = -1) := by
      ext x; simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]; exact quadraticChar_eq_neg_one_iff_pow hF
    rw [this]; exact stepanov_count_le hF hf hd_odd hd3 (Or.inr rfl)
  have hpart : S1.card + Sm.card + S0.card = Q := by
    have h1 : ∀ x : F, (if quadraticChar F (f.eval x) = 1 then 1 else 0) +
        (if quadraticChar F (f.eval x) = -1 then 1 else 0) +
        (if f.eval x = 0 then 1 else 0) = 1 := fun x => by
      by_cases h0 : f.eval x = 0
      · simp [h0]
      · rcases quadraticChar_dichotomy h0 with h | h <;> simp [h, h0]
    have := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl fun x _ => h1 x
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at this
    exact this
  have hsum_eq : ∑ x : F, (quadraticChar F (f.eval x) : ℝ) = (S1.card : ℝ) - (Sm.card : ℝ) := by
    have h1 : ∀ x : F, (quadraticChar F (f.eval x) : ℝ) =
        (if quadraticChar F (f.eval x) = 1 then (1 : ℝ) else 0) -
        (if quadraticChar F (f.eval x) = -1 then (1 : ℝ) else 0) := fun x => by
      by_cases h0 : f.eval x = 0
      · simp [h0]
      · rcases quadraticChar_dichotomy h0 with h | h <;> simp [h]
    simp_rw [h1]; rw [Finset.sum_sub_distrib]; simp [S1, Sm, Finset.sum_boole]
  have hS0_le : (S0.card : ℝ) ≤ Real.sqrt Q := by
    have hS0_d : S0.card ≤ f.natDegree := by
      have hsub : S0 ⊆ f.roots.toFinset := fun x hx =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf.ne_zero).mpr (Finset.mem_filter.mp hx).2)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f))
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast le_trans (Nat.pow_le_pow_left hS0_d 2) hQ_small.le
  rw [hsum_eq, abs_le]
  have hpart_r : (S1.card : ℝ) + (Sm.card : ℝ) + (S0.card : ℝ) = (Q : ℝ) := by
    exact_mod_cast hpart
  push_cast; constructor <;> linarith

/-- Clean version with `Squarefree f`: `g(t) = (h.coeff 0)⁻¹ * h.reverse(t)` is monic of odd degree `d - 1`. -/
theorem stepanov_char_sum_le_even_sf_of_root {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f)
    (hd_even : f.natDegree % 2 = 0) (hd4 : 4 ≤ f.natDegree) {a : F} (ha : f.eval a = 0) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((32 * f.natDegree + 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  set d := f.natDegree
  let fs : F[X] := taylor a f
  have hfs_monic : fs.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]; exact hf.leadingCoeff
  have hfs_deg : fs.natDegree = d := Polynomial.natDegree_taylor f a
  have hfs0 : fs.eval 0 = 0 := by simp [fs, Polynomial.taylor_eval, ha]
  obtain ⟨h, hh_eq⟩ := Polynomial.X_dvd_iff.mpr
    (show fs.coeff 0 = 0 by rwa [Polynomial.coeff_zero_eq_eval_zero])
  have hh_monic : h.Monic := Polynomial.monic_X.of_mul_monic_left (by rwa [← hh_eq])
  have hh_deg : h.natDegree = d - 1 := by
    have := congrArg Polynomial.natDegree hh_eq
    rw [hfs_deg, Polynomial.natDegree_mul Polynomial.X_ne_zero hh_monic.ne_zero,
        Polynomial.natDegree_X] at this
    omega
  have hc0_ne : h.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨h₂, hh₂⟩ := Polynomial.X_dvd_iff.mpr h0
    have hX2_fs : X * X ∣ fs := ⟨h₂, by rw [hh_eq, hh₂]; ring⟩
    have hcomp : f = fs.comp (X - C a) := by
      change f = (taylor a f).comp (X - C a)
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc]; simp
    have hsq_dvd : (X - C a) * (X - C a) ∣ f := by
      obtain ⟨q, hq⟩ := hX2_fs
      refine ⟨q.comp (X - C a), ?_⟩
      rw [hcomp, hq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.X_comp]
    have hunit := hsf (X - C a) hsq_dvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg
  let g : F[X] := C (h.coeff 0)⁻¹ * h.reverse
  have hg_deg : g.natDegree = d - 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0_ne)]
    have hrev_lc : h.reverse.coeff h.natDegree = h.coeff 0 := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hrev_le : h.reverse.natDegree ≤ h.natDegree := Polynomial.reverse_natDegree_le h
    have hrev_ge : h.natDegree ≤ h.reverse.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hrev_lc ▸ hc0_ne)
    omega
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, ← hh_deg,
        Polynomial.coeff_C_mul, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self,
        inv_mul_cancel₀ hc0_ne]
  have hsum_eq : ∑ x : F, quadraticChar F (f.eval x) =
      quadraticChar F (h.coeff 0) *
        (∑ t : F, quadraticChar F (g.eval t) - quadraticChar F (g.eval 0)) := by
    have hshift : ∑ x : F, quadraticChar F (f.eval x) =
        ∑ y : F, quadraticChar F (fs.eval y) := by
      have := Equiv.sum_comp (Equiv.addRight a) (fun x => quadraticChar F (f.eval x))
      simpa [fs, Polynomial.taylor_eval] using this.symm
    rw [hshift]
    have hsplit : ∑ y : F, quadraticChar F (fs.eval y) =
        ∑ y ∈ Finset.univ.erase (0 : F), quadraticChar F (fs.eval y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hfs0, quadraticChar_zero, zero_add]
    rw [hsplit]
    have hbij : ∑ y ∈ Finset.univ.erase (0 : F), quadraticChar F (fs.eval y) =
        ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (fs.eval t⁻¹) :=
      Finset.sum_bij (fun y _ => y⁻¹)
        (fun y hy => Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩)
        (fun y₁ _ y₂ _ h => inv_injective h)
        (fun t ht => ⟨t⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp ht).1,
          Finset.mem_univ _⟩, inv_inv t⟩)
        (fun y _ => by simp)
    rw [hbij]
    have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
        quadraticChar F (fs.eval t⁻¹) =
          quadraticChar F (h.coeff 0) * quadraticChar F (g.eval t) := by
      intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have hrev_eval : h.reverse.eval t = t ^ h.natDegree * h.eval t⁻¹ := by
        let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
        have := Polynomial.eval₂_reverse_mul_pow (RingHom.id F) t⁻¹ h
        have hinv : ⅟t⁻¹ = t := by simp [invOf_eq_inv]
        rw [hinv, Polynomial.eval₂_id, Polynomial.eval₂_id] at this
        calc h.reverse.eval t
            = h.reverse.eval t * ((t⁻¹) ^ h.natDegree * t ^ h.natDegree) := by
              rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
          _ = (h.reverse.eval t * (t⁻¹) ^ h.natDegree) * t ^ h.natDegree := by ring
          _ = t ^ h.natDegree * h.eval t⁻¹ := by rw [this, mul_comm]
      rw [show fs.eval t⁻¹ = (h.coeff 0 * g.eval t) * ((t⁻¹) ^ (d / 2)) ^ 2 by
        have hg_ev : h.coeff 0 * g.eval t = h.reverse.eval t := by
          simp only [g, eval_mul, eval_C]; field_simp [hc0_ne]
        rw [hg_ev, hrev_eval, hh_eq, eval_mul, eval_X, hh_deg, ← pow_mul]
        have hd_eq : d / 2 * 2 = d := by omega
        rw [hd_eq]
        have h1 : t ^ (d - 1) * (t⁻¹) ^ d = t⁻¹ := by
          rw [show (t⁻¹) ^ d = (t⁻¹) ^ (d - 1) * t⁻¹ by
            rw [← pow_succ, show d - 1 + 1 = d by omega]]
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
        calc t⁻¹ * h.eval t⁻¹ = (t ^ (d - 1) * (t⁻¹) ^ d) * h.eval t⁻¹ := by rw [h1]
          _ = t ^ (d - 1) * h.eval t⁻¹ * (t⁻¹) ^ d := by ring]
      rw [map_mul, quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero ht0)), mul_one, map_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have := Finset.add_sum_erase Finset.univ (fun t : F => quadraticChar F (g.eval t))
      (Finset.mem_univ (0 : F))
    linarith
  have hg_odd : g.natDegree % 2 = 1 := by omega
  have hg_3 : 3 ≤ g.natDegree := by omega
  have hodd_bound := stepanov_char_sum_le_odd hF hg_monic hg_odd hg_3
  have hcast_sum : ∑ x : F, (quadraticChar F (f.eval x) : ℝ) =
      (quadraticChar F (h.coeff 0) : ℝ) *
        (∑ t : F, (quadraticChar F (g.eval t) : ℝ) - (quadraticChar F (g.eval 0) : ℝ)) := by
    exact_mod_cast hsum_eq
  rw [hcast_sum, abs_mul]
  have hc_abs : |(quadraticChar F (h.coeff 0) : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy hc0_ne with h1 | h1 <;> simp [h1]
  have hg0_abs : |(quadraticChar F (g.eval 0) : ℝ)| ≤ 1 := by
    by_cases h0 : g.eval 0 = 0
    · simp [h0]
    · rcases quadraticChar_dichotomy h0 with h1 | h1 <;> simp [h1]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast Fintype.card_pos
  rw [hc_abs, one_mul]
  calc |∑ t : F, (quadraticChar F (g.eval t) : ℝ) - (quadraticChar F (g.eval 0) : ℝ)|
      ≤ |∑ t : F, (quadraticChar F (g.eval t) : ℝ)| + |(quadraticChar F (g.eval 0) : ℝ)| :=
        abs_sub _ _
    _ ≤ ((32 * g.natDegree + 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) + 1 :=
        add_le_add hodd_bound hg0_abs
    _ ≤ ((32 * d + 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
        rw [hg_deg]; push_cast
        have : (d - 1 : ℕ) ≤ d := by omega
        have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        nlinarith

/-! ### Section 4: Multiplicative Character on Monic Polynomials & Vanishing for `n ≥ deg f` -/

/-- Multiplicative character on `F[X]` associated to `f`:
`ψ(g) = (χ(-1))^{deg f * deg g} * χ(Res(f, g, deg f, deg g))`. -/
def polyChar {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f g : F[X]) : ℤ :=
  (quadraticChar F (-1)) ^ (f.natDegree * g.natDegree) *
    quadraticChar F (Polynomial.resultant f g f.natDegree g.natDegree)

private lemma polyChar_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : F[X]) :
    polyChar f 1 = 1 := by
  unfold polyChar
  rw [Polynomial.natDegree_one, mul_zero, pow_zero, one_mul,
      show (1 : F[X]) = C 1 from (map_one C).symm,
      Polynomial.resultant_C_zero_right, one_pow, map_one]

private lemma polyChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] {f g₁ g₂ : F[X]}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    polyChar f (g₁ * g₂) = polyChar f g₁ * polyChar f g₂ := by
  unfold polyChar
  rw [hg₁.natDegree_mul hg₂]
  have hres : Polynomial.resultant f (g₁ * g₂) f.natDegree (g₁.natDegree + g₂.natDegree) =
      Polynomial.resultant f g₁ f.natDegree g₁.natDegree *
        Polynomial.resultant f g₂ f.natDegree g₂.natDegree := by
    rw [Polynomial.resultant_comm,
        Polynomial.resultant_mul_left g₁ g₂ f f.natDegree le_rfl,
        Polynomial.resultant_comm g₁ f, Polynomial.resultant_comm g₂ f]
    have hsign : (-1 : F) ^ ((g₁.natDegree + g₂.natDegree) * f.natDegree) *
        ((-1 : F) ^ (g₁.natDegree * f.natDegree) * (-1 : F) ^ (g₂.natDegree * f.natDegree)) = 1 := by
      rw [← pow_add, ← pow_add, show (g₁.natDegree + g₂.natDegree) * f.natDegree +
        (g₁.natDegree * f.natDegree + g₂.natDegree * f.natDegree) =
        2 * ((g₁.natDegree + g₂.natDegree) * f.natDegree) by ring, pow_mul]
      norm_num
    linear_combination hsign * (Polynomial.resultant f g₁ f.natDegree g₁.natDegree *
      Polynomial.resultant f g₂ f.natDegree g₂.natDegree)
  rw [hres, map_mul, mul_add, pow_add]; ring

private lemma polyChar_eq_norm_of_irred {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (_hF : ringChar F ≠ 2) {P g : F[X]}
    (hP : P.Monic) (hPirr : Irreducible P) {β : E} (hβ : P.aeval β = 0)
    (hdim : Module.finrank F E = P.natDegree) :
    Polynomial.resultant P g P.natDegree g.natDegree = Algebra.norm F (g.aeval β) := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [zero_pow hPirr.natDegree_pos.ne', Algebra.norm_zero]
  let K := AlgebraicClosure F
  apply (algebraMap F K).injective
  rw [← Polynomial.resultant_map_map (φ := algebraMap F K)]
  have hinj : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have hP_K : (P.map (algebraMap F K)).Monic := hP.map _
  have hP_splits : (P.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hP_deg : (P.map (algebraMap F K)).natDegree = P.natDegree := hP.natDegree_map _
  have hg_deg : (g.map (algebraMap F K)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj g
  rw [← hP_deg, ← hg_deg]
  let g₁ := C (g.leadingCoeff⁻¹) * g
  have hg₁_monic : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)]
  have hg_eq : g = C g.leadingCoeff * g₁ := by
    simp [g₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg0)]
  have hres_lhs :
      Polynomial.resultant (P.map (algebraMap F K)) (g.map (algebraMap F K))
        (P.map (algebraMap F K)).natDegree (g.map (algebraMap F K)).natDegree =
      ((P.map (algebraMap F K)).roots.map (fun α => (g.map (algebraMap F K)).eval α)).prod := by
    conv_lhs => rw [hg_eq, Polynomial.map_mul, Polynomial.map_C]
    rw [Polynomial.resultant_C_mul_right]
    have hg₁_deg : (g₁.map (algebraMap F K)).natDegree = (g.map (algebraMap F K)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective hinj,
          Polynomial.natDegree_map_eq_of_injective hinj,
          show g₁ = C g.leadingCoeff⁻¹ * g from rfl,
          Polynomial.natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0))]
    have hg_mul_deg : (C (algebraMap F K g.leadingCoeff) * g₁.map (algebraMap F K)).natDegree =
        (g₁.map (algebraMap F K)).natDegree :=
      Polynomial.natDegree_C_mul (by exact (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hg0))
    rw [hg_mul_deg, Polynomial.resultant_eq_prod_roots_sub _ _ hP_K (hg₁_monic.map _)
          hP_splits (IsAlgClosed.splits _)]
    have heval_g₁ : ∀ α : K,
        (g₁.map (algebraMap F K)).eval α =
          ((g₁.map (algebraMap F K)).roots.map (fun γ => α - γ)).prod := fun α => by
      conv_lhs => rw [(IsAlgClosed.splits (g₁.map (algebraMap F K))).eq_prod_roots_of_monic
        (hg₁_monic.map _)]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod_eq :
        (((P.map (algebraMap F K)).roots ×ˢ (g₁.map (algebraMap F K)).roots).map
          (fun ij => ij.1 - ij.2)).prod =
        ((P.map (algebraMap F K)).roots.map (fun α => (g₁.map (algebraMap F K)).eval α)).prod := by
      have hbind : ∀ (s t : Multiset K) (φ : K → K → K),
          ((s ×ˢ t).map fun ij => φ ij.1 ij.2).prod = (s.map fun a => (t.map fun b => φ a b).prod).prod := by
        intro s t φ
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, Multiset.map_cons,
            Multiset.prod_cons, Multiset.map_map, ih]; rfl
      rw [hbind]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => (heval_g₁ α).symm)
    rw [hprod_eq]
    conv_lhs => rw [hP_splits.natDegree_eq_card_roots]
    have hl : (algebraMap F K g.leadingCoeff) ^ (P.map (algebraMap F K)).roots.card =
        ((P.map (algebraMap F K)).roots.map (fun _ => algebraMap F K g.leadingCoeff)).prod := by
      simp
    rw [hl, ← Multiset.prod_map_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => by
      conv_rhs => rw [hg_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C])
  rw [hres_lhs, Algebra.norm_eq_prod_embeddings F K (g.aeval β)]
  have hmin : minpoly F β = P := (minpoly.eq_of_irreducible_of_monic hPirr hβ hP).symm
  have hnd : (P.map (algebraMap F K)).roots.Nodup :=
    Polynomial.nodup_roots ((PerfectField.separable_of_irreducible hPirr).map)
  rw [show ((P.map (algebraMap F K)).roots.map (fun α => (g.map (algebraMap F K)).eval α)).prod =
      ∏ α ∈ (P.map (algebraMap F K)).roots.toFinset, (g.map (algebraMap F K)).eval α by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]]
  symm
  refine Finset.prod_bij (fun σ _ => σ β) ?_ ?_ ?_ ?_
  · intro σ _
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_K.ne_zero).mpr ?_)
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply σ β P, hβ, map_zero]
  · intro σ₁ _ σ₂ _ hσeq
    have hgen : Algebra.adjoin F ({β} : Set E) = ⊤ := by
      apply Subalgebra.toSubmodule_injective
      apply Submodule.eq_top_of_finrank_eq
      change Module.finrank F (Algebra.adjoin F ({β} : Set E)) = Module.finrank F E
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) β)
      have h2 : Module.finrank F (Algebra.adjoin F ({β} : Set E)) =
          Module.finrank F (IntermediateField.adjoin F ({β} : Set E)) := by
        have hsub : (IntermediateField.adjoin F ({β} : Set E)).toSubalgebra = Algebra.adjoin F ({β} : Set E) :=
          IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx => by
            simp only [Set.mem_singleton_iff] at hx; rw [hx]; exact IsAlgebraic.of_finite F β)
        rw [← hsub]; rfl
      rw [h2, h1, hmin, hdim]
    exact AlgHom.ext_of_adjoin_eq_top hgen fun x hx => by simp at hx; rw [hx, hσeq]
  · intro α hα
    have hα_root : P.aeval α = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hP_K.ne_zero).mp (Multiset.mem_toFinset.mp hα)
    have : Fact (Irreducible P) := ⟨hPirr⟩
    have : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
    let φ : AdjoinRoot P →ₐ[F] K := AdjoinRoot.liftAlgHom P (Algebra.ofId F K) α hα_root
    let ψ : AdjoinRoot P →ₐ[F] E := AdjoinRoot.liftAlgHom P (Algebra.ofId F E) β hβ
    have hψ_bij : Function.Bijective ψ := by
      have hinj' : Function.Injective ψ := RingHom.injective ψ.toRingHom
      have hcard_eq : Module.finrank F (AdjoinRoot P) = Module.finrank F E := by
        rw [hdim, (AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap) hcard_eq).mp hinj'⟩
    let ψeq : AdjoinRoot P ≃ₐ[F] E := AlgEquiv.ofBijective ψ hψ_bij
    refine ⟨φ.comp ψeq.symm.toAlgHom, Finset.mem_univ _, ?_⟩
    have hψr : ψeq (AdjoinRoot.root P) = β := AdjoinRoot.liftAlgHom_root P (Algebra.ofId F E) β hβ
    rw [← hψr]; change φ (ψeq.symm (ψeq (AdjoinRoot.root P))) = α
    rw [AlgEquiv.symm_apply_apply]; exact AdjoinRoot.liftAlgHom_root P (Algebra.ofId F K) α hα_root
  · intro σ _
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply σ β g]

private lemma quadraticChar_norm_eq {q k : ℕ} [Fact q.Prime] (hq : q ≠ 2) (hk : 1 ≤ k)
    (u : GaloisField q k) :
    quadraticChar (ZMod q) (Algebra.norm (ZMod q) u) = quadraticChar (GaloisField q k) u := by
  have : CharP (GaloisField q k) q := inferInstance
  have hchar_q : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  have hchar_E : ringChar (GaloisField q k) ≠ 2 := by
    rw [ringChar.eq (GaloisField q k) q]; exact hq
  by_cases hu0 : u = 0
  · subst hu0; simp [Algebra.norm_zero]
  have hnorm0 : Algebra.norm (ZMod q) u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
  have hnorm_pow := FiniteField.algebraMap_norm_eq_pow (K := ZMod q) (K' := GaloisField q k) (x := u)
  have hcard_q : Nat.card (ZMod q) = q := Nat.card_zmod q
  have hcard_E : Nat.card (GaloisField q k) = q ^ k := GaloisField.card q k (by omega)
  rw [hcard_q, hcard_E] at hnorm_pow
  have hraise : algebraMap (ZMod q) (GaloisField q k)
      (Algebra.norm (ZMod q) u ^ ((q - 1) / 2)) = u ^ ((q ^ k - 1) / 2) := by
    rw [map_pow, hnorm_pow, ← pow_mul]
    congr 1
    have hq_odd : q % 2 = 1 := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq
    obtain ⟨t, ht⟩ : q - 1 ∣ q ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 k
    rw [ht, Nat.mul_div_cancel_left t (by have := (Fact.out : q.Prime).two_le; omega),
        show t * ((q - 1) / 2) = (q - 1) * t / 2 by
          have h2q : q - 1 = 2 * ((q - 1) / 2) := by omega
          have hmul : (q - 1) * t = 2 * (t * ((q - 1) / 2)) := by
            calc (q - 1) * t = (2 * ((q - 1) / 2)) * t := congrArg (· * t) h2q
              _ = 2 * (t * ((q - 1) / 2)) := by ring
          rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]]
  have hL : algebraMap (ZMod q) (GaloisField q k)
      (quadraticChar (ZMod q) (Algebra.norm (ZMod q) u) : ZMod q) =
      algebraMap (ZMod q) (GaloisField q k) (Algebra.norm (ZMod q) u ^ ((q - 1) / 2)) := by
    congr 1; simpa [ZMod.card] using quadraticChar_cast_eq_pow hchar_q hnorm0
  have hR : (quadraticChar (GaloisField q k) u : GaloisField q k) = u ^ ((q ^ k - 1) / 2) := by
    have hfc : Fintype.card (GaloisField q k) = q ^ k := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_E
    simpa [hfc] using quadraticChar_cast_eq_pow hchar_E hu0
  have heq_cast : ((quadraticChar (ZMod q) (Algebra.norm (ZMod q) u) : ℤ) : GaloisField q k) =
      ((quadraticChar (GaloisField q k) u : ℤ) : GaloisField q k) := by
    rw [show ((quadraticChar (ZMod q) (Algebra.norm (ZMod q) u) : ℤ) : GaloisField q k) =
      algebraMap (ZMod q) (GaloisField q k) (quadraticChar (ZMod q) (Algebra.norm (ZMod q) u) : ZMod q) by simp,
      hL, hraise, ← hR]
  have hneg := neg_one_ne_one_of_ringChar_ne_two hchar_E
  rcases quadraticChar_dichotomy hnorm0 with h1 | hm1 <;>
  rcases quadraticChar_dichotomy hu0 with h2 | hm2 <;> simp_all

theorem polyChar_irred_eq_quadraticChar {q k : ℕ} [Fact q.Prime] (hq : q ≠ 2) (hk : 1 ≤ k)
    {f P : (ZMod q)[X]} (hP : P.Monic) (hPirr : Irreducible P) (hPdeg : P.natDegree = k)
    {β : GaloisField q k} (hβ : P.aeval β = 0) :
    polyChar f P = quadraticChar (GaloisField q k) (f.aeval β) := by
  have hchar_q : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  have hdim : Module.finrank (ZMod q) (GaloisField q k) = P.natDegree := by
    rw [GaloisField.finrank (p := q) (by omega), hPdeg]
  have hres := polyChar_eq_norm_of_irred (g := f) hchar_q hP hPirr hβ hdim
  unfold polyChar
  rw [Polynomial.resultant_comm f P f.natDegree P.natDegree, map_mul, map_pow, ← mul_assoc,
      ← pow_add, show f.natDegree * P.natDegree + f.natDegree * P.natDegree =
        2 * (f.natDegree * P.natDegree) by ring, pow_mul,
      quadraticChar_sq_one (by intro h; exact neg_one_ne_one_of_ringChar_ne_two hchar_q (by
        have := (show (-1 : ZMod q) = 0 from h); simp_all)),
      one_pow, one_mul, hres]
  exact quadraticChar_norm_eq hq hk (f.aeval β)

/-- Finset of all polynomials over `F` of degree `< n` (encoded via `Fin n → F`). -/
noncomputable def polyLT {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Finset F[X] :=
  Finset.univ.image (fun c : Fin n → F => ∑ i : Fin n, C (c i) * X ^ i.val)

/-- Finset of all monic polynomials over `F` of degree exactly `n`. -/
noncomputable def monicPolys {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Finset F[X] :=
  (polyLT n).image (fun r => X ^ n + r)

private lemma mem_polyLT_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {p : F[X]} :
    p ∈ polyLT n ↔ p = 0 ∨ p.natDegree < n := by
  unfold polyLT
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    by_cases hn : n = 0
    · subst hn; left; simp
    · right
      have hle : (∑ i : Fin n, C (c i) * X ^ i.val).natDegree ≤ n - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ =>
          le_trans (natDegree_C_mul_le _ _) (by simpa using (show i.val ≤ n - 1 by omega))
      omega
  · intro hp
    refine ⟨fun i => p.coeff i.val, ?_⟩
    ext k
    change (Polynomial.lcoeff F k) _ = _
    rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hne; rw [ite_eq_right (show k ≠ i.val from fun h => hne (Fin.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · rcases hp with rfl | hdeg
        · simp
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i _; exact by simp [show k ≠ i.val by omega]

private lemma mem_monicPolys_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {p : F[X]} :
    p ∈ monicPolys n ↔ p.Monic ∧ p.natDegree = n := by
  unfold monicPolys
  simp only [Finset.mem_image, mem_polyLT_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr_deg : r = 0 ∨ r.natDegree < n := hr
    have hlt : r.degree < (X ^ n : F[X]).degree := by
      rcases hr_deg with rfl | h
      · simp
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h)
    exact ⟨(Polynomial.monic_X_pow n).add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
  · rintro ⟨hm, hd⟩
    refine ⟨p - X ^ n, ?_, by ring⟩
    by_cases hz : p - X ^ n = 0
    · exact Or.inl hz
    · right
      refine lt_of_le_of_ne ?_ ?_
      · have := natDegree_sub_le p (X ^ n)
        rw [hd, Polynomial.natDegree_X_pow, max_self] at this
        exact this
      · intro heq
        have hlc : (p - X ^ n).coeff n = 0 := by
          rw [coeff_sub, coeff_X_pow_self, ← hd, show p.coeff p.natDegree = p.leadingCoeff from rfl,
              hm.leadingCoeff, sub_self]
        have hlc2 : (p - X ^ n).leadingCoeff = 0 := by
          change (p - X ^ n).coeff (p - X ^ n).natDegree = 0; rwa [heq]
        exact leadingCoeff_ne_zero.mpr hz hlc2

private lemma resultant_modByMonic_eq {F : Type*} [Field F] {p g : F[X]} {n : ℕ}
    (hp : p.Monic) (hg : g.natDegree ≤ n) (hpn : p.natDegree ≤ n) :
    Polynomial.resultant p g p.natDegree n =
      Polynomial.resultant p (g %ₘ p) p.natDegree p.natDegree := by
  have hrem_le : (g %ₘ p).natDegree ≤ p.natDegree := by
    by_cases h0 : g %ₘ p = 0
    · simp [h0]
    · have hlt := Polynomial.degree_modByMonic_lt g hp
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hp.ne_zero] at hlt
      exact (Nat.cast_lt.mp hlt).le
  have hstep1 : Polynomial.resultant p g p.natDegree n =
      Polynomial.resultant p (g %ₘ p) p.natDegree n := by
    by_cases hq0 : g /ₘ p = 0
    · have : g = g %ₘ p := by
        have := Polynomial.modByMonic_add_div g p
        rw [hq0, mul_zero, add_zero] at this; exact this.symm
      conv_lhs => rw [this]
    · have hdecomp : g = g %ₘ p + p * (g /ₘ p) := (Polynomial.modByMonic_add_div g p).symm
      have hqdeg : (g /ₘ p).natDegree + p.natDegree ≤ n := by
        have h1 : g.natDegree = p.natDegree + (g /ₘ p).natDegree := by
          have hlt : (g %ₘ p).degree < (p * (g /ₘ p)).degree := by
            refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt g hp) ?_
            rw [Polynomial.degree_eq_natDegree hp.ne_zero,
                Polynomial.degree_eq_natDegree (mul_ne_zero hp.ne_zero hq0),
                Polynomial.natDegree_mul hp.ne_zero hq0]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
          conv_lhs => rw [hdecomp]
          rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
              Polynomial.natDegree_mul hp.ne_zero hq0]
        omega
      conv_lhs => rw [hdecomp]
      exact Polynomial.resultant_add_mul_right (f := p) (g := g %ₘ p) (p := g /ₘ p)
        (m := p.natDegree) (n := n) hqdeg le_rfl
  have hpad := Polynomial.resultant_add_right_deg (f := p) (g := g %ₘ p)
    (m := p.natDegree) (n := p.natDegree) (n - p.natDegree) hrem_le
  rw [show p.natDegree + (n - p.natDegree) = n by omega,
      show p.coeff p.natDegree = p.leadingCoeff from rfl, hp.leadingCoeff,
      one_pow, one_mul] at hpad
  exact hstep1.trans hpad

private lemma resultant_mul_modByMonic_eq {F : Type*} [Field F] {f g₁ g₂ : F[X]}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (h1 : g₁.natDegree ≤ f.natDegree) (h2 : g₂.natDegree ≤ f.natDegree) :
    Polynomial.resultant f ((g₁ * g₂) %ₘ f) f.natDegree f.natDegree =
      Polynomial.resultant f g₁ f.natDegree f.natDegree *
        Polynomial.resultant f g₂ f.natDegree f.natDegree := by
  set d := f.natDegree
  have hprod_le : (g₁ * g₂).natDegree ≤ d + d := le_trans natDegree_mul_le (Nat.add_le_add h1 h2)
  rw [← resultant_modByMonic_eq hf hprod_le (by omega)]
  rw [Polynomial.resultant_comm,
      show Polynomial.resultant (g₁ * g₂) f (d + d) d =
        Polynomial.resultant g₁ f d d * Polynomial.resultant g₂ f d d by
    by_cases hg10 : g₁ = 0
    · subst hg10; rw [zero_mul, Polynomial.resultant_zero_left, Polynomial.resultant_zero_left, zero_pow (by omega : d ≠ 0), zero_mul, zero_mul, zero_mul]
    by_cases hg20 : g₂ = 0
    · subst hg20; rw [mul_zero, Polynomial.resultant_zero_left, Polynomial.resultant_zero_left, zero_pow (by omega : d ≠ 0), zero_mul, zero_mul, mul_zero]
    have hpad_l : ∀ (p : F[X]) (k : ℕ), p.natDegree ≤ k →
        Polynomial.resultant p f k d =
          (-1 : F) ^ ((k - p.natDegree) * d) * f.coeff d ^ (k - p.natDegree) *
            Polynomial.resultant p f p.natDegree d := fun p k hpk => by
      rw [Polynomial.resultant_comm p f k d, Polynomial.resultant_comm p f p.natDegree d]
      have hpad := Polynomial.resultant_add_right_deg (f := f) (g := p) (m := d)
        (n := p.natDegree) (k - p.natDegree) le_rfl
      rw [show p.natDegree + (k - p.natDegree) = k by omega] at hpad
      rw [hpad]
      have hpow : (-1 : F) ^ (d * k) = (-1 : F) ^ (d * (k - p.natDegree)) *
          (-1 : F) ^ (d * p.natDegree) := by
        rw [← pow_add]; congr 1; zify [hpk]; ring
      have hcomm1 : (k - p.natDegree) * d = d * (k - p.natDegree) := mul_comm _ _
      have hcomm2 : p.natDegree * d = d * p.natDegree := mul_comm _ _
      rw [mul_comm k d, hcomm1, hcomm2, hpow]; ring
    rw [hpad_l (g₁ * g₂) (d + d) hprod_le, hpad_l g₁ d h1, hpad_l g₂ d h2,
        Polynomial.natDegree_mul hg10 hg20,
        Polynomial.resultant_mul_left g₁ g₂ f d le_rfl,
        show f.coeff d = f.leadingCoeff from rfl, hf.leadingCoeff, one_pow, one_pow, one_pow,
        mul_one, mul_one, mul_one]
    have hexp : (d + d - (g₁.natDegree + g₂.natDegree)) * d =
        (d - g₁.natDegree) * d + (d - g₂.natDegree) * d := by
      zify [h1, h2, show g₁.natDegree + g₂.natDegree ≤ d + d by omega]; ring
    rw [hexp, pow_add]; ring]
  rw [Polynomial.resultant_comm g₁ f d d, Polynomial.resultant_comm g₂ f d d]
  have hsign : (-1 : F) ^ ((d + d) * d) *
      ((-1 : F) ^ (d * d) * (-1 : F) ^ (d * d)) = 1 := by
    rw [← pow_add, ← pow_add,
        show (d + d) * d + (d * d + d * d) = 2 * ((d + d) * d) by ring, pow_mul]
    norm_num
  rw [show f.natDegree = d from rfl, mul_comm d (d + d)]
  calc (-1 : F) ^ ((d + d) * d) *
        ((-1 : F) ^ (d * d) * Polynomial.resultant f g₁ d d *
          ((-1 : F) ^ (d * d) * Polynomial.resultant f g₂ d d))
      = ((-1 : F) ^ ((d + d) * d) * ((-1 : F) ^ (d * d) * (-1 : F) ^ (d * d))) *
          (Polynomial.resultant f g₁ d d * Polynomial.resultant f g₂ d d) := by ring
    _ = _ := by rw [hsign, one_mul]

private lemma exists_unit_resultant_neg {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {f : (ZMod q)[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    ∃ w ∈ polyLT f.natDegree,
      quadraticChar (ZMod q) (Polynomial.resultant f w f.natDegree f.natDegree) = -1 := by
  set d := f.natDegree
  have hchar_q : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  obtain ⟨f₁, hf₁_irr, hf₁_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd
  let f₁m := C (f₁.leadingCoeff⁻¹) * f₁
  have hf₁m_monic : f₁m.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
  have hf₁m_irr : Irreducible f₁m :=
    (associated_unit_mul_left f₁ (C f₁.leadingCoeff⁻¹)
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))))).irreducible_iff.mpr hf₁_irr
  have hf₁m_dvd : f₁m ∣ f := by
    obtain ⟨q₀, hq₀⟩ := hf₁_dvd
    refine ⟨C f₁.leadingCoeff * q₀, ?_⟩
    rw [hq₀]; dsimp only [f₁m]
    have hm : C f₁.leadingCoeff⁻¹ * C f₁.leadingCoeff = (1 : (ZMod q)[X]) := by
      rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero), map_one]
    calc f₁ * q₀ = (C f₁.leadingCoeff⁻¹ * C f₁.leadingCoeff) * (f₁ * q₀) := by rw [hm, one_mul]
      _ = C f₁.leadingCoeff⁻¹ * f₁ * (C f₁.leadingCoeff * q₀) := by ring
  obtain ⟨f₂, hf_eq⟩ := hf₁m_dvd
  have hcop : IsCoprime f₁m f₂ := by
    have hnot : ¬ f₁m ∣ f₂ := fun hdvd => by
      have hu := hsf f₁m (by obtain ⟨c, hc⟩ := hdvd; exact ⟨c, by rw [hf_eq, hc]; ring⟩)
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      have := hf₁m_irr.natDegree_pos; omega
    exact hf₁m_irr.prime.coprime_iff_not_dvd.mpr hnot
  have hf₂_monic : f₂.Monic := hf₁m_monic.of_mul_monic_left (hf_eq ▸ hf)
  have : Fact (Irreducible f₁m) := ⟨hf₁m_irr⟩
  let E := AdjoinRoot f₁m
  have : Finite E := by
    have : Module.Finite (ZMod q) E := (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finite
    exact Module.finite_of_finite (ZMod q)
  have : Fintype E := Fintype.ofFinite E
  have hchar_E : ringChar E ≠ 2 := by
    have : CharP E q := charP_of_injective_algebraMap (algebraMap (ZMod q) E).injective q
    rw [ringChar.eq E q]; exact hq
  obtain ⟨u, hu_neg⟩ := quadraticChar_exists_neg_one hchar_E
  obtain ⟨r₁, hr₁⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨a_b, b_b, hbez⟩ := hcop
  -- CRT lift `w = r₁ * (b_b * f₂) + 1 * (a_b * f₁m)` satisfies `w ≡ r₁ (mod f₁m)` and `w ≡ 1 (mod f₂)`.
  let w : (ZMod q)[X] := (r₁ * (b_b * f₂) + a_b * f₁m) %ₘ f
  have hw_mem : w ∈ polyLT d := mem_polyLT_iff.mpr (by
    by_cases h0 : w = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (r₁ * (b_b * f₂) + a_b * f₁m) hf
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
      exact_mod_cast hlt)
  have hw_res : Polynomial.resultant f w d d =
      Algebra.norm (ZMod q) u := by
    have hdeg_sum : f₁m.natDegree + f₂.natDegree = d := by
      have := hf₁m_monic.natDegree_mul hf₂_monic
      rw [← hf_eq] at this; exact this.symm
    have hw_le : w.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hrw := Polynomial.resultant_mul_left f₁m f₂ w d hw_le
    rw [hdeg_sum, ← hf_eq] at hrw
    rw [hrw]
    have hw_mod_f : w = r₁ * (b_b * f₂) + a_b * f₁m - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f := by
      have := Polynomial.modByMonic_add_div (r₁ * (b_b * f₂) + a_b * f₁m) f
      dsimp only [w]; linear_combination this
    have hdvd1 : f₁m ∣ w - r₁ :=
      ⟨a_b - a_b * r₁ - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f₂, by
        rw [hw_mod_f, hf_eq]; linear_combination r₁ * hbez⟩
    have hdvd2 : f₂ ∣ w - 1 :=
      ⟨r₁ * b_b - b_b - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f₁m, by
        rw [hw_mod_f, hf_eq]; linear_combination hbez⟩
    have hmod_dvd : ∀ (p a b : (ZMod q)[X]), p.Monic → p ∣ a - b → a %ₘ p = b %ₘ p := by
      intro p a b hp ⟨c, hc⟩
      have h1 := Polynomial.modByMonic_add_div a p
      have h2 := Polynomial.modByMonic_add_div b p
      have hlt : (a %ₘ p - b %ₘ p).degree < p.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.degree_modByMonic_lt a hp) (Polynomial.degree_modByMonic_lt b hp))
      have hdvd_diff : p ∣ a %ₘ p - b %ₘ p :=
        ⟨c - (a /ₘ p - b /ₘ p), by linear_combination hc + h1 - h2⟩
      by_contra hne
      have hnz : a %ₘ p - b %ₘ p ≠ 0 := sub_ne_zero.mpr hne
      have hge := Polynomial.degree_le_of_dvd hdvd_diff hnz
      exact not_lt_of_ge hge hlt
    have hmod1 : w %ₘ f₁m = r₁ %ₘ f₁m := hmod_dvd f₁m w r₁ hf₁m_monic hdvd1
    have hmod2 : w %ₘ f₂ = (1 : (ZMod q)[X]) %ₘ f₂ := hmod_dvd f₂ w 1 hf₂_monic hdvd2
    have hres_f1 : Polynomial.resultant f₁m w f₁m.natDegree d =
        Polynomial.resultant f₁m r₁ f₁m.natDegree r₁.natDegree := by
      rw [resultant_modByMonic_eq hf₁m_monic hw_le (by omega), hmod1]
      rw [← resultant_modByMonic_eq hf₁m_monic
            (le_max_left _ _) (le_max_right _ _)]
      have hpad := Polynomial.resultant_add_right_deg (f := f₁m) (g := r₁) (m := f₁m.natDegree)
        (n := r₁.natDegree) (max r₁.natDegree f₁m.natDegree - r₁.natDegree) le_rfl
      rw [show r₁.natDegree + (max r₁.natDegree f₁m.natDegree - r₁.natDegree) =
            max r₁.natDegree f₁m.natDegree by omega,
          show f₁m.coeff f₁m.natDegree = f₁m.leadingCoeff from rfl, hf₁m_monic.leadingCoeff,
          one_pow, one_mul] at hpad
      exact hpad
    have hres_f2 : Polynomial.resultant f₂ w f₂.natDegree d = 1 := by
      rw [resultant_modByMonic_eq hf₂_monic hw_le (by omega), hmod2]
      rw [← resultant_modByMonic_eq (p := f₂) (g := 1) (n := f₂.natDegree) hf₂_monic (by simp) le_rfl]
      have hpad := Polynomial.resultant_add_right_deg (f := f₂) (g := 1) (m := f₂.natDegree)
        (n := 0) f₂.natDegree (by simp : (1 : (ZMod q)[X]).natDegree ≤ 0)
      rw [show (0 : ℕ) + f₂.natDegree = f₂.natDegree by omega,
          show f₂.coeff f₂.natDegree = f₂.leadingCoeff from rfl, hf₂_monic.leadingCoeff,
          one_pow, one_mul, show (1 : (ZMod q)[X]) = C 1 from (map_one C).symm,
          Polynomial.resultant_C_zero_right, one_pow] at hpad
      exact hpad
    rw [hres_f2, mul_one, hres_f1]
    have hr₁_eval : r₁.aeval (AdjoinRoot.root f₁m) = u := by
      rw [AdjoinRoot.aeval_eq]; exact hr₁
    rw [← hr₁_eval]
    exact polyChar_eq_norm_of_irred hchar_q hf₁m_monic hf₁m_irr (by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self)
      ((AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hf₁m_monic.ne_zero))
  have hw_chi_neg : quadraticChar (ZMod q) (Polynomial.resultant f w d d) = -1 := by
    rw [hw_res]
    set k₁ := f₁m.natDegree
    have hk₁ : 1 ≤ k₁ := hf₁m_irr.natDegree_pos
    have hcard_E : Nat.card E = q ^ k₁ := by
      rw [← FiniteField.pow_finrank_eq_natCard q E,
          (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    let e : E ≃ₐ[ZMod q] GaloisField q k₁ := GaloisField.algEquivGaloisField (p := q) k₁ hcard_E
    have hnorm_eq : Algebra.norm (ZMod q) u = Algebra.norm (ZMod q) (e u) :=
      (Algebra.norm_eq_of_algEquiv e u).symm
    rw [hnorm_eq, quadraticChar_norm_eq hq hk₁ (e u)]
    have hu0 : u ≠ 0 := by intro h0; rw [h0, quadraticChar_zero] at hu_neg; norm_num at hu_neg
    have hsq_eq : quadraticChar E u = 1 ↔ quadraticChar (GaloisField q k₁) (e u) = 1 := by
      rw [quadraticChar_one_iff_isSquare hu0,
          quadraticChar_one_iff_isSquare (map_ne_zero_iff e e.injective |>.mpr hu0)]
      constructor
      · rintro ⟨r, hr⟩; exact ⟨e r, by rw [← map_mul, ← hr]⟩
      · rintro ⟨r, hr⟩; exact ⟨e.symm r, by rw [← map_mul, ← hr, AlgEquiv.symm_apply_apply]⟩
    have heu0 : e u ≠ 0 := (map_ne_zero_iff e e.injective).mpr hu0
    exact (quadraticChar_eq_neg_one_iff_not_one heu0).mpr (fun h => by
      have := hsq_eq.mpr h; linarith)
  exact ⟨w, hw_mem, hw_chi_neg⟩

private lemma sum_resultant_char_eq_zero {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {f : (ZMod q)[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    ∑ r ∈ polyLT f.natDegree,
      quadraticChar (ZMod q) (Polynomial.resultant f r f.natDegree f.natDegree) = 0 := by
  set d := f.natDegree
  obtain ⟨w, hw_mem, hw_chi_neg⟩ := exists_unit_resultant_neg hq hf hsf hd
  have hw_cop : IsCoprime f w := by
    have hres_ne : Polynomial.resultant f w d d ≠ 0 := by
      intro h0; rw [h0, quadraticChar_zero] at hw_chi_neg; norm_num at hw_chi_neg
    have hw_le : w.natDegree ≤ d := by rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hpad : Polynomial.resultant f w = Polynomial.resultant f w d d := by
      have hp := Polynomial.resultant_add_right_deg (f := f) (g := w) (m := d) (n := w.natDegree) (d - w.natDegree) le_rfl
      rw [show w.natDegree + (d - w.natDegree) = d by omega, show f.coeff d = f.leadingCoeff from rfl, hf.leadingCoeff, one_pow, one_mul] at hp
      exact hp.symm
    exact (Polynomial.isUnit_resultant_iff_isCoprime hf).mp (isUnit_iff_ne_zero.mpr (hpad ▸ hres_ne))
  have hS_eq : ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f r d d) =
      quadraticChar (ZMod q) (Polynomial.resultant f w d d) *
        ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f r d d) := by
    rw [Finset.mul_sum]
    have hbij : ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f r d d) =
        ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f ((w * r) %ₘ f) d d) := by
      symm
      refine Finset.sum_bij (fun r _ => (w * r) %ₘ f) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r _
        exact mem_polyLT_iff.mpr (by
          by_cases h0 : (w * r) %ₘ f = 0
          · exact Or.inl h0
          · right
            have hlt := Polynomial.degree_modByMonic_lt (w * r) hf
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
      · intro r₁ h₁ r₂ h₂ heq
        have hdvd_wr : f ∣ w * (r₁ - r₂) := by
          have h1 := Polynomial.modByMonic_add_div (w * r₁) f
          have h2 := Polynomial.modByMonic_add_div (w * r₂) f
          exact ⟨(w * r₁) /ₘ f - (w * r₂) /ₘ f, by linear_combination h2 - h1 + heq⟩
        have hdvd_r : f ∣ r₁ - r₂ := hw_cop.dvd_of_dvd_mul_left hdvd_wr
        by_contra hne
        have hnz : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
        have hge : d ≤ (r₁ - r₂).natDegree := Polynomial.natDegree_le_of_dvd hdvd_r hnz
        have hlt : (r₁ - r₂).natDegree < d := by
          have hsub := natDegree_sub_le r₁ r₂
          have h1d : r₁.natDegree < d := by rcases mem_polyLT_iff.mp h₁ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
          have h2d : r₂.natDegree < d := by rcases mem_polyLT_iff.mp h₂ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
          exact lt_of_le_of_lt hsub (max_lt h1d h2d)
        omega
      · intro s hs
        obtain ⟨u₀, v₀, huv⟩ := hw_cop
        let r := (v₀ * s) %ₘ f
        have hr_mem : r ∈ polyLT d := mem_polyLT_iff.mpr (by
          by_cases h0 : r = 0
          · exact Or.inl h0
          · right
            have hlt := Polynomial.degree_modByMonic_lt (v₀ * s) hf
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
        refine ⟨r, hr_mem, ?_⟩
        have hwr_eq : (w * r) %ₘ f = s %ₘ f := by
          have hdvd : f ∣ w * r - s := by
            have h1 := Polynomial.modByMonic_add_div (v₀ * s) f
            exact ⟨-(u₀ * s) - w * ((v₀ * s) /ₘ f), by
              dsimp only [r]
              calc w * (v₀ * s %ₘ f) - s
                  = w * (v₀ * s - f * (v₀ * s /ₘ f)) - s * (u₀ * f + v₀ * w) := by
                    rw [huv, mul_one]; congr 2; linear_combination h1
                _ = f * (-(u₀ * s) - w * (v₀ * s /ₘ f)) := by ring⟩
          obtain ⟨c, hc⟩ := hdvd
          have h1 := Polynomial.modByMonic_add_div (w * r) f
          have h2 := Polynomial.modByMonic_add_div s f
          have hlt : ((w * r) %ₘ f - s %ₘ f).degree < f.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
              (max_lt (Polynomial.degree_modByMonic_lt (w * r) hf) (Polynomial.degree_modByMonic_lt s hf))
          have hdd : f ∣ (w * r) %ₘ f - s %ₘ f :=
            ⟨c - ((w * r) /ₘ f - s /ₘ f), by linear_combination hc + h1 - h2⟩
          by_contra hne
          exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdd (sub_ne_zero.mpr hne)) hlt
        rw [hwr_eq, Polynomial.modByMonic_eq_self_iff hf |>.mpr]
        rcases mem_polyLT_iff.mp hs with rfl | h
        · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf.ne_zero]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h)
    rw [hbij]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hw_le : w.natDegree ≤ d := by rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hr_le : r.natDegree ≤ d := by rcases mem_polyLT_iff.mp hr with h | h <;> [simp [h]; omega]
    rw [resultant_mul_modByMonic_eq hf hd hw_le hr_le, map_mul]
  rw [hw_chi_neg] at hS_eq
  omega


/-- **Key Vanishing Lemma**: for every `n ≥ deg f` (with `f` monic squarefree of degree `d ≥ 1`
over `ZMod q`, odd prime `q`), `∑_{deg g = n, monic} polyChar f g = 0`. -/
theorem sum_polyChar_monic_eq_zero_of_ge {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {f : (ZMod q)[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ∑ g ∈ monicPolys (F := ZMod q) n, polyChar f g = 0 := by
  set d := f.natDegree
  -- Factor out `q₀ * f + r`: every `g ∈ monicPolys n` is uniquely `q₀ * f + r`
  -- with `q₀ ∈ monicPolys (n - d)` and `r ∈ polyLT d`!
  have hres_mod : ∀ (q₀ r : (ZMod q)[X]), q₀ ∈ monicPolys (n - d) → r ∈ polyLT d →
      Polynomial.resultant f (q₀ * f + r) d n = Polynomial.resultant f r d d := by
    intro q₀ r hq₀ hr
    have hq₀d : q₀.natDegree = n - d := (mem_monicPolys_iff.mp hq₀).2
    have h1 : Polynomial.resultant f (q₀ * f + r) d n = Polynomial.resultant f r d n := by
      rw [add_comm, mul_comm q₀ f]
      exact Polynomial.resultant_add_mul_right (f := f) (g := r) (p := q₀) (m := d) (n := n) (by omega : q₀.natDegree + d ≤ n) le_rfl
    have hr_le : r.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hr with rfl | h <;> [simp; omega]
    have h2 : Polynomial.resultant f r d n =
        f.coeff d ^ (n - d) * Polynomial.resultant f r d d := by
      have := Polynomial.resultant_add_right_deg (f := f) (g := r) (m := d) (n := d) (n - d) hr_le
      rwa [show d + (n - d) = n by omega] at this
    rw [h1, h2, show f.coeff d = f.leadingCoeff from rfl, hf.leadingCoeff, one_pow, one_mul]
  have hsum_split : ∑ g ∈ monicPolys (F := ZMod q) n, polyChar f g =
      (quadraticChar (ZMod q) (-1)) ^ (d * n) * (monicPolys (F := ZMod q) (n - d)).card *
        ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f r d d) := by
    have hbij : ∑ g ∈ monicPolys (F := ZMod q) n, polyChar f g =
        ∑ qr ∈ (monicPolys (F := ZMod q) (n - d)) ×ˢ (polyLT (F := ZMod q) d), polyChar f (qr.1 * f + qr.2) := by
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * f + qr.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨q₀, r⟩ hqr
        obtain ⟨hq₀, hr⟩ := Finset.mem_product.mp hqr
        obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys_iff.mp hq₀
        have hlt : r.degree < (q₀ * f).degree := by
          rw [Polynomial.degree_eq_natDegree (hq₀m.mul hf).ne_zero, hq₀m.natDegree_mul hf,
              hq₀d, show n - d + d = n by omega]
          rcases mem_polyLT_iff.mp hr with rfl | h
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le h hn))
        exact mem_monicPolys_iff.mpr ⟨(hq₀m.mul hf).add_of_left hlt, by
          rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hq₀d]; omega⟩
      · intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
        have hr₁ := mem_polyLT_iff.mp (Finset.mem_product.mp h₁).2
        have hr₂ := mem_polyLT_iff.mp (Finset.mem_product.mp h₂).2
        have hsub : (q₁ - q₂) * f = r₂ - r₁ := by linear_combination heq
        have hqeq : q₁ = q₂ := by
          by_contra hne
          have hnz : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
          have hd1 : d ≤ ((q₁ - q₂) * f).natDegree := by
            rw [Polynomial.natDegree_mul hnz hf.ne_zero]; omega
          have hd2 : (r₂ - r₁).natDegree < d := by
            have h1d : r₁.natDegree < d := by rcases hr₁ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
            have h2d : r₂.natDegree < d := by rcases hr₂ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
            exact lt_of_le_of_lt (natDegree_sub_le r₂ r₁) (max_lt h2d h1d)
          rw [hsub] at hd1; omega
        exact Prod.ext hqeq (by linear_combination heq - hqeq * f)
      · intro g hg
        obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hg
        let q₀ := g /ₘ f
        let r := g %ₘ f
        have hdecomp : q₀ * f + r = g := by
          have := Polynomial.modByMonic_add_div g f
          linear_combination this
        have hr_mem : r ∈ polyLT d := mem_polyLT_iff.mpr (by
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · right
            have hlt := Polynomial.degree_modByMonic_lt g hf
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
        have hq₀_mem : q₀ ∈ monicPolys (n - d) := mem_monicPolys_iff.mpr (by
          have hlt : r.degree < (q₀ * f).degree := by
            have hdeg_f : r.degree < f.degree := Polynomial.degree_modByMonic_lt g hf
            have hdeg_g : f.degree ≤ g.degree := by
              rw [Polynomial.degree_eq_natDegree hf.ne_zero, Polynomial.degree_eq_natDegree hgm.ne_zero]
              exact WithBot.coe_le_coe.mpr (by rwa [hgd])
            have hq₀f : q₀ * f = g - r := by linear_combination hdecomp
            rw [hq₀f, Polynomial.degree_sub_eq_left_of_degree_lt (lt_of_lt_of_le hdeg_f hdeg_g)]
            exact lt_of_lt_of_le hdeg_f hdeg_g
          have hq₀f_m : (q₀ * f).Monic := by
            have : (q₀ * f + r).Monic := hdecomp.symm ▸ hgm
            exact by rw [Polynomial.Monic, ← Polynomial.leadingCoeff_add_of_degree_lt hlt, add_comm]; exact this.leadingCoeff
          have hq₀m : q₀.Monic := by
            have hlc : (q₀ * f).leadingCoeff = q₀.leadingCoeff * f.leadingCoeff :=
              Polynomial.leadingCoeff_mul q₀ f
            rw [hq₀f_m.leadingCoeff, hf.leadingCoeff, mul_one] at hlc
            exact hlc.symm
          have hq₀d : q₀.natDegree = n - d := by
            have := congrArg Polynomial.natDegree hdecomp
            rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hgd] at this
            omega
          exact ⟨hq₀m, hq₀d⟩)
        exact ⟨(q₀, r), Finset.mem_product.mpr ⟨hq₀_mem, hr_mem⟩, hdecomp⟩
    rw [hbij, Finset.sum_product]
    have hinner : ∀ q₀ ∈ monicPolys (n - d),
        ∑ r ∈ polyLT d, polyChar f (q₀ * f + r) =
          (quadraticChar (ZMod q) (-1)) ^ (d * n) *
            ∑ r ∈ polyLT d, quadraticChar (ZMod q) (Polynomial.resultant f r d d) := fun q₀ hq₀ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hdg : (q₀ * f + r).natDegree = n := by
        obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys_iff.mp hq₀
        have hlt : r.degree < (q₀ * f).degree := by
          rw [Polynomial.degree_eq_natDegree (hq₀m.mul hf).ne_zero, hq₀m.natDegree_mul hf,
              hq₀d, show n - d + d = n by omega]
          rcases mem_polyLT_iff.mp hr with rfl | h
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le h hn))
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hq₀d]; omega
      unfold polyChar
      rw [hdg, hres_mod q₀ r hq₀ hr]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_split, sum_resultant_char_eq_zero hq hf hsf hd, mul_zero]

/-! ### Section 5: L-Polynomial, Finite Euler Product & Main Unconditional Weil Bound -/

/-- Character sum over the degree-`n` extension `𝔽_{q^n}` (`GaloisField q n`). -/
noncomputable def charSumExt (q : ℕ) [Fact q.Prime] (f : (ZMod q)[X]) (n : ℕ) : ℂ :=
  if _ : n = 0 then 0
  else ∑ x : GaloisField q n, (quadraticChar (GaloisField q n) (f.aeval x) : ℂ)

/-- Degree-`n` coefficient `c_n = ∑_{deg g = n, monic} polyChar f g`. -/
noncomputable def lCoeff (q : ℕ) [Fact q.Prime] (f : (ZMod q)[X]) (n : ℕ) : ℂ :=
  ∑ g ∈ monicPolys n, (polyChar f g : ℂ)

/-- The L-polynomial `L(t) = ∑_{n < deg f} c_n t^n ∈ ℂ[X]` (degree `≤ d - 1`, `L(0) = 1`). -/
noncomputable def lPoly (q : ℕ) [Fact q.Prime] (f : (ZMod q)[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range f.natDegree, C (lCoeff q f n) * X ^ n

private lemma lPoly_eval_zero {q : ℕ} [Fact q.Prime] {f : (ZMod q)[X]} (hd : 1 ≤ f.natDegree) :
    (lPoly q f).eval 0 = 1 := by
  unfold lPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [eval_C, pow_zero, mul_one, lCoeff]
    have hm0 : monicPolys (F := ZMod q) 0 = {1} := by
      ext p; simp only [mem_monicPolys_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hm, hd0⟩ => by
          have := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [this, show p.coeff 0 = p.leadingCoeff by rw [Polynomial.leadingCoeff, hd0],
              hm.leadingCoeff, map_one],
        fun h => by subst h; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩⟩
    rw [hm0, Finset.sum_singleton, polyChar_one]; norm_num
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (Finset.mem_range.mpr hd) h

private lemma lPoly_natDegree_le {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) :
    (lPoly q f).natDegree ≤ f.natDegree - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun n hn =>
    le_trans (natDegree_C_mul_le _ _) (by
      have := Finset.mem_range.mp hn; simpa using (show n ≤ f.natDegree - 1 by omega))

private lemma powerSeries_log_deriv_prod {ι : Type*} (s : Finset ι)
    (fac geomInv : ι → PowerSeries ℂ) (d : ι → ℕ) (a : ι → ℂ)
    (hinv : ∀ P ∈ s, fac P * geomInv P = 1)
    (hd : ∀ P ∈ s, PowerSeries.derivative (fac P) =
      - PowerSeries.C ((d P : ℂ) * a P) * PowerSeries.X ^ (d P - 1)) :
    PowerSeries.derivative (∏ P ∈ s, fac P) * (∏ P ∈ s, geomInv P) =
      - ∑ P ∈ s, PowerSeries.C ((d P : ℂ) * a P) *
        PowerSeries.X ^ (d P - 1) * geomInv P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    have hP_mem := Finset.mem_insert_self P s
    have hinv_s : ∀ Q ∈ s, fac Q * geomInv Q = 1 := fun Q hQ => hinv Q (Finset.mem_insert_of_mem hQ)
    have hd_s : ∀ Q ∈ s, PowerSeries.derivative (fac Q) =
        - PowerSeries.C ((d Q : ℂ) * a Q) * PowerSeries.X ^ (d Q - 1) :=
      fun Q hQ => hd Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs, Finset.prod_insert hPs, Finset.sum_insert hPs,
        Derivation.leibniz, hd P hP_mem]
    set Pf := ∏ Q ∈ s, fac Q
    set Pg := ∏ Q ∈ s, geomInv Q
    set Df := PowerSeries.derivative Pf
    set term := PowerSeries.C ((d P : ℂ) * a P) * PowerSeries.X ^ (d P - 1)
    have h1 : fac P * geomInv P = 1 := hinv P hP_mem
    have h2 : Pf * Pg = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one hinv_s
    have h3 : Df * Pg = - ∑ Q ∈ s, PowerSeries.C ((d Q : ℂ) * a Q) *
        PowerSeries.X ^ (d Q - 1) * geomInv Q := ih hinv_s hd_s
    have halg : ∀ x y z u v w : PowerSeries ℂ, (x * z + y * (-v)) * (u * w) = (x * u) * (z * w) - (y * w) * (v * u) :=
      fun _ _ _ _ _ _ => by ring
    simp only [smul_eq_mul]
    rw [neg_mul, halg (fac P) Pf Df (geomInv P) (PowerSeries.C ((d P : ℂ) * a P) * PowerSeries.X ^ (d P - 1)) Pg, h1, h2, h3, one_mul, one_mul]
    abel

private lemma euler_product_coeff_eq {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X])
    (s : Finset (ZMod q)[X])
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree) (m : ℕ) :
    PowerSeries.coeff m (∏ P ∈ s, PowerSeries.mk (fun r =>
        if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0)) =
      ∑ g ∈ (monicPolys m).filter (fun g =>
        ∀ Q : (ZMod q)[X], Q.Monic → Irreducible Q → Q ∣ g → Q ∈ s),
        (polyChar f g : ℂ) := by
  let geomInv (P : (ZMod q)[X]) : PowerSeries ℂ :=
    PowerSeries.mk fun r =>
      if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0
  change PowerSeries.coeff m (∏ P ∈ s, geomInv P) = _
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.notMem_empty, imp_false]
    by_cases hm0 : m = 0
    · subst hm0
      have hm_eq : (monicPolys (F := ZMod q) 0).filter
          (fun g => ∀ Q : (ZMod q)[X], Q.Monic → Irreducible Q → Q ∣ g → False) = {1} := by
        ext g; simp only [Finset.mem_filter, mem_monicPolys_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hgm, hgd0⟩, _⟩
          rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0,
              show g.coeff 0 = g.leadingCoeff by rw [Polynomial.leadingCoeff, hgd0],
              hgm.leadingCoeff, map_one]
        · rintro rfl
          exact ⟨⟨Polynomial.monic_one, Polynomial.natDegree_one⟩,
            fun Q _ hQi hd => hQi.not_isUnit (isUnit_of_dvd_one hd)⟩
      rw [hm_eq, Finset.sum_singleton, polyChar_one]; simp
    · simp only [hm0, ite_false]
      symm
      refine Finset.sum_eq_zero fun g hg => ?_
      obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp (Finset.mem_filter.mp hg).1
      have hno := (Finset.mem_filter.mp hg).2
      obtain ⟨Q, hQi, hQd⟩ := Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < g.natDegree)
      let Qm := C Q.leadingCoeff⁻¹ * Q
      have hQm_m : Qm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero)]
      have hQm_i : Irreducible Qm :=
        (associated_unit_mul_left Q (C Q.leadingCoeff⁻¹)
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            (inv_ne_zero (leadingCoeff_ne_zero.mpr hQi.ne_zero))))).irreducible_iff.mpr hQi
      have hQm_d : Qm ∣ g := by
        obtain ⟨c, hc⟩ := hQd
        refine ⟨C Q.leadingCoeff * c, ?_⟩
        rw [hc]
        dsimp only [Qm]
        have hmul : C Q.leadingCoeff⁻¹ * C Q.leadingCoeff = (1 : (ZMod q)[X]) := by
          rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero), map_one]
        calc Q * c = (C Q.leadingCoeff⁻¹ * C Q.leadingCoeff) * (Q * c) := by rw [hmul, one_mul]
          _ = C Q.leadingCoeff⁻¹ * Q * (C Q.leadingCoeff * c) := by ring
      exact (hno Qm hQm_m hQm_i hQm_d).elim
  | insert P s hPs ih =>
    have ⟨hPm, hPi, hPd_pos⟩ := hs P (Finset.mem_insert_self P s)
    have hs' : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q ∧ 1 ≤ Q.natDegree :=
      fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs, PowerSeries.coeff_mul]
    have hpow_char : ∀ j : ℕ, (polyChar f P : ℂ) ^ j = (polyChar f (P ^ j) : ℂ) := fun j => by
      induction j with
      | zero => simp [polyChar_one]
      | succ j ihj => rw [pow_succ, ihj, pow_succ, polyChar_mul (hPm.pow j) hPm]; push_cast; rfl
    rw [← Finset.sum_filter_add_sum_filter_not (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ))
          (fun pq => P.natDegree ∣ pq.1)]
    have hzero_rest : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
          (fun pq => ¬ P.natDegree ∣ pq.1),
          PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) = 0 :=
      Finset.sum_eq_zero fun pq hpq => by
        simp [geomInv, PowerSeries.coeff_mk, (Finset.mem_filter.mp hpq).2]
    rw [hzero_rest, add_zero]
    have hsum_j : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
          (fun pq => P.natDegree ∣ pq.1),
          PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) =
        ∑ j ∈ Finset.range (m / P.natDegree + 1),
          ∑ h ∈ (monicPolys (m - j * P.natDegree)).filter (fun h =>
            ∀ Q : (ZMod q)[X], Q.Monic → Irreducible Q → Q ∣ h → Q ∈ s),
            (polyChar f (P ^ j * h) : ℂ) := by
      have hbij : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
            (fun pq => P.natDegree ∣ pq.1),
            PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) =
          ∑ j ∈ Finset.range (m / P.natDegree + 1),
            (polyChar f P : ℂ) ^ j *
              PowerSeries.coeff (m - j * P.natDegree) (∏ Q ∈ s, geomInv Q) := by
        symm
        refine Finset.sum_bij (fun j _ => (j * P.natDegree, m - j * P.natDegree)) ?_ ?_ ?_ ?_
        · intro j hj
          have hle : j * P.natDegree ≤ m := by
            have := Finset.mem_range.mp hj
            have := Nat.div_mul_le_self m P.natDegree; nlinarith
          exact Finset.mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega), dvd_mul_left _ _⟩
        · intro j₁ _ j₂ _ heq
          exact Nat.eq_of_mul_eq_mul_right hPd_pos (congrArg Prod.fst heq)
        · intro pq hpq
          obtain ⟨hadd, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hpq
          have hsum := mem_antidiagonal.mp hadd
          have hj_le : j ≤ m / P.natDegree := by
            rw [Nat.le_div_iff_mul_le hPd_pos]
            have : pq.1 ≤ m := by omega
            rw [hj] at this; simpa [mul_comm] using this
          exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
            Prod.ext (by rw [hj, mul_comm]) (by rw [hj, mul_comm] at hsum; omega)⟩
        · intro j _
          simp [geomInv, PowerSeries.coeff_mk, dvd_mul_left, Nat.mul_div_cancel _ hPd_pos]
      rw [hbij]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih hs' (m - j * P.natDegree), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhm := (mem_monicPolys_iff.mp (Finset.mem_filter.mp hh).1).1
      rw [hpow_char j, ← Int.cast_mul, ← polyChar_mul (hPm.pow j) hhm]
    rw [hsum_j, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => P ^ x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨j, h⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff] at hx
      obtain ⟨hj, ⟨hhm, hhd⟩, hfac⟩ := hx
      have hj_le : j * P.natDegree ≤ m := by
        have := Nat.div_mul_le_self m P.natDegree; nlinarith
      refine Finset.mem_filter.mpr ⟨mem_monicPolys_iff.mpr
        ⟨(hPm.pow j).mul hhm, by rw [(hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow, hhd]; omega⟩,
        fun Q hQm hQi hQd => ?_⟩
      rcases hQi.prime.dvd_or_dvd hQd with h1 | h2
      · obtain ⟨u, hu⟩ := hQi.prime.dvd_of_dvd_pow h1
        have hu_unit : IsUnit u := (hPi.isUnit_or_isUnit hu).resolve_left hQi.not_isUnit
        exact Finset.mem_insert.mpr (Or.inl (Polynomial.eq_of_monic_of_associated hQm hPm ⟨hu_unit.unit, hu.symm⟩))
      · exact Finset.mem_insert.mpr (Or.inr (hfac Q hQm hQi h2))
    · rintro ⟨j₁, h₁⟩ hx₁ ⟨j₂, h₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff] at hx₁ hx₂
      have hP_ndvd1 : ¬ P ∣ h₁ := fun hd => hPs (hx₁.2.2 P hPm hPi hd)
      have hP_ndvd2 : ¬ P ∣ h₂ := fun hd => hPs (hx₂.2.2 P hPm hPi hd)
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcan : h₁ = P ^ (j₂ - j₁) * h₂ :=
            mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) (by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq)
          exact hP_ndvd1 (by rw [hcan]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _)
        · have hcan : h₂ = P ^ (j₁ - j₂) * h₁ :=
            mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) (by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact heq.symm)
          exact hP_ndvd2 (by rw [hcan]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _)
      subst hj_eq
      exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) heq))
    · intro g hg
      obtain ⟨hgm_d, hfac⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hgm_d
      have hex_pow : ∀ p : (ZMod q)[X], p ≠ 0 →
          ∃ (j : ℕ) (h : (ZMod q)[X]), p = P ^ j * h ∧ ¬ P ∣ h := fun p => by
        induction hd_p : p.natDegree using Nat.strong_induction_on generalizing p with
        | _ k ihk =>
          intro hp0
          by_cases hpd : P ∣ p
          · obtain ⟨q₀, hq₀⟩ := hpd
            have hq₀0 : q₀ ≠ 0 := fun h0 => hp0 (by rw [hq₀, h0, mul_zero])
            have hlt : q₀.natDegree < k := by
              have := congrArg Polynomial.natDegree hq₀
              rw [hd_p, Polynomial.natDegree_mul hPi.ne_zero hq₀0] at this; omega
            obtain ⟨j, h, hh_eq, hnd⟩ := ihk q₀.natDegree hlt q₀ rfl hq₀0
            exact ⟨j + 1, h, by rw [hq₀, hh_eq, pow_succ']; ring, hnd⟩
          · exact ⟨0, p, by simp, hpd⟩
      obtain ⟨j, h, hh_eq, hP_ndvd⟩ := hex_pow g hgm.ne_zero
      have hhm : h.Monic := (hPm.pow j).of_mul_monic_left (hh_eq ▸ hgm)
      have hj_le : j * P.natDegree ≤ m := by
        have := congrArg Polynomial.natDegree hh_eq
        rw [hgd, (hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow] at this; omega
      have hhd : h.natDegree = m - j * P.natDegree := by
        have := congrArg Polynomial.natDegree hh_eq
        rw [hgd, (hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow] at this; omega
      refine ⟨⟨j, h⟩, ?_, hh_eq.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff]
      refine ⟨by rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hPd_pos]; exact hj_le,
        ⟨hhm, hhd⟩, fun Q hQm hQi hQd => ?_⟩
      rcases Finset.mem_insert.mp (hfac Q hQm hQi (dvd_trans hQd ⟨P ^ j, by rw [hh_eq]; ring⟩)) with rfl | hQs
      · exact absurd hQd hP_ndvd
      · exact hQs

private lemma quadraticChar_ext_lift {q dP r : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (hdP : 1 ≤ dP) (hr : 1 ≤ r) (hPdvd : dP ∣ r)
    (ι : GaloisField q dP →ₐ[ZMod q] GaloisField q r) (u : GaloisField q dP) :
    quadraticChar (GaloisField q r) (ι u) = (quadraticChar (GaloisField q dP) u) ^ (r / dP) := by
  have : CharP (GaloisField q dP) q := inferInstance
  have : CharP (GaloisField q r) q := inferInstance
  have hchar_dP : ringChar (GaloisField q dP) ≠ 2 := by rw [ringChar.eq (GaloisField q dP) q]; exact hq
  have hchar_r : ringChar (GaloisField q r) ≠ 2 := by rw [ringChar.eq (GaloisField q r) q]; exact hq
  by_cases hu0 : u = 0
  · have hr_div_pos : 0 < r / dP := Nat.div_pos (Nat.le_of_dvd hr hPdvd) hdP
    rw [hu0, map_zero, quadraticChar_zero, quadraticChar_zero, zero_pow hr_div_pos.ne']
  · have hιu0 : ι u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hu0
    have hcast_L := quadraticChar_cast_eq_pow hchar_r hιu0
    have hcast_R := quadraticChar_cast_eq_pow hchar_dP hu0
    have hcard_r : Fintype.card (GaloisField q r) = q ^ r := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q r (by omega)
    have hcard_dP : Fintype.card (GaloisField q dP) = q ^ dP := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q dP (by omega)
    rw [hcard_r] at hcast_L; rw [hcard_dP] at hcast_R
    set t := r / dP
    have hr_eq : r = dP * t := (Nat.mul_div_cancel' hPdvd).symm
    have hq_odd : q % 2 = 1 := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq
    have hqdp_odd : q ^ dP % 2 = 1 := by rw [Nat.pow_mod]; simp [hq_odd]
    have hgeom : (q ^ dP - 1) * (∑ j ∈ Finset.range t, (q ^ dP) ^ j) = q ^ r - 1 := by
      rw [hr_eq, pow_mul]
      have hg : ∀ (a k : ℕ), 1 ≤ a → (a - 1) * ∑ j ∈ Finset.range k, a ^ j = a ^ k - 1 := fun a k ha => by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
          have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
          rw [Nat.sub_mul, one_mul, mul_comm a (a ^ k)]
          have h2 : a ^ k ≤ a ^ k * a := Nat.le_mul_of_pos_right _ ha
          omega
      exact hg (q ^ dP) t (Nat.one_le_pow dP q (Fact.out : q.Prime).pos)
    have hT_mod : (∑ j ∈ Finset.range t, (q ^ dP) ^ j) % 2 = t % 2 := by
      clear hgeom
      induction t with
      | zero => simp
      | succ t iht => rw [Finset.sum_range_succ, Nat.add_mod, iht, Nat.pow_mod, hqdp_odd]; simp
    have hexp : (q ^ r - 1) / 2 = ((q ^ dP - 1) / 2) * (∑ j ∈ Finset.range t, (q ^ dP) ^ j) := by
      have h1 : q ^ dP - 1 = 2 * ((q ^ dP - 1) / 2) := by omega
      have h2 := congrArg (· / 2) hgeom.symm
      rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h2
      exact h2
    have hval_cast : (quadraticChar (GaloisField q r) (ι u) : GaloisField q r) =
        ((quadraticChar (GaloisField q dP) u ^ t : ℤ) : GaloisField q r) := by
      rw [hcast_L, hexp, pow_mul, ← map_pow, ← hcast_R]
      have hpm : (quadraticChar (GaloisField q dP) u) ^ 2 = 1 := quadraticChar_sq_one hu0
      have hmod_pow : ∀ a : ℤ, a ^ 2 = 1 → ∀ m₁ m₂ : ℕ, m₁ % 2 = m₂ % 2 → a ^ m₁ = a ^ m₂ := by
        intro a ha m₁ m₂ hm
        rw [← Nat.div_add_mod m₁ 2, ← Nat.div_add_mod m₂ 2, pow_add, pow_add,
            pow_mul, pow_mul, ha, one_pow, one_pow, one_mul, one_mul, hm]
      have hpow_eq := hmod_pow _ hpm _ t hT_mod
      rw [show (ι (quadraticChar (GaloisField q dP) u : GaloisField q dP)) ^
            (∑ j ∈ Finset.range t, (q ^ dP) ^ j) =
            ((quadraticChar (GaloisField q dP) u ^ (∑ j ∈ Finset.range t, (q ^ dP) ^ j) : ℤ) :
              GaloisField q r) by simp, hpow_eq]
    have hneg := neg_one_ne_one_of_ringChar_ne_two hchar_r
    have hpm_r := quadraticChar_dichotomy hιu0
    have hpm_d := quadraticChar_dichotomy hu0
    have ht_pm : quadraticChar (GaloisField q dP) u ^ t = 1 ∨
        quadraticChar (GaloisField q dP) u ^ t = -1 := by
      rcases hpm_d with h | h
      · left; simp [h]
      · rw [h]; exact neg_one_pow_eq_or ℤ t
    rcases hpm_r with h1 | h1 <;> rcases ht_pm with h2 | h2
    · rw [h1, h2]
    · exfalso; rw [h1, h2] at hval_cast; push_cast at hval_cast; exact hneg hval_cast.symm
    · exfalso; rw [h1, h2] at hval_cast; push_cast at hval_cast; exact hneg hval_cast
    · rw [h1, h2]

private lemma irred_card_minpoly_roots {q r : ℕ} [Fact q.Prime] (hr : 1 ≤ r)
    {P : (ZMod q)[X]} (hPm : P.Monic) (hPirr : Irreducible P) (hPdvd : P.natDegree ∣ r) :
    (Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P)).card = P.natDegree := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Module.Finite (ZMod q) (AdjoinRoot P) := (AdjoinRoot.powerBasis hPm.ne_zero).finite
  have hset : Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P) =
      (P.map (algebraMap (ZMod q) (GaloisField q r))).roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact ⟨fun h => h ▸ minpoly.aeval (ZMod q) x,
      fun h => (minpoly.eq_of_irreducible_of_monic hPirr h hPm).symm⟩
  rw [hset]
  have hnd : (P.map (algebraMap (ZMod q) (GaloisField q r))).roots.Nodup :=
    Polynomial.nodup_roots ((PerfectField.separable_of_irreducible hPirr).map)
  rw [Multiset.toFinset_card_of_nodup hnd]
  have hsplits_r : (P.map (algebraMap (ZMod q) (GaloisField q r))).Splits := by
    have hdvd_fr : Module.finrank (ZMod q) (AdjoinRoot P) ∣
        Module.finrank (ZMod q) (GaloisField q r) := by
      rw [(AdjoinRoot.powerBasis hPm.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
          GaloisField.finrank (p := q) (by omega)]
      exact hPdvd
    obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod q) hdvd_fr
    have hdiv : P ∣ (X ^ Fintype.card (GaloisField q r) - X) := by
      have ha_root : P.aeval (ι (AdjoinRoot.root P)) = 0 := by
        rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
      have hmin_eq : minpoly (ZMod q) (ι (AdjoinRoot.root P)) = P :=
        (minpoly.eq_of_irreducible_of_monic hPirr ha_root hPm).symm
      rw [← hmin_eq]
      exact minpoly.dvd (ZMod q) _ (by
        simp only [map_sub, map_pow, aeval_X]
        exact sub_eq_zero.mpr (FiniteField.pow_card (ι (AdjoinRoot.root P))))
    have hne : (X ^ Fintype.card (GaloisField q r) - X : (ZMod q)[X]) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hQ2 : 1 < Fintype.card (GaloisField q r) := Fintype.one_lt_card
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by simpa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] using hQ2),
          Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      omega
    exact Polynomial.Splits.of_dvd
      (FiniteField.splits_X_pow_card_sub_X (p := q) (K := GaloisField q r))
      (Polynomial.map_ne_zero hne)
      (Polynomial.map_dvd (algebraMap (ZMod q) (GaloisField q r)) hdiv)
  rw [hsplits_r.natDegree_eq_card_roots.symm, hPm.natDegree_map]

/-- **Power-sum identity for `L(t)`**: factoring `L(t) = ∏_{j : Fin D} (1 - ω_j t)` over `ℂ`
(with `D = (lPoly q f).natDegree ≤ f.natDegree - 1`), every extension character sum satisfies
`charSumExt q f n = - ∑ j : Fin D, ω_j ^ n` for all `n ≥ 1`. -/
private theorem exists_reciprocal_roots_of_lPoly {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {f : (ZMod q)[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    ∃ (D : ℕ) (ω : Fin D → ℂ),
      D ≤ f.natDegree - 1 ∧
      ∀ n : ℕ, 1 ≤ n → charSumExt q f n = - ∑ j : Fin D, ω j ^ n := by
  let L := lPoly q f
  have hL0 : L.eval 0 = 1 := lPoly_eval_zero hd
  have hL_ne : L ≠ 0 := fun h0 => by rw [h0, eval_zero] at hL0; norm_num at hL0
  have hsplits : L.Splits := IsAlgClosed.splits L
  have hdeg_eq : L.roots.card = L.natDegree := hsplits.natDegree_eq_card_roots.symm
  set D := L.roots.card
  have hD_le : D ≤ f.natDegree - 1 := by rw [show D = L.natDegree from hdeg_eq]; exact lPoly_natDegree_le f
  let rootsList := L.roots.toList
  have hlen : rootsList.length = D := by simp [rootsList, D]
  let ω : Fin D → ℂ := fun j => (rootsList.get (j.cast hlen.symm))⁻¹
  have hroots_ne : ∀ j : Fin D, rootsList.get (j.cast hlen.symm) ≠ 0 := fun j hr0 => by
    have hmem : (0 : ℂ) ∈ L.roots := Multiset.mem_toList.mp (hr0 ▸ List.get_mem _ _)
    have := (Polynomial.mem_roots hL_ne).mp hmem
    rw [Polynomial.IsRoot, hL0] at this; norm_num at this
  have hL_prod : L = ∏ j : Fin D, (1 - C (ω j) * X) := by
    have hfac := hsplits.eq_prod_roots
    have hmult : (L.roots.map (fun r => X - C r)).prod =
        ∏ j : Fin D, (X - C (rootsList.get (j.cast hlen.symm))) := by
      rw [show L.roots = (rootsList : Multiset ℂ) from (Multiset.coe_toList _).symm,
          Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2; simp
    have hfactor : ∀ j : Fin D,
        X - C (rootsList.get (j.cast hlen.symm)) =
          C (-rootsList.get (j.cast hlen.symm)) * (1 - C (ω j) * X) := fun j => by
      simp only [ω, map_neg]
      have hne := hroots_ne j
      have : C (rootsList.get (j.cast hlen.symm)) * C (rootsList.get (j.cast hlen.symm))⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      linear_combination -X * this
    rw [hfac, hmult]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc]
    have hconst : L.leadingCoeff * ∏ j : Fin D, (-rootsList.get (j.cast hlen.symm)) = 1 := by
      have hL_rew : L = C (L.leadingCoeff * ∏ j : Fin D, (-rootsList.get (j.cast hlen.symm))) *
          ∏ j : Fin D, (1 - C (ω j) * X) := by
        conv_lhs => rw [hfac, hmult]
        simp_rw [hfactor]
        rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
      have hev := congrArg (fun p : ℂ[X] => p.eval 0) hL_rew
      simpa [hL0, eval_prod] using hev.symm
    rw [← map_mul, hconst, map_one, one_mul]
  -- Prove the formal power-series identity `L' = - L * ∑_{m ≥ 0} charSumExt q f (m + 1) * X^m`
  -- by truncating the Euler product over `Irreds N` modulo `X^(N + 1)`!
  have hlogderiv_eq : ∀ n : ℕ, 1 ≤ n →
      charSumExt q f n = - ∑ j : Fin D, ω j ^ n := by
    -- First compute `coeff (n - 1)` of `L'.toPowerSeries` using `hL_prod`:
    have hps_roots : (Polynomial.derivative L : PowerSeries ℂ) =
        - (L : PowerSeries ℂ) *
          PowerSeries.mk (fun m => ∑ j : Fin D, ω j ^ (m + 1)) := by
      -- Product rule on `L = ∏ j : Fin D, (1 - C (ω j) * X)` in `ℂ⟦X⟧`!
      have hgeom : ∀ a : ℂ,
          (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun m => a ^ m) = 1 := fun a => by
        ext m
        cases m with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ m =>
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
              PowerSeries.coeff_one]
          simp [pow_succ']
      have hprod_deriv : ∀ (s : Finset (Fin D)),
          PowerSeries.derivative
            (∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)) =
          -(∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)) *
            ∑ j ∈ s, PowerSeries.C (ω j) * PowerSeries.mk (fun m => ω j ^ m) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
              Derivation.leibniz, ih]
          have hda : PowerSeries.derivative (1 - PowerSeries.C (ω a) * PowerSeries.X) =
              -PowerSeries.C (ω a) := by simp
          rw [hda]
          have hga := hgeom (ω a)
          set Ps : PowerSeries ℂ := ∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)
          set fa : PowerSeries ℂ := 1 - PowerSeries.C (ω a) * PowerSeries.X
          set ga : PowerSeries ℂ := PowerSeries.mk fun m => ω a ^ m
          set ca : PowerSeries ℂ := PowerSeries.C (ω a)
          set Ss : PowerSeries ℂ := ∑ j ∈ s, PowerSeries.C (ω j) * PowerSeries.mk fun m => ω j ^ m
          have h1 : fa * (-(Ps * Ss)) + Ps * (-ca) = -(fa * Ps) * (ca * ga + Ss) := by
            have hfa : fa * ga = 1 := hga
            calc fa * (-(Ps * Ss)) + Ps * (-ca)
                = -(fa * Ps) * Ss - Ps * ca * (fa * ga) := by rw [hfa]; ring
              _ = -(fa * Ps) * (ca * ga + Ss) := by ring
          simpa [Ps, fa, ga, ca, Ss, smul_eq_mul, add_comm, mul_comm, mul_left_comm, mul_assoc] using h1
      have hcast_L : (L : PowerSeries ℂ) =
          ∏ j : Fin D, (1 - PowerSeries.C (ω j) * PowerSeries.X) := by
        rw [hL_prod]
        have hind : ∀ s : Finset (Fin D),
            ((∏ j ∈ s, (1 - C (ω j) * X) : ℂ[X]) : PowerSeries ℂ) =
              ∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
            simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
              Polynomial.coe_X]
        exact hind Finset.univ
      rw [← PowerSeries.derivative_coe, hcast_L, hprod_deriv]
      congr 1
      ext m
      simp [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']
    -- Second, prove via the finite Euler product up to degree `N = n` that for all `m < n`,
    -- `coeff m (L'.toPowerSeries) = coeff m (- L * mk (fun k => charSumExt q f (k + 1)))`!
    intro n hn
    have hps_euler : ∀ m < n,
        PowerSeries.coeff m (Polynomial.derivative L : PowerSeries ℂ) =
          PowerSeries.coeff m ((L : PowerSeries ℂ) *
            PowerSeries.mk (fun k => charSumExt q f (k + 1))) := by
      let Irreds : Finset (ZMod q)[X] :=
        (Finset.Icc 1 n).biUnion fun k => (monicPolys k).filter Irreducible
      have hIrreds_spec : ∀ P : (ZMod q)[X],
          P ∈ Irreds ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
        intro P
        simp only [Irreds, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff]
        exact ⟨fun ⟨k, ⟨h1, h2⟩, ⟨hm, hd'⟩, hirr⟩ => ⟨hm, hirr, hd' ▸ h1, hd' ▸ h2⟩,
          fun ⟨hm, hirr, h1, h2⟩ => ⟨P.natDegree, ⟨h1, h2⟩, ⟨hm, rfl⟩, hirr⟩⟩
      let geomInv (P : (ZMod q)[X]) : PowerSeries ℂ :=
        PowerSeries.mk fun r =>
          if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0
      let fac (P : (ZMod q)[X]) : PowerSeries ℂ :=
        1 - PowerSeries.C (polyChar f P : ℂ) * PowerSeries.X ^ P.natDegree
      have hfac_inv : ∀ P ∈ Irreds, fac P * geomInv P = 1 := fun P hP => by
        have hk_pos : 0 < P.natDegree := (hIrreds_spec P).mp hP |>.2.2.1
        ext r
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
        by_cases hr0 : r = 0
        · subst hr0; simp [show ¬ P.natDegree ≤ 0 by omega]
        · simp only [hr0, ite_false]
          by_cases hdvd : P.natDegree ∣ r
          · have hge : P.natDegree ≤ r := Nat.le_of_dvd (by omega) hdvd
            have hdvd' : P.natDegree ∣ r - P.natDegree := by
              obtain ⟨t, ht⟩ := hdvd; exact ⟨t - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; exact congrArg (· - P.natDegree) ht⟩
            have hdiv : (r - P.natDegree) / P.natDegree + 1 = r / P.natDegree := by
              obtain ⟨t, ht⟩ := hdvd
              have ht1 : 1 ≤ t := by nlinarith
              rw [ht, Nat.mul_div_cancel_left _ hk_pos,
                  show P.natDegree * t - P.natDegree = P.natDegree * (t - 1) by
                    rw [Nat.mul_sub_left_distrib, mul_one],
                  Nat.mul_div_cancel_left _ hk_pos]; omega
            simp only [geomInv, PowerSeries.coeff_mk, hdvd, ite_true, hge, hdvd', ← pow_succ', hdiv,
              sub_self]
          · by_cases hge : P.natDegree ≤ r
            · have hndvd' : ¬ P.natDegree ∣ r - P.natDegree := fun ⟨t, ht⟩ => hdvd ⟨t + 1, by
                have h1 : P.natDegree * (t + 1) = P.natDegree * t + P.natDegree := by ring
                omega⟩
              simp [geomInv, PowerSeries.coeff_mk, hdvd, hge, hndvd']
            · simp [hdvd, hge]
      let Qn : PowerSeries ℂ := ∏ P ∈ Irreds, fac P
      let En : PowerSeries ℂ := ∏ P ∈ Irreds, geomInv P
      have hQE : Qn * En = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one hfac_inv
      -- Match coefficients of `En` and `L` for all `r ≤ n` (unique factorization of monic polynomials!).
      have hEn_coeff : ∀ r ≤ n, PowerSeries.coeff r En = PowerSeries.coeff r (L : PowerSeries ℂ) := by
        intro r hr
        have hsum_c : ∀ (s : Finset ℕ) (g : ℕ → ℂ[X]),
            (∑ t ∈ s, g t).coeff r = ∑ t ∈ s, (g t).coeff r := fun s g => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
        have hL_r : PowerSeries.coeff r (L : PowerSeries ℂ) = lCoeff q f r := by
          rw [Polynomial.coeff_coe]
          by_cases hlt : r < f.natDegree
          · unfold L lPoly
            rw [hsum_c, Finset.sum_eq_single r]
            · simp
            · intro k _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_range.mpr hlt) h
          · unfold L lPoly
            rw [hsum_c, Finset.sum_eq_zero (fun k hk => by
              have := Finset.mem_range.mp hk; simp [show r ≠ k by omega])]
            unfold lCoeff
            have h0 := sum_polyChar_monic_eq_zero_of_ge hq hf hsf hd (by omega : f.natDegree ≤ r)
            exact_mod_cast h0.symm
        rw [hL_r]
        -- Expand `En.coeff r` as sum over exponent vectors `e : Irreds → ℕ` with `∑ e_P * deg P = r`!
        -- By `Finset.induction_on s`, prove for every `s ⊆ Irreds` and every `m`:
        -- `coeff m (∏ P ∈ s, geomInv P) = ∑ g ∈ (monicPolys m).filter (all monic irred factors ∈ s), ψ(g)`.
        rw [euler_product_coeff_eq f Irreds (fun P hP => let h := (hIrreds_spec P).mp hP; ⟨h.1, h.2.1, h.2.2.1⟩) r]
        unfold lCoeff
        congr 1
        ext g; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hg Q hQm hQi hQd
        obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hg
        have hQd_le : Q.natDegree ≤ r := by
          have := Polynomial.natDegree_le_of_dvd hQd hgm.ne_zero; omega
        exact (hIrreds_spec Q).mpr ⟨hQm, hQi, hQi.natDegree_pos, by omega⟩
      -- Differentiate `Qn * L ≡ 1 (mod X^(n+1))` and multiply by `En`!
      have hQL_mod : ∀ r ≤ n, PowerSeries.coeff r (Qn * (L : PowerSeries ℂ)) =
          PowerSeries.coeff r 1 := fun r hr => by
        have hsub : ∀ j ≤ n, PowerSeries.coeff j ((L : PowerSeries ℂ) - En) = 0 := fun j hj => by
          rw [map_sub, hEn_coeff j hj, sub_self]
        have hmul0 : PowerSeries.coeff r (Qn * ((L : PowerSeries ℂ) - En)) = 0 := by
          rw [PowerSeries.coeff_mul]
          exact Finset.sum_eq_zero fun pq hpq => by
            have hle : pq.2 ≤ n := by have := mem_antidiagonal.mp hpq; omega
            rw [hsub pq.2 hle, mul_zero]
        rw [mul_sub, map_sub, hQE, sub_eq_zero] at hmul0
        exact hmul0
      have hdQL : ∀ k < n, PowerSeries.coeff k (PowerSeries.derivative (Qn * (L : PowerSeries ℂ))) = 0 := by
        intro k hk
        rw [PowerSeries.coeff_derivative, hQL_mod (k + 1) (by omega),
            PowerSeries.coeff_one, ite_eq_right (by omega), zero_mul]
      have hlog_mod : ∀ k < n,
          PowerSeries.coeff k (Polynomial.derivative L : PowerSeries ℂ) =
            PowerSeries.coeff k (-(L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En)) := by
        intro k hk
        have h1 : PowerSeries.coeff k (En * PowerSeries.derivative (Qn * (L : PowerSeries ℂ))) = 0 := by
          rw [PowerSeries.coeff_mul]
          exact Finset.sum_eq_zero fun pq hpq => by
            have hle : pq.2 < n := by have := mem_antidiagonal.mp hpq; omega
            rw [hdQL pq.2 hle, mul_zero]
        rw [Derivation.leibniz, mul_add] at h1
        simp only [smul_eq_mul] at h1
        have h2 : En * (Qn * PowerSeries.derivative (L : PowerSeries ℂ)) =
            PowerSeries.derivative (L : PowerSeries ℂ) := by
          rw [← mul_assoc, mul_comm En Qn, hQE, one_mul]
        rw [h2, PowerSeries.derivative_coe] at h1
        have h3 : En * ((L : PowerSeries ℂ) * PowerSeries.derivative Qn) =
            (L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En) := by ring
        rw [h3, map_add] at h1
        rw [neg_mul, map_neg]
        linear_combination h1
      -- Identify `coeff k (Qn' * En) = - charSumExt q f (k + 1)` for all `k < n`!
      have hQE_deriv : PowerSeries.derivative Qn * En =
          - ∑ P ∈ Irreds,
              PowerSeries.C ((P.natDegree : ℂ) * (polyChar f P : ℂ)) *
                PowerSeries.X ^ (P.natDegree - 1) * geomInv P := by
        exact powerSeries_log_deriv_prod Irreds fac geomInv Polynomial.natDegree
          (fun P => (polyChar f P : ℂ)) hfac_inv (fun P _ => by
            have hdp_all : ∀ k : ℕ, PowerSeries.derivative (PowerSeries.X ^ k : PowerSeries ℂ) =
                PowerSeries.C (k : ℂ) * PowerSeries.X ^ (k - 1) := fun k => by
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ, Derivation.leibniz, ihk, PowerSeries.derivative_X, smul_eq_mul,
                    smul_eq_mul, mul_one]
                cases k with
                | zero => simp
                | succ k =>
                  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
                  rw [pow_succ]; ring
            have hC0 : PowerSeries.derivative (PowerSeries.C (polyChar f P : ℂ) : PowerSeries ℂ) = 0 :=
              PowerSeries.derivative_C
            change PowerSeries.derivative
              (1 - PowerSeries.C (polyChar f P : ℂ) * PowerSeries.X ^ P.natDegree) = _
            rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, hC0, hdp_all P.natDegree,
                smul_eq_mul, smul_eq_mul, mul_zero, add_zero, zero_sub, map_mul]; ring)
      -- Now compare `charSumExt q f (k + 1)` with `∑_{P ∈ Irreds, deg P ∣ k + 1} deg P * ψ(P)^((k+1)/deg P)`!
      intro m hm
      rw [hlog_mod m hm]
      -- Sign check: `En = L` mod `X^(n+1)` and `Qn * En = 1` ⇒ `L' = - L * (Qn' * En) = + L * mk S_{k+1}`!
      have hcoeff_QE : ∀ k < n,
          PowerSeries.coeff k (PowerSeries.derivative Qn * En) =
            - charSumExt q f (k + 1) := by
        intro k hk
        rw [hQE_deriv, map_neg, map_sum, neg_inj]
        set r := k + 1
        have hr1 : 1 ≤ r := by omega
        have hrm : r ≤ n := by omega
        -- Compute `coeff k (C (deg P * ψ(P)) * X^(deg P - 1) * geomInv P)`!
        have hsum_P : ∑ P ∈ Irreds,
              PowerSeries.coeff k
                (PowerSeries.C ((P.natDegree : ℂ) * (polyChar f P : ℂ)) *
                  PowerSeries.X ^ (P.natDegree - 1) * geomInv P) =
            ∑ P ∈ Irreds.filter (fun P => P.natDegree ∣ r),
              (P.natDegree : ℂ) * (polyChar f P : ℂ) ^ (r / P.natDegree) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hd_pos : 0 < P.natDegree := (hIrreds_spec P).mp hP |>.2.2.1
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
          by_cases hle : P.natDegree - 1 ≤ k
          · simp only [hle, ite_true, geomInv, PowerSeries.coeff_mk]
            by_cases hdvd : P.natDegree ∣ r
            · have hdvd' : P.natDegree ∣ k - (P.natDegree - 1) := by
                have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
                rw [hk_eq]; obtain ⟨t, ht⟩ := hdvd
                exact ⟨t - 1, by rw [Nat.mul_sub_left_distrib, mul_one, ← ht]⟩
              have hq_eq : (k - (P.natDegree - 1)) / P.natDegree + 1 = r / P.natDegree := by
                have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
                rw [hk_eq]; obtain ⟨t, ht⟩ := hdvd
                cases t with
                | zero => simp at ht
                | succ t =>
                  rw [ht, Nat.mul_div_cancel_left _ hd_pos,
                      show P.natDegree * (t + 1) - P.natDegree = P.natDegree * t by
                        rw [Nat.mul_add, mul_one, Nat.add_sub_cancel],
                      Nat.mul_div_cancel_left _ hd_pos]
              simp only [hdvd, hdvd', ite_true]
              rw [mul_assoc, ← pow_succ', hq_eq]
            · have hndvd' : ¬ P.natDegree ∣ k - (P.natDegree - 1) := fun ⟨t, ht⟩ =>
                hdvd ⟨t + 1, by
                  have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
                  have h1 : P.natDegree * (t + 1) = P.natDegree * t + P.natDegree := by ring
                  have hle_r : P.natDegree ≤ r := by omega
                  omega⟩
              simp [hdvd, hndvd']
          · have hndvd : ¬ P.natDegree ∣ r := fun hd => by
              have := Nat.le_of_dvd (by omega : 0 < r) hd; omega
            simp [hle, hndvd]
        rw [hsum_P]
        -- Partition `x ∈ GaloisField q r` by `P = minpoly (ZMod q) x`!
        unfold charSumExt
        rw [dite_eq_right (by omega : r ≠ 0)]
        have hpart_min :
            ∑ x : GaloisField q r, (quadraticChar (GaloisField q r) (f.aeval x) : ℂ) =
              ∑ P ∈ Irreds.filter (fun P => P.natDegree ∣ r),
                ∑ x ∈ Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P),
                  (quadraticChar (GaloisField q r) (f.aeval x) : ℂ) := by
          symm
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            refine ⟨minpoly (ZMod q) x, ?_, rfl⟩
            have hint : IsIntegral (ZMod q) x := Algebra.IsIntegral.isIntegral x
            have hm := minpoly.monic hint
            have hirr := minpoly.irreducible hint
            have hdvd : (minpoly (ZMod q) x).natDegree ∣ r := by
              have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod q) x)
              have h2 := Module.finrank_mul_finrank (ZMod q)
                (IntermediateField.adjoin (ZMod q) ({x} : Set (GaloisField q r)))
                (GaloisField q r)
              rw [h1, GaloisField.finrank (p := q) (by omega)] at h2
              exact ⟨_, h2.symm⟩
            exact ⟨(hIrreds_spec _).mpr ⟨hm, hirr, hirr.natDegree_pos,
              le_trans (Nat.le_of_dvd hr1 hdvd) hrm⟩, hdvd⟩
          · intro P₁ _ P₂ _ hne
            exact Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart_min]
        refine Finset.sum_congr rfl fun P hP => ?_
        obtain ⟨hP_irr_mem, hPdvd⟩ := Finset.mem_filter.mp hP
        obtain ⟨hPm, hPirr, hPd_pos, _⟩ := (hIrreds_spec P).mp hP_irr_mem
        set dP := P.natDegree
        have : Fact (Irreducible P) := ⟨hPirr⟩
        have : Module.Finite (ZMod q) (AdjoinRoot P) := (AdjoinRoot.powerBasis hPm.ne_zero).finite
        have : Finite (AdjoinRoot P) := Module.finite_of_finite (ZMod q) (M := AdjoinRoot P)
        have hcard_root : Nat.card (AdjoinRoot P) = q ^ dP := by
          rw [← FiniteField.pow_finrank_eq_natCard q (AdjoinRoot P),
              (AdjoinRoot.powerBasis hPm.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
        let eP : AdjoinRoot P ≃ₐ[ZMod q] GaloisField q dP :=
          GaloisField.algEquivGaloisField (p := q) dP hcard_root
        let β : GaloisField q dP := eP (AdjoinRoot.root P)
        have hβ_root : P.aeval β = 0 := by
          rw [show β = eP.toAlgHom (AdjoinRoot.root P) from rfl,
              Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]; simp
        have hpc := polyChar_irred_eq_quadraticChar hq hPd_pos (f := f) hPm hPirr rfl hβ_root
        -- Every root `x ∈ GaloisField q r` of `P` satisfies `χ_r(f(x)) = χ_{dP}(f(β))^(r/dP) = ψ(P)^(r/dP)`!
        have hval : ∀ x : GaloisField q r, minpoly (ZMod q) x = P →
            quadraticChar (GaloisField q r) (f.aeval x) = (polyChar f P) ^ (r / dP) := by
          intro x hx
          have hx_root : P.aeval x = 0 := hx ▸ minpoly.aeval (ZMod q) x
          let φ : AdjoinRoot P →ₐ[ZMod q] GaloisField q r := AdjoinRoot.liftAlgHom P (Algebra.ofId (ZMod q) (GaloisField q r)) x hx_root
          let ι : GaloisField q dP →ₐ[ZMod q] GaloisField q r := φ.comp eP.symm.toAlgHom
          have hι_β : ι β = x := by
            change φ (eP.symm (eP (AdjoinRoot.root P))) = x
            rw [AlgEquiv.symm_apply_apply]; exact AdjoinRoot.liftAlgHom_root P _ x hx_root
          have hfx : f.aeval x = ι (f.aeval β) := by
            rw [← hι_β, Polynomial.aeval_algHom_apply]
          rw [hfx, hpc]
          exact quadraticChar_ext_lift hq hPd_pos hr1 hPdvd ι (f.aeval β)
        have hcount : (Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P)).card = dP :=
          irred_card_minpoly_roots hr1 hPm hPirr hPdvd
        have hsum_eq :
            ∑ x ∈ Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P),
              (quadraticChar (GaloisField q r) (f.aeval x) : ℂ) =
            ∑ _x ∈ Finset.univ.filter (fun x : GaloisField q r => minpoly (ZMod q) x = P),
              ((polyChar f P : ℂ) ^ (r / dP)) :=
          Finset.sum_congr rfl fun x hx => by
            exact_mod_cast hval x (Finset.mem_filter.mp hx).2
        rw [hsum_eq, Finset.sum_const, hcount, nsmul_eq_mul]
      rw [neg_mul, map_neg]
      have hsum_eq : PowerSeries.coeff m ((L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En)) =
          - PowerSeries.coeff m ((L : PowerSeries ℂ) * PowerSeries.mk (fun k => charSumExt q f (k + 1))) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hle : pq.2 < n := by have := HasAntidiagonal.mem_antidiagonal.mp hpq; omega
        rw [hcoeff_QE pq.2 hle, PowerSeries.coeff_mk]; ring
      rw [hsum_eq, neg_neg]
    -- Wait: check sign between `hps_roots` (`L' = -L * mk (∑ ω_j^(k+1))`) and `hps_euler` (`L' = -L * (-mk S_{k+1}) = +L * mk S_{k+1}`)!
    -- Cancel unit `L` by strong induction on `m < n`!
    have hL_const : PowerSeries.coeff 0 (L : PowerSeries ℂ) = 1 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, hL0]
    have hcancel : ∀ m < n,
        charSumExt q f (m + 1) + ∑ j : Fin D, ω j ^ (m + 1) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hm
        have h1 := hps_euler m hm
        have h2 := congrArg (PowerSeries.coeff m) hps_roots
        rw [h2] at h1
        have hsum_zero : PowerSeries.coeff m ((L : PowerSeries ℂ) *
            PowerSeries.mk (fun k => charSumExt q f (k + 1) + ∑ j : Fin D, ω j ^ (k + 1))) = 0 := by
          have hmk : PowerSeries.mk (fun k => charSumExt q f (k + 1) + ∑ j : Fin D, ω j ^ (k + 1)) =
              PowerSeries.mk (fun k => charSumExt q f (k + 1)) +
              PowerSeries.mk (fun k => ∑ j : Fin D, ω j ^ (k + 1)) := by ext k; simp
          rw [hmk, mul_add, map_add]
          simp only [neg_mul, map_neg] at h1
          linear_combination -h1
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)] at hsum_zero
        · simpa [hL_const] using hsum_zero
        · intro pq hpq hne
          have hadd := mem_antidiagonal.mp hpq
          have hlt : pq.2 < m := by
            by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
          simp [PowerSeries.coeff_mk, ihm pq.2 hlt (by omega)]
        · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
    have hres := hcancel (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hres
    linear_combination hres
  exact ⟨D, ω, hD_le, hlogderiv_eq⟩

/-- **Classical Weil Quadratic Character-Sum Bound (Unconditional)**:
for every odd prime `q` and every squarefree monic polynomial `f : (ZMod q)[X]` of degree
`d = f.natDegree ≥ 1`,
`|∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤ (d - 1 : ℝ) * √q`. -/
theorem weil_quadratic_char_sum_bound {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {f : (ZMod q)[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt q := by
  have hchar_q : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  by_cases hd1 : f.natDegree = 1
  · have h0 := quadraticChar_sum_deg1 hchar_q hf hd1
    have h0r : ∑ x : ZMod q, ((quadraticChar (ZMod q) (f.eval x) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h0
    simp only [hd1, Nat.sub_self, Nat.cast_zero, zero_mul, h0r, abs_zero, le_refl]
  by_cases hd2 : f.natDegree = 2
  · have hm1 := quadraticChar_sum_deg2 hchar_q hf hsf hd2
    have hm1r : ∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ) = -1 := by exact_mod_cast hm1
    rw [hm1r, hd2]
    simp only [show 2 - 1 = 1 by omega, Nat.cast_one, one_mul, abs_neg, abs_one]
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (Fact.out : q.Prime).pos
  -- General case `d ≥ 3`!
  have hd3 : 3 ≤ f.natDegree := by omega
  obtain ⟨D, ω, hD_le, hS_eq⟩ := exists_reciprocal_roots_of_lPoly hq hf hsf hd
  have hω_le : ∀ j : Fin D, ‖ω j‖ ≤ Real.sqrt q := by
    by_cases hodd : f.natDegree % 2 = 1
    · refine norm_le_of_power_sum_bound (k := 1) (R := Real.sqrt q)
        (C := ((32 * f.natDegree + 1 : ℕ) : ℝ)) le_rfl
        (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).pos))
        (by positivity) fun m hm => ?_
      rw [one_mul]
      have hS := hS_eq m hm
      have hnorm_S : ‖∑ j : Fin D, ω j ^ m‖ = ‖charSumExt q f m‖ := by
        rw [hS, norm_neg]
      rw [hnorm_S]
      have hchar_E : ringChar (GaloisField q m) ≠ 2 := by
        have : CharP (GaloisField q m) q := inferInstance
        rw [ringChar.eq (GaloisField q m) q]; exact hq
      have hf_m_monic : (f.map (algebraMap (ZMod q) (GaloisField q m))).Monic := hf.map _
      have hf_m_deg : (f.map (algebraMap (ZMod q) (GaloisField q m))).natDegree = f.natDegree :=
        hf.natDegree_map _
      have hstep := stepanov_char_sum_le_odd hchar_E hf_m_monic
        (by rwa [hf_m_deg]) (by rwa [hf_m_deg])
      have hcard_E : Fintype.card (GaloisField q m) = q ^ m := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q m (by omega)
      rw [hf_m_deg, hcard_E] at hstep
      have hsqrt_pow : Real.sqrt ((q ^ m : ℕ) : ℝ) = Real.sqrt q ^ m := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm, Real.rpow_mul (Nat.cast_nonneg q),
          Real.rpow_natCast]
      rw [hsqrt_pow] at hstep
      have hnorm_eq : ‖charSumExt q f m‖ =
          |∑ x : GaloisField q m,
            (quadraticChar (GaloisField q m) ((f.map (algebraMap (ZMod q) (GaloisField q m))).eval x) : ℝ)| := by
        unfold charSumExt
        rw [dite_eq_right (by omega : m ≠ 0)]
        have heq_c : ∑ x : GaloisField q m, (quadraticChar (GaloisField q m) (f.aeval x) : ℂ) =
            ((∑ x : GaloisField q m,
              (quadraticChar (GaloisField q m) ((f.map (algebraMap (ZMod q) (GaloisField q m))).eval x) : ℝ) : ℝ) : ℂ) := by
          push_cast
          exact Finset.sum_congr rfl fun x _ => by rw [Polynomial.aeval_def, Polynomial.eval_map]
        rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]; exact hstep
    · -- Even `d ≥ 4`: pick irreducible factor `f₁ ∣ f` of degree `k ≥ 1`, so `f` has a root in `𝔽_{q^{k*m}}`!
      have hd_even : f.natDegree % 2 = 0 := by omega
      have hd4 : 4 ≤ f.natDegree := by omega
      obtain ⟨f₁, hf₁_irr, hf₁_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd
      let k := f₁.natDegree
      have hk : 1 ≤ k := hf₁_irr.natDegree_pos
      let f₁m := C f₁.leadingCoeff⁻¹ * f₁
      have hf₁m_monic : f₁m.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
      have hf₁m_irr : Irreducible f₁m :=
        (associated_unit_mul_left f₁ (C f₁.leadingCoeff⁻¹)
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))))).irreducible_iff.mpr hf₁_irr
      have : Fact (Irreducible f₁m) := ⟨hf₁m_irr⟩
      have : Module.Finite (ZMod q) (AdjoinRoot f₁m) := (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finite
      have : Finite (AdjoinRoot f₁m) :=
        Module.finite_of_finite (ZMod q) (M := AdjoinRoot f₁m)
      have hcard_root : Nat.card (AdjoinRoot f₁m) = q ^ k := by
        rw [← FiniteField.pow_finrank_eq_natCard q (AdjoinRoot f₁m),
            (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank,
            AdjoinRoot.powerBasis_dim,
            show f₁m.natDegree = k from Polynomial.natDegree_C_mul
              (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))]
      refine norm_le_of_power_sum_bound (k := k) (R := Real.sqrt q)
        (C := ((32 * f.natDegree + 2 : ℕ) : ℝ)) hk
        (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).pos))
        (by positivity) fun m hm => ?_
      have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
      have hnorm_S : ‖∑ j : Fin D, ω j ^ (k * m)‖ = ‖charSumExt q f (k * m)‖ := by
        rw [hS_eq (k * m) hkm, norm_neg]
      rw [hnorm_S]
      have hchar_E : ringChar (GaloisField q (k * m)) ≠ 2 := by
        have : CharP (GaloisField q (k * m)) q := inferInstance
        rw [ringChar.eq (GaloisField q (k * m)) q]; exact hq
      have hdvd_fr : Module.finrank (ZMod q) (AdjoinRoot f₁m) ∣
          Module.finrank (ZMod q) (GaloisField q (k * m)) := by
        rw [(AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank,
            AdjoinRoot.powerBasis_dim,
            GaloisField.finrank (p := q) (by omega),
            show f₁m.natDegree = k from Polynomial.natDegree_C_mul
              (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))]
        exact dvd_mul_right k m
      obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod q) hdvd_fr
      let a : GaloisField q (k * m) := ι (AdjoinRoot.root f₁m)
      have ha_root : (f.map (algebraMap (ZMod q) (GaloisField q (k * m)))).eval a = 0 := by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
        obtain ⟨g₀, hg₀⟩ := hf₁_dvd
        rw [hg₀, map_mul]
        have hf₁0 : f₁.aeval (AdjoinRoot.root f₁m) = 0 := by
          have h1 : f₁m.aeval (AdjoinRoot.root f₁m) = 0 := by simp [AdjoinRoot.aeval_eq]
          have : f₁ = C f₁.leadingCoeff * f₁m := by
            simp [f₁m, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
          rw [this, map_mul, h1, mul_zero]
        rw [hf₁0, zero_mul, map_zero]
      have hf_m_monic : (f.map (algebraMap (ZMod q) (GaloisField q (k * m)))).Monic := hf.map _
      have hf_m_deg : (f.map (algebraMap (ZMod q) (GaloisField q (k * m)))).natDegree = f.natDegree :=
        hf.natDegree_map _
      have hf_m_sf : Squarefree (f.map (algebraMap (ZMod q) (GaloisField q (k * m)))) := by
        exact (PerfectField.separable_iff_squarefree.mpr hsf).map |>
          PerfectField.separable_iff_squarefree.mp
      have hstep := stepanov_char_sum_le_even_sf_of_root hchar_E hf_m_monic hf_m_sf
        (by rwa [hf_m_deg]) (by rwa [hf_m_deg]) ha_root
      have hcard_E : Fintype.card (GaloisField q (k * m)) = q ^ (k * m) := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (k * m) (by omega)
      rw [hf_m_deg, hcard_E] at hstep
      have hsqrt_pow : Real.sqrt ((q ^ (k * m) : ℕ) : ℝ) = Real.sqrt q ^ (k * m) := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm, Real.rpow_mul (Nat.cast_nonneg q),
          Real.rpow_natCast]
      rw [hsqrt_pow] at hstep
      have hnorm_eq : ‖charSumExt q f (k * m)‖ =
          |∑ x : GaloisField q (k * m),
            (quadraticChar (GaloisField q (k * m))
              ((f.map (algebraMap (ZMod q) (GaloisField q (k * m)))).eval x) : ℝ)| := by
        unfold charSumExt
        rw [dite_eq_right (by omega : k * m ≠ 0)]
        have heq_c : ∑ x : GaloisField q (k * m),
              (quadraticChar (GaloisField q (k * m)) (f.aeval x) : ℂ) =
            ((∑ x : GaloisField q (k * m),
              (quadraticChar (GaloisField q (k * m))
                ((f.map (algebraMap (ZMod q) (GaloisField q (k * m)))).eval x) : ℝ) : ℝ) : ℂ) := by
          push_cast
          exact Finset.sum_congr rfl fun x _ => by rw [Polynomial.aeval_def, Polynomial.eval_map]
        rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
      rwa [hnorm_eq]
  -- Conclude `|S_1| = ‖- ∑ j, ω j‖ ≤ ∑ j, ‖ω j‖ ≤ D √q ≤ (d - 1) √q`!
  have hS1_eq : ‖charSumExt q f 1‖ =
      |∑ x : ZMod q, (quadraticChar (ZMod q) (f.eval x) : ℝ)| := by
    unfold charSumExt
    rw [dite_eq_right one_ne_zero]
    let e : ZMod q ≃ₐ[ZMod q] GaloisField q 1 :=
      GaloisField.algEquivGaloisField (p := q) 1 (by rw [Nat.card_zmod, pow_one])
    have hsum_iso : ∑ x : GaloisField q 1, (quadraticChar (GaloisField q 1) (f.aeval x) : ℂ) =
        ∑ y : ZMod q, (quadraticChar (ZMod q) (f.eval y) : ℂ) := by
      have hbij := Equiv.sum_comp e.toEquiv (fun x : GaloisField q 1 =>
        (quadraticChar (GaloisField q 1) (f.aeval x) : ℂ))
      rw [← hbij]
      refine Finset.sum_congr rfl fun y _ => ?_
      have haev : f.aeval (e.toEquiv y) = e (f.eval y) := by
        change f.aeval (e.toAlgHom y) = e.toAlgHom (f.eval y)
        rw [Polynomial.aeval_algHom_apply e.toAlgHom y f, Polynomial.aeval_def]; simp
      rw [haev]
      congr 1
      by_cases hy0 : f.eval y = 0
      · simp [hy0]
      · have hey0 : e (f.eval y) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hy0
        have hsq : quadraticChar (ZMod q) (f.eval y) = 1 ↔
            quadraticChar (GaloisField q 1) (e (f.eval y)) = 1 := by
          rw [quadraticChar_one_iff_isSquare hy0, quadraticChar_one_iff_isSquare hey0]
          exact ⟨fun ⟨r, hr⟩ => ⟨e r, by rw [← map_mul, ← hr]⟩,
            fun ⟨r, hr⟩ => ⟨e.symm r, by rw [← map_mul, ← hr, AlgEquiv.symm_apply_apply]⟩⟩
        rcases quadraticChar_dichotomy hy0 with h1 | h1 <;>
        rcases quadraticChar_dichotomy hey0 with h2 | h2 <;> simp_all
    rw [hsum_iso]
    have hcast : ∑ y : ZMod q, (quadraticChar (ZMod q) (f.eval y) : ℂ) =
        ((∑ y : ZMod q, (quadraticChar (ZMod q) (f.eval y) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hS1_eq, hS_eq 1 le_rfl, norm_neg]
  calc ‖∑ j : Fin D, ω j ^ 1‖ = ‖∑ j : Fin D, ω j‖ := by simp
    _ ≤ ∑ j : Fin D, ‖ω j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin D, Real.sqrt q := Finset.sum_le_sum fun j _ => hω_le j
    _ = (D : ℝ) * Real.sqrt q := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le) (Real.sqrt_nonneg _)

/-! ### Section 6: Generalization to Arbitrary Odd-Characteristic Finite Fields `𝔽_{p^m}` -/

private lemma quadraticChar_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) (a : F₁) :
    quadraticChar F₂ (e a) = quadraticChar F₁ a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hea : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hsq : quadraticChar F₂ (e a) = 1 ↔ quadraticChar F₁ a = 1 := by
      rw [quadraticChar_one_iff_isSquare hea, quadraticChar_one_iff_isSquare ha]
      exact ⟨fun ⟨r, hr⟩ => ⟨e.symm r, by
        apply e.injective; simpa [map_mul] using hr⟩,
        fun ⟨r, hr⟩ => ⟨e r, by simpa [map_mul] using congrArg e hr⟩⟩
    rcases quadraticChar_dichotomy ha with h1 | h1 <;>
    rcases quadraticChar_dichotomy hea with h2 | h2 <;> simp_all

private lemma ringChar_ne_two_of_ringHom {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] (hF : ringChar F ≠ 2) (ι : F →+* E) :
    ringChar E ≠ 2 := by
  have : CharP E (ringChar F) :=
    ⟨fun n => by rw [← map_natCast ι n, map_eq_zero_iff ι ι.injective,
      CharP.cast_eq_zero_iff F (ringChar F) n]⟩
  rw [ringChar.eq E (ringChar F)]
  exact hF

private lemma quadraticChar_norm_eq_field {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hF : ringChar F ≠ 2) (u : E) :
    quadraticChar F (Algebra.norm F u) = quadraticChar E u := by
  have hchar_E : ringChar E ≠ 2 := ringChar_ne_two_of_ringHom hF (algebraMap F E)
  by_cases hu0 : u = 0
  · subst hu0; simp [Algebra.norm_zero]
  have hnorm0 : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
  set Q := Nat.card F
  set k := Module.finrank F E
  have hcard_F : Fintype.card F = Q := (Nat.card_eq_fintype_card (α := F)).symm
  have hQ_gt1 : 1 < Q := by rw [← hcard_F]; exact Fintype.one_lt_card
  have hQ_odd : Q % 2 = 1 := by rw [← hcard_F]; exact card_odd_of_ringChar_ne_two hF
  have hcard_E_nat : Nat.card E = Q ^ k := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hcard_E : Fintype.card E = Q ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact hcard_E_nat
  have hnorm_pow := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := E) (x := u)
  rw [show Nat.card F = Q from rfl, hcard_E_nat] at hnorm_pow
  have hraise : algebraMap F E (Algebra.norm F u ^ ((Q - 1) / 2)) = u ^ ((Q ^ k - 1) / 2) := by
    rw [map_pow, hnorm_pow, ← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ : Q - 1 ∣ Q ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow Q 1 k
    rw [ht, Nat.mul_div_cancel_left t (by omega)]
    have h2Q : Q - 1 = 2 * ((Q - 1) / 2) := by omega
    have hmul : (Q - 1) * t = 2 * (t * ((Q - 1) / 2)) := by
      calc (Q - 1) * t = (2 * ((Q - 1) / 2)) * t := congrArg (· * t) h2Q
        _ = 2 * (t * ((Q - 1) / 2)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
  have hL : algebraMap F E (quadraticChar F (Algebra.norm F u) : F) =
      algebraMap F E (Algebra.norm F u ^ ((Q - 1) / 2)) := by
    congr 1
    simpa [hcard_F] using quadraticChar_cast_eq_pow hF hnorm0
  have hR : (quadraticChar E u : E) = u ^ ((Q ^ k - 1) / 2) := by
    simpa [hcard_E] using quadraticChar_cast_eq_pow hchar_E hu0
  have heq_cast : ((quadraticChar F (Algebra.norm F u) : ℤ) : E) =
      ((quadraticChar E u : ℤ) : E) := by
    rw [show ((quadraticChar F (Algebra.norm F u) : ℤ) : E) =
      algebraMap F E (quadraticChar F (Algebra.norm F u) : F) by simp, hL, hraise, ← hR]
  have hneg := neg_one_ne_one_of_ringChar_ne_two hchar_E
  rcases quadraticChar_dichotomy hnorm0 with h1 | hm1 <;>
  rcases quadraticChar_dichotomy hu0 with h2 | hm2 <;> simp_all

/-- General finite-field identification of `polyChar f P` with `quadraticChar E (f.aeval β)`
for any monic irreducible `P : F[X]` and root `β` in an extension `E` of degree `deg P`. -/
theorem polyChar_irred_eq_quadraticChar_field {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hF : ringChar F ≠ 2)
    {f P : F[X]} (hP : P.Monic) (hPirr : Irreducible P) {β : E} (hβ : P.aeval β = 0)
    (hdim : Module.finrank F E = P.natDegree) :
    polyChar f P = quadraticChar E (f.aeval β) := by
  have hres := polyChar_eq_norm_of_irred (g := f) hF hP hPirr hβ hdim
  unfold polyChar
  rw [Polynomial.resultant_comm f P f.natDegree P.natDegree, map_mul, map_pow, ← mul_assoc,
      ← pow_add, show f.natDegree * P.natDegree + f.natDegree * P.natDegree =
        2 * (f.natDegree * P.natDegree) by ring, pow_mul,
      quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)),
      one_pow, one_mul, hres]
  exact quadraticChar_norm_eq_field hF (f.aeval β)

private lemma exists_unit_resultant_neg_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    ∃ w ∈ polyLT f.natDegree,
      quadraticChar F (Polynomial.resultant f w f.natDegree f.natDegree) = -1 := by
  set d := f.natDegree
  obtain ⟨f₁, hf₁_irr, hf₁_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd
  let f₁m := C (f₁.leadingCoeff⁻¹) * f₁
  have hf₁m_monic : f₁m.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
  have hf₁m_irr : Irreducible f₁m :=
    (associated_unit_mul_left f₁ (C f₁.leadingCoeff⁻¹)
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))))).irreducible_iff.mpr hf₁_irr
  have hf₁m_dvd : f₁m ∣ f := by
    obtain ⟨q₀, hq₀⟩ := hf₁_dvd
    refine ⟨C f₁.leadingCoeff * q₀, ?_⟩
    rw [hq₀]; dsimp only [f₁m]
    have hm : C f₁.leadingCoeff⁻¹ * C f₁.leadingCoeff = (1 : F[X]) := by
      rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero), map_one]
    calc f₁ * q₀ = (C f₁.leadingCoeff⁻¹ * C f₁.leadingCoeff) * (f₁ * q₀) := by rw [hm, one_mul]
      _ = C f₁.leadingCoeff⁻¹ * f₁ * (C f₁.leadingCoeff * q₀) := by ring
  obtain ⟨f₂, hf_eq⟩ := hf₁m_dvd
  have hcop : IsCoprime f₁m f₂ := by
    have hnot : ¬ f₁m ∣ f₂ := fun hdvd => by
      have hu := hsf f₁m (by obtain ⟨c, hc⟩ := hdvd; exact ⟨c, by rw [hf_eq, hc]; ring⟩)
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      have := hf₁m_irr.natDegree_pos; omega
    exact hf₁m_irr.prime.coprime_iff_not_dvd.mpr hnot
  have hf₂_monic : f₂.Monic := hf₁m_monic.of_mul_monic_left (hf_eq ▸ hf)
  have : Fact (Irreducible f₁m) := ⟨hf₁m_irr⟩
  let E := AdjoinRoot f₁m
  have : Finite E := by
    have : Module.Finite F E := (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finite
    exact Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have hchar_E : ringChar E ≠ 2 := ringChar_ne_two_of_ringHom hF (algebraMap F E)
  obtain ⟨u, hu_neg⟩ := quadraticChar_exists_neg_one hchar_E
  obtain ⟨r₁, hr₁⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨a_b, b_b, hbez⟩ := hcop
  let w : F[X] := (r₁ * (b_b * f₂) + a_b * f₁m) %ₘ f
  have hw_mem : w ∈ polyLT d := mem_polyLT_iff.mpr (by
    by_cases h0 : w = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (r₁ * (b_b * f₂) + a_b * f₁m) hf
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
      exact_mod_cast hlt)
  have hw_res : Polynomial.resultant f w d d = Algebra.norm F u := by
    have hdeg_sum : f₁m.natDegree + f₂.natDegree = d := by
      have := hf₁m_monic.natDegree_mul hf₂_monic
      rw [← hf_eq] at this; exact this.symm
    have hw_le : w.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hrw := Polynomial.resultant_mul_left f₁m f₂ w d hw_le
    rw [hdeg_sum, ← hf_eq] at hrw
    rw [hrw]
    have hw_mod_f : w = r₁ * (b_b * f₂) + a_b * f₁m - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f := by
      have := Polynomial.modByMonic_add_div (r₁ * (b_b * f₂) + a_b * f₁m) f
      dsimp only [w]; linear_combination this
    have hdvd1 : f₁m ∣ w - r₁ :=
      ⟨a_b - a_b * r₁ - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f₂, by
        rw [hw_mod_f, hf_eq]; linear_combination r₁ * hbez⟩
    have hdvd2 : f₂ ∣ w - 1 :=
      ⟨r₁ * b_b - b_b - ((r₁ * (b_b * f₂) + a_b * f₁m) /ₘ f) * f₁m, by
        rw [hw_mod_f, hf_eq]; linear_combination hbez⟩
    have hmod_dvd : ∀ (p a b : F[X]), p.Monic → p ∣ a - b → a %ₘ p = b %ₘ p := by
      intro p a b hp ⟨c, hc⟩
      have h1 := Polynomial.modByMonic_add_div a p
      have h2 := Polynomial.modByMonic_add_div b p
      have hlt : (a %ₘ p - b %ₘ p).degree < p.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.degree_modByMonic_lt a hp) (Polynomial.degree_modByMonic_lt b hp))
      have hdvd_diff : p ∣ a %ₘ p - b %ₘ p :=
        ⟨c - (a /ₘ p - b /ₘ p), by linear_combination hc + h1 - h2⟩
      by_contra hne
      have hge := Polynomial.degree_le_of_dvd hdvd_diff (sub_ne_zero.mpr hne)
      exact not_lt_of_ge hge hlt
    have hmod1 : w %ₘ f₁m = r₁ %ₘ f₁m := hmod_dvd f₁m w r₁ hf₁m_monic hdvd1
    have hmod2 : w %ₘ f₂ = (1 : F[X]) %ₘ f₂ := hmod_dvd f₂ w 1 hf₂_monic hdvd2
    have hres_f1 : Polynomial.resultant f₁m w f₁m.natDegree d =
        Polynomial.resultant f₁m r₁ f₁m.natDegree r₁.natDegree := by
      rw [resultant_modByMonic_eq hf₁m_monic hw_le (by omega), hmod1]
      rw [← resultant_modByMonic_eq hf₁m_monic (le_max_left _ _) (le_max_right _ _)]
      have hpad := Polynomial.resultant_add_right_deg (f := f₁m) (g := r₁) (m := f₁m.natDegree)
        (n := r₁.natDegree) (max r₁.natDegree f₁m.natDegree - r₁.natDegree) le_rfl
      rw [show r₁.natDegree + (max r₁.natDegree f₁m.natDegree - r₁.natDegree) =
            max r₁.natDegree f₁m.natDegree by omega,
          show f₁m.coeff f₁m.natDegree = f₁m.leadingCoeff from rfl, hf₁m_monic.leadingCoeff,
          one_pow, one_mul] at hpad
      exact hpad
    have hres_f2 : Polynomial.resultant f₂ w f₂.natDegree d = 1 := by
      rw [resultant_modByMonic_eq hf₂_monic hw_le (by omega), hmod2]
      rw [← resultant_modByMonic_eq (p := f₂) (g := 1) (n := f₂.natDegree) hf₂_monic (by simp) le_rfl]
      have hpad := Polynomial.resultant_add_right_deg (f := f₂) (g := 1) (m := f₂.natDegree)
        (n := 0) f₂.natDegree (by simp : (1 : F[X]).natDegree ≤ 0)
      rw [show (0 : ℕ) + f₂.natDegree = f₂.natDegree by omega,
          show f₂.coeff f₂.natDegree = f₂.leadingCoeff from rfl, hf₂_monic.leadingCoeff,
          one_pow, one_mul, show (1 : F[X]) = C 1 from (map_one C).symm,
          Polynomial.resultant_C_zero_right, one_pow] at hpad
      exact hpad
    rw [hres_f2, mul_one, hres_f1]
    have hr₁_eval : r₁.aeval (AdjoinRoot.root f₁m) = u := by
      rw [AdjoinRoot.aeval_eq]; exact hr₁
    rw [← hr₁_eval]
    exact polyChar_eq_norm_of_irred hF hf₁m_monic hf₁m_irr
      (by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self)
      ((AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank.trans
        (AdjoinRoot.powerBasis_dim hf₁m_monic.ne_zero))
  refine ⟨w, hw_mem, ?_⟩
  rw [hw_res, quadraticChar_norm_eq_field hF u, hu_neg]

private lemma sum_resultant_char_eq_zero_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    ∑ r ∈ polyLT f.natDegree,
      quadraticChar F (Polynomial.resultant f r f.natDegree f.natDegree) = 0 := by
  set d := f.natDegree
  obtain ⟨w, hw_mem, hw_chi_neg⟩ := exists_unit_resultant_neg_field hF hf hsf hd
  have hw_cop : IsCoprime f w := by
    have hres_ne : Polynomial.resultant f w d d ≠ 0 := by
      intro h0; rw [h0, quadraticChar_zero] at hw_chi_neg; norm_num at hw_chi_neg
    have hw_le : w.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hpad : Polynomial.resultant f w = Polynomial.resultant f w d d := by
      have hp := Polynomial.resultant_add_right_deg (f := f) (g := w) (m := d) (n := w.natDegree)
        (d - w.natDegree) le_rfl
      rw [show w.natDegree + (d - w.natDegree) = d by omega,
          show f.coeff d = f.leadingCoeff from rfl, hf.leadingCoeff, one_pow, one_mul] at hp
      exact hp.symm
    exact (Polynomial.isUnit_resultant_iff_isCoprime hf).mp
      (isUnit_iff_ne_zero.mpr (hpad ▸ hres_ne))
  have hS_eq : ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f r d d) =
      quadraticChar F (Polynomial.resultant f w d d) *
        ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f r d d) := by
    rw [Finset.mul_sum]
    have hbij : ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f r d d) =
        ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f ((w * r) %ₘ f) d d) := by
      symm
      refine Finset.sum_bij (fun r _ => (w * r) %ₘ f) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r _
        exact mem_polyLT_iff.mpr (by
          by_cases h0 : (w * r) %ₘ f = 0
          · exact Or.inl h0
          · right
            have hlt := Polynomial.degree_modByMonic_lt (w * r) hf
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
      · intro r₁ h₁ r₂ h₂ heq
        have hdvd_wr : f ∣ w * (r₁ - r₂) := by
          have h1 := Polynomial.modByMonic_add_div (w * r₁) f
          have h2 := Polynomial.modByMonic_add_div (w * r₂) f
          exact ⟨(w * r₁) /ₘ f - (w * r₂) /ₘ f, by linear_combination h2 - h1 + heq⟩
        have hdvd_r : f ∣ r₁ - r₂ := hw_cop.dvd_of_dvd_mul_left hdvd_wr
        by_contra hne
        have hnz : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
        have hge : d ≤ (r₁ - r₂).natDegree := Polynomial.natDegree_le_of_dvd hdvd_r hnz
        have hlt : (r₁ - r₂).natDegree < d := by
          have h1d : r₁.natDegree < d := by
            rcases mem_polyLT_iff.mp h₁ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
          have h2d : r₂.natDegree < d := by
            rcases mem_polyLT_iff.mp h₂ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
          exact lt_of_le_of_lt (natDegree_sub_le r₁ r₂) (max_lt h1d h2d)
        omega
      · intro s hs
        obtain ⟨u₀, v₀, huv⟩ := hw_cop
        let r := (v₀ * s) %ₘ f
        have hr_mem : r ∈ polyLT d := mem_polyLT_iff.mpr (by
          by_cases h0 : r = 0
          · exact Or.inl h0
          · right
            have hlt := Polynomial.degree_modByMonic_lt (v₀ * s) hf
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
        refine ⟨r, hr_mem, ?_⟩
        have hwr_eq : (w * r) %ₘ f = s %ₘ f := by
          have hdvd : f ∣ w * r - s := by
            have h1 := Polynomial.modByMonic_add_div (v₀ * s) f
            exact ⟨-(u₀ * s) - w * ((v₀ * s) /ₘ f), by
              dsimp only [r]
              calc w * (v₀ * s %ₘ f) - s
                  = w * (v₀ * s - f * (v₀ * s /ₘ f)) - s * (u₀ * f + v₀ * w) := by
                    rw [huv, mul_one]; congr 2; linear_combination h1
                _ = f * (-(u₀ * s) - w * (v₀ * s /ₘ f)) := by ring⟩
          obtain ⟨c, hc⟩ := hdvd
          have h1 := Polynomial.modByMonic_add_div (w * r) f
          have h2 := Polynomial.modByMonic_add_div s f
          have hlt : ((w * r) %ₘ f - s %ₘ f).degree < f.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
              (max_lt (Polynomial.degree_modByMonic_lt (w * r) hf)
                (Polynomial.degree_modByMonic_lt s hf))
          have hdd : f ∣ (w * r) %ₘ f - s %ₘ f :=
            ⟨c - ((w * r) /ₘ f - s /ₘ f), by linear_combination hc + h1 - h2⟩
          by_contra hne
          exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdd (sub_ne_zero.mpr hne)) hlt
        rw [hwr_eq, (Polynomial.modByMonic_eq_self_iff hf).mpr]
        rcases mem_polyLT_iff.mp hs with rfl | h
        · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf.ne_zero]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h)
    rw [hbij]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hw_le : w.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hw_mem with h | h <;> [simp [h]; omega]
    have hr_le : r.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hr with h | h <;> [simp [h]; omega]
    rw [resultant_mul_modByMonic_eq hf hd hw_le hr_le, map_mul]
  rw [hw_chi_neg] at hS_eq
  omega

/-- **Key Vanishing Lemma over any odd-characteristic finite field `F`**: for every `n ≥ deg f`
(with `f : F[X]` monic squarefree of degree `d ≥ 1`), `∑_{deg g = n, monic} polyChar f g = 0`. -/
theorem sum_polyChar_monic_eq_zero_of_ge_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ∑ g ∈ monicPolys (F := F) n, polyChar f g = 0 := by
  set d := f.natDegree
  have hres_mod : ∀ (q₀ r : F[X]), q₀ ∈ monicPolys (n - d) → r ∈ polyLT d →
      Polynomial.resultant f (q₀ * f + r) d n = Polynomial.resultant f r d d := by
    intro q₀ r hq₀ hr
    have hq₀d : q₀.natDegree = n - d := (mem_monicPolys_iff.mp hq₀).2
    have h1 : Polynomial.resultant f (q₀ * f + r) d n = Polynomial.resultant f r d n := by
      rw [add_comm, mul_comm q₀ f]
      exact Polynomial.resultant_add_mul_right (f := f) (g := r) (p := q₀) (m := d) (n := n)
        (by omega : q₀.natDegree + d ≤ n) le_rfl
    have hr_le : r.natDegree ≤ d := by
      rcases mem_polyLT_iff.mp hr with rfl | h <;> [simp; omega]
    have h2 : Polynomial.resultant f r d n =
        f.coeff d ^ (n - d) * Polynomial.resultant f r d d := by
      have := Polynomial.resultant_add_right_deg (f := f) (g := r) (m := d) (n := d) (n - d) hr_le
      rwa [show d + (n - d) = n by omega] at this
    rw [h1, h2, show f.coeff d = f.leadingCoeff from rfl, hf.leadingCoeff, one_pow, one_mul]
  have hsum_split : ∑ g ∈ monicPolys (F := F) n, polyChar f g =
      (quadraticChar F (-1)) ^ (d * n) * (monicPolys (F := F) (n - d)).card *
        ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f r d d) := by
    have hbij : ∑ g ∈ monicPolys (F := F) n, polyChar f g =
        ∑ qr ∈ (monicPolys (F := F) (n - d)) ×ˢ (polyLT (F := F) d),
          polyChar f (qr.1 * f + qr.2) := by
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * f + qr.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨q₀, r⟩ hqr
        obtain ⟨hq₀, hr⟩ := Finset.mem_product.mp hqr
        obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys_iff.mp hq₀
        have hlt : r.degree < (q₀ * f).degree := by
          rw [Polynomial.degree_eq_natDegree (hq₀m.mul hf).ne_zero, hq₀m.natDegree_mul hf,
              hq₀d, show n - d + d = n by omega]
          rcases mem_polyLT_iff.mp hr with rfl | h
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
              (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le h hn))
        exact mem_monicPolys_iff.mpr ⟨(hq₀m.mul hf).add_of_left hlt, by
          rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hq₀d]; omega⟩
      · intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
        have hr₁ := mem_polyLT_iff.mp (Finset.mem_product.mp h₁).2
        have hr₂ := mem_polyLT_iff.mp (Finset.mem_product.mp h₂).2
        have hsub : (q₁ - q₂) * f = r₂ - r₁ := by linear_combination heq
        have hqeq : q₁ = q₂ := by
          by_contra hne
          have hd1 : d ≤ ((q₁ - q₂) * f).natDegree := by
            rw [Polynomial.natDegree_mul (sub_ne_zero.mpr hne) hf.ne_zero]; omega
          have hd2 : (r₂ - r₁).natDegree < d := by
            have h1d : r₁.natDegree < d := by
              rcases hr₁ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
            have h2d : r₂.natDegree < d := by
              rcases hr₂ with rfl | h <;> [rw [Polynomial.natDegree_zero]; exact h]; omega
            exact lt_of_le_of_lt (natDegree_sub_le r₂ r₁) (max_lt h2d h1d)
          rw [hsub] at hd1; omega
        exact Prod.ext hqeq (by linear_combination heq - hqeq * f)
      · intro g hg
        obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hg
        let q₀ := g /ₘ f
        let r := g %ₘ f
        have hdecomp : q₀ * f + r = g := by
          have := Polynomial.modByMonic_add_div g f
          linear_combination this
        have hr_mem : r ∈ polyLT d := mem_polyLT_iff.mpr (by
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · right
            have hlt := Polynomial.degree_modByMonic_lt g hf
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf.ne_zero] at hlt
            exact_mod_cast hlt)
        have hq₀_mem : q₀ ∈ monicPolys (n - d) := mem_monicPolys_iff.mpr (by
          have hlt : r.degree < (q₀ * f).degree := by
            have hdeg_f : r.degree < f.degree := Polynomial.degree_modByMonic_lt g hf
            have hdeg_g : f.degree ≤ g.degree := by
              rw [Polynomial.degree_eq_natDegree hf.ne_zero, Polynomial.degree_eq_natDegree hgm.ne_zero]
              exact WithBot.coe_le_coe.mpr (by rwa [hgd])
            have hq₀f : q₀ * f = g - r := by linear_combination hdecomp
            rw [hq₀f, Polynomial.degree_sub_eq_left_of_degree_lt (lt_of_lt_of_le hdeg_f hdeg_g)]
            exact lt_of_lt_of_le hdeg_f hdeg_g
          have hq₀f_m : (q₀ * f).Monic := by
            have : (q₀ * f + r).Monic := hdecomp.symm ▸ hgm
            rw [Polynomial.Monic, ← Polynomial.leadingCoeff_add_of_degree_lt hlt, add_comm]
            exact this.leadingCoeff
          have hq₀m : q₀.Monic := by
            have hlc : (q₀ * f).leadingCoeff = q₀.leadingCoeff * f.leadingCoeff :=
              Polynomial.leadingCoeff_mul q₀ f
            rw [hq₀f_m.leadingCoeff, hf.leadingCoeff, mul_one] at hlc
            exact hlc.symm
          have hq₀d : q₀.natDegree = n - d := by
            have := congrArg Polynomial.natDegree hdecomp
            rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hgd] at this
            omega
          exact ⟨hq₀m, hq₀d⟩)
        exact ⟨(q₀, r), Finset.mem_product.mpr ⟨hq₀_mem, hr_mem⟩, hdecomp⟩
    rw [hbij, Finset.sum_product]
    have hinner : ∀ q₀ ∈ monicPolys (n - d),
        ∑ r ∈ polyLT d, polyChar f (q₀ * f + r) =
          (quadraticChar F (-1)) ^ (d * n) *
            ∑ r ∈ polyLT d, quadraticChar F (Polynomial.resultant f r d d) := fun q₀ hq₀ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hdg : (q₀ * f + r).natDegree = n := by
        obtain ⟨hq₀m, hq₀d⟩ := mem_monicPolys_iff.mp hq₀
        have hlt : r.degree < (q₀ * f).degree := by
          rw [Polynomial.degree_eq_natDegree (hq₀m.mul hf).ne_zero, hq₀m.natDegree_mul hf,
              hq₀d, show n - d + d = n by omega]
          rcases mem_polyLT_iff.mp hr with rfl | h
          · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
              (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le h hn))
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq₀m.natDegree_mul hf, hq₀d]; omega
      unfold polyChar
      rw [hdg, hres_mod q₀ r hq₀ hr]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_split, sum_resultant_char_eq_zero_field hF hf hsf hd, mul_zero]

private lemma euler_product_coeff_eq_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (s : Finset F[X])
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree) (m : ℕ) :
    PowerSeries.coeff m (∏ P ∈ s, PowerSeries.mk (fun r =>
        if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0)) =
      ∑ g ∈ (monicPolys m).filter (fun g =>
        ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ g → Q ∈ s),
        (polyChar f g : ℂ) := by
  let geomInv (P : F[X]) : PowerSeries ℂ :=
    PowerSeries.mk fun r =>
      if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0
  change PowerSeries.coeff m (∏ P ∈ s, geomInv P) = _
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.notMem_empty, imp_false]
    by_cases hm0 : m = 0
    · subst hm0
      have hm_eq : (monicPolys (F := F) 0).filter
          (fun g => ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ g → False) = {1} := by
        ext g; simp only [Finset.mem_filter, mem_monicPolys_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hgm, hgd0⟩, _⟩
          rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0,
              show g.coeff 0 = g.leadingCoeff by rw [Polynomial.leadingCoeff, hgd0],
              hgm.leadingCoeff, map_one]
        · rintro rfl
          exact ⟨⟨Polynomial.monic_one, Polynomial.natDegree_one⟩,
            fun Q _ hQi hd => hQi.not_isUnit (isUnit_of_dvd_one hd)⟩
      rw [hm_eq, Finset.sum_singleton, polyChar_one]; simp
    · simp only [hm0, ite_false]
      symm
      refine Finset.sum_eq_zero fun g hg => ?_
      obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp (Finset.mem_filter.mp hg).1
      have hno := (Finset.mem_filter.mp hg).2
      obtain ⟨Q, hQi, hQd⟩ :=
        Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < g.natDegree)
      let Qm := C Q.leadingCoeff⁻¹ * Q
      have hQm_m : Qm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero)]
      have hQm_i : Irreducible Qm :=
        (associated_unit_mul_left Q (C Q.leadingCoeff⁻¹)
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            (inv_ne_zero (leadingCoeff_ne_zero.mpr hQi.ne_zero))))).irreducible_iff.mpr hQi
      have hQm_d : Qm ∣ g := by
        obtain ⟨c, hc⟩ := hQd
        refine ⟨C Q.leadingCoeff * c, ?_⟩
        rw [hc]; dsimp only [Qm]
        have hmul : C Q.leadingCoeff⁻¹ * C Q.leadingCoeff = (1 : F[X]) := by
          rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQi.ne_zero), map_one]
        calc Q * c = (C Q.leadingCoeff⁻¹ * C Q.leadingCoeff) * (Q * c) := by rw [hmul, one_mul]
          _ = C Q.leadingCoeff⁻¹ * Q * (C Q.leadingCoeff * c) := by ring
      exact (hno Qm hQm_m hQm_i hQm_d).elim
  | insert P s hPs ih =>
    have ⟨hPm, hPi, hPd_pos⟩ := hs P (Finset.mem_insert_self P s)
    have hs' : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q ∧ 1 ≤ Q.natDegree :=
      fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPs, PowerSeries.coeff_mul]
    have hpow_char : ∀ j : ℕ, (polyChar f P : ℂ) ^ j = (polyChar f (P ^ j) : ℂ) := fun j => by
      induction j with
      | zero => simp [polyChar_one]
      | succ j ihj => rw [pow_succ, ihj, pow_succ, polyChar_mul (hPm.pow j) hPm]; push_cast; rfl
    rw [← Finset.sum_filter_add_sum_filter_not (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ))
          (fun pq => P.natDegree ∣ pq.1)]
    have hzero_rest : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
          (fun pq => ¬ P.natDegree ∣ pq.1),
          PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) = 0 :=
      Finset.sum_eq_zero fun pq hpq => by
        simp [geomInv, PowerSeries.coeff_mk, (Finset.mem_filter.mp hpq).2]
    rw [hzero_rest, add_zero]
    have hsum_j : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
          (fun pq => P.natDegree ∣ pq.1),
          PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) =
        ∑ j ∈ Finset.range (m / P.natDegree + 1),
          ∑ h ∈ (monicPolys (m - j * P.natDegree)).filter (fun h =>
            ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ h → Q ∈ s),
            (polyChar f (P ^ j * h) : ℂ) := by
      have hbij : ∑ pq ∈ (HasAntidiagonal.antidiagonal m : Finset (ℕ × ℕ)).filter
            (fun pq => P.natDegree ∣ pq.1),
            PowerSeries.coeff pq.1 (geomInv P) * PowerSeries.coeff pq.2 (∏ Q ∈ s, geomInv Q) =
          ∑ j ∈ Finset.range (m / P.natDegree + 1),
            (polyChar f P : ℂ) ^ j *
              PowerSeries.coeff (m - j * P.natDegree) (∏ Q ∈ s, geomInv Q) := by
        symm
        refine Finset.sum_bij (fun j _ => (j * P.natDegree, m - j * P.natDegree)) ?_ ?_ ?_ ?_
        · intro j hj
          have hle : j * P.natDegree ≤ m := by
            have := Finset.mem_range.mp hj
            have := Nat.div_mul_le_self m P.natDegree; nlinarith
          exact Finset.mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega), dvd_mul_left _ _⟩
        · intro j₁ _ j₂ _ heq
          exact Nat.eq_of_mul_eq_mul_right hPd_pos (congrArg Prod.fst heq)
        · intro pq hpq
          obtain ⟨hadd, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hpq
          have hsum := mem_antidiagonal.mp hadd
          have hj_le : j ≤ m / P.natDegree := by
            rw [Nat.le_div_iff_mul_le hPd_pos]
            have : pq.1 ≤ m := by omega
            rw [hj] at this; simpa [mul_comm] using this
          exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
            Prod.ext (by rw [hj, mul_comm]) (by rw [hj, mul_comm] at hsum; omega)⟩
        · intro j _
          simp [geomInv, PowerSeries.coeff_mk, dvd_mul_left, Nat.mul_div_cancel _ hPd_pos]
      rw [hbij]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih hs' (m - j * P.natDegree), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhm := (mem_monicPolys_iff.mp (Finset.mem_filter.mp hh).1).1
      rw [hpow_char j, ← Int.cast_mul, ← polyChar_mul (hPm.pow j) hhm]
    rw [hsum_j, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => P ^ x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨j, h⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff] at hx
      obtain ⟨hj, ⟨hhm, hhd⟩, hfac⟩ := hx
      have hj_le : j * P.natDegree ≤ m := by
        have := Nat.div_mul_le_self m P.natDegree; nlinarith
      refine Finset.mem_filter.mpr ⟨mem_monicPolys_iff.mpr
        ⟨(hPm.pow j).mul hhm, by rw [(hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow, hhd]; omega⟩,
        fun Q hQm hQi hQd => ?_⟩
      rcases hQi.prime.dvd_or_dvd hQd with h1 | h2
      · obtain ⟨u, hu⟩ := hQi.prime.dvd_of_dvd_pow h1
        have hu_unit : IsUnit u := (hPi.isUnit_or_isUnit hu).resolve_left hQi.not_isUnit
        exact Finset.mem_insert.mpr
          (Or.inl (Polynomial.eq_of_monic_of_associated hQm hPm ⟨hu_unit.unit, hu.symm⟩))
      · exact Finset.mem_insert.mpr (Or.inr (hfac Q hQm hQi h2))
    · rintro ⟨j₁, h₁⟩ hx₁ ⟨j₂, h₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff] at hx₁ hx₂
      have hP_ndvd1 : ¬ P ∣ h₁ := fun hd => hPs (hx₁.2.2 P hPm hPi hd)
      have hP_ndvd2 : ¬ P ∣ h₂ := fun hd => hPs (hx₂.2.2 P hPm hPi hd)
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcan : h₁ = P ^ (j₂ - j₁) * h₂ :=
            mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) (by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq)
          exact hP_ndvd1 (by rw [hcan]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _)
        · have hcan : h₂ = P ^ (j₁ - j₂) * h₁ :=
            mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) (by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact heq.symm)
          exact hP_ndvd2 (by rw [hcan]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _)
      subst hj_eq
      exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (pow_ne_zero _ hPi.ne_zero) heq))
    · intro g hg
      obtain ⟨hgm_d, hfac⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hgm_d
      have hex_pow : ∀ p : F[X], p ≠ 0 →
          ∃ (j : ℕ) (h : F[X]), p = P ^ j * h ∧ ¬ P ∣ h := fun p => by
        induction hd_p : p.natDegree using Nat.strong_induction_on generalizing p with
        | _ k ihk =>
          intro hp0
          by_cases hpd : P ∣ p
          · obtain ⟨q₀, hq₀⟩ := hpd
            have hq₀0 : q₀ ≠ 0 := fun h0 => hp0 (by rw [hq₀, h0, mul_zero])
            have hlt : q₀.natDegree < k := by
              have := congrArg Polynomial.natDegree hq₀
              rw [hd_p, Polynomial.natDegree_mul hPi.ne_zero hq₀0] at this; omega
            obtain ⟨j, h, hh_eq, hnd⟩ := ihk q₀.natDegree hlt q₀ rfl hq₀0
            exact ⟨j + 1, h, by rw [hq₀, hh_eq, pow_succ']; ring, hnd⟩
          · exact ⟨0, p, by simp, hpd⟩
      obtain ⟨j, h, hh_eq, hP_ndvd⟩ := hex_pow g hgm.ne_zero
      have hhm : h.Monic := (hPm.pow j).of_mul_monic_left (hh_eq ▸ hgm)
      have hj_le : j * P.natDegree ≤ m := by
        have := congrArg Polynomial.natDegree hh_eq
        rw [hgd, (hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow] at this; omega
      have hhd : h.natDegree = m - j * P.natDegree := by
        have := congrArg Polynomial.natDegree hh_eq
        rw [hgd, (hPm.pow j).natDegree_mul hhm, hPm.natDegree_pow] at this; omega
      refine ⟨⟨j, h⟩, ?_, hh_eq.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicPolys_iff]
      refine ⟨by rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hPd_pos]; exact hj_le,
        ⟨hhm, hhd⟩, fun Q hQm hQi hQd => ?_⟩
      rcases Finset.mem_insert.mp (hfac Q hQm hQi (dvd_trans hQd ⟨P ^ j, by rw [hh_eq]; ring⟩)) with
        rfl | hQs
      · exact absurd hQd hP_ndvd
      · exact hQs

private lemma quadraticChar_ext_lift_field {E₁ E₂ : Type*} [Field E₁] [Fintype E₁] [DecidableEq E₁]
    [Field E₂] [Fintype E₂] [DecidableEq E₂] (hE₁ : ringChar E₁ ≠ 2)
    {Q dP r : ℕ} (hQ_odd : Q % 2 = 1) (hQ_pos : 1 ≤ Q)
    (hdP : 1 ≤ dP) (hr : 1 ≤ r) (hPdvd : dP ∣ r)
    (hc1 : Fintype.card E₁ = Q ^ dP) (hc2 : Fintype.card E₂ = Q ^ r)
    (ι : E₁ →+* E₂) (u : E₁) :
    quadraticChar E₂ (ι u) = (quadraticChar E₁ u) ^ (r / dP) := by
  have hchar_E₂ : ringChar E₂ ≠ 2 := ringChar_ne_two_of_ringHom hE₁ ι
  by_cases hu0 : u = 0
  · have hr_div_pos : 0 < r / dP := Nat.div_pos (Nat.le_of_dvd hr hPdvd) hdP
    rw [hu0, map_zero, quadraticChar_zero, quadraticChar_zero, zero_pow hr_div_pos.ne']
  · have hιu0 : ι u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hu0
    have hcast_L := quadraticChar_cast_eq_pow hchar_E₂ hιu0
    have hcast_R := quadraticChar_cast_eq_pow hE₁ hu0
    rw [hc2] at hcast_L; rw [hc1] at hcast_R
    set t := r / dP
    have hr_eq : r = dP * t := (Nat.mul_div_cancel' hPdvd).symm
    have hQdp_odd : Q ^ dP % 2 = 1 := by rw [Nat.pow_mod]; simp [hQ_odd]
    have hgeom : (Q ^ dP - 1) * (∑ j ∈ Finset.range t, (Q ^ dP) ^ j) = Q ^ r - 1 := by
      rw [hr_eq, pow_mul]
      have hg : ∀ (a k : ℕ), 1 ≤ a → (a - 1) * ∑ j ∈ Finset.range k, a ^ j = a ^ k - 1 :=
        fun a k ha => by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]
            have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
            rw [Nat.sub_mul, one_mul, mul_comm a (a ^ k)]
            have h2 : a ^ k ≤ a ^ k * a := Nat.le_mul_of_pos_right _ ha
            omega
      exact hg (Q ^ dP) t (Nat.one_le_pow dP Q hQ_pos)
    have hT_mod : (∑ j ∈ Finset.range t, (Q ^ dP) ^ j) % 2 = t % 2 := by
      clear hgeom
      induction t with
      | zero => simp
      | succ t iht => rw [Finset.sum_range_succ, Nat.add_mod, iht, Nat.pow_mod, hQdp_odd]; simp
    have hexp : (Q ^ r - 1) / 2 = ((Q ^ dP - 1) / 2) * (∑ j ∈ Finset.range t, (Q ^ dP) ^ j) := by
      have h1 : Q ^ dP - 1 = 2 * ((Q ^ dP - 1) / 2) := by omega
      have h2 := congrArg (· / 2) hgeom.symm
      rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h2
      exact h2
    have hval_cast : (quadraticChar E₂ (ι u) : E₂) =
        ((quadraticChar E₁ u ^ t : ℤ) : E₂) := by
      rw [hcast_L, hexp, pow_mul, ← map_pow, ← hcast_R]
      have hpm : (quadraticChar E₁ u) ^ 2 = 1 := quadraticChar_sq_one hu0
      have hmod_pow : ∀ a : ℤ, a ^ 2 = 1 → ∀ m₁ m₂ : ℕ, m₁ % 2 = m₂ % 2 → a ^ m₁ = a ^ m₂ := by
        intro a ha m₁ m₂ hm
        rw [← Nat.div_add_mod m₁ 2, ← Nat.div_add_mod m₂ 2, pow_add, pow_add,
            pow_mul, pow_mul, ha, one_pow, one_pow, one_mul, one_mul, hm]
      have hpow_eq := hmod_pow _ hpm _ t hT_mod
      rw [show (ι (quadraticChar E₁ u : E₁)) ^ (∑ j ∈ Finset.range t, (Q ^ dP) ^ j) =
            ((quadraticChar E₁ u ^ (∑ j ∈ Finset.range t, (Q ^ dP) ^ j) : ℤ) : E₂) by simp,
          hpow_eq]
    have hneg := neg_one_ne_one_of_ringChar_ne_two hchar_E₂
    have hpm_r := quadraticChar_dichotomy hιu0
    have hpm_d := quadraticChar_dichotomy hu0
    have ht_pm : quadraticChar E₁ u ^ t = 1 ∨ quadraticChar E₁ u ^ t = -1 := by
      rcases hpm_d with h | h
      · left; simp [h]
      · rw [h]; exact neg_one_pow_eq_or ℤ t
    rcases hpm_r with h1 | h1 <;> rcases ht_pm with h2 | h2
    · rw [h1, h2]
    · exfalso; rw [h1, h2] at hval_cast; push_cast at hval_cast; exact hneg hval_cast.symm
    · exfalso; rw [h1, h2] at hval_cast; push_cast at hval_cast; exact hneg hval_cast
    · rw [h1, h2]

private lemma irred_card_minpoly_roots_field {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {r : ℕ} (hdim : Module.finrank F E = r)
    {P : F[X]} (hPm : P.Monic) (hPirr : Irreducible P) (hPdvd : P.natDegree ∣ r) :
    (Finset.univ.filter (fun x : E => minpoly F x = P)).card = P.natDegree := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hPm.ne_zero).finite
  have hset : Finset.univ.filter (fun x : E => minpoly F x = P) =
      (P.map (algebraMap F E)).roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots (hPm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact ⟨fun h => h ▸ minpoly.aeval F x,
      fun h => (minpoly.eq_of_irreducible_of_monic hPirr h hPm).symm⟩
  rw [hset]
  have hnd : (P.map (algebraMap F E)).roots.Nodup :=
    Polynomial.nodup_roots ((PerfectField.separable_of_irreducible hPirr).map)
  rw [Multiset.toFinset_card_of_nodup hnd]
  have hsplits_E : (P.map (algebraMap F E)).Splits := by
    have hdvd_fr : Module.finrank F (AdjoinRoot P) ∣ Module.finrank F E := by
      rw [(AdjoinRoot.powerBasis hPm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdim]
      exact hPdvd
    obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) hdvd_fr
    have hdiv : P ∣ (X ^ Fintype.card E - X : F[X]) := by
      have ha_root : P.aeval (ι (AdjoinRoot.root P)) = 0 := by
        rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
      have hmin_eq : minpoly F (ι (AdjoinRoot.root P)) = P :=
        (minpoly.eq_of_irreducible_of_monic hPirr ha_root hPm).symm
      rw [← hmin_eq]
      exact minpoly.dvd F _ (by
        simp only [map_sub, map_pow, aeval_X]
        exact sub_eq_zero.mpr (FiniteField.pow_card (ι (AdjoinRoot.root P))))
    have hQ2 : 1 < Fintype.card E := Fintype.one_lt_card
    have hdeg_S : (X ^ Fintype.card E - X : E[X]).natDegree = Fintype.card E := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by simpa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] using hQ2),
          Polynomial.natDegree_X_pow]
    have hne_S : (X ^ Fintype.card E - X : E[X]) ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hdeg_S; omega
    have hsplits_S : (X ^ Fintype.card E - X : E[X]).Splits := by
      rw [Polynomial.splits_iff_card_roots]
      apply le_antisymm (Polynomial.card_roots' _)
      rw [hdeg_S]
      have hsub : (Finset.univ : Finset E) ⊆ (X ^ Fintype.card E - X : E[X]).roots.toFinset :=
        fun a _ => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_S).mpr (by
          simp [Polynomial.IsRoot, FiniteField.pow_card a]))
      calc Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ (X ^ Fintype.card E - X : E[X]).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (X ^ Fintype.card E - X : E[X]).roots.card := Multiset.toFinset_card_le _
    have hdvd_E : P.map (algebraMap F E) ∣ (X ^ Fintype.card E - X : E[X]) := by
      simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
        Polynomial.map_dvd (algebraMap F E) hdiv
    exact Polynomial.Splits.of_dvd hsplits_S hne_S hdvd_E
  rw [hsplits_E.natDegree_eq_card_roots.symm, hPm.natDegree_map]

private noncomputable def extEmbField (p m r : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r) :
    GaloisField p m →ₐ[ZMod p] GaloisField p (m * r) :=
  Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (by
    rw [GaloisField.finrank (p := p) (by omega), GaloisField.finrank (p := p) (by positivity)]
    exact dvd_mul_right m r))

/-- Character sum over the degree-`r` extension `𝔽_{p^{mr}}` of `GaloisField p m`. -/
noncomputable def charSumExtField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (f : (GaloisField p m)[X]) (r : ℕ) : ℂ :=
  if hr : r = 0 then 0
  else ∑ x : GaloisField p (m * r),
    (quadraticChar (GaloisField p (m * r))
      ((f.map (extEmbField p m r hm (Nat.pos_of_ne_zero hr)).toRingHom).eval x) : ℂ)

/-- Degree-`n` L-polynomial coefficient over any finite field `F`:
`c_n = ∑_{deg g = n, monic} polyChar f g`. -/
noncomputable def lCoeffField {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (n : ℕ) : ℂ :=
  ∑ g ∈ monicPolys n, (polyChar f g : ℂ)

/-- The L-polynomial `L(t) = ∑_{n < deg f} c_n t^n ∈ ℂ[X]` over any finite field `F`. -/
noncomputable def lPolyField {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range f.natDegree, C (lCoeffField f n) * X ^ n

private lemma lPolyField_eval_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hd : 1 ≤ f.natDegree) :
    (lPolyField f).eval 0 = 1 := by
  unfold lPolyField
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [eval_C, pow_zero, mul_one, lCoeffField]
    have hm0 : monicPolys (F := F) 0 = {1} := by
      ext p; simp only [mem_monicPolys_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hm, hd0⟩ => by
          have := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [this, show p.coeff 0 = p.leadingCoeff by rw [Polynomial.leadingCoeff, hd0],
              hm.leadingCoeff, map_one],
        fun h => by subst h; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩⟩
    rw [hm0, Finset.sum_singleton, polyChar_one]; norm_num
  · intro n _ hn; simp [zero_pow hn]
  · intro h; exact absurd (Finset.mem_range.mpr hd) h

private lemma lPolyField_natDegree_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) :
    (lPolyField f).natDegree ≤ f.natDegree - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun n hn =>
    le_trans (natDegree_C_mul_le _ _) (by
      have := Finset.mem_range.mp hn; simpa using (show n ≤ f.natDegree - 1 by omega))

private lemma finrank_extEmbField {p m r : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let _ : Algebra (GaloisField p m) (GaloisField p (m * r)) :=
      (extEmbField p m r hm hr).toRingHom.toAlgebra
    Module.finrank (GaloisField p m) (GaloisField p (m * r)) = r := by
  let ι := extEmbField p m r hm hr
  let : Algebra (GaloisField p m) (GaloisField p (m * r)) := ι.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (GaloisField p m) (GaloisField p (m * r)) :=
    IsScalarTower.of_algebraMap_eq (fun a => (ι.commutes a).symm)
  have hmul := Module.finrank_mul_finrank (ZMod p) (GaloisField p m) (GaloisField p (m * r))
  rw [GaloisField.finrank (p := p) (by omega), GaloisField.finrank (p := p) (by positivity)] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul

private lemma euler_sum_eq_charSumExtField {p m n r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrm : r ≤ n) (f : (GaloisField p m)[X]) :
    let Irreds : Finset (GaloisField p m)[X] :=
      (Finset.Icc 1 n).biUnion fun k => (monicPolys k).filter Irreducible
    ∑ P ∈ Irreds.filter (fun P => P.natDegree ∣ r),
      (P.natDegree : ℂ) * (polyChar f P : ℂ) ^ (r / P.natDegree) =
      charSumExtField p m hm f r := by
  intro Irreds
  let F₀ := GaloisField p m
  have hchar_F₀ : ringChar F₀ ≠ 2 := by
    have : CharP F₀ p := inferInstance
    rw [ringChar.eq F₀ p]; exact hp
  have hcard_F₀ : Fintype.card F₀ = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
  set Q := Fintype.card F₀
  have hQ_odd : Q % 2 = 1 := card_odd_of_ringChar_ne_two hchar_F₀
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hIrreds_spec : ∀ P : F₀[X],
      P ∈ Irreds ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
    intro P
    simp only [Irreds, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff]
    exact ⟨fun ⟨k, ⟨h1, h2⟩, ⟨hPm, hd'⟩, hirr⟩ => ⟨hPm, hirr, hd' ▸ h1, hd' ▸ h2⟩,
      fun ⟨hPm, hirr, h1, h2⟩ => ⟨P.natDegree, ⟨h1, h2⟩, ⟨hPm, rfl⟩, hirr⟩⟩
  unfold charSumExtField
  rw [dite_eq_right (by omega : r ≠ 0)]
  let E_r := GaloisField p (m * r)
  let ι_r : F₀ →ₐ[ZMod p] E_r := extEmbField p m r hm hr1
  let : Algebra F₀ E_r := ι_r.toRingHom.toAlgebra
  have hdim_Er : Module.finrank F₀ E_r = r := finrank_extEmbField hm hr1
  have hcard_Er : Fintype.card E_r = Q ^ r := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F₀) (V := E_r),
        hdim_Er, Nat.card_eq_fintype_card]
  symm
  have hpart_min :
      ∑ x : E_r, (quadraticChar E_r ((f.map ι_r.toRingHom).eval x) : ℂ) =
        ∑ P ∈ Irreds.filter (fun P => P.natDegree ∣ r),
          ∑ x ∈ Finset.univ.filter (fun x : E_r => minpoly F₀ x = P),
            (quadraticChar E_r (f.aeval x) : ℂ) := by
    symm
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun x _ => by
        rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl)
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨minpoly F₀ x, ?_, rfl⟩
      have hint : IsIntegral F₀ x := Algebra.IsIntegral.isIntegral x
      have hmin_m := minpoly.monic hint
      have hirr := minpoly.irreducible hint
      have hdvd : (minpoly F₀ x).natDegree ∣ r := by
        have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F₀) x)
        have h2 := Module.finrank_mul_finrank F₀
          (IntermediateField.adjoin F₀ ({x} : Set E_r)) E_r
        rw [h1, hdim_Er] at h2
        exact ⟨_, h2.symm⟩
      exact ⟨(hIrreds_spec _).mpr ⟨hmin_m, hirr, hirr.natDegree_pos,
        le_trans (Nat.le_of_dvd hr1 hdvd) hrm⟩, hdvd⟩
    · intro P₁ _ P₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change ∑ x : E_r, (quadraticChar E_r ((f.map ι_r.toRingHom).eval x) : ℂ) = _
  rw [hpart_min]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hP_irr_mem, hPdvd⟩ := Finset.mem_filter.mp hP
  obtain ⟨hPm, hPirr, hPd_pos, _⟩ := (hIrreds_spec P).mp hP_irr_mem
  set dP := P.natDegree
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Module.Finite F₀ (AdjoinRoot P) := (AdjoinRoot.powerBasis hPm.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F₀ (M := AdjoinRoot P)
  have : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hdim_P : Module.finrank F₀ (AdjoinRoot P) = dP :=
    (AdjoinRoot.powerBasis hPm.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hPm.ne_zero)
  have hcard_P : Fintype.card (AdjoinRoot P) = Q ^ dP := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F₀) (V := AdjoinRoot P),
        hdim_P, Nat.card_eq_fintype_card]
  have hchar_P : ringChar (AdjoinRoot P) ≠ 2 :=
    ringChar_ne_two_of_ringHom hchar_F₀ (algebraMap F₀ (AdjoinRoot P))
  have hpc : polyChar f P = quadraticChar (AdjoinRoot P) (f.aeval (AdjoinRoot.root P)) :=
    polyChar_irred_eq_quadraticChar_field hchar_F₀ hPm hPirr
      (by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self) hdim_P
  have hval : ∀ x : E_r, minpoly F₀ x = P →
      quadraticChar E_r (f.aeval x) = (polyChar f P) ^ (r / dP) := by
    intro x hx
    have hx_root : P.aeval x = 0 := hx ▸ minpoly.aeval F₀ x
    let φ : AdjoinRoot P →ₐ[F₀] E_r := AdjoinRoot.liftAlgHom P (Algebra.ofId F₀ E_r) x hx_root
    have hfx : f.aeval x = φ (f.aeval (AdjoinRoot.root P)) := by
      rw [← AdjoinRoot.liftAlgHom_root P (Algebra.ofId F₀ E_r) x hx_root,
          Polynomial.aeval_algHom_apply]
    rw [hfx, hpc]
    exact quadraticChar_ext_lift_field hchar_P hQ_odd hQ_pos hPd_pos hr1 hPdvd
      hcard_P hcard_Er φ.toRingHom (f.aeval (AdjoinRoot.root P))
  have hcount : (Finset.univ.filter (fun x : E_r => minpoly F₀ x = P)).card = dP :=
    irred_card_minpoly_roots_field hdim_Er hPm hPirr hPdvd
  have hsum_eq :
      ∑ x ∈ Finset.univ.filter (fun x : E_r => minpoly F₀ x = P),
        (quadraticChar E_r (f.aeval x) : ℂ) =
      ∑ _x ∈ Finset.univ.filter (fun x : E_r => minpoly F₀ x = P),
        ((polyChar f P : ℂ) ^ (r / dP)) :=
    Finset.sum_congr rfl fun x hx => by
      exact_mod_cast hval x (Finset.mem_filter.mp hx).2
  rw [hsum_eq, Finset.sum_const, hcount, nsmul_eq_mul]

private lemma lPolyField_log_deriv_euler {p m n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) {f : (GaloisField p m)[X]} (hf : f.Monic) (hsf : Squarefree f)
    (hd : 1 ≤ f.natDegree) :
    ∀ t < n,
      PowerSeries.coeff t (Polynomial.derivative (lPolyField f) : PowerSeries ℂ) =
        PowerSeries.coeff t ((lPolyField f : PowerSeries ℂ) *
          PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1))) := by
  let F₀ := GaloisField p m
  have hchar_F₀ : ringChar F₀ ≠ 2 := by
    have : CharP F₀ p := inferInstance
    rw [ringChar.eq F₀ p]; exact hp
  let L := lPolyField f
  let Irreds : Finset F₀[X] :=
    (Finset.Icc 1 n).biUnion fun k => (monicPolys k).filter Irreducible
  have hIrreds_spec : ∀ P : F₀[X],
      P ∈ Irreds ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
    intro P
    simp only [Irreds, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys_iff]
    exact ⟨fun ⟨k, ⟨h1, h2⟩, ⟨hPm, hd'⟩, hirr⟩ => ⟨hPm, hirr, hd' ▸ h1, hd' ▸ h2⟩,
      fun ⟨hPm, hirr, h1, h2⟩ => ⟨P.natDegree, ⟨h1, h2⟩, ⟨hPm, rfl⟩, hirr⟩⟩
  let geomInv (P : F₀[X]) : PowerSeries ℂ :=
    PowerSeries.mk fun r =>
      if P.natDegree ∣ r then (polyChar f P : ℂ) ^ (r / P.natDegree) else 0
  let fac (P : F₀[X]) : PowerSeries ℂ :=
    1 - PowerSeries.C (polyChar f P : ℂ) * PowerSeries.X ^ P.natDegree
  have hfac_inv : ∀ P ∈ Irreds, fac P * geomInv P = 1 := fun P hP => by
    have hk_pos : 0 < P.natDegree := (hIrreds_spec P).mp hP |>.2.2.1
    ext r
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    by_cases hr0 : r = 0
    · subst hr0; simp [show ¬ P.natDegree ≤ 0 by omega]
    · simp only [hr0, ite_false]
      by_cases hdvd : P.natDegree ∣ r
      · have hge : P.natDegree ≤ r := Nat.le_of_dvd (by omega) hdvd
        have hdvd' : P.natDegree ∣ r - P.natDegree := by
          obtain ⟨u, hu⟩ := hdvd
          exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; exact congrArg (· - P.natDegree) hu⟩
        have hdiv : (r - P.natDegree) / P.natDegree + 1 = r / P.natDegree := by
          obtain ⟨u, hu⟩ := hdvd
          have hu1 : 1 ≤ u := by nlinarith
          rw [hu, Nat.mul_div_cancel_left _ hk_pos,
              show P.natDegree * u - P.natDegree = P.natDegree * (u - 1) by
                rw [Nat.mul_sub_left_distrib, mul_one],
              Nat.mul_div_cancel_left _ hk_pos]; omega
        simp only [geomInv, PowerSeries.coeff_mk, hdvd, ite_true, hge, hdvd', ← pow_succ',
          hdiv, sub_self]
      · by_cases hge : P.natDegree ≤ r
        · have hndvd' : ¬ P.natDegree ∣ r - P.natDegree := fun ⟨u, hu⟩ => hdvd ⟨u + 1, by
            have h1 : P.natDegree * (u + 1) = P.natDegree * u + P.natDegree := by ring
            omega⟩
          simp [geomInv, PowerSeries.coeff_mk, hdvd, hge, hndvd']
        · simp [hdvd, hge]
  let Qn : PowerSeries ℂ := ∏ P ∈ Irreds, fac P
  let En : PowerSeries ℂ := ∏ P ∈ Irreds, geomInv P
  have hQE : Qn * En = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hfac_inv
  have hEn_coeff : ∀ r ≤ n, PowerSeries.coeff r En = PowerSeries.coeff r (L : PowerSeries ℂ) := by
    intro r hr
    have hsum_c : ∀ (s : Finset ℕ) (g : ℕ → ℂ[X]),
        (∑ t ∈ s, g t).coeff r = ∑ t ∈ s, (g t).coeff r := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
    have hL_r : PowerSeries.coeff r (L : PowerSeries ℂ) = lCoeffField f r := by
      rw [Polynomial.coeff_coe]
      by_cases hlt : r < f.natDegree
      · unfold L lPolyField
        rw [hsum_c, Finset.sum_eq_single r]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      · unfold L lPolyField
        rw [hsum_c, Finset.sum_eq_zero (fun k hk => by
          have := Finset.mem_range.mp hk; simp [show r ≠ k by omega])]
        unfold lCoeffField
        have h0 := sum_polyChar_monic_eq_zero_of_ge_field hchar_F₀ hf hsf hd
          (by omega : f.natDegree ≤ r)
        exact_mod_cast h0.symm
    rw [hL_r, euler_product_coeff_eq_field f Irreds
      (fun P hP => let h := (hIrreds_spec P).mp hP; ⟨h.1, h.2.1, h.2.2.1⟩) r]
    unfold lCoeffField
    congr 1; ext g
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hg Q' hQm hQi hQd
    obtain ⟨hgm, hgd⟩ := mem_monicPolys_iff.mp hg
    have hQd_le : Q'.natDegree ≤ r := by
      have := Polynomial.natDegree_le_of_dvd hQd hgm.ne_zero; omega
    exact (hIrreds_spec Q').mpr ⟨hQm, hQi, hQi.natDegree_pos, by omega⟩
  have hQL_mod : ∀ r ≤ n, PowerSeries.coeff r (Qn * (L : PowerSeries ℂ)) =
      PowerSeries.coeff r 1 := fun r hr => by
    have hsub : ∀ j ≤ n, PowerSeries.coeff j ((L : PowerSeries ℂ) - En) = 0 := fun j hj => by
      rw [map_sub, hEn_coeff j hj, sub_self]
    have hmul0 : PowerSeries.coeff r (Qn * ((L : PowerSeries ℂ) - En)) = 0 := by
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun pq hpq => by
        have hle : pq.2 ≤ n := by have := mem_antidiagonal.mp hpq; omega
        rw [hsub pq.2 hle, mul_zero]
    rw [mul_sub, map_sub, hQE, sub_eq_zero] at hmul0
    exact hmul0
  have hdQL : ∀ k < n, PowerSeries.coeff k (PowerSeries.derivative (Qn * (L : PowerSeries ℂ))) = 0 := by
    intro k hk
    rw [PowerSeries.coeff_derivative, hQL_mod (k + 1) (by omega),
        PowerSeries.coeff_one, ite_eq_right (by omega), zero_mul]
  have hlog_mod : ∀ k < n,
      PowerSeries.coeff k (Polynomial.derivative L : PowerSeries ℂ) =
        PowerSeries.coeff k (-(L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En)) := by
    intro k hk
    have h1 : PowerSeries.coeff k (En * PowerSeries.derivative (Qn * (L : PowerSeries ℂ))) = 0 := by
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun pq hpq => by
        have hle : pq.2 < n := by have := mem_antidiagonal.mp hpq; omega
        rw [hdQL pq.2 hle, mul_zero]
    rw [Derivation.leibniz, mul_add] at h1
    simp only [smul_eq_mul] at h1
    have h2 : En * (Qn * PowerSeries.derivative (L : PowerSeries ℂ)) =
        PowerSeries.derivative (L : PowerSeries ℂ) := by
      rw [← mul_assoc, mul_comm En Qn, hQE, one_mul]
    rw [h2, PowerSeries.derivative_coe] at h1
    have h3 : En * ((L : PowerSeries ℂ) * PowerSeries.derivative Qn) =
        (L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En) := by ring
    rw [h3, map_add] at h1
    rw [neg_mul, map_neg]
    linear_combination h1
  have hQE_deriv : PowerSeries.derivative Qn * En =
      - ∑ P ∈ Irreds,
          PowerSeries.C ((P.natDegree : ℂ) * (polyChar f P : ℂ)) *
            PowerSeries.X ^ (P.natDegree - 1) * geomInv P :=
    powerSeries_log_deriv_prod Irreds fac geomInv Polynomial.natDegree
      (fun P => (polyChar f P : ℂ)) hfac_inv (fun P _ => by
        have hdp_all : ∀ k : ℕ, PowerSeries.derivative (PowerSeries.X ^ k : PowerSeries ℂ) =
            PowerSeries.C (k : ℂ) * PowerSeries.X ^ (k - 1) := fun k => by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, Derivation.leibniz, ihk, PowerSeries.derivative_X, smul_eq_mul,
                smul_eq_mul, mul_one]
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
              rw [pow_succ]; ring
        have hC0 : PowerSeries.derivative (PowerSeries.C (polyChar f P : ℂ) : PowerSeries ℂ) = 0 :=
          PowerSeries.derivative_C
        change PowerSeries.derivative
          (1 - PowerSeries.C (polyChar f P : ℂ) * PowerSeries.X ^ P.natDegree) = _
        rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, hC0, hdp_all P.natDegree,
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero, zero_sub, map_mul]; ring)
  have hcoeff_QE : ∀ k < n,
      PowerSeries.coeff k (PowerSeries.derivative Qn * En) =
        - charSumExtField p m hm f (k + 1) := by
    intro k hk
    rw [hQE_deriv, map_neg, map_sum, neg_inj]
    set r := k + 1
    have hsum_P : ∑ P ∈ Irreds,
          PowerSeries.coeff k
            (PowerSeries.C ((P.natDegree : ℂ) * (polyChar f P : ℂ)) *
              PowerSeries.X ^ (P.natDegree - 1) * geomInv P) =
        ∑ P ∈ Irreds.filter (fun P => P.natDegree ∣ r),
          (P.natDegree : ℂ) * (polyChar f P : ℂ) ^ (r / P.natDegree) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hd_pos : 0 < P.natDegree := (hIrreds_spec P).mp hP |>.2.2.1
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases hle : P.natDegree - 1 ≤ k
      · simp only [hle, ite_true, geomInv, PowerSeries.coeff_mk]
        by_cases hdvd : P.natDegree ∣ r
        · have hdvd' : P.natDegree ∣ k - (P.natDegree - 1) := by
            have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
            rw [hk_eq]; obtain ⟨u, hu⟩ := hdvd
            exact ⟨u - 1, by rw [Nat.mul_sub_left_distrib, mul_one, ← hu]⟩
          have hq_eq : (k - (P.natDegree - 1)) / P.natDegree + 1 = r / P.natDegree := by
            have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
            rw [hk_eq]; obtain ⟨u, hu⟩ := hdvd
            cases u with
            | zero => simp at hu
            | succ u =>
              rw [hu, Nat.mul_div_cancel_left _ hd_pos,
                  show P.natDegree * (u + 1) - P.natDegree = P.natDegree * u by
                    rw [Nat.mul_add, mul_one, Nat.add_sub_cancel],
                  Nat.mul_div_cancel_left _ hd_pos]
          simp only [hdvd, hdvd', ite_true]
          rw [mul_assoc, ← pow_succ', hq_eq]
        · have hndvd' : ¬ P.natDegree ∣ k - (P.natDegree - 1) := fun ⟨u, hu⟩ =>
            hdvd ⟨u + 1, by
              have hk_eq : k - (P.natDegree - 1) = r - P.natDegree := by omega
              have h1 : P.natDegree * (u + 1) = P.natDegree * u + P.natDegree := by ring
              have hle_r : P.natDegree ≤ r := by omega
              omega⟩
          simp [hdvd, hndvd']
      · have hndvd : ¬ P.natDegree ∣ r := fun hd => by
          have := Nat.le_of_dvd (by omega : 0 < r) hd; omega
        simp [hle, hndvd]
    rw [hsum_P]
    exact euler_sum_eq_charSumExtField hp hm (by omega : 1 ≤ r) (by omega : r ≤ n) f
  intro t ht
  rw [hlog_mod t ht, neg_mul, map_neg]
  have hsum_eq : PowerSeries.coeff t ((L : PowerSeries ℂ) * (PowerSeries.derivative Qn * En)) =
      - PowerSeries.coeff t ((L : PowerSeries ℂ) *
          PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1))) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hle : pq.2 < n := by have := HasAntidiagonal.mem_antidiagonal.mp hpq; omega
    rw [hcoeff_QE pq.2 hle, PowerSeries.coeff_mk]; ring
  rw [hsum_eq, neg_neg]

private theorem exists_reciprocal_roots_of_lPoly_field {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) {f : (GaloisField p m)[X]} (hf : f.Monic) (hsf : Squarefree f)
    (hd : 1 ≤ f.natDegree) :
    ∃ (D : ℕ) (ω : Fin D → ℂ),
      D ≤ f.natDegree - 1 ∧
      ∀ n : ℕ, 1 ≤ n → charSumExtField p m hm f n = - ∑ j : Fin D, ω j ^ n := by
  let L := lPolyField f
  have hL0 : L.eval 0 = 1 := lPolyField_eval_zero hd
  have hL_ne : L ≠ 0 := fun h0 => by rw [h0, eval_zero] at hL0; norm_num at hL0
  have hsplits : L.Splits := IsAlgClosed.splits L
  have hdeg_eq : L.roots.card = L.natDegree := hsplits.natDegree_eq_card_roots.symm
  set D := L.roots.card
  have hD_le : D ≤ f.natDegree - 1 := by
    rw [show D = L.natDegree from hdeg_eq]; exact lPolyField_natDegree_le f
  let rootsList := L.roots.toList
  have hlen : rootsList.length = D := by simp [rootsList, D]
  let ω : Fin D → ℂ := fun j => (rootsList.get (j.cast hlen.symm))⁻¹
  have hroots_ne : ∀ j : Fin D, rootsList.get (j.cast hlen.symm) ≠ 0 := fun j hr0 => by
    have hmem : (0 : ℂ) ∈ L.roots := Multiset.mem_toList.mp (hr0 ▸ List.get_mem _ _)
    have := (Polynomial.mem_roots hL_ne).mp hmem
    rw [Polynomial.IsRoot, hL0] at this; norm_num at this
  have hL_prod : L = ∏ j : Fin D, (1 - C (ω j) * X) := by
    have hfac := hsplits.eq_prod_roots
    have hmult : (L.roots.map (fun r => X - C r)).prod =
        ∏ j : Fin D, (X - C (rootsList.get (j.cast hlen.symm))) := by
      rw [show L.roots = (rootsList : Multiset ℂ) from (Multiset.coe_toList _).symm,
          Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2; simp
    have hfactor : ∀ j : Fin D,
        X - C (rootsList.get (j.cast hlen.symm)) =
          C (-rootsList.get (j.cast hlen.symm)) * (1 - C (ω j) * X) := fun j => by
      simp only [ω, map_neg]
      have hne := hroots_ne j
      have : C (rootsList.get (j.cast hlen.symm)) * C (rootsList.get (j.cast hlen.symm))⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      linear_combination -X * this
    rw [hfac, hmult]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc]
    have hconst : L.leadingCoeff * ∏ j : Fin D, (-rootsList.get (j.cast hlen.symm)) = 1 := by
      have hL_rew : L = C (L.leadingCoeff * ∏ j : Fin D, (-rootsList.get (j.cast hlen.symm))) *
          ∏ j : Fin D, (1 - C (ω j) * X) := by
        conv_lhs => rw [hfac, hmult]
        simp_rw [hfactor]
        rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
      have hev := congrArg (fun q : ℂ[X] => q.eval 0) hL_rew
      simpa [hL0, eval_prod] using hev.symm
    rw [← map_mul, hconst, map_one, one_mul]
  have hlogderiv_eq : ∀ n : ℕ, 1 ≤ n →
      charSumExtField p m hm f n = - ∑ j : Fin D, ω j ^ n := by
    have hps_roots : (Polynomial.derivative L : PowerSeries ℂ) =
        - (L : PowerSeries ℂ) *
          PowerSeries.mk (fun k => ∑ j : Fin D, ω j ^ (k + 1)) := by
      have hgeom : ∀ a : ℂ,
          (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ k) = 1 := fun a => by
        ext k
        cases k with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ k =>
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
              PowerSeries.coeff_one]
          simp [pow_succ']
      have hprod_deriv : ∀ (s : Finset (Fin D)),
          PowerSeries.derivative
            (∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)) =
          -(∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)) *
            ∑ j ∈ s, PowerSeries.C (ω j) * PowerSeries.mk (fun k => ω j ^ k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih]
          have hda : PowerSeries.derivative (1 - PowerSeries.C (ω a) * PowerSeries.X) =
              -PowerSeries.C (ω a) := by simp
          rw [hda]
          have hga := hgeom (ω a)
          set Ps : PowerSeries ℂ := ∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X)
          set fa : PowerSeries ℂ := 1 - PowerSeries.C (ω a) * PowerSeries.X
          set ga : PowerSeries ℂ := PowerSeries.mk fun k => ω a ^ k
          set ca : PowerSeries ℂ := PowerSeries.C (ω a)
          set Ss : PowerSeries ℂ := ∑ j ∈ s, PowerSeries.C (ω j) * PowerSeries.mk fun k => ω j ^ k
          have h1 : fa * (-(Ps * Ss)) + Ps * (-ca) = -(fa * Ps) * (ca * ga + Ss) := by
            have hfa : fa * ga = 1 := hga
            calc fa * (-(Ps * Ss)) + Ps * (-ca)
                = -(fa * Ps) * Ss - Ps * ca * (fa * ga) := by rw [hfa]; ring
              _ = -(fa * Ps) * (ca * ga + Ss) := by ring
          simpa [Ps, fa, ga, ca, Ss, smul_eq_mul, add_comm, mul_comm, mul_left_comm, mul_assoc]
            using h1
      have hcast_L : (L : PowerSeries ℂ) =
          ∏ j : Fin D, (1 - PowerSeries.C (ω j) * PowerSeries.X) := by
        rw [hL_prod]
        have hind : ∀ s : Finset (Fin D),
            ((∏ j ∈ s, (1 - C (ω j) * X) : ℂ[X]) : PowerSeries ℂ) =
              ∏ j ∈ s, (1 - PowerSeries.C (ω j) * PowerSeries.X) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
            simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
              Polynomial.coe_X]
        exact hind Finset.univ
      rw [← PowerSeries.derivative_coe, hcast_L, hprod_deriv]
      congr 1; ext k
      simp [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']
    intro n hn
    have hps_euler : ∀ t < n,
        PowerSeries.coeff t (Polynomial.derivative L : PowerSeries ℂ) =
          PowerSeries.coeff t ((L : PowerSeries ℂ) *
            PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1))) :=
      lPolyField_log_deriv_euler (n := n) hp hm hf hsf hd
    have hL_const : PowerSeries.coeff 0 (L : PowerSeries ℂ) = 1 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, hL0]
    have hcancel : ∀ t < n,
        charSumExtField p m hm f (t + 1) + ∑ j : Fin D, ω j ^ (t + 1) = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t iht =>
        intro ht
        have h1 := hps_euler t ht
        have h2 := congrArg (PowerSeries.coeff t) hps_roots
        rw [h2] at h1
        have hsum_zero : PowerSeries.coeff t ((L : PowerSeries ℂ) *
            PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1) +
              ∑ j : Fin D, ω j ^ (k + 1))) = 0 := by
          have hmk : PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1) +
                ∑ j : Fin D, ω j ^ (k + 1)) =
              PowerSeries.mk (fun k => charSumExtField p m hm f (k + 1)) +
              PowerSeries.mk (fun k => ∑ j : Fin D, ω j ^ (k + 1)) := by ext k; simp
          rw [hmk, mul_add, map_add]
          simp only [neg_mul, map_neg] at h1
          linear_combination -h1
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, t)] at hsum_zero
        · simpa [hL_const] using hsum_zero
        · intro pq hpq hne
          have hadd := mem_antidiagonal.mp hpq
          have hlt : pq.2 < t := by
            by_contra hge; apply hne; exact Prod.ext (by omega) (by omega)
          simp [PowerSeries.coeff_mk, iht pq.2 hlt (by omega)]
        · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
    have hres := hcancel (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hres
    linear_combination hres
  exact ⟨D, ω, hD_le, hlogderiv_eq⟩

/-- **Classical Weil Quadratic Character-Sum Bound over `𝔽_{p^m}` (Unconditional)**:
for every odd prime `p`, every `m ≥ 1`, and every squarefree monic polynomial
`f : (GaloisField p m)[X]` of degree `d = f.natDegree ≥ 1`,
`|∑ x : GaloisField p m, (quadraticChar (GaloisField p m) (f.eval x) : ℝ)| ≤ (d - 1) * √(p^m)`. -/
theorem weil_quadratic_char_sum_bound_galoisField {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) {f : (GaloisField p m)[X]} (hf : f.Monic) (hsf : Squarefree f)
    (hd : 1 ≤ f.natDegree) :
    |∑ x : GaloisField p m, (quadraticChar (GaloisField p m) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (GaloisField p m) : ℝ) := by
  let F₀ := GaloisField p m
  have hchar_F₀ : ringChar F₀ ≠ 2 := by
    have : CharP F₀ p := inferInstance
    rw [ringChar.eq F₀ p]; exact hp
  have hcard_F₀ : Fintype.card F₀ = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
  set Q := Fintype.card F₀
  by_cases hd1 : f.natDegree = 1
  · have h0 := quadraticChar_sum_deg1 hchar_F₀ hf hd1
    have h0r : ∑ x : F₀, ((quadraticChar F₀ (f.eval x) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    dsimp only [F₀] at h0r
    rw [hd1, h0r]; simp
  by_cases hd2 : f.natDegree = 2
  · have hm1 := quadraticChar_sum_deg2 hchar_F₀ hf hsf hd2
    have hm1r : ∑ x : F₀, (quadraticChar F₀ (f.eval x) : ℝ) = -1 := by exact_mod_cast hm1
    rw [hm1r, hd2]
    simp only [show 2 - 1 = 1 by omega, Nat.cast_one, one_mul, abs_neg, abs_one]
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast Fintype.card_pos (α := F₀)
  have hd3 : 3 ≤ f.natDegree := by omega
  obtain ⟨D, ω, hD_le, hS_eq⟩ := exists_reciprocal_roots_of_lPoly_field hp hm hf hsf hd
  have hω_le : ∀ j : Fin D, ‖ω j‖ ≤ Real.sqrt (Q : ℝ) := by
    by_cases hodd : f.natDegree % 2 = 1
    · refine norm_le_of_power_sum_bound (k := 1) (R := Real.sqrt (Q : ℝ))
        (C := ((32 * f.natDegree + 1 : ℕ) : ℝ)) le_rfl
        (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := F₀)))
        (by positivity) fun t ht => ?_
      rw [one_mul]
      have hnorm_S : ‖∑ j : Fin D, ω j ^ t‖ = ‖charSumExtField p m hm f t‖ := by
        rw [hS_eq t ht, norm_neg]
      rw [hnorm_S]
      let E_t := GaloisField p (m * t)
      let ι_t := extEmbField p m t hm ht
      have hchar_E : ringChar E_t ≠ 2 := ringChar_ne_two_of_ringHom hchar_F₀ ι_t.toRingHom
      have hf_t_monic : (f.map ι_t.toRingHom).Monic := hf.map _
      have hf_t_deg : (f.map ι_t.toRingHom).natDegree = f.natDegree := hf.natDegree_map _
      have hstep := stepanov_char_sum_le_odd hchar_E hf_t_monic
        (by rwa [hf_t_deg]) (by rwa [hf_t_deg])
      have hcard_E : Fintype.card E_t = Q ^ t := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card p (m * t) (by positivity),
            pow_mul, ← hcard_F₀]
      rw [hf_t_deg, hcard_E] at hstep
      have hsqrt_pow : Real.sqrt ((Q ^ t : ℕ) : ℝ) = Real.sqrt (Q : ℝ) ^ t := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg Q), mul_comm, Real.rpow_mul (Nat.cast_nonneg Q),
          Real.rpow_natCast]
      rw [hsqrt_pow] at hstep
      have hnorm_eq : ‖charSumExtField p m hm f t‖ =
          |∑ x : E_t, (quadraticChar E_t ((f.map ι_t.toRingHom).eval x) : ℝ)| := by
        unfold charSumExtField
        rw [dite_eq_right (by omega : t ≠ 0)]
        have heq_c : ∑ x : E_t, (quadraticChar E_t ((f.map ι_t.toRingHom).eval x) : ℂ) =
            ((∑ x : E_t, (quadraticChar E_t ((f.map ι_t.toRingHom).eval x) : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]; exact hstep
    · have hd_even : f.natDegree % 2 = 0 := by omega
      have hd4 : 4 ≤ f.natDegree := by omega
      obtain ⟨f₁, hf₁_irr, hf₁_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd
      let k := f₁.natDegree
      have hk : 1 ≤ k := hf₁_irr.natDegree_pos
      let f₁m := C f₁.leadingCoeff⁻¹ * f₁
      have hf₁m_monic : f₁m.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
      have hf₁m_irr : Irreducible f₁m :=
        (associated_unit_mul_left f₁ (C f₁.leadingCoeff⁻¹)
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))))).irreducible_iff.mpr hf₁_irr
      have : Fact (Irreducible f₁m) := ⟨hf₁m_irr⟩
      have : Module.Finite F₀ (AdjoinRoot f₁m) := (AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finite
      refine norm_le_of_power_sum_bound (k := k) (R := Real.sqrt (Q : ℝ))
        (C := ((32 * f.natDegree + 2 : ℕ) : ℝ)) hk
        (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := F₀)))
        (by positivity) fun t ht => ?_
      have hkt : 1 ≤ k * t := Nat.mul_pos hk ht
      have hnorm_S : ‖∑ j : Fin D, ω j ^ (k * t)‖ = ‖charSumExtField p m hm f (k * t)‖ := by
        rw [hS_eq (k * t) hkt, norm_neg]
      rw [hnorm_S]
      let E_kt := GaloisField p (m * (k * t))
      let ι_kt := extEmbField p m (k * t) hm hkt
      let : Algebra F₀ E_kt := ι_kt.toRingHom.toAlgebra
      have hdim_Ekt : Module.finrank F₀ E_kt = k * t := finrank_extEmbField hm hkt
      have hchar_E : ringChar E_kt ≠ 2 := ringChar_ne_two_of_ringHom hchar_F₀ ι_kt.toRingHom
      have hdvd_fr : Module.finrank F₀ (AdjoinRoot f₁m) ∣ Module.finrank F₀ E_kt := by
        rw [(AdjoinRoot.powerBasis hf₁m_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdim_Ekt,
            show f₁m.natDegree = k from Polynomial.natDegree_C_mul
              (inv_ne_zero (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero))]
        exact dvd_mul_right k t
      obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F₀) hdvd_fr
      let a : E_kt := j (AdjoinRoot.root f₁m)
      have ha_root : (f.map ι_kt.toRingHom).eval a = 0 := by
        have haev : (f.map ι_kt.toRingHom).eval a = f.aeval a := by
          rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
        rw [haev, Polynomial.aeval_algHom_apply]
        obtain ⟨g₀, hg₀⟩ := hf₁_dvd
        rw [hg₀, map_mul]
        have hf₁0 : f₁.aeval (AdjoinRoot.root f₁m) = 0 := by
          have h1 : f₁m.aeval (AdjoinRoot.root f₁m) = 0 := by simp [AdjoinRoot.aeval_eq]
          have : f₁ = C f₁.leadingCoeff * f₁m := by
            simp [f₁m, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf₁_irr.ne_zero)]
          rw [this, map_mul, h1, mul_zero]
        rw [hf₁0, zero_mul, map_zero]
      have hf_t_monic : (f.map ι_kt.toRingHom).Monic := hf.map _
      have hf_t_deg : (f.map ι_kt.toRingHom).natDegree = f.natDegree := hf.natDegree_map _
      have hf_t_sf : Squarefree (f.map ι_kt.toRingHom) :=
        (PerfectField.separable_iff_squarefree.mpr hsf).map |>
          PerfectField.separable_iff_squarefree.mp
      have hstep := stepanov_char_sum_le_even_sf_of_root hchar_E hf_t_monic hf_t_sf
        (by rwa [hf_t_deg]) (by rwa [hf_t_deg]) ha_root
      have hcard_E : Fintype.card E_kt = Q ^ (k * t) := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card p (m * (k * t)) (by positivity),
            pow_mul, ← hcard_F₀]
      rw [hf_t_deg, hcard_E] at hstep
      have hsqrt_pow : Real.sqrt ((Q ^ (k * t) : ℕ) : ℝ) = Real.sqrt (Q : ℝ) ^ (k * t) := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg Q), mul_comm, Real.rpow_mul (Nat.cast_nonneg Q),
          Real.rpow_natCast]
      rw [hsqrt_pow] at hstep
      have hnorm_eq : ‖charSumExtField p m hm f (k * t)‖ =
          |∑ x : E_kt, (quadraticChar E_kt ((f.map ι_kt.toRingHom).eval x) : ℝ)| := by
        unfold charSumExtField
        rw [dite_eq_right (by omega : k * t ≠ 0)]
        have heq_c : ∑ x : E_kt, (quadraticChar E_kt ((f.map ι_kt.toRingHom).eval x) : ℂ) =
            ((∑ x : E_kt, (quadraticChar E_kt ((f.map ι_kt.toRingHom).eval x) : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
      rwa [hnorm_eq]
  have hS1_eq : ‖charSumExtField p m hm f 1‖ =
      |∑ x : F₀, (quadraticChar F₀ (f.eval x) : ℝ)| := by
    unfold charSumExtField
    rw [dite_eq_right one_ne_zero]
    let ι₁ := extEmbField p m 1 hm le_rfl
    have hcard_eq : Fintype.card F₀ = Fintype.card (GaloisField p (m * 1)) := by
      rw [show Fintype.card F₀ = Q from rfl, hcard_F₀, ← Nat.card_eq_fintype_card,
          GaloisField.card p (m * 1) (by omega), mul_one]
    have hbij_ι : Function.Bijective ι₁.toRingHom :=
      (Fintype.bijective_iff_injective_and_card ι₁.toRingHom).mpr
        ⟨ι₁.toRingHom.injective, hcard_eq⟩
    let e₁ : F₀ ≃+* GaloisField p (m * 1) := RingEquiv.ofBijective ι₁.toRingHom hbij_ι
    have hsum_iso : ∑ x : GaloisField p (m * 1),
          (quadraticChar (GaloisField p (m * 1)) ((f.map ι₁.toRingHom).eval x) : ℂ) =
        ∑ y : F₀, (quadraticChar F₀ (f.eval y) : ℂ) := by
      rw [← Equiv.sum_comp e₁.toEquiv (fun x : GaloisField p (m * 1) =>
        (quadraticChar (GaloisField p (m * 1)) ((f.map ι₁.toRingHom).eval x) : ℂ))]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hev : (f.map ι₁.toRingHom).eval (e₁.toEquiv y) = e₁ (f.eval y) := by
        change (f.map e₁.toRingHom).eval (e₁ y) = e₁ (f.eval y)
        exact Polynomial.eval_map_apply e₁.toRingHom y
      rw [hev, quadraticChar_ringEquiv e₁ (f.eval y)]
    rw [hsum_iso]
    have hcast : ∑ y : F₀, (quadraticChar F₀ (f.eval y) : ℂ) =
        ((∑ y : F₀, (quadraticChar F₀ (f.eval y) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hS1_eq, hS_eq 1 le_rfl, norm_neg]
  calc ‖∑ j : Fin D, ω j ^ 1‖ = ‖∑ j : Fin D, ω j‖ := by simp
    _ ≤ ∑ j : Fin D, ‖ω j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin D, Real.sqrt (Q : ℝ) := Finset.sum_le_sum fun j _ => hω_le j
    _ = (D : ℝ) * Real.sqrt (Q : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le) (Real.sqrt_nonneg _)

/-- **Classical Weil Quadratic Character-Sum Bound over ANY Odd-Characteristic Finite Field `F`**:
for every finite field `F` with `ringChar F ≠ 2` (prime or non-prime extension `𝔽_{p^m}`, any
universe) and every squarefree monic polynomial `f : F[X]` of degree `d = f.natDegree ≥ 1`,
`|∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (d - 1) * √|F|`. -/
theorem weil_quadratic_char_sum_bound_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have hcard_nat : Nat.card F = (ringChar F) ^ m.val := by
    rw [Nat.card_eq_fintype_card]; exact hcard
  let e : F ≃ₐ[ZMod (ringChar F)] GaloisField (ringChar F) m.val :=
    GaloisField.algEquivGaloisField (p := ringChar F) m.val hcard_nat
  let f₀ : (GaloisField (ringChar F) m.val)[X] := f.map e.toRingHom
  have hf₀_monic : f₀.Monic := hf.map e.toRingHom
  have hf₀_deg : f₀.natDegree = f.natDegree := hf.natDegree_map e.toRingHom
  have hf₀_sf : Squarefree f₀ := by
    intro a ha
    obtain ⟨k, hk⟩ := ha
    let ePoly := Polynomial.mapEquiv e.toRingEquiv
    have hdvd : ePoly.symm a * ePoly.symm a ∣ f :=
      ⟨ePoly.symm k, by
        have h1 := congrArg ePoly.symm hk
        have hf_eq : ePoly.symm f₀ = f := ePoly.symm_apply_apply f
        simpa [map_mul, hf_eq] using h1⟩
    have hu := hsf (ePoly.symm a) hdvd
    have : a = ePoly (ePoly.symm a) := (ePoly.apply_symm_apply a).symm
    rw [this]
    exact hu.map ePoly.toRingHom
  have hcard_eq : Fintype.card (GaloisField (ringChar F) m.val) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (ringChar F) m.val m.pos.ne', hcard]
  have hsum_eq : ∑ x : F, (quadraticChar F (f.eval x) : ℝ) =
      ∑ y : GaloisField (ringChar F) m.val,
        (quadraticChar (GaloisField (ringChar F) m.val) (f₀.eval y) : ℝ) := by
    rw [← Equiv.sum_comp e.toEquiv (fun y : GaloisField (ringChar F) m.val =>
      (quadraticChar (GaloisField (ringChar F) m.val) (f₀.eval y) : ℝ))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hev : f₀.eval (e.toEquiv x) = e.toRingEquiv (f.eval x) :=
      Polynomial.eval_map_apply e.toRingHom x
    rw [hev, quadraticChar_ringEquiv e.toRingEquiv (f.eval x)]
  rw [hsum_eq, ← hcard_eq, ← hf₀_deg]
  exact weil_quadratic_char_sum_bound_galoisField hF m.pos hf₀_monic hf₀_sf (hf₀_deg ▸ hd)

/-- **Non-Monic Classical Weil Quadratic Character-Sum Bound over ANY Odd-Characteristic
Finite Field `F`**: for every finite field `F` with `ringChar F ≠ 2` and every (possibly
non-monic) squarefree polynomial `f : F[X]` with `1 ≤ f.natDegree`,
`|∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1) * √|F|`. -/
theorem weil_quadratic_char_sum_bound_nonmonic_field {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have hf_ne : f ≠ 0 := hsf.ne_zero
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let g : F[X] := C f.leadingCoeff⁻¹ * f
  have hg_monic : g.Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc_ne)
  have hg_deg : g.natDegree = f.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  have hg_sf : Squarefree g := by
    intro a ⟨k, hk⟩
    have h1 : C f.leadingCoeff * C f.leadingCoeff⁻¹ = (1 : F[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one]
    exact hsf a ⟨C f.leadingCoeff * k, by
      calc f = C f.leadingCoeff * g := by dsimp only [g]; rw [← mul_assoc, h1, one_mul]
        _ = C f.leadingCoeff * ((a * a) * k) := by rw [hk]
        _ = (a * a) * (C f.leadingCoeff * k) := by ring⟩
  have hsum_eq : ∑ x : F, (quadraticChar F (g.eval x) : ℝ) =
      (quadraticChar F f.leadingCoeff⁻¹ : ℝ) * ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, Polynomial.eval_mul, Polynomial.eval_C, map_mul, Int.cast_mul]
  have habs_lc : |(quadraticChar F f.leadingCoeff⁻¹ : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy (inv_ne_zero hlc_ne) with h1 | h1 <;> simp [h1]
  have habs : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| =
      |∑ x : F, (quadraticChar F (g.eval x) : ℝ)| := by
    rw [hsum_eq, abs_mul, habs_lc, one_mul]
  rw [habs, ← hg_deg]
  exact weil_quadratic_char_sum_bound_field hF hg_monic hg_sf (by omega)

end AntPrimeWeil
