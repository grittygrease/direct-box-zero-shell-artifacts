module
public import ClosedOrbitDupLean4.ShiftSymmetry

@[expose] public section

open scoped BigOperators
open Complex Polynomial

namespace ClosedOrbitDupLean4

/-- The primitive `q`-th root of unity `exp(2 * π * I / q)`. -/
noncomputable def nbOmega (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

lemma nbOmega_isPrimitiveRoot {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (nbOmega q) q :=
  Complex.isPrimitiveRoot_exp q hq

lemma norm_nbOmega (q : ℕ) : ‖nbOmega q‖ = 1 := by
  unfold nbOmega
  have h : 2 * Real.pi * Complex.I / (q : ℂ) = ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma nbOmega_ne_zero {q : ℕ} (hq : 0 < q) : nbOmega q ≠ 0 :=
  (nbOmega_isPrimitiveRoot (by omega)).ne_zero (by omega)

lemma norm_nbOmega_zpow (q : ℕ) (e : ℤ) : ‖(nbOmega q) ^ e‖ = 1 := by
  rw [Complex.norm_zpow, norm_nbOmega, one_zpow]

lemma nbOmega_pow_mul (q : ℕ) (m : ℕ) (j : ℤ) :
    (nbOmega q ^ m) ^ j = (nbOmega q) ^ ((m : ℤ) * j) := by
  rw [← zpow_natCast (nbOmega q) m, ← zpow_mul' (nbOmega q) j (m : ℤ), mul_comm]

/-- Degree-`d` Laurent polynomial evaluation `∑_{k=-d}^d c_k z^k`. -/
noncomputable def laurentEval (d : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * z ^ k

/-- Nonnegative real `k`-exclusion weight vanishing on a forbidden set `A`. -/
noncomputable def exclWeight (q r : ℕ) (A : Finset (Fin q)) (m : Fin q) : ℝ :=
  ∏ a ∈ A, ‖1 - (nbOmega q) ^ (((m.val : ℤ) - (a.val : ℤ)) * (r : ℤ))‖ ^ 2

lemma exclWeight_nonneg (q r : ℕ) (A : Finset (Fin q)) (m : Fin q) :
    0 ≤ exclWeight q r A m := by
  unfold exclWeight
  exact Finset.prod_nonneg (fun a _ => sq_nonneg _)

lemma exclWeight_eq_zero_of_mem (q r : ℕ) (A : Finset (Fin q)) {a : Fin q} (ha : a ∈ A) :
    exclWeight q r A a = 0 := by
  unfold exclWeight
  apply Finset.prod_eq_zero ha
  simp

lemma ofReal_norm_sq_one_sub {u : ℂ} (hu : ‖u‖ = 1) :
    ((‖1 - u‖ ^ 2 : ℝ) : ℂ) = 2 - u - u⁻¹ := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hconj : (starRingEnd ℂ) u = u⁻¹ := (Complex.inv_eq_conj hu).symm
  have h1 : ((Complex.normSq (1 - u) : ℝ) : ℂ) = (1 - u) * (starRingEnd ℂ) (1 - u) :=
    (Complex.mul_conj (1 - u)).symm
  rw [← Complex.normSq_eq_norm_sq, h1]
  simp only [map_sub, map_one, hconj]
  have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  calc (1 - u) * (1 - u⁻¹) = 1 - u - u⁻¹ + u * u⁻¹ := by ring
    _ = 1 - u - u⁻¹ + 1 := by rw [huu]
    _ = 2 - u - u⁻¹ := by ring

lemma exclWeight_complex_eq (q r : ℕ) (A : Finset (Fin q)) (m : Fin q) :
    (exclWeight q r A m : ℂ) =
      ∏ a ∈ A, (2 - (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ) - (a.val : ℤ) * (r : ℤ))
                  - (nbOmega q) ^ ((a.val : ℤ) * (r : ℤ) - (m.val : ℤ) * (r : ℤ))) := by
  unfold exclWeight
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  set e : ℤ := ((m.val : ℤ) - (a.val : ℤ)) * (r : ℤ) with he
  have h1 : ((‖1 - (nbOmega q) ^ e‖ ^ 2 : ℝ) : ℂ) = 2 - (nbOmega q) ^ e - ((nbOmega q) ^ e)⁻¹ :=
    ofReal_norm_sq_one_sub (norm_nbOmega_zpow q e)
  have h2 : ((nbOmega q) ^ e)⁻¹ = (nbOmega q) ^ (-e) := (zpow_neg (nbOmega q) e).symm
  have h3 : (nbOmega q) ^ e = (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ) - (a.val : ℤ) * (r : ℤ)) := by
    congr 1; rw [he]; ring
  have h4 : (nbOmega q) ^ (-e) = (nbOmega q) ^ ((a.val : ℤ) * (r : ℤ) - (m.val : ℤ) * (r : ℤ)) := by
    congr 1; rw [he]; ring
  rw [h1, h2, h3, h4]

/-- Bridge between `ℤ`-interval sum `Icc (-k) k` and `range (2k+1)`. -/
lemma sum_Icc_int_eq_sum_range {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℤ → α) :
    ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), f t
      = ∑ j ∈ Finset.range (2 * k + 1), f ((j : ℤ) - (k : ℤ)) := by
  refine Finset.sum_bij (fun t ht => (t + (k : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    simp only [Finset.mem_range]
    have h0 : 0 ≤ t + (k : ℤ) := by omega
    have hcast : ((t + (k : ℤ)).toNat : ℤ) = t + (k : ℤ) := Int.toNat_of_nonneg h0
    have h1 : ((t + (k : ℤ)).toNat : ℤ) ≤ 2 * (k : ℤ) := by omega
    have h2 : (t + (k : ℤ)).toNat ≤ 2 * k := by exact_mod_cast h1
    omega
  · intro t1 ht1 t2 ht2 h
    simp only [Finset.mem_Icc] at ht1 ht2
    have h1 : ((t1 + (k : ℤ)).toNat : ℤ) = t1 + (k : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ((t2 + (k : ℤ)).toNat : ℤ) = t2 + (k : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have hh : (t1 + (k : ℤ)).toNat = (t2 + (k : ℤ)).toNat := h
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨(j : ℤ) - (k : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]; omega
    · have hval : ((j : ℤ) - (k : ℤ)) + (k : ℤ) = (j : ℤ) := by ring
      rw [hval]
      exact Int.toNat_natCast j
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have h0 : 0 ≤ t + (k : ℤ) := by omega
    have hcast : ((t + (k : ℤ)).toNat : ℤ) = t + (k : ℤ) := Int.toNat_of_nonneg h0
    congr 1
    omega

/-- Fixed-interval multiplication shift by `w`. -/
lemma mul_w_sum_Icc_fixed {k s : ℕ} (hs : s < k) (α : ℤ → ℂ)
    (hα : ∀ t : ℤ, (s : ℤ) < |t| → α t = 0) (w : ℂ) (hw : w ≠ 0) :
    w * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t)
      = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (t - 1) * w ^ t := by
  rw [Finset.mul_sum]
  have hstep1 : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), w * (α t * w ^ t) = α t * w ^ (t + 1) := by
    intro t _
    rw [mul_left_comm, mul_comm w (w ^ t), ← zpow_add_one₀ hw t]
  rw [Finset.sum_congr rfl hstep1]
  have hIcc_split : Finset.Icc (-(k : ℤ)) (k : ℤ) =
      insert (k : ℤ) (Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hk_not_mem : (k : ℤ) ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hαk : α (k : ℤ) = 0 := by
    apply hα
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ k)]
    omega
  have hshift : ∑ t ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1), α t * w ^ (t + 1)
      = ∑ u ∈ Finset.Icc (-(k : ℤ) + 1) (k : ℤ), α (u - 1) * w ^ u := by
    refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 _ t2 _ h; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu
      refine ⟨u - 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · omega
    · intro t _; congr 2; omega
  have hIcc_split2 : Finset.Icc (-(k : ℤ)) (k : ℤ) =
      insert (-(k : ℤ)) (Finset.Icc (-(k : ℤ) + 1) (k : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnk_not_mem : (-(k : ℤ)) ∉ Finset.Icc (-(k : ℤ) + 1) (k : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hαnk : α (-(k : ℤ) - 1) = 0 := by
    apply hα
    rw [abs_of_neg (by omega : -(k : ℤ) - 1 < 0)]
    omega
  have hterm : α (-(k : ℤ) - 1) * w ^ (-(k : ℤ)) = 0 := by rw [hαnk, zero_mul]
  calc ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ (t + 1)
      = ∑ t ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1), α t * w ^ (t + 1) := by
          rw [hIcc_split, Finset.sum_insert hk_not_mem, hαk, zero_mul, zero_add]
    _ = ∑ u ∈ Finset.Icc (-(k : ℤ) + 1) (k : ℤ), α (u - 1) * w ^ u := hshift
    _ = ∑ u ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (u - 1) * w ^ u := by
          rw [hIcc_split2, Finset.sum_insert hnk_not_mem, hterm, zero_add]

/-- Fixed-interval multiplication shift by `w⁻¹`. -/
lemma inv_w_sum_Icc_fixed {k s : ℕ} (hs : s < k) (α : ℤ → ℂ)
    (hα : ∀ t : ℤ, (s : ℤ) < |t| → α t = 0) (w : ℂ) (hw : w ≠ 0) :
    w⁻¹ * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t)
      = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (t + 1) * w ^ t := by
  rw [Finset.mul_sum]
  have hstep1 : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), w⁻¹ * (α t * w ^ t) = α t * w ^ (t - 1) := by
    intro t _
    rw [mul_left_comm, mul_comm w⁻¹ (w ^ t), ← zpow_sub_one₀ hw t]
  rw [Finset.sum_congr rfl hstep1]
  have hIcc_split : Finset.Icc (-(k : ℤ)) (k : ℤ) =
      insert (-(k : ℤ)) (Finset.Icc (-(k : ℤ) + 1) (k : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnk_not_mem : (-(k : ℤ)) ∉ Finset.Icc (-(k : ℤ) + 1) (k : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hαnk : α (-(k : ℤ)) = 0 := by
    apply hα
    rw [abs_of_neg (by omega : -(k : ℤ) < 0)]
    omega
  have hshift : ∑ t ∈ Finset.Icc (-(k : ℤ) + 1) (k : ℤ), α t * w ^ (t - 1)
      = ∑ u ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1), α (u + 1) * w ^ u := by
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 _ t2 _ h; omega
    · intro u hu; simp only [Finset.mem_Icc] at hu
      refine ⟨u + 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · omega
    · intro t _; congr 2; omega
  have hIcc_split2 : Finset.Icc (-(k : ℤ)) (k : ℤ) =
      insert (k : ℤ) (Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hk_not_mem : (k : ℤ) ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hαkp1 : α ((k : ℤ) + 1) = 0 := by
    apply hα
    rw [abs_of_pos (by omega : (0 : ℤ) < k + 1)]
    omega
  have hterm : α ((k : ℤ) + 1) * w ^ (k : ℤ) = 0 := by rw [hαkp1, zero_mul]
  calc ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ (t - 1)
      = ∑ t ∈ Finset.Icc (-(k : ℤ) + 1) (k : ℤ), α t * w ^ (t - 1) := by
          rw [hIcc_split, Finset.sum_insert hnk_not_mem, hαnk, zero_mul, zero_add]
    _ = ∑ u ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1), α (u + 1) * w ^ u := hshift
    _ = ∑ u ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (u + 1) * w ^ u := by
          rw [hIcc_split2, Finset.sum_insert hk_not_mem, hterm, zero_add]

/-- Expansion of the product of `A.card` trigonometric factors into a finite sum of
`A.card`-supported characters `ω^(m * t * r)`. -/
lemma exists_expansion_of_card_le (q k r : ℕ) (hq : 0 < q) (A : Finset (Fin q)) (hAk : A.card ≤ k) :
    ∃ α : ℤ → ℂ,
      (∀ t : ℤ, (A.card : ℤ) < |t| → α t = 0) ∧
      ∀ m : Fin q,
        ∏ a ∈ A, (2 - (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ) - (a.val : ℤ) * (r : ℤ))
                    - (nbOmega q) ^ ((a.val : ℤ) * (r : ℤ) - (m.val : ℤ) * (r : ℤ)))
        = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * (nbOmega q) ^ ((m.val : ℤ) * t * (r : ℤ)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨fun t => if t = 0 then 1 else 0, ?_, ?_⟩
      · intro t ht
        have hne : t ≠ 0 := by
          intro h0; rw [h0, abs_zero] at ht; omega
        simp [hne]
      · intro m
        simp only [Finset.prod_empty]
        have h0mem : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h0mem h
  | insert a B ha ih =>
      have hBk : B.card ≤ k := by
        have h := Finset.card_insert_le a B
        have hcard : (insert a B).card = B.card + 1 := Finset.card_insert_of_notMem ha
        omega
      obtain ⟨α, hαsupp, hαeq⟩ := ih hBk
      have hs_lt_k : B.card < k := by
        have hcard : (insert a B).card = B.card + 1 := Finset.card_insert_of_notMem ha
        omega
      let y : ℂ := (nbOmega q) ^ ((a.val : ℤ) * (r : ℤ))
      let yinv : ℂ := (nbOmega q) ^ (-((a.val : ℤ) * (r : ℤ)))
      refine ⟨fun t => 2 * α t - yinv * α (t - 1) - y * α (t + 1), ?_, ?_⟩
      · intro t ht
        have hcard : (insert a B).card = B.card + 1 := Finset.card_insert_of_notMem ha
        have ht' : (B.card : ℤ) + 1 < |t| := by
          rw [hcard] at ht
          push_cast at ht
          exact ht
        have h1 : (B.card : ℤ) < |t - 1| := by
          have h := abs_add_le (t - 1) (1 : ℤ)
          simp only [abs_one] at h
          have hsub : t - 1 + 1 = t := by ring
          rw [hsub] at h
          omega
        have h2 : (B.card : ℤ) < |t + 1| := by
          have h := abs_add_le (t + 1) (-1 : ℤ)
          simp only [abs_neg, abs_one] at h
          have hsub : t + 1 + -1 = t := by ring
          rw [hsub] at h
          omega
        have h0 : (B.card : ℤ) < |t| := by omega
        dsimp only
        rw [hαsupp t h0, hαsupp (t - 1) h1, hαsupp (t + 1) h2]
        ring
      · intro m
        have hwne : (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ)) ≠ 0 :=
          zpow_ne_zero _ (nbOmega_ne_zero (q := q) hq)
        have hfac : ∀ b : Fin q,
            2 - (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ) - (b.val : ℤ) * (r : ℤ))
              - (nbOmega q) ^ ((b.val : ℤ) * (r : ℤ) - (m.val : ℤ) * (r : ℤ))
            = 2 - (nbOmega q) ^ (-((b.val : ℤ) * (r : ℤ))) * ((nbOmega q) ^ ((m.val : ℤ) * (r : ℤ)))
              - (nbOmega q) ^ ((b.val : ℤ) * (r : ℤ)) * ((nbOmega q) ^ ((m.val : ℤ) * (r : ℤ)))⁻¹ := by
          intro b
          have hω := nbOmega_ne_zero (q := q) hq
          congr 2
          · rw [← zpow_add₀ hω]; congr 1; ring
          · rw [← div_eq_mul_inv, ← zpow_sub₀ hω]
        rw [Finset.prod_insert ha, hαeq m, hfac a]
        -- Set w = omega^(m*r), y = omega^(a*r), yinv = omega^(-(a*r))
        set w : ℂ := (nbOmega q) ^ ((m.val : ℤ) * (r : ℤ)) with hwdef
        have hwne' : w ≠ 0 := hwne
        have hyeq : (nbOmega q) ^ ((a.val : ℤ) * (r : ℤ)) = y := rfl
        have hyinveq : (nbOmega q) ^ (-((a.val : ℤ) * (r : ℤ))) = yinv := rfl
        rw [hyeq, hyinveq]
        have hwt : ∀ t : ℤ, w ^ t = (nbOmega q) ^ ((m.val : ℤ) * t * (r : ℤ)) := by
          intro t
          rw [hwdef, ← zpow_mul' (a := nbOmega q) (m := t) (n := (m.val : ℤ) * (r : ℤ))]
          congr 1
          ring
        simp_rw [← hwt]
        -- Multiply (2 - yinv*w - y*w⁻¹) with sum
        rw [show 2 - yinv * w - y * w⁻¹ = 2 - yinv * w - y * w⁻¹ by rfl]
        calc (2 - yinv * w - y * w⁻¹) * ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t
            = 2 * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t)
              - yinv * (w * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t))
              - y * (w⁻¹ * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t)) := by ring
          _ = 2 * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α t * w ^ t)
              - yinv * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (t - 1) * w ^ t)
              - y * (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), α (t + 1) * w ^ t) := by
                rw [mul_w_sum_Icc_fixed hs_lt_k α hαsupp w hwne',
                  inv_w_sum_Icc_fixed hs_lt_k α hαsupp w hwne']
          _ = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                (2 * α t - yinv * α (t - 1) - y * α (t + 1)) * w ^ t := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
                  ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro t _
                ring

lemma not_dvd_of_pos_lt {q : ℤ} (hq : 0 < q) {e : ℤ} (h0 : 0 < |e|) (hlt : |e| < q) :
    ¬ q ∣ e := by
  intro hdvd
  rcases hdvd with ⟨s, hs⟩
  have habs : |e| = q * |s| := by rw [hs, abs_mul, abs_of_nonneg (le_of_lt hq)]
  rcases eq_or_ne s 0 with rfl | hsne
  · rw [abs_zero, mul_zero] at habs
    linarith
  · have hs1 : 1 ≤ |s| := by
      have : 0 < |s| := abs_pos.mpr hsne
      omega
    have hqle : q ≤ q * |s| := by nlinarith
    linarith

lemma exists_pos_exclWeight {q d k : ℕ} (hk : 1 ≤ k) (hq : (k + 1) * (d + 1) ≤ q)
    (A : Finset (Fin q)) (hA : A.card ≤ k) :
    ∃ m : Fin q, 0 < exclWeight q (d + 1) A m := by
  have hqpos : 0 < q := by nlinarith
  have hdpos : 0 < d + 1 := by omega
  set g : ℕ := Nat.gcd q (d + 1) with hgdef
  set p' : ℕ := q / g with hpdef
  set r' : ℕ := (d + 1) / g with hrdef
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q (d + 1)) hqpos
  have hgp : g * p' = q := by
    rw [hpdef]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left q (d + 1))
  have hgr : g * r' = d + 1 := by
    rw [hrdef]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right q (d + 1))
  have hgle : g ≤ d + 1 := Nat.gcd_le_right q hdpos
  have hkp : k + 1 ≤ p' := by
    have h1 : (k + 1) * (d + 1) ≤ g * p' := by rw [hgp]; exact hq
    have h2 : (k + 1) * (d + 1) ≤ (d + 1) * p' :=
      le_trans h1 (Nat.mul_le_mul_right p' hgle)
    have h3 : (k + 1) * (d + 1) ≤ p' * (d + 1) := by simpa [mul_comm] using h2
    exact Nat.le_of_mul_le_mul_right h3 hdpos
  set S : Finset ℕ := A.image (fun a : Fin q => a.val % p') with hSdef
  have hScard : S.card ≤ k := Finset.card_image_le.trans hA
  have hSlt : S.card < (Finset.range p').card := by
    rw [Finset.card_range]
    omega
  have hnotsubset : ¬ Finset.range p' ⊆ S := by
    intro hsub
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    omega
  rw [Finset.not_subset] at hnotsubset
  obtain ⟨m₀, hm₀range, hm₀notS⟩ := hnotsubset
  rw [Finset.mem_range] at hm₀range
  have hm₀q : m₀ < q := by
    have hple : p' ≤ q := Nat.div_le_self q g
    omega
  have hm₀not : ∀ a ∈ A, m₀ ≠ a.val % p' := by
    intro a ha heq
    apply hm₀notS
    rw [hSdef]
    exact Finset.mem_image.mpr ⟨a, ha, heq.symm⟩
  let m : Fin q := ⟨m₀, hm₀q⟩
  refine ⟨m, ?_⟩
  unfold exclWeight
  apply Finset.prod_pos
  intro a ha
  have hne : (nbOmega q) ^ (((m.val : ℤ) - (a.val : ℤ)) * ((d + 1 : ℕ) : ℤ)) ≠ 1 := by
    intro h1
    have hζ : IsPrimitiveRoot (nbOmega q) q := nbOmega_isPrimitiveRoot (by omega)
    have hdvd : (q : ℤ) ∣ ((m.val : ℤ) - (a.val : ℤ)) * ((d + 1 : ℕ) : ℤ) :=
      (hζ.zpow_eq_one_iff_dvd _).mp h1
    have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hq_int : (q : ℤ) = (g : ℤ) * (p' : ℤ) := by exact_mod_cast hgp.symm
    have hr_int : ((d + 1 : ℕ) : ℤ) = (g : ℤ) * (r' : ℤ) := by exact_mod_cast hgr.symm
    rcases hdvd with ⟨t, ht⟩
    have hcancel : ((m.val : ℤ) - (a.val : ℤ)) * (r' : ℤ) = (p' : ℤ) * t := by
      apply mul_left_cancel₀ hg_ne
      calc (g : ℤ) * (((m.val : ℤ) - (a.val : ℤ)) * (r' : ℤ))
          = ((m.val : ℤ) - (a.val : ℤ)) * ((g : ℤ) * (r' : ℤ)) := by ring
        _ = ((m.val : ℤ) - (a.val : ℤ)) * ((d + 1 : ℕ) : ℤ) := by rw [hr_int]
        _ = (q : ℤ) * t := ht
        _ = (g : ℤ) * ((p' : ℤ) * t) := by rw [hq_int]; ring
    have hcop_nat : Nat.Coprime p' r' := by
      have hgpos' : 0 < Nat.gcd q (d + 1) := by rwa [← hgdef]
      exact Nat.coprime_div_gcd_div_gcd hgpos'
    have hcop_int : IsCoprime (p' : ℤ) (r' : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop_nat
    have hp_dvd : (p' : ℤ) ∣ (m.val : ℤ) - (a.val : ℤ) :=
      hcop_int.dvd_of_dvd_mul_right ⟨t, hcancel⟩
    have hmod : (m.val : ℤ) % (p' : ℤ) = (a.val : ℤ) % (p' : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact Int.emod_eq_zero_of_dvd hp_dvd
    have hmval : (m.val : ℤ) = (m₀ : ℤ) := rfl
    rw [hmval] at hmod
    have hL : (m₀ : ℤ) % (p' : ℤ) = (m₀ : ℤ) := by
      apply Int.emod_eq_of_lt (by omega)
      exact_mod_cast hm₀range
    have hR : (a.val : ℤ) % (p' : ℤ) = ((a.val % p' : ℕ) : ℤ) :=
      (Int.natCast_emod a.val p').symm
    rw [hL, hR] at hmod
    have hEq : m₀ = a.val % p' := by exact_mod_cast hmod
    exact hm₀not a ha hEq
  have hnormpos : 0 < ‖1 - (nbOmega q) ^ (((m.val : ℤ) - (a.val : ℤ)) * ((d + 1 : ℕ) : ℤ))‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    exact Ne.symm hne
  exact pow_pos hnormpos 2

lemma sum_fin_omega_mul_eq {q : ℕ} (hqpos : 0 < q) (E : ℤ) :
    ∑ m : Fin q, (nbOmega q) ^ ((m.val : ℤ) * E)
      = if (q : ℤ) ∣ E then (q : ℂ) else 0 := by
  have hζ : IsPrimitiveRoot (nbOmega q) q := nbOmega_isPrimitiveRoot (by omega)
  set x : ℂ := (nbOmega q) ^ E with hxdef
  have hxpow : ∀ m : Fin q, (nbOmega q) ^ ((m.val : ℤ) * E) = x ^ m.val := by
    intro m
    rw [hxdef, zpow_mul', zpow_natCast]
  simp_rw [hxpow]
  rw [Fin.sum_univ_eq_sum_range (fun m => x ^ m) q]
  by_cases hdvd : (q : ℤ) ∣ E
  · have hx1 : x = 1 := by
      rw [hxdef]
      exact (hζ.zpow_eq_one_iff_dvd E).mpr hdvd
    simp only [hdvd, ↓reduceIte]
    simp [hx1]
  · have hxne : x ≠ 1 := by
      intro hx1
      have hx1' : (nbOmega q) ^ E = 1 := by rwa [hxdef] at hx1
      exact hdvd ((hζ.zpow_eq_one_iff_dvd E).mp hx1')
    simp only [hdvd, ↓reduceIte]
    have hxq : x ^ q = 1 := by
      calc x ^ q = ((nbOmega q) ^ E) ^ q := by rw [hxdef]
        _ = ((nbOmega q) ^ E) ^ (q : ℤ) := (zpow_natCast ((nbOmega q) ^ E) q).symm
        _ = (nbOmega q) ^ ((q : ℤ) * E) := by
              rw [← zpow_mul' (a := nbOmega q) (m := (q : ℤ)) (n := E)]
        _ = (nbOmega q) ^ (E * (q : ℤ)) := by rw [mul_comm]
        _ = ((nbOmega q) ^ (q : ℤ)) ^ E := zpow_mul' (a := nbOmega q) (m := E) (n := (q : ℤ))
        _ = 1 := by
              rw [zpow_natCast (nbOmega q) q, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq hxne q, hxq]
    simp

lemma dft_weighted_sum_of_expansion {q d k : ℕ} (hk : 1 ≤ k) (hqk : (k + 1) * (d + 1) ≤ q)
    {A : Finset (Fin q)} {α : ℤ → ℂ}
    (hαeq : ∀ m : Fin q, (exclWeight q (d + 1) A m : ℂ) =
      ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        α t * (nbOmega q) ^ ((m.val : ℤ) * t * ((d + 1 : ℕ) : ℤ)))
    (c : ℤ → ℂ) :
    ∑ m : Fin q, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)
      = α 0 * (q : ℂ) * c 0 := by
  have hqpos : 0 < q := by nlinarith
  have hq_ne : q ≠ 0 := by omega
  have hdk : d < q := by nlinarith
  have hω := nbOmega_ne_zero (q := q) hqpos
  have hterm : ∀ m : Fin q,
      (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)
        = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            α t * c j * (nbOmega q) ^ ((m.val : ℤ) * (t * ((d + 1 : ℕ) : ℤ) + j)) := by
    intro m
    rw [hαeq m]
    unfold laurentEval
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [nbOmega_pow_mul q m.val j]
    have hexp : (nbOmega q) ^ ((m.val : ℤ) * t * ((d + 1 : ℕ) : ℤ)) * (nbOmega q) ^ ((m.val : ℤ) * j)
        = (nbOmega q) ^ ((m.val : ℤ) * (t * ((d + 1 : ℕ) : ℤ) + j)) := by
      rw [← zpow_add₀ hω]
      congr 1
      ring
    calc (α t * (nbOmega q) ^ ((m.val : ℤ) * t * ((d + 1 : ℕ) : ℤ))) * (c j * (nbOmega q) ^ ((m.val : ℤ) * j))
        = α t * c j * ((nbOmega q) ^ ((m.val : ℤ) * t * ((d + 1 : ℕ) : ℤ)) * (nbOmega q) ^ ((m.val : ℤ) * j)) := by ring
      _ = α t * c j * (nbOmega q) ^ ((m.val : ℤ) * (t * ((d + 1 : ℕ) : ℤ) + j)) := by rw [hexp]
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  calc ∑ m : Fin q, ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          α t * c j * (nbOmega q) ^ ((m.val : ℤ) * (t * ((d + 1 : ℕ) : ℤ) + j))
      = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ m : Fin q,
          α t * c j * (nbOmega q) ^ ((m.val : ℤ) * (t * ((d + 1 : ℕ) : ℤ) + j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_comm]
    _ = ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          α t * c j * (if (q : ℤ) ∣ (t * ((d + 1 : ℕ) : ℤ) + j) then (q : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum, sum_fin_omega_mul_eq hqpos]
    _ = α 0 * (q : ℂ) * c 0 := by
            have ht_ge : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), t ≠ 0 →
                0 < |t * ((d + 1 : ℕ) : ℤ) + 0| := by
              intro t ht htne
              simp only [Finset.mem_Icc] at ht
              have htabs_le : |t| ≤ (k : ℤ) := by
                rw [abs_le]; exact ⟨ht.1, ht.2⟩
              have htabs_pos : 0 < |t| := abs_pos.mpr htne
              have htabs_ge : 1 ≤ |t| := by omega
              have hlow : 1 ≤ |t * ((d + 1 : ℕ) : ℤ)| := by
                rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ))]
                have hd1 : (1 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by omega
                nlinarith [abs_nonneg t]
              rw [add_zero]
              omega
            have ht_upper : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                |t * ((d + 1 : ℕ) : ℤ)| ≤ (k : ℤ) * ((d + 1 : ℕ) : ℤ) := by
              intro t ht
              simp only [Finset.mem_Icc] at ht
              rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ))]
              have htabs_le : |t| ≤ (k : ℤ) := by
                rw [abs_le]; exact ⟨ht.1, ht.2⟩
              exact mul_le_mul_of_nonneg_right htabs_le (by omega)
            have hE_bound : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                ∀ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), t ≠ 0 →
                ¬ (q : ℤ) ∣ (t * ((d + 1 : ℕ) : ℤ) + j) := by
              intro t ht j hj htne
              simp only [Finset.mem_Icc] at ht hj
              have hjabs_le : |j| ≤ (d : ℤ) := by
                rw [abs_le]; exact ⟨hj.1, hj.2⟩
              have htabs_le : |t| ≤ (k : ℤ) := by
                rw [abs_le]; exact ⟨ht.1, ht.2⟩
              have htabs_pos : 0 < |t| := abs_pos.mpr htne
              have htabs_ge : 1 ≤ |t| := by omega
              have hlow_abs : 1 ≤ |t * ((d + 1 : ℕ) : ℤ) + j| := by
                have h := abs_add_le (t * ((d + 1 : ℕ) : ℤ) + j) (-j)
                rw [abs_neg] at h
                have hsub : t * ((d + 1 : ℕ) : ℤ) + j + -j = t * ((d + 1 : ℕ) : ℤ) := by ring
                rw [hsub, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ))] at h
                have : (d : ℤ) + 1 ≤ |t| * ((d + 1 : ℕ) : ℤ) := by
                  have hd1 : ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
                  calc (d : ℤ) + 1 = 1 * ((d + 1 : ℕ) : ℤ) := by rw [one_mul, hd1]
                    _ ≤ |t| * ((d + 1 : ℕ) : ℤ) :=
                          mul_le_mul_of_nonneg_right htabs_ge (by omega)
                omega
              have hhigh_abs : |t * ((d + 1 : ℕ) : ℤ) + j| < (q : ℤ) := by
                have h := abs_add_le (t * ((d + 1 : ℕ) : ℤ)) j
                have htr : |t * ((d + 1 : ℕ) : ℤ)| ≤ (k : ℤ) * ((d + 1 : ℕ) : ℤ) := by
                  rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ))]
                  exact mul_le_mul_of_nonneg_right htabs_le (by omega)
                have h1 : |t * ((d + 1 : ℕ) : ℤ) + j| ≤ (k : ℤ) * ((d + 1 : ℕ) : ℤ) + (d : ℤ) := by
                  linarith [h, htr, hjabs_le]
                have h2 : ((k : ℤ) + 1) * ((d : ℤ) + 1) ≤ (q : ℤ) := by exact_mod_cast hqk
                have h3 : (k : ℤ) * ((d + 1 : ℕ) : ℤ) + (d : ℤ)
                    = ((k : ℤ) + 1) * ((d : ℤ) + 1) - 1 := by
                  rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring]
                  ring
                linarith
              exact not_dvd_of_pos_lt (by omega) hlow_abs hhigh_abs
            have hj_ge : ∀ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), j ≠ 0 → ¬ (q : ℤ) ∣ j := by
              intro j hj hjne
              simp only [Finset.mem_Icc] at hj
              have hjabs_le : |j| ≤ (d : ℤ) := by
                rw [abs_le]; exact ⟨hj.1, hj.2⟩
              have hjabs_pos : 0 < |j| := abs_pos.mpr hjne
              exact not_dvd_of_pos_lt (by omega) hjabs_pos (by omega)
            have h0memk : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
              simp only [Finset.mem_Icc]; omega
            have h0memd : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
              simp only [Finset.mem_Icc]; omega
            rw [Finset.sum_eq_single (0 : ℤ)]
            · rw [Finset.sum_eq_single (0 : ℤ)]
              · simp only [zero_mul, zero_add, Int.dvd_zero, ↓reduceIte]
                ring
              · intro j hj hjne
                simp only [zero_mul, zero_add, hj_ge j hj hjne, ↓reduceIte]
                ring
              · intro hnot
                exact absurd h0memd hnot
            · intro t ht htne
              apply Finset.sum_eq_zero
              intro j hj
              simp only [hE_bound t ht j hj htne, ↓reduceIte]
              ring
            · intro hnot
              exact absurd h0memk hnot

lemma dft_weighted_sum_eq {q d k : ℕ} (hk : 1 ≤ k) (hqk : (k + 1) * (d + 1) ≤ q)
    (A : Finset (Fin q)) (hA : A.card ≤ k) (c : ℤ → ℂ) :
    ∑ m : Fin q, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)
      = (∑ m : Fin q, (exclWeight q (d + 1) A m : ℂ)) * c 0 := by
  have hqpos : 0 < q := by nlinarith
  obtain ⟨α, hαsupp, hαexp⟩ := exists_expansion_of_card_le q k (d + 1) hqpos A hA
  have hαeq : ∀ m : Fin q, (exclWeight q (d + 1) A m : ℂ) =
      ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        α t * (nbOmega q) ^ ((m.val : ℤ) * t * ((d + 1 : ℕ) : ℤ)) := by
    intro m
    rw [exclWeight_complex_eq q (d + 1) A m]
    exact hαexp m
  have hc := dft_weighted_sum_of_expansion hk hqk hαeq c
  let c1 : ℤ → ℂ := fun j => if j = 0 then 1 else 0
  have hc1_eval : ∀ m : Fin q, laurentEval d c1 (nbOmega q ^ m.val) = 1 := by
    intro m
    unfold laurentEval
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [c1]
    · intro j _ hjne; simp [c1, hjne]
    · intro hnot; exact absurd h0mem hnot
  have hc1 := dft_weighted_sum_of_expansion hk hqk hαeq c1
  simp only [hc1_eval, mul_one, c1, ↓reduceIte] at hc1
  rw [← hc1] at hc
  exact hc

theorem exists_good_point_avoiding {d k q : ℕ} (hk : 1 ≤ k) (hq : (k + 1) * (d + 1) ≤ q)
    (c : ℤ → ℂ) (A : Finset (Fin q)) (hA : A.card ≤ k) :
    ∃ m : Fin q, m ∉ A ∧ ‖c 0‖ ≤ ‖laurentEval d c (nbOmega q ^ m.val)‖ := by
  have hqpos : 0 < q := by nlinarith
  have hdft := dft_weighted_sum_eq (d := d) (k := k) hk hq A hA c
  obtain ⟨m₀, hm₀⟩ := exists_pos_exclWeight (d := d) (k := k) hk hq A hA
  set W : ℝ := ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m with hWdef
  have hsubW : W = ∑ m : Fin q, exclWeight q (d + 1) A m := by
    rw [hWdef]
    apply Finset.sum_subset (Finset.subset_univ (Finset.univ \ A))
    intro x _ hxnot
    have hxA : x ∈ A := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hxnot
      exact hxnot
    exact exclWeight_eq_zero_of_mem q (d + 1) A hxA
  have hsubL : ∑ m ∈ Finset.univ \ A, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)
      = ∑ m : Fin q, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val) := by
    apply Finset.sum_subset (Finset.subset_univ (Finset.univ \ A))
    intro x _ hxnot
    have hxA : x ∈ A := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hxnot
      exact hxnot
    rw [exclWeight_eq_zero_of_mem q (d + 1) A hxA]
    simp
  have hW_pos : 0 < W := by
    rw [hsubW]
    exact Finset.sum_pos' (fun m _ => exclWeight_nonneg q (d + 1) A m) ⟨m₀, Finset.mem_univ m₀, hm₀⟩
  have hkey : ∑ m ∈ Finset.univ \ A, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)
      = (W : ℂ) * c 0 := by
    rw [hsubL, hdft]
    have hsubC : ∑ m : Fin q, (exclWeight q (d + 1) A m : ℂ) = (W : ℂ) := by
      rw [← Complex.ofReal_sum, ← hsubW]
    rw [hsubC]
  have hnorm : ‖∑ m ∈ Finset.univ \ A, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)‖
      = W * ‖c 0‖ := by
    rw [hkey, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hW_pos)]
  have hle : W * ‖c 0‖ ≤
      ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m * ‖laurentEval d c (nbOmega q ^ m.val)‖ := by
    rw [← hnorm]
    calc ‖∑ m ∈ Finset.univ \ A, (exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)‖
        ≤ ∑ m ∈ Finset.univ \ A, ‖(exclWeight q (d + 1) A m : ℂ) * laurentEval d c (nbOmega q ^ m.val)‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m * ‖laurentEval d c (nbOmega q ^ m.val)‖ := by
          apply Finset.sum_congr rfl
          intro m _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (exclWeight_nonneg q (d + 1) A m)]
  by_contra hno
  push Not at hno
  have hstrict : ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m * ‖laurentEval d c (nbOmega q ^ m.val)‖
      < ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m * ‖c 0‖ := by
    apply Finset.sum_lt_sum
    · intro m hm
      exact mul_le_mul_of_nonneg_left (le_of_lt (hno m (Finset.mem_sdiff.mp hm).2))
        (exclWeight_nonneg q (d + 1) A m)
    · have hpos_exists : ∃ m ∈ Finset.univ \ A, 0 < exclWeight q (d + 1) A m := by
        by_contra hnone
        push Not at hnone
        have hWle : W ≤ 0 := by
          rw [hWdef]
          apply Finset.sum_nonpos
          intro m hm
          have h0 := exclWeight_nonneg q (d + 1) A m
          have hle0 := hnone m hm
          linarith
        linarith
      obtain ⟨m, hm, hmpos⟩ := hpos_exists
      exact ⟨m, hm, mul_lt_mul_of_pos_left (hno m (Finset.mem_sdiff.mp hm).2) hmpos⟩
  have hsumeq : ∑ m ∈ Finset.univ \ A, exclWeight q (d + 1) A m * ‖c 0‖ = W * ‖c 0‖ := by
    rw [← Finset.sum_mul]
  linarith

theorem exists_nonzero_norm_ge_one {d q : ℕ} (hq : 2 * d + 2 ≤ q)
    (c : ℤ → ℂ) (hc0 : c 0 = 1) :
    ∃ m : Fin q, m.val ≠ 0 ∧ 1 ≤ ‖laurentEval d c (nbOmega q ^ m.val)‖ := by
  have hqpos : 0 < q := by nlinarith
  let z : Fin q := ⟨0, hqpos⟩
  have hcard : ({z} : Finset (Fin q)).card ≤ 1 := by simp
  obtain ⟨m, hmnot, hbound⟩ :=
    exists_good_point_avoiding (d := d) (k := 1) (q := q) (by norm_num) (by omega) c {z} hcard
  have hmval : m.val ≠ 0 := by
    intro h0
    apply hmnot
    simp only [Finset.mem_singleton]
    exact Fin.ext (by simpa [z] using h0)
  refine ⟨m, hmval, ?_⟩
  rw [hc0, norm_one] at hbound
  exact hbound

theorem exists_t_nonzero_norm_ge_one {d q : ℕ} (c : ℤ → ℂ) (hc0 : c 0 = 1) (t : ℕ)
    (hq : (t + 1) * (d + 1) ≤ q) :
    ∃ S : Finset (Fin q), S.card = t ∧
      ∀ m ∈ S, m.val ≠ 0 ∧ 1 ≤ ‖laurentEval d c (nbOmega q ^ m.val)‖ := by
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
      have hq_le : (t + 1) * (d + 1) ≤ q := by nlinarith
      obtain ⟨S, hScard, hSgood⟩ := ih hq_le
      have hqpos : 0 < q := by nlinarith
      let z : Fin q := ⟨0, hqpos⟩
      have hznot : z ∉ S := by
        intro hz
        exact (hSgood z hz).1 rfl
      let A : Finset (Fin q) := insert z S
      have hAcard : A.card ≤ t + 1 := by
        rw [show A = insert z S from rfl, Finset.card_insert_of_notMem hznot, hScard]
      have hqk : ((t + 1) + 1) * (d + 1) ≤ q := by
        have h : (t + 1 + 1) * (d + 1) ≤ q := hq
        omega
      obtain ⟨m, hmnot, hbound⟩ :=
        exists_good_point_avoiding (d := d) (k := t + 1) (q := q) (by omega) hqk c A hAcard
      have hmS : m ∉ S := by
        intro hmS
        exact hmnot (Finset.mem_insert_of_mem hmS)
      have hmz : m ≠ z := by
        intro hmeq
        apply hmnot
        rw [hmeq]
        exact Finset.mem_insert_self z S
      refine ⟨insert m S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hmS, hScard]
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · refine ⟨?_, ?_⟩
          · intro hval0
            apply hmz
            exact Fin.ext (by simpa [z] using hval0)
          · rw [hc0, norm_one] at hbound
            exact hbound
        · exact hSgood x hxS

theorem exists_three_nonzero_norm_ge_one {d q : ℕ} (hq : 4 * d + 4 ≤ q)
    (c : ℤ → ℂ) (hc0 : c 0 = 1) :
    ∃ m₁ m₂ m₃ : Fin q,
      m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧
      m₁.val ≠ 0 ∧ m₂.val ≠ 0 ∧ m₃.val ≠ 0 ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₁.val)‖ ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₂.val)‖ ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₃.val)‖ := by
  obtain ⟨S, hScard, hSgood⟩ :=
    exists_t_nonzero_norm_ge_one (d := d) (q := q) c hc0 3 (by omega)
  rw [Finset.card_eq_three] at hScard
  obtain ⟨m₁, m₂, m₃, h12, h13, h23, rfl⟩ := hScard
  have h1 := hSgood m₁ (by simp)
  have h2 := hSgood m₂ (by simp)
  have h3 := hSgood m₃ (by simp)
  exact ⟨m₁, m₂, m₃, h12, h13, h23, h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩

theorem exists_three_nonzero_norm_ge_one_odd {d q : ℕ} (hq : 4 * d + 5 ≤ q)
    (c : ℤ → ℂ) (hc0 : c 0 = 1) :
    ∃ m₁ m₂ m₃ : Fin q,
      m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ ∧
      m₁.val ≠ 0 ∧ m₂.val ≠ 0 ∧ m₃.val ≠ 0 ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₁.val)‖ ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₂.val)‖ ∧
      1 ≤ ‖laurentEval d c (nbOmega q ^ m₃.val)‖ :=
  exists_three_nonzero_norm_ge_one (by omega) c hc0

/-- **Sharp counterexample at `q = 2d + 1`:** the Dirichlet kernel Laurent polynomial
`L(z) = ∑_{k=-d}^d z^k` (coefficients `c k = 1`, so `c₀ = 1`) vanishes at every nontrivial
`(2d+1)`-st root of unity. -/
theorem counterexample_punctured_vanishes_at_2d_plus_1 {d : ℕ} (hd : 1 ≤ d) :
    let q := 2 * d + 1
    let c : ℤ → ℂ := fun _ => 1
    c 0 = 1 ∧ ∀ m : Fin q, m.val ≠ 0 → laurentEval d c (nbOmega q ^ m.val) = 0 := by
  dsimp only
  constructor
  · rfl
  · intro m hmne
    have hqpos : 0 < 2 * d + 1 := by omega
    have hζ : IsPrimitiveRoot (nbOmega (2 * d + 1)) (2 * d + 1) :=
      nbOmega_isPrimitiveRoot (by omega)
    set u : ℂ := nbOmega (2 * d + 1) ^ m.val with hudef
    have hu_ne_one : u ≠ 1 := by
      intro h1
      have hdvd : (2 * d + 1) ∣ m.val := (hζ.pow_eq_one_iff_dvd m.val).mp h1
      exact Nat.not_dvd_of_pos_of_lt (by omega) m.isLt hdvd
    have huq : u ^ (2 * d + 1) = 1 := by
      rw [hudef]
      calc (nbOmega (2 * d + 1) ^ m.val) ^ (2 * d + 1)
          = (nbOmega (2 * d + 1)) ^ (m.val * (2 * d + 1)) := (pow_mul _ _ _).symm
        _ = (nbOmega (2 * d + 1)) ^ ((2 * d + 1) * m.val) := by
              rw [mul_comm m.val (2 * d + 1)]
        _ = ((nbOmega (2 * d + 1)) ^ (2 * d + 1)) ^ m.val := pow_mul _ _ _
        _ = 1 := by rw [hζ.pow_eq_one, one_pow]
    have hu0 : u ≠ 0 := by
      rw [hudef]
      exact pow_ne_zero _ (nbOmega_ne_zero (q := 2 * d + 1) hqpos)
    have hsum0 : ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), u ^ k = 0 := by
      have hmul : u ^ d * (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), u ^ k) = 0 := by
        calc u ^ d * (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), u ^ k)
            = ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), u ^ (k + (d : ℤ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [← zpow_natCast u d, mul_comm (u ^ (d : ℤ)) (u ^ k)]
              exact (zpow_add₀ (a := u) hu0 k (d : ℤ)).symm
          _ = ∑ j ∈ Finset.range (2 * d + 1), u ^ (j : ℤ) := by
              rw [sum_Icc_int_eq_sum_range (k := d) (f := fun k : ℤ => u ^ (k + (d : ℤ)))]
              apply Finset.sum_congr rfl
              intro j _
              congr 1
              ring
          _ = 0 := by
              simp_rw [zpow_natCast]
              rw [geom_sum_eq hu_ne_one (2 * d + 1), huq]
              simp
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d hu0)
    unfold laurentEval
    simp only [one_mul]
    exact hsum0

/-- Auxiliary root `ζ = ω_{2d+3}` for the `q = 2d+3` counterexample. -/
noncomputable def cqZeta (d : ℕ) : ℂ := nbOmega (2 * d + 3)

noncomputable def cqA (d : ℕ) : ℂ :=
  1 / ((1 - (cqZeta d)⁻¹) * (1 - ((cqZeta d)⁻¹) ^ 2))

noncomputable def cqB (d : ℕ) : ℂ :=
  1 / ((1 - cqZeta d) * (1 - (cqZeta d)⁻¹))

noncomputable def cqC (d : ℕ) : ℂ :=
  1 / ((1 - (cqZeta d) ^ 2) * (1 - cqZeta d))

noncomputable def cqCoef (d : ℕ) (j : ℤ) : ℂ :=
  cqA d + cqB d * (cqZeta d) ^ (-j) + cqC d * (cqZeta d) ^ (-2 * j)

/-- Explicit coefficient sequence for the sharp `q = 2d + 3` counterexample:
`L(z) = z^{-d} * (1 - z^q) / ((1 - z)(1 - ζ⁻¹z)(1 - ζ⁻²z))` normalized to `c₀ = 1`. -/
noncomputable def thirdLargestCounterexampleCoeff (d : ℕ) (k : ℤ) : ℂ :=
  cqCoef d (k + (d : ℤ)) / cqCoef d (d : ℤ)

lemma cq_zeta_ne_zero (d : ℕ) : cqZeta d ≠ 0 :=
  nbOmega_ne_zero (q := 2 * d + 3) (by omega)

lemma cq_norm_zeta (d : ℕ) : ‖cqZeta d‖ = 1 := by
  unfold cqZeta
  exact norm_nbOmega (2 * d + 3)

lemma cq_zeta_ne_one (d : ℕ) : cqZeta d ≠ 1 :=
  (nbOmega_isPrimitiveRoot (q := 2 * d + 3) (by omega)).ne_one (by omega)

lemma cq_zeta_pow_eq_one (d : ℕ) : (cqZeta d) ^ (2 * d + 3) = 1 :=
  (nbOmega_isPrimitiveRoot (q := 2 * d + 3) (by omega)).pow_eq_one

lemma cq_one_sub_zeta_ne_zero (d : ℕ) : 1 - cqZeta d ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (cq_zeta_ne_one d))

lemma cq_one_sub_zeta_sq_ne_zero (d : ℕ) (hd : 1 ≤ d) :
    1 - (cqZeta d) ^ 2 ≠ 0 := by
  intro h
  have hz2 : (cqZeta d) ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have hdvd : (2 * d + 3) ∣ 2 :=
    ((nbOmega_isPrimitiveRoot (q := 2 * d + 3) (by omega)).pow_eq_one_iff_dvd 2).mp hz2
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega) hdvd

lemma cq_one_sub_zeta_inv_ne_zero (d : ℕ) : 1 - (cqZeta d)⁻¹ ≠ 0 := by
  intro h
  have h1 : (cqZeta d)⁻¹ = 1 := (sub_eq_zero.mp h).symm
  exact cq_zeta_ne_one d (inv_eq_one.mp h1)

lemma cq_one_sub_zeta_inv_sq_ne_zero (d : ℕ) (hd : 1 ≤ d) :
    1 - ((cqZeta d)⁻¹) ^ 2 ≠ 0 := by
  intro h
  have h1 : ((cqZeta d)⁻¹) ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have h2 : ((cqZeta d) ^ 2)⁻¹ = 1 := by
    rw [← inv_pow]
    exact h1
  have hz2 : (cqZeta d) ^ 2 = 1 := inv_eq_one.mp h2
  exact cq_one_sub_zeta_sq_ne_zero d hd (by rw [hz2]; norm_num)

lemma cq_one_add_zeta_ne_zero (d : ℕ) (hd : 1 ≤ d) : 1 + cqZeta d ≠ 0 := by
  intro h
  have hz : cqZeta d = -1 := by linear_combination h
  have hz2 : (cqZeta d) ^ 2 = 1 := by rw [hz]; norm_num
  have hdvd : (2 * d + 3) ∣ 2 :=
    ((nbOmega_isPrimitiveRoot (q := 2 * d + 3) (by omega)).pow_eq_one_iff_dvd 2).mp hz2
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega) hdvd

lemma cq_one_add_zeta_inv_ne_zero (d : ℕ) (hd : 1 ≤ d) :
    1 + (cqZeta d)⁻¹ ≠ 0 := by
  intro h
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have hmul : cqZeta d + 1 = 0 := by
    have h' := congrArg (fun x => cqZeta d * x) h
    rw [mul_add, mul_one, mul_inv_cancel₀ hζ_ne, mul_zero] at h'
    exact h'
  exact cq_one_add_zeta_ne_zero d hd (by linear_combination hmul)

lemma cqA_eq_cqC (d : ℕ) (hd : 1 ≤ d) :
    cqA d = (cqZeta d) ^ 3 * cqC d := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have h1ζ : 1 - cqZeta d ≠ 0 := cq_one_sub_zeta_ne_zero d
  have h1ζ2 : 1 - (cqZeta d) ^ 2 ≠ 0 := cq_one_sub_zeta_sq_ne_zero d hd
  unfold cqA cqC
  have hinv1 : 1 - (cqZeta d)⁻¹ = -(1 - cqZeta d) / cqZeta d := by
    field_simp [hζ_ne]
    ring
  have hinv2 : 1 - ((cqZeta d)⁻¹) ^ 2 = -(1 - (cqZeta d) ^ 2) / (cqZeta d) ^ 2 := by
    field_simp [hζ_ne]
    ring
  rw [hinv1, hinv2]
  field_simp [hζ_ne, h1ζ, h1ζ2]

lemma cq_zpow_add_mul_q (d : ℕ) (n : ℤ) (k : ℕ) :
    (cqZeta d) ^ (n + (k : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) = (cqZeta d) ^ n := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have hζq : (cqZeta d) ^ (2 * d + 3) = 1 := cq_zeta_pow_eq_one d
  rw [zpow_add₀ hζ_ne]
  have hk : (cqZeta d) ^ ((k : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) = 1 := by
    rw [zpow_mul']
    have hq : (cqZeta d) ^ (((2 * d + 3 : ℕ) : ℤ)) = 1 := by rw [zpow_natCast, hζq]
    rw [hq, one_zpow]
  rw [hk, mul_one]

lemma cqCoef_d (d : ℕ) (hd : 1 ≤ d) :
    cqCoef d (d : ℤ) = 2 * cqA d + cqB d * (cqZeta d) ^ (-(d : ℤ)) := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have hζq : (cqZeta d) ^ (2 * d + 3) = 1 := cq_zeta_pow_eq_one d
  have hAC : cqA d = (cqZeta d) ^ 3 * cqC d := cqA_eq_cqC d hd
  have hCA : cqC d = (cqZeta d) ^ (-3 : ℤ) * cqA d := by
    have hpow : (cqZeta d) ^ (-3 : ℤ) * (cqZeta d) ^ 3 = 1 := by
      rw [show (cqZeta d) ^ 3 = (cqZeta d) ^ (3 : ℤ) by exact (zpow_natCast (cqZeta d) 3).symm,
        ← zpow_add₀ hζ_ne, show (-3 : ℤ) + 3 = 0 by norm_num, zpow_zero]
    calc cqC d = 1 * cqC d := (one_mul _).symm
      _ = ((cqZeta d) ^ (-3 : ℤ) * (cqZeta d) ^ 3) * cqC d := by rw [hpow]
      _ = (cqZeta d) ^ (-3 : ℤ) * ((cqZeta d) ^ 3 * cqC d) := by ring
      _ = (cqZeta d) ^ (-3 : ℤ) * cqA d := by rw [← hAC]
  have hC2 : cqC d * (cqZeta d) ^ (-2 * (d : ℤ)) = cqA d := by
    calc cqC d * (cqZeta d) ^ (-2 * (d : ℤ))
        = ((cqZeta d) ^ (-3 : ℤ) * cqA d) * (cqZeta d) ^ (-2 * (d : ℤ)) := by rw [hCA]
      _ = cqA d * ((cqZeta d) ^ (-3 : ℤ) * (cqZeta d) ^ (-2 * (d : ℤ))) := by ring
      _ = cqA d * (cqZeta d) ^ ((-3 : ℤ) + -2 * (d : ℤ)) := by rw [← zpow_add₀ hζ_ne]
      _ = cqA d * 1 := by
            congr 1
            have hexp : (-3 : ℤ) + -2 * (d : ℤ) = -((2 * d + 3 : ℕ) : ℤ) := by push_cast; ring
            rw [hexp, zpow_neg,
              show (cqZeta d) ^ ((2 * d + 3 : ℕ) : ℤ) = 1 by rw [zpow_natCast, hζq], inv_one]
      _ = cqA d := by ring
  unfold cqCoef
  rw [hC2]
  ring

lemma cqB_eq (d : ℕ) : cqB d = -cqZeta d / (1 - cqZeta d) ^ 2 := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have h1ζ : 1 - cqZeta d ≠ 0 := cq_one_sub_zeta_ne_zero d
  unfold cqB
  have hinv : 1 - (cqZeta d)⁻¹ = -(1 - cqZeta d) / cqZeta d := by
    field_simp [hζ_ne]
    ring
  rw [hinv]
  field_simp [hζ_ne, h1ζ, pow_ne_zero 2 h1ζ]

lemma cqC_mul_one_add (d : ℕ) (hd : 1 ≤ d) :
    cqC d * (1 + cqZeta d) = 1 / (1 - cqZeta d) ^ 2 := by
  have h1ζ : 1 - cqZeta d ≠ 0 := cq_one_sub_zeta_ne_zero d
  have h1pζ : 1 + cqZeta d ≠ 0 := cq_one_add_zeta_ne_zero d hd
  unfold cqC
  have hfac : 1 - (cqZeta d) ^ 2 = (1 - cqZeta d) * (1 + cqZeta d) := by ring
  rw [hfac]
  field_simp [h1ζ, h1pζ]

lemma cqCoef_d_ne_zero (d : ℕ) (hd : 1 ≤ d) : cqCoef d (d : ℤ) ≠ 0 := by
  have hζ : IsPrimitiveRoot (cqZeta d) (2 * d + 3) := nbOmega_isPrimitiveRoot (by omega)
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have h1ζ_ne_pow : 1 - (cqZeta d)⁻¹ ≠ 0 := cq_one_sub_zeta_inv_ne_zero d
  have h1pζinv : 1 + (cqZeta d)⁻¹ ≠ 0 := cq_one_add_zeta_inv_ne_zero d hd
  have hden_d : cqCoef d (d : ℤ) =
      (1 / (1 - (cqZeta d)⁻¹) ^ 2) *
        (2 / (1 + (cqZeta d)⁻¹) - (cqZeta d) ^ (-(d : ℤ) - 1)) := by
    rw [cqCoef_d d hd]
    have hA_form : cqA d = 1 / ((1 - (cqZeta d)⁻¹) ^ 2 * (1 + (cqZeta d)⁻¹)) := by
      unfold cqA
      have hfac : 1 - ((cqZeta d)⁻¹) ^ 2 = (1 - (cqZeta d)⁻¹) * (1 + (cqZeta d)⁻¹) := by ring
      have hden : (1 - (cqZeta d)⁻¹) * (1 - ((cqZeta d)⁻¹) ^ 2)
          = (1 - (cqZeta d)⁻¹) ^ 2 * (1 + (cqZeta d)⁻¹) := by
        rw [hfac]
        ring
      rw [hden]
    have hB_form : cqB d = -(1 / (cqZeta d * (1 - (cqZeta d)⁻¹) ^ 2)) := by
      unfold cqB
      have hfac : (1 - cqZeta d) * (1 - (cqZeta d)⁻¹) =
          -(cqZeta d * (1 - (cqZeta d)⁻¹) ^ 2) := by
        field_simp [hζ_ne]
        ring
      rw [hfac]
      have hD : cqZeta d * (1 - (cqZeta d)⁻¹) ^ 2 ≠ 0 :=
        mul_ne_zero hζ_ne (pow_ne_zero 2 h1ζ_ne_pow)
      field_simp [hD]
    rw [hA_form, hB_form]
    rw [show (-(d : ℤ) - 1 : ℤ) = -(d : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hζ_ne, zpow_neg_one]
    field_simp [hζ_ne, h1ζ_ne_pow, h1pζinv, pow_ne_zero 2 h1ζ_ne_pow]
    ring
  have hnorm_pos : 0 < ‖1 + (cqZeta d)⁻¹‖ := norm_pos_iff.mpr h1pζinv
  have h1pζinv_lt : ‖1 + (cqZeta d)⁻¹‖ < 2 := by
    have hζconj : (cqZeta d)⁻¹ = starRingEnd ℂ (cqZeta d) :=
      Complex.inv_eq_conj (cq_norm_zeta d)
    have hw_re : ((cqZeta d)⁻¹).re = (cqZeta d).re := by
      rw [hζconj, Complex.conj_re]
    have hsq : ‖1 + (cqZeta d)⁻¹‖ ^ 2 = 2 + 2 * (cqZeta d).re := by
      have h1 : ‖1 + (cqZeta d)⁻¹‖ ^ 2 = Complex.normSq (1 + (cqZeta d)⁻¹) :=
        (Complex.normSq_eq_norm_sq _).symm
      rw [h1, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      rw [hw_re]
      have hw_normSq : Complex.normSq ((cqZeta d)⁻¹) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_inv, cq_norm_zeta d, inv_one, one_pow]
      have hnormSq_apply : Complex.normSq ((cqZeta d)⁻¹)
          = ((cqZeta d)⁻¹).re * ((cqZeta d)⁻¹).re
            + ((cqZeta d)⁻¹).im * ((cqZeta d)⁻¹).im := Complex.normSq_apply _
      rw [hw_re] at hnormSq_apply
      nlinarith
    have hζ_re_le : (cqZeta d).re ≤ 1 := by
      have h := Complex.re_le_norm (cqZeta d)
      rwa [cq_norm_zeta d] at h
    have hζ_re_ne : (cqZeta d).re ≠ 1 := by
      intro hre
      have hnormSq : Complex.normSq (cqZeta d) = 1 := by
        rw [Complex.normSq_eq_norm_sq, cq_norm_zeta d, one_pow]
      have happly : Complex.normSq (cqZeta d)
          = (cqZeta d).re * (cqZeta d).re + (cqZeta d).im * (cqZeta d).im := Complex.normSq_apply _
      have him : (cqZeta d).im = 0 := by nlinarith [sq_nonneg (cqZeta d).im]
      apply hζ.ne_one (by omega : 1 < 2 * d + 3)
      exact Complex.ext (by simpa using hre) (by simpa using him)
    have hζ_re_lt : (cqZeta d).re < 1 := lt_of_le_of_ne hζ_re_le hζ_re_ne
    have hsq_lt : ‖1 + (cqZeta d)⁻¹‖ ^ 2 < 4 := by rw [hsq]; linarith
    nlinarith [norm_nonneg (1 + (cqZeta d)⁻¹), sq_nonneg (‖1 + (cqZeta d)⁻¹‖ - 2)]
  have hnorm_div : 1 < ‖(2 : ℂ) / (1 + (cqZeta d)⁻¹)‖ := by
    rw [Complex.norm_div]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm, lt_div_iff₀ hnorm_pos]
    linarith
  have hbracket_ne : 2 / (1 + (cqZeta d)⁻¹) - (cqZeta d) ^ (-(d : ℤ) - 1) ≠ 0 := by
    have hdiff_gt : 0 < ‖2 / (1 + (cqZeta d)⁻¹) - (cqZeta d) ^ (-(d : ℤ) - 1)‖ := by
      have h := norm_sub_norm_le (2 / (1 + (cqZeta d)⁻¹)) ((cqZeta d) ^ (-(d : ℤ) - 1))
      rw [Complex.norm_zpow, cq_norm_zeta d, one_zpow] at h
      linarith
    exact norm_pos_iff.mp hdiff_gt
  rw [hden_d]
  exact mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 2 h1ζ_ne_pow)) hbracket_ne

lemma cqCoef_q1 (d : ℕ) (hd : 1 ≤ d) :
    cqCoef d ((2 * d + 2 : ℕ) : ℤ) = 0 := by
  have hz1 : (cqZeta d) ^ (-((2 * d + 2 : ℕ) : ℤ)) = cqZeta d := by
    have hexp : -((2 * d + 2 : ℕ) : ℤ) + (1 : ℤ) * ((2 * d + 3 : ℕ) : ℤ) = 1 := by
      push_cast; ring
    calc (cqZeta d) ^ (-((2 * d + 2 : ℕ) : ℤ))
        = (cqZeta d) ^ (-((2 * d + 2 : ℕ) : ℤ) + (1 : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) :=
            (cq_zpow_add_mul_q d _ 1).symm
      _ = (cqZeta d) ^ (1 : ℤ) := by rw [hexp]
      _ = cqZeta d := zpow_one _
  have hz2 : (cqZeta d) ^ (-2 * ((2 * d + 2 : ℕ) : ℤ)) = (cqZeta d) ^ 2 := by
    have hexp : -2 * ((2 * d + 2 : ℕ) : ℤ) + (2 : ℤ) * ((2 * d + 3 : ℕ) : ℤ) = 2 := by
      push_cast; ring
    calc (cqZeta d) ^ (-2 * ((2 * d + 2 : ℕ) : ℤ))
        = (cqZeta d) ^ (-2 * ((2 * d + 2 : ℕ) : ℤ) + (2 : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) :=
            (cq_zpow_add_mul_q d _ 2).symm
      _ = (cqZeta d) ^ (2 : ℤ) := by rw [hexp]
      _ = (cqZeta d) ^ 2 := zpow_natCast _ 2
  unfold cqCoef
  rw [hz1, hz2, cqA_eq_cqC d hd]
  have hgrp : (cqZeta d) ^ 3 * cqC d + cqB d * cqZeta d + cqC d * (cqZeta d) ^ 2
      = (cqC d * (1 + cqZeta d)) * (cqZeta d) ^ 2 + cqB d * cqZeta d := by ring
  rw [hgrp, cqC_mul_one_add d hd, cqB_eq d]
  ring

lemma cqCoef_q2 (d : ℕ) (hd : 1 ≤ d) :
    cqCoef d ((2 * d + 1 : ℕ) : ℤ) = 0 := by
  have hz1 : (cqZeta d) ^ (-((2 * d + 1 : ℕ) : ℤ)) = (cqZeta d) ^ 2 := by
    have hexp : -((2 * d + 1 : ℕ) : ℤ) + (1 : ℤ) * ((2 * d + 3 : ℕ) : ℤ) = 2 := by
      push_cast; ring
    calc (cqZeta d) ^ (-((2 * d + 1 : ℕ) : ℤ))
        = (cqZeta d) ^ (-((2 * d + 1 : ℕ) : ℤ) + (1 : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) :=
            (cq_zpow_add_mul_q d _ 1).symm
      _ = (cqZeta d) ^ (2 : ℤ) := by rw [hexp]
      _ = (cqZeta d) ^ 2 := zpow_natCast _ 2
  have hz2 : (cqZeta d) ^ (-2 * ((2 * d + 1 : ℕ) : ℤ)) = (cqZeta d) ^ 4 := by
    have hexp : -2 * ((2 * d + 1 : ℕ) : ℤ) + (2 : ℤ) * ((2 * d + 3 : ℕ) : ℤ) = 4 := by
      push_cast; ring
    calc (cqZeta d) ^ (-2 * ((2 * d + 1 : ℕ) : ℤ))
        = (cqZeta d) ^ (-2 * ((2 * d + 1 : ℕ) : ℤ) + (2 : ℤ) * ((2 * d + 3 : ℕ) : ℤ)) :=
            (cq_zpow_add_mul_q d _ 2).symm
      _ = (cqZeta d) ^ (4 : ℤ) := by rw [hexp]
      _ = (cqZeta d) ^ 4 := zpow_natCast _ 4
  unfold cqCoef
  rw [hz1, hz2, cqA_eq_cqC d hd]
  have hgrp : (cqZeta d) ^ 3 * cqC d + cqB d * (cqZeta d) ^ 2 + cqC d * (cqZeta d) ^ 4
      = (cqC d * (1 + cqZeta d)) * (cqZeta d) ^ 3 + cqB d * (cqZeta d) ^ 2 := by ring
  rw [hgrp, cqC_mul_one_add d hd, cqB_eq d]
  ring

lemma cq_hquad (d : ℕ) (hd : 1 ≤ d) (w : ℂ) :
    cqA d * (1 - (cqZeta d)⁻¹ * w) * (1 - ((cqZeta d)⁻¹) ^ 2 * w)
    + cqB d * (1 - w) * (1 - ((cqZeta d)⁻¹) ^ 2 * w)
    + cqC d * (1 - w) * (1 - (cqZeta d)⁻¹ * w) = 1 := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have h1ζ : 1 - cqZeta d ≠ 0 := cq_one_sub_zeta_ne_zero d
  have h1ζ2 : 1 - (cqZeta d) ^ 2 ≠ 0 := cq_one_sub_zeta_sq_ne_zero d hd
  have h1ζinv : 1 - (cqZeta d)⁻¹ ≠ 0 := cq_one_sub_zeta_inv_ne_zero d
  have h1ζinv2 : 1 - ((cqZeta d)⁻¹) ^ 2 ≠ 0 := cq_one_sub_zeta_inv_sq_ne_zero d hd
  have hζm1 : cqZeta d - 1 ≠ 0 := sub_ne_zero.mpr (cq_zeta_ne_one d)
  have hζ2m1 : (cqZeta d) ^ 2 - 1 ≠ 0 := by
    intro h
    exact cq_one_sub_zeta_sq_ne_zero d hd (by linear_combination -h)
  unfold cqA cqB cqC
  field_simp [hζ_ne, h1ζ, h1ζ2, h1ζinv, h1ζinv2, hζm1, hζ2m1]
  ring

noncomputable def cqQ (d : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2 * d + 1), cqCoef d (j : ℤ) * z ^ (j : ℤ)

lemma cqQ_identity (d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    (1 - z) * (1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z) * cqQ d z
      = 1 - z ^ (2 * d + 3) := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have hζq : (cqZeta d) ^ (2 * d + 3) = 1 := cq_zeta_pow_eq_one d
  let Sfull : ℂ := ∑ j ∈ Finset.range (2 * d + 3), cqCoef d (j : ℤ) * z ^ (j : ℤ)
  have hαpow : ∀ j : ℤ, ((cqZeta d)⁻¹) ^ j = (cqZeta d) ^ (-j) :=
    fun j => inv_zpow' (cqZeta d) j
  have hβpow : ∀ j : ℤ, (((cqZeta d)⁻¹) ^ 2) ^ j = (cqZeta d) ^ (-2 * j) := by
    intro j
    rw [show ((cqZeta d)⁻¹) ^ (2 : ℕ) = ((cqZeta d)⁻¹) ^ (2 : ℤ) by
      exact (zpow_natCast ((cqZeta d)⁻¹) 2).symm]
    rw [← zpow_mul' (a := (cqZeta d)⁻¹) (m := j) (n := (2 : ℤ)), inv_zpow' (cqZeta d) (j * 2)]
    congr 1
    ring
  have hS : Sfull = cqA d * (∑ j ∈ Finset.range (2 * d + 3), z ^ (j : ℤ))
      + cqB d * (∑ j ∈ Finset.range (2 * d + 3), ((cqZeta d)⁻¹ * z) ^ (j : ℤ))
      + cqC d * (∑ j ∈ Finset.range (2 * d + 3), (((cqZeta d)⁻¹) ^ 2 * z) ^ (j : ℤ)) := by
    dsimp only [Sfull]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold cqCoef
    rw [Commute.mul_zpow (mul_comm ((cqZeta d)⁻¹) z) (j : ℤ),
      Commute.mul_zpow (mul_comm (((cqZeta d)⁻¹) ^ 2) z) (j : ℤ),
      ← hαpow (j : ℤ), ← hβpow (j : ℤ)]
    ring
  have hgeom_z : (1 - z) * (∑ j ∈ Finset.range (2 * d + 3), z ^ (j : ℤ))
      = 1 - z ^ (2 * d + 3) := by
    simp_rw [zpow_natCast]
    exact mul_neg_geom_sum z (2 * d + 3)
  have hζinv_q : ((cqZeta d)⁻¹) ^ (2 * d + 3) = 1 := by
    rw [← zpow_natCast, inv_zpow', zpow_neg,
      show (cqZeta d) ^ ((2 * d + 3 : ℕ) : ℤ) = 1 by rw [zpow_natCast, hζq], inv_one]
  have hβ_q : (((cqZeta d)⁻¹) ^ 2) ^ (2 * d + 3) = 1 := by
    rw [← pow_mul, mul_comm 2 (2 * d + 3), pow_mul, hζinv_q, one_pow]
  have hgeom_α : (1 - (cqZeta d)⁻¹ * z)
      * (∑ j ∈ Finset.range (2 * d + 3), ((cqZeta d)⁻¹ * z) ^ (j : ℤ))
      = 1 - z ^ (2 * d + 3) := by
    simp_rw [zpow_natCast]
    rw [mul_neg_geom_sum ((cqZeta d)⁻¹ * z) (2 * d + 3), mul_pow, hζinv_q, one_mul]
  have hgeom_β : (1 - ((cqZeta d)⁻¹) ^ 2 * z)
      * (∑ j ∈ Finset.range (2 * d + 3), (((cqZeta d)⁻¹) ^ 2 * z) ^ (j : ℤ))
      = 1 - z ^ (2 * d + 3) := by
    simp_rw [zpow_natCast]
    rw [mul_neg_geom_sum (((cqZeta d)⁻¹) ^ 2 * z) (2 * d + 3), mul_pow, hβ_q, one_mul]
  have hQfull : (1 - z) * (1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z) * Sfull
      = 1 - z ^ (2 * d + 3) := by
    rw [hS]
    calc (1 - z) * (1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z)
          * (cqA d * (∑ j ∈ Finset.range (2 * d + 3), z ^ (j : ℤ))
            + cqB d * (∑ j ∈ Finset.range (2 * d + 3), ((cqZeta d)⁻¹ * z) ^ (j : ℤ))
            + cqC d * (∑ j ∈ Finset.range (2 * d + 3), (((cqZeta d)⁻¹) ^ 2 * z) ^ (j : ℤ)))
        = cqA d * ((1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z)
              * ((1 - z) * ∑ j ∈ Finset.range (2 * d + 3), z ^ (j : ℤ)))
          + cqB d * ((1 - z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z)
              * ((1 - (cqZeta d)⁻¹ * z) * ∑ j ∈ Finset.range (2 * d + 3), ((cqZeta d)⁻¹ * z) ^ (j : ℤ)))
          + cqC d * ((1 - z) * (1 - (cqZeta d)⁻¹ * z)
              * ((1 - ((cqZeta d)⁻¹) ^ 2 * z) * ∑ j ∈ Finset.range (2 * d + 3), (((cqZeta d)⁻¹) ^ 2 * z) ^ (j : ℤ))) := by ring
      _ = cqA d * ((1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z) * (1 - z ^ (2 * d + 3)))
          + cqB d * ((1 - z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z) * (1 - z ^ (2 * d + 3)))
          + cqC d * ((1 - z) * (1 - (cqZeta d)⁻¹ * z) * (1 - z ^ (2 * d + 3))) := by
            rw [hgeom_z, hgeom_α, hgeom_β]
      _ = (1 - z ^ (2 * d + 3)) * (cqA d * (1 - (cqZeta d)⁻¹ * z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z)
            + cqB d * (1 - z) * (1 - ((cqZeta d)⁻¹) ^ 2 * z)
            + cqC d * (1 - z) * (1 - (cqZeta d)⁻¹ * z)) := by ring
      _ = 1 - z ^ (2 * d + 3) := by rw [cq_hquad d hd z, mul_one]
  have hS_split : Sfull = cqQ d z
      + cqCoef d ((2 * d + 2 : ℕ) : ℤ) * z ^ ((2 * d + 2 : ℕ) : ℤ)
      + cqCoef d ((2 * d + 1 : ℕ) : ℤ) * z ^ ((2 * d + 1 : ℕ) : ℤ) := by
    dsimp only [Sfull]
    rw [show 2 * d + 3 = (2 * d + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have h1 : (2 * d + 1 + 1 : ℕ) = 2 * d + 2 := by omega
    rw [h1]
    dsimp only [cqQ]
    ring
  have hS_Q : Sfull = cqQ d z := by
    rw [hS_split, cqCoef_q1 d hd, cqCoef_q2 d hd]
    ring
  rw [hS_Q] at hQfull
  exact hQfull

lemma cqQ_zero_of_good (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm3 : 3 ≤ m)
    (hmlt : m < 2 * d + 3) : cqQ d (cqZeta d ^ m) = 0 := by
  have hζ : IsPrimitiveRoot (cqZeta d) (2 * d + 3) := nbOmega_isPrimitiveRoot (by omega)
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have h := cqQ_identity d hd (cqZeta d ^ m)
  have hzq : (cqZeta d ^ m) ^ (2 * d + 3) = 1 := by
    rw [← pow_mul, mul_comm m (2 * d + 3), pow_mul, hζ.pow_eq_one, one_pow]
  have hR : 1 - (cqZeta d ^ m) ^ (2 * d + 3) = 0 := by rw [hzq, sub_self]
  rw [hR] at h
  have h1 : 1 - cqZeta d ^ m ≠ 0 := by
    intro hh
    have hpow : cqZeta d ^ m = 1 := (sub_eq_zero.mp hh).symm
    have hdvd : (2 * d + 3) ∣ m := (hζ.pow_eq_one_iff_dvd m).mp hpow
    exact Nat.not_dvd_of_pos_of_lt (by omega) hmlt hdvd
  have h2 : 1 - (cqZeta d)⁻¹ * cqZeta d ^ m ≠ 0 := by
    intro hh
    have heq : (cqZeta d)⁻¹ * cqZeta d ^ m = 1 := (sub_eq_zero.mp hh).symm
    have hmul : cqZeta d ^ m = cqZeta d := by
      have h' := congrArg (fun x => cqZeta d * x) heq
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul] at h'
      exact h'
    have hm1 : cqZeta d ^ (m - 1) = 1 := by
      have hsplit : m = (m - 1) + 1 := by omega
      rw [hsplit, pow_succ] at hmul
      exact mul_right_cancel₀ hζ_ne (by rw [hmul, one_mul])
    have hdvd : (2 * d + 3) ∣ m - 1 := (hζ.pow_eq_one_iff_dvd (m - 1)).mp hm1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have h3 : 1 - ((cqZeta d)⁻¹) ^ 2 * cqZeta d ^ m ≠ 0 := by
    intro hh
    have heq : ((cqZeta d)⁻¹) ^ 2 * cqZeta d ^ m = 1 := (sub_eq_zero.mp hh).symm
    have hmul : cqZeta d ^ m = cqZeta d ^ 2 := by
      have h' := congrArg (fun x => cqZeta d ^ 2 * x) heq
      rw [mul_one] at h'
      have hsimp : cqZeta d ^ 2 * (((cqZeta d)⁻¹) ^ 2 * cqZeta d ^ m) = cqZeta d ^ m := by
        have hcancel : cqZeta d ^ 2 * ((cqZeta d)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow]
        rw [← mul_assoc, hcancel, one_mul]
      rw [hsimp] at h'
      exact h'
    have hm2 : cqZeta d ^ (m - 2) = 1 := by
      have hsplit : m = (m - 2) + 2 := by omega
      rw [hsplit, pow_add] at hmul
      exact mul_right_cancel₀ (pow_ne_zero 2 hζ_ne) (by rw [hmul, one_mul])
    have hdvd : (2 * d + 3) ∣ m - 2 := (hζ.pow_eq_one_iff_dvd (m - 2)).mp hm2
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  rcases mul_eq_zero.mp h with h12 | hQ
  · rcases mul_eq_zero.mp h12 with h123 | h3z
    · rcases mul_eq_zero.mp h123 with h1z | h2z
      · exact absurd h1z h1
      · exact absurd h2z h2
    · exact absurd h3z h3
  · exact hQ

lemma div_mul_eq_mul_div {α : Type*} [Field α] (a b c : α) : (a / b) * c = (a * c) / b := by
  calc (a / b) * c = (a * b⁻¹) * c := by rw [div_eq_mul_inv]
    _ = a * (b⁻¹ * c) := by rw [mul_assoc]
    _ = a * (c * b⁻¹) := by rw [mul_comm b⁻¹ c]
    _ = a * c * b⁻¹ := by rw [← mul_assoc]
    _ = (a * c) / b := by rw [div_eq_mul_inv]

lemma sum_div_factor {α : Type*} [Field α] (d : ℕ) (f : ℤ → α) (z a : α) :
    ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (f (k + (d : ℤ)) / a) * z ^ k
      = (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f (k + (d : ℤ)) * z ^ k) / a := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  exact div_mul_eq_mul_div _ _ _

lemma sum_Icc_shift_zpow (d : ℕ) (f : ℤ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f (k + (d : ℤ)) * z ^ k
      = z ^ (-(d : ℤ)) * ∑ j ∈ Finset.range (2 * d + 1), f (j : ℤ) * z ^ (j : ℤ) := by
  calc ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f (k + (d : ℤ)) * z ^ k
      = ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          f (k + (d : ℤ)) * (z ^ (k + (d : ℤ)) * z ^ (-(d : ℤ))) := by
            apply Finset.sum_congr rfl
            intro k _
            congr 1
            rw [← zpow_add₀ hz (k + (d : ℤ)) (-(d : ℤ)),
              show (k + (d : ℤ)) + -(d : ℤ) = k by omega]
    _ = z ^ (-(d : ℤ)) * ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          f (k + (d : ℤ)) * z ^ (k + (d : ℤ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            calc f (k + (d : ℤ)) * (z ^ (k + (d : ℤ)) * z ^ (-(d : ℤ)))
                = f (k + (d : ℤ)) * z ^ (k + (d : ℤ)) * z ^ (-(d : ℤ)) := by rw [← mul_assoc]
              _ = z ^ (-(d : ℤ)) * (f (k + (d : ℤ)) * z ^ (k + (d : ℤ))) := by
                    rw [mul_comm (f (k + (d : ℤ)) * z ^ (k + (d : ℤ))) (z ^ (-(d : ℤ)))]
    _ = z ^ (-(d : ℤ)) * ∑ j ∈ Finset.range (2 * d + 1), f (j : ℤ) * z ^ (j : ℤ) := by
            congr 1
            rw [sum_Icc_int_eq_sum_range (k := d)
              (f := fun k : ℤ => f (k + (d : ℤ)) * z ^ (k + (d : ℤ)))]
            apply Finset.sum_congr rfl
            intro j _
            have hsub : ((j : ℤ) - (d : ℤ)) + (d : ℤ) = (j : ℤ) := by omega
            rw [hsub]

lemma laurentEval_thirdCounterexample_zero (d : ℕ) (hd : 1 ≤ d) {m : ℕ}
    (hm3 : 3 ≤ m) (hmlt : m < 2 * d + 3) :
    laurentEval d (thirdLargestCounterexampleCoeff d) (cqZeta d ^ m) = 0 := by
  have hζ_ne : cqZeta d ≠ 0 := cq_zeta_ne_zero d
  have hQsum : (∑ j ∈ Finset.range (2 * d + 1),
      cqCoef d (j : ℤ) * (cqZeta d ^ m) ^ (j : ℤ)) = 0 := by
    have h := cqQ_zero_of_good d hd hm3 hmlt
    unfold cqQ at h
    exact h
  unfold laurentEval thirdLargestCounterexampleCoeff
  rw [sum_div_factor d (cqCoef d) (cqZeta d ^ m) (cqCoef d d),
    sum_Icc_shift_zpow d (cqCoef d) (pow_ne_zero _ hζ_ne), hQsum, mul_zero, zero_div]

/-- **Sharp counterexample at `q = 2d + 3`:** for every `d ≥ 1`, the normalized explicit
Laurent polynomial `thirdLargestCounterexampleCoeff d` has `c₀ = 1` and vanishes at
`ζ^3, ζ^4, ..., ζ^{q-1}`, so at most two points of `{1, ..., q-1}` are nonzero. -/
theorem counterexample_third_largest_zero_at_2d_plus_3 {d : ℕ} (hd : 1 ≤ d) :
    let q := 2 * d + 3
    thirdLargestCounterexampleCoeff d 0 = 1 ∧
    ∀ m : Fin q, 3 ≤ m.val →
      laurentEval d (thirdLargestCounterexampleCoeff d) (nbOmega q ^ m.val) = 0 := by
  dsimp only
  constructor
  · unfold thirdLargestCounterexampleCoeff
    simp only [zero_add]
    exact div_self (cqCoef_d_ne_zero d hd)
  · intro m hm3
    exact laurentEval_thirdCounterexample_zero d hd hm3 m.isLt

lemma laurentEval_one_eq (c : ℤ → ℂ) (z : ℂ) :
    laurentEval 1 c z = c (-1) * z⁻¹ + c 0 + c 1 * z := by
  unfold laurentEval
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  rw [zpow_neg_one, zpow_zero, zpow_one]
  ring

noncomputable def d1q6Coeff : ℤ → ℂ := fun k =>
  if k = -1 then (2 / 3 : ℂ) * nbOmega 6
  else if k = 0 then 1
  else if k = 1 then (2 / 3 : ℂ) * (nbOmega 6)⁻¹
  else 0

/-- **Sharp `d = 1, q = 6` counterexample:** `c₀ = 1` and for all `3 ≤ m < 6`,
`‖L(ω₆^m)‖ = 1/3 < 1`, showing `q ≥ 4d + 4` is tight for the `≥ 1` bound. -/
theorem counterexample_d1_q6_norm_le_one_third :
    d1q6Coeff 0 = 1 ∧
    ∀ m : Fin 6, 3 ≤ m.val → ‖laurentEval 1 d1q6Coeff (nbOmega 6 ^ m.val)‖ ≤ 1 / 3 := by
  constructor
  · simp [d1q6Coeff]
  · intro m hm3
    have hζne : nbOmega 6 ≠ 0 := nbOmega_ne_zero (q := 6) (by norm_num)
    have hζ3 : (nbOmega 6) ^ 3 = -1 := by
      unfold nbOmega
      have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ) =
          (Real.pi : ℂ) * Complex.I / 3 := by
        push_cast
        ring
      rw [hexp, ← Complex.exp_nat_mul]
      have h3 : ((3 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I / 3) = (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h3, Complex.exp_pi_mul_I]
    have hζneneg1 : nbOmega 6 ≠ -1 := by
      intro h
      have h2 : (nbOmega 6) ^ 2 = 1 := by rw [h]; norm_num
      have hdvd : 6 ∣ 2 := ((nbOmega_isPrimitiveRoot (q := 6) (by norm_num)).pow_eq_one_iff_dvd 2).mp h2
      norm_num at hdvd
    have hquad : (nbOmega 6) ^ 2 - nbOmega 6 + 1 = 0 := by
      have hprod : (nbOmega 6 + 1) * ((nbOmega 6) ^ 2 - nbOmega 6 + 1) = 0 := by
        calc (nbOmega 6 + 1) * ((nbOmega 6) ^ 2 - nbOmega 6 + 1) = (nbOmega 6) ^ 3 + 1 := by ring
          _ = 0 := by rw [hζ3]; ring
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact absurd (by linear_combination h1) hζneneg1
      · exact h2
    have hζ2 : (nbOmega 6) ^ 2 = nbOmega 6 - 1 := by linear_combination hquad
    have hζ4 : (nbOmega 6) ^ 4 = -nbOmega 6 := by
      calc (nbOmega 6) ^ 4 = (nbOmega 6) ^ 3 * nbOmega 6 := by ring
        _ = -nbOmega 6 := by rw [hζ3]; ring
    have hζ5 : (nbOmega 6) ^ 5 = 1 - nbOmega 6 := by
      calc (nbOmega 6) ^ 5 = (nbOmega 6) ^ 4 * nbOmega 6 := by ring
        _ = -nbOmega 6 * nbOmega 6 := by rw [hζ4]
        _ = -((nbOmega 6) ^ 2) := by ring
        _ = -(nbOmega 6 - 1) := by rw [hζ2]
        _ = 1 - nbOmega 6 := by ring
    have hζinv : (nbOmega 6)⁻¹ = 1 - nbOmega 6 := by
      apply mul_left_cancel₀ hζne
      rw [mul_inv_cancel₀ hζne]
      linear_combination hquad
    have hζ3inv : (nbOmega 6 ^ 3)⁻¹ = -1 := by rw [hζ3]; norm_num
    have hζ4inv : (nbOmega 6 ^ 4)⁻¹ = nbOmega 6 ^ 2 := by
      rw [hζ4, inv_neg, hζinv, hζ2]; ring
    have hζ5inv : (nbOmega 6 ^ 5)⁻¹ = nbOmega 6 := by
      apply mul_left_cancel₀ (pow_ne_zero 5 hζne)
      rw [mul_inv_cancel₀ (pow_ne_zero 5 hζne)]
      have h6 : (nbOmega 6) ^ 6 = 1 := (nbOmega_isPrimitiveRoot (q := 6) (by norm_num)).pow_eq_one
      have h65 : (nbOmega 6) ^ 6 = (nbOmega 6) ^ 5 * nbOmega 6 := by ring
      rw [← h6]
      exact h65
    have hc1 : d1q6Coeff (-1) = (2 / 3 : ℂ) * nbOmega 6 := by simp [d1q6Coeff]
    have hc0 : d1q6Coeff 0 = 1 := by simp [d1q6Coeff]
    have hc1' : d1q6Coeff 1 = (2 / 3 : ℂ) * (nbOmega 6)⁻¹ := by simp [d1q6Coeff]
    have hmval : m.val = 3 ∨ m.val = 4 ∨ m.val = 5 := by omega
    rcases hmval with h3 | h4 | h5
    · have hm : m = ⟨3, by norm_num⟩ := Fin.ext h3
      subst hm
      have hval : laurentEval 1 d1q6Coeff (nbOmega 6 ^ 3) = 1 / 3 := by
        rw [laurentEval_one_eq, hc1, hc0, hc1', hζ3inv, hζ3, hζinv]
        field_simp
        ring
      rw [hval, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · have hm : m = ⟨4, by norm_num⟩ := Fin.ext h4
      subst hm
      have hval : laurentEval 1 d1q6Coeff (nbOmega 6 ^ 4) = -1 / 3 := by
        rw [laurentEval_one_eq, hc1, hc0, hc1', hζ4inv, hζ4, hζ2, hζinv]
        field_simp
        linear_combination (4 : ℂ) * hquad
      rw [hval, show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · have hm : m = ⟨5, by norm_num⟩ := Fin.ext h5
      subst hm
      have hval : laurentEval 1 d1q6Coeff (nbOmega 6 ^ 5) = 1 / 3 := by
        rw [laurentEval_one_eq, hc1, hc0, hc1', hζ5inv, hζ5, hζinv]
        field_simp
        linear_combination (4 : ℂ) * hquad
      rw [hval, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num

#print axioms exists_good_point_avoiding
#print axioms exists_nonzero_norm_ge_one
#print axioms exists_t_nonzero_norm_ge_one
#print axioms exists_three_nonzero_norm_ge_one
#print axioms exists_three_nonzero_norm_ge_one_odd
#print axioms counterexample_punctured_vanishes_at_2d_plus_1
#print axioms counterexample_third_largest_zero_at_2d_plus_3
#print axioms counterexample_d1_q6_norm_le_one_third
