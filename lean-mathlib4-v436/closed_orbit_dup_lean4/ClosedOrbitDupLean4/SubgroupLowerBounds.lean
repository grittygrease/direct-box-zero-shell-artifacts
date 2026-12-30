module
public import ClosedOrbitDupLean4.ModQShellInjection

@[expose] public section

open scoped BigOperators Matrix
open Complex

namespace ClosedOrbitDupLean4

/-! ## Part D.1 — Exact parity minimisers of the `Y_v` family -/

/-- Canonical parity minimiser `nPos v` satisfying `nPos v + R₀/2 = v/2`. -/
def nPos {s : ℕ} (v : Fin s → ℤ) : Fin s → ℤ :=
  fun i => if v i = 1 then 0 else if v i = -1 then -1 else 0

/-- Canonical parity minimiser `nNeg v` satisfying `nNeg v + R₀/2 = -v/2`. -/
def nNeg {s : ℕ} (v : Fin s → ℤ) : Fin s → ℤ :=
  fun i => if v i = 1 then -1 else if v i = -1 then 0 else 0

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  have h := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

lemma nPos_add_half {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    (fun i => (nPos v i : ℝ) + parityHalfVec (absFin2 v) i) =
      fun i => (v i : ℝ) / 2 := by
  funext i
  rw [parityHalfVec_absFin2 hv i]
  rcases hv i with h | h | h
  · simp [nPos, h]; norm_num
  · simp [nPos, h]
  · simp [nPos, h]

lemma nNeg_add_half {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    (fun i => (nNeg v i : ℝ) + parityHalfVec (absFin2 v) i) =
      fun i => -((v i : ℝ) / 2) := by
  funext i
  rw [parityHalfVec_absFin2 hv i]
  rcases hv i with h | h | h
  · simp [nNeg, h]; norm_num
  · simp [nNeg, h]
  · simp [nNeg, h]; norm_num

lemma nPos_sub_nNeg {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    nPos v - nNeg v = v := by
  funext i
  rcases hv i with h | h | h <;> simp [nPos, nNeg, h]

lemma nPos_ne_nNeg {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hvne : v ≠ 0) :
    nPos v ≠ nNeg v := by
  intro h
  apply hvne
  have hsub := nPos_sub_nNeg hv
  rw [h, sub_self] at hsub
  exact hsub.symm

/-- Exact characterization of the parity-coset minimisers of `Y_v`: the minimisers are
precisely the vectors whose parity-coset representative is `± v / 2`. -/
theorem Yv_parityMin_iff {s : ℕ} (hs : 1 ≤ s) {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (n : Fin s → ℤ) :
    IsParityMin (Yv s v) (absFin2 v) n ↔
      (∀ i, (n i : ℝ) + parityHalfVec (absFin2 v) i = (v i : ℝ) / 2) ∨
      (∀ i, (n i : ℝ) + parityHalfVec (absFin2 v) i = -((v i : ℝ) / 2)) := by
  classical
  let R0 := absFin2 v
  let y : Fin s → ℝ := fun i => (n i : ℝ) + parityHalfVec R0 i
  have hy1 : ∀ i, v i ≠ 0 → ∃ k : ℤ, y i = (k : ℝ) + 1 / 2 := by
    intro i hi
    refine ⟨n i, ?_⟩
    simp only [y, R0]
    rw [parityHalfVec_absFin2 hv i]
    simp [hi]
  have hcos := Yv_qf_coset_ge_and_eq hs hv y hy1
  constructor
  · intro hmin
    have hle : qf (Yv s v) y ≤
        qf (Yv s v) (fun i => (nPos v i : ℝ) + parityHalfVec R0 i) := hmin (nPos v)
    have hvec : (fun i => (nPos v i : ℝ) + parityHalfVec R0 i) =
        fun i => (1 : ℝ) * (v i : ℝ) / 2 := by
      funext i
      have := congrFun (nPos_add_half hv) i
      simpa [R0] using this
    have hQ : qf (Yv s v) (fun i => (nPos v i : ℝ) + parityHalfVec R0 i) =
        (1 + yvC s) * (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 4)
          - yvC s *
            ((((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 2) ^ 2) := by
      rw [hvec]
      simpa using Yv_qf_half hv (1 : ℝ) (by norm_num)
    have hEq : qf (Yv s v) y =
        (1 + yvC s) * (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 4)
          - yvC s *
            ((((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 2) ^ 2) := by
      linarith [hcos.1, hle, hQ]
    rcases hcos.2.mp hEq with hy | hy
    · left
      intro i
      have hi := congrFun hy i
      simpa [y] using hi
    · right
      intro i
      have hi := congrFun hy i
      simpa [y] using hi
  · intro hy
    have hEq : qf (Yv s v) y =
        (1 + yvC s) * (((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 4)
          - yvC s *
            ((((Finset.univ.filter (fun i : Fin s => v i ≠ 0)).card : ℝ) / 2) ^ 2) := by
      apply hcos.2.mpr
      rcases hy with hy | hy
      · left
        funext i
        have hi := hy i
        simpa [y] using hi
      · right
        funext i
        have hi := hy i
        simpa [y] using hi
    intro m
    change qf (Yv s v) y ≤ qf (Yv s v) (fun i => (m i : ℝ) + parityHalfVec R0 i)
    have hm1 : ∀ i, v i ≠ 0 → ∃ k : ℤ,
        (fun i => (m i : ℝ) + parityHalfVec R0 i) i = (k : ℝ) + 1 / 2 := by
      intro i hi
      refine ⟨m i, ?_⟩
      simp only [R0]
      rw [parityHalfVec_absFin2 hv i]
      simp [hi]
    have hcosm := (Yv_qf_coset_ge_and_eq hs hv
      (fun i => (m i : ℝ) + parityHalfVec R0 i) hm1).1
    linarith [hEq, hcosm]

/-- The two exact integer witnesses `nPos v` and `nNeg v` are distinct parity minimisers
whose difference is `v`. -/
theorem Yv_parityMin_witnesses {s : ℕ} (hs : 1 ≤ s) {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hvne : v ≠ 0) :
    IsParityMin (Yv s v) (absFin2 v) (nPos v) ∧
    IsParityMin (Yv s v) (absFin2 v) (nNeg v) ∧
    nPos v ≠ nNeg v ∧ nPos v - nNeg v = v := by
  refine ⟨?_, ?_, nPos_ne_nNeg hv hvne, nPos_sub_nNeg hv⟩
  · rw [Yv_parityMin_iff hs hv]
    left
    intro i
    exact congrFun (nPos_add_half hv) i
  · rw [Yv_parityMin_iff hs hv]
    right
    intro i
    exact congrFun (nNeg_add_half hv) i

/-! ## Part D.2 — Universal subgroup lower bound via pigeonhole and parity ties -/

/-- Explicit shift vector `b₀ = Pi.single i₀ (1 / (2 * v i₀))`. -/
noncomputable def shiftVec {s : ℕ} (v : Fin s → ℤ) (i₀ : Fin s) : Fin s → ℝ :=
  Pi.single i₀ (1 / (2 * (v i₀ : ℝ)))

lemma sum_shiftVec_mul {s : ℕ} {v : Fin s → ℤ} {i₀ : Fin s} (hv₀ : v i₀ ≠ 0) :
    (∑ i : Fin s, shiftVec v i₀ i * (v i : ℝ)) = 1 / 2 := by
  classical
  unfold shiftVec
  rw [Finset.sum_eq_single i₀]
  · rw [Pi.single_eq_same]
    have hv₀R : (v i₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀
    field_simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- Universal parity-tie vanishing: if `h` annihilates `ker φ` and `v ∈ ker φ`, then the
two term character sum over the exact shell `{nPos v, nNeg v}` vanishes identically. -/
lemma exp_two_pi_I_exp_tie_sum_zero {s : ℕ} {v : Fin s → ℤ}
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) {b₀ h : Fin s → ℝ}
    (hb : (∑ i : Fin s, b₀ i * (v i : ℝ)) = 1 / 2)
    {k : ℤ} (hk : (∑ i : Fin s, h i * (v i : ℝ)) = (k : ℝ)) :
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ i : Fin s, (b₀ i + h i) *
        ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i))) +
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ i : Fin s, (b₀ i + h i) *
        ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i))) = 0 := by
  classical
  let P : ℝ := ∑ i : Fin s, (b₀ i + h i) *
    ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i)
  let N : ℝ := ∑ i : Fin s, (b₀ i + h i) *
    ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i)
  have hPN : P - N = 1 / 2 + (k : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin s,
        (b₀ i + h i) * ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i) -
          (b₀ i + h i) * ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i)
        = (b₀ i + h i) * (v i : ℝ) := by
      intro i
      have hd : (nPos v i : ℝ) - (nNeg v i : ℝ) = (v i : ℝ) := by
        have hzi := congrFun (nPos_sub_nNeg hv) i
        exact_mod_cast hzi
      calc (b₀ i + h i) * ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i) -
            (b₀ i + h i) * ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i)
          = (b₀ i + h i) *
              (((nPos v i : ℝ) + parityHalfVec (absFin2 v) i) -
                ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i)) := by ring
        _ = (b₀ i + h i) * ((nPos v i : ℝ) - (nNeg v i : ℝ)) := by ring
        _ = (b₀ i + h i) * (v i : ℝ) := by rw [hd]
    calc (∑ i : Fin s,
          ((b₀ i + h i) * ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i) -
            (b₀ i + h i) * ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i)))
        = ∑ i : Fin s, (b₀ i + h i) * (v i : ℝ) := by
          apply Finset.sum_congr rfl; intro i _; exact hterm i
      _ = (∑ i : Fin s, b₀ i * (v i : ℝ)) + ∑ i : Fin s, h i * (v i : ℝ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = 1 / 2 + (k : ℝ) := by rw [hb, hk]
  let eP : ℂ := ∑ i : Fin s,
    (((b₀ i + h i) * ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i) : ℝ) : ℂ)
  let eN : ℂ := ∑ i : Fin s,
    (((b₀ i + h i) * ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i) : ℝ) : ℂ)
  have hP_cast : ((P : ℝ) : ℂ) = eP := by
    simp only [P, eP, Complex.ofReal_sum]
  have hN_cast : ((N : ℝ) : ℂ) = eN := by
    simp only [N, eN, Complex.ofReal_sum]
  have he_sub : eP - eN = (1 / 2 : ℂ) + (k : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hPN
    push_cast at h
    rw [hP_cast, hN_cast] at h
    simpa using h
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hargP : C * eP = C * eN +
      ((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    have heP : eP = eN + ((1 / 2 : ℂ) + (k : ℂ)) := by
      linear_combination he_sub
    rw [heP]
    ring
  have hexp_diff : Complex.exp ((Real.pi : ℂ) * Complex.I +
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hsum : Complex.exp (C * eP) + Complex.exp (C * eN) = 0 := by
    have hPexp : Complex.exp (C * eP) = Complex.exp (C * eN) * (-1) := by
      rw [hargP, Complex.exp_add, hexp_diff]
    rw [hPexp]
    ring
  have hgoalP : (2 * Real.pi * Complex.I *
      (∑ i : Fin s, (b₀ i + h i) *
        ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i))) = C * eP := by
    simp only [C, eP, Complex.ofReal_sum]
  have hgoalN : (2 * Real.pi * Complex.I *
      (∑ i : Fin s, (b₀ i + h i) *
        ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i))) = C * eN := by
    simp only [C, eN, Complex.ofReal_sum]
  rw [hgoalP, hgoalN]
  exact hsum

/-- **Universal subgroup lower bound:** every finite additive quotient `Q` of `ℤ^s` with
`|Q| < 2^s` admits a nonzero `{-1,0,1}` vector `v ∈ ker φ` whose perturbed Gram matrix
`Y_v` is positive definite with minimum `≥ 1`, and whose exact two-point parity shell
`{nPos v, nNeg v}` has vanishing leading character sum for every character annihilating
`ker φ`. -/
theorem universal_subgroup_card_ge_two_pow {s : ℕ} (hs : 1 ≤ s)
    {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (hQ : Fintype.card Q < 2 ^ s)
    (φ : (Fin s → ℤ) →+ Q) :
    ∃ (v : Fin s → ℤ) (i₀ : Fin s),
      (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      v ≠ 0 ∧ φ v = 0 ∧ v i₀ ≠ 0 ∧
      (Yv s v).PosDef ∧
      (∀ n : Fin s → ℤ, n ≠ 0 →
        1 ≤ qf (Yv s v) (fun i => (n i : ℝ))) ∧
      (∑ i : Fin s, shiftVec v i₀ i * (v i : ℝ) = 1 / 2) ∧
      ∀ h : Fin s → ℝ,
        (∀ u : Fin s → ℤ, φ u = 0 → ∃ k : ℤ,
          (∑ i : Fin s, h i * (u i : ℝ)) = (k : ℝ)) →
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin s, (shiftVec v i₀ i + h i) *
            ((nPos v i : ℝ) + parityHalfVec (absFin2 v) i))) +
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin s, (shiftVec v i₀ i + h i) *
            ((nNeg v i : ℝ) + parityHalfVec (absFin2 v) i))) = 0 := by
  classical
  let f : (Fin s → Fin 2) → Q := fun x => φ (fun i => ((x i : ℕ) : ℤ))
  have hcard : Fintype.card Q < Fintype.card (Fin s → Fin 2) := by
    have h2 : Fintype.card (Fin s → Fin 2) = 2 ^ s := by
      rw [Fintype.card_fun]
      simp [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let v : Fin s → ℤ := fun i => ((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)
  have hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1 := by
    intro i
    have ha2 : a i = 0 ∨ a i = 1 := fin2_eq_zero_or_one (a i)
    have hb2 : b i = 0 ∨ b i = 1 := fin2_eq_zero_or_one (b i)
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> simp [v, ha, hb]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hab
    funext i
    have hi := congrFun hv0 i
    simp only [v, Pi.zero_apply, sub_eq_zero] at hi
    exact Fin.ext (by exact_mod_cast hi)
  have hφv : φ v = 0 := by
    have hsub : v = (fun i => ((a i : ℕ) : ℤ)) - (fun i => ((b i : ℕ) : ℤ)) := by
      funext i; simp [v]
    rw [hsub, map_sub]
    have ha : φ (fun i => ((a i : ℕ) : ℤ)) = f a := rfl
    have hb : φ (fun i => ((b i : ℕ) : ℤ)) = f b := rfl
    rw [ha, hb, hfab, sub_self]
  have hex : ∃ i : Fin s, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hvne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨v, i₀, hv, hvne, hφv, hi₀, Yv_posDef hs v hv, Yv_lambda1_ge_one hs hv,
    sum_shiftVec_mul hi₀, ?_⟩
  intro h hker
  obtain ⟨k, hk⟩ := hker v hφv
  exact exp_two_pi_I_exp_tie_sum_zero hv (sum_shiftVec_mul hi₀) hk

/-! ## Part D.3 — Refutation of the `H₂` (identity) character identity -/

/-- The `{0, -1}^s` parity-minimal shell of the identity matrix at `R₀ = 1`. -/
def cubeShell (s : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => ({0, -1} : Finset ℤ))

lemma mem_cubeShell {s : ℕ} {n : Fin s → ℤ} :
    n ∈ cubeShell s ↔ ∀ i : Fin s, n i = 0 ∨ n i = -1 := by
  simp [cubeShell, Fintype.mem_piFinset]

lemma qf_one_parityHalfVec_one (s : ℕ) (n : Fin s → ℤ) :
    qf (1 : Matrix (Fin s) (Fin s) ℝ)
      (fun i => (n i : ℝ) + parityHalfVec (fun _ : Fin s => (1 : Fin 2)) i) =
    ∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2 := by
  rw [qf_one_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro i _
  simp [parityHalfVec]

lemma sq_add_half_ge_quarter (m : ℤ) :
    (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  have h : ((m : ℝ) + 1 / 2) ^ 2 - 1 / 4 = (m : ℝ) * ((m : ℝ) + 1) := by ring
  have hm : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by
    by_cases h0 : 0 ≤ m
    · have h0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h0
      exact mul_nonneg h0R (by linarith)
    · push Not at h0
      have hle : m ≤ -1 := by omega
      have hR : (m : ℝ) ≤ -1 := by exact_mod_cast hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

lemma sq_add_half_eq_quarter_iff (m : ℤ) :
    ((m : ℝ) + 1 / 2) ^ 2 = 1 / 4 ↔ m = 0 ∨ m = -1 := by
  constructor
  · intro h
    have hprod : (m : ℝ) * ((m : ℝ) + 1) = 0 := by
      have h' : ((m : ℝ) + 1 / 2) ^ 2 - 1 / 4 = 0 := by linarith
      have hring : ((m : ℝ) + 1 / 2) ^ 2 - 1 / 4 = (m : ℝ) * ((m : ℝ) + 1) := by ring
      linarith
    rcases mul_eq_zero.mp hprod with h0 | h1
    · left; exact_mod_cast h0
    · right
      have : (m : ℝ) = -1 := by linarith
      exact_mod_cast this
  · rintro (rfl | rfl) <;> norm_num

lemma isParityMin_one_iff {s : ℕ} (n : Fin s → ℤ) :
    IsParityMin (1 : Matrix (Fin s) (Fin s) ℝ)
      (fun _ : Fin s => (1 : Fin 2)) n ↔
      ∀ i : Fin s, n i = 0 ∨ n i = -1 := by
  constructor
  · intro hmin
    have hle : qf (1 : Matrix (Fin s) (Fin s) ℝ)
        (fun i => (n i : ℝ) + parityHalfVec (fun _ : Fin s => (1 : Fin 2)) i) ≤
        qf (1 : Matrix (Fin s) (Fin s) ℝ)
        (fun i => ((0 : Fin s → ℤ) i : ℝ) +
          parityHalfVec (fun _ : Fin s => (1 : Fin 2)) i) := hmin 0
    rw [qf_one_parityHalfVec_one s n, qf_one_parityHalfVec_one s 0] at hle
    simp only [Pi.zero_apply, Int.cast_zero, zero_add] at hle
    have hsum_le : (∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2) ≤ (s : ℝ) * (1 / 4) := by
      have hrhs : (∑ _i : Fin s, ((1 / 2 : ℝ)) ^ 2) = (s : ℝ) * (1 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      linarith
    have hsum_ge : (s : ℝ) * (1 / 4) ≤ (∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2) := by
      calc (s : ℝ) * (1 / 4) = ∑ _i : Fin s, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2 :=
            Finset.sum_le_sum (fun i _ => sq_add_half_ge_quarter (n i))
    have hsum_eq : (∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2) = (s : ℝ) * (1 / 4) :=
      le_antisymm hsum_le hsum_ge
    have hdiff : (∑ i : Fin s, (((n i : ℝ) + 1 / 2) ^ 2 - 1 / 4)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hconst : (∑ _i : Fin s, (1 / 4 : ℝ)) = (s : ℝ) * (1 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, hsum_eq]
      ring
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ ((n i : ℝ) + 1 / 2) ^ 2 - 1 / 4 := by
      intro i _
      linarith [sq_add_half_ge_quarter (n i)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    intro i
    exact (sq_add_half_eq_quarter_iff (n i)).mp (by linarith [hzero i (Finset.mem_univ i)])
  · intro hn m
    rw [qf_one_parityHalfVec_one s n, qf_one_parityHalfVec_one s m]
    have hge : ∀ i : Fin s, (1 / 4 : ℝ) ≤ ((m i : ℝ) + 1 / 2) ^ 2 :=
      fun i => sq_add_half_ge_quarter (m i)
    have hsum_m : (s : ℝ) * (1 / 4) ≤ (∑ i : Fin s, ((m i : ℝ) + 1 / 2) ^ 2) := by
      calc (s : ℝ) * (1 / 4) = ∑ _i : Fin s, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin s, ((m i : ℝ) + 1 / 2) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hge i)
    have hsum_n : (∑ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2) = (s : ℝ) * (1 / 4) := by
      have hterm : ∀ i : Fin s, ((n i : ℝ) + 1 / 2) ^ 2 = (1 / 4 : ℝ) := by
        intro i
        exact (sq_add_half_eq_quarter_iff (n i)).mpr (hn i)
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

theorem cubeShell_iff_isParityMin (s : ℕ) (n : Fin s → ℤ) :
    n ∈ cubeShell s ↔
      IsParityMin (1 : Matrix (Fin s) (Fin s) ℝ)
        (fun _ : Fin s => (1 : Fin 2)) n := by
  rw [mem_cubeShell, isParityMin_one_iff]

theorem cubeShell_charSum (s : ℕ) (e : Fin s → Fin 2) :
    (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ))))
      = ∏ i : Fin s,
          (1 + Complex.exp (-Real.pi * Complex.I * ((e i : ℕ) : ℂ))) := by
  classical
  have hterm : ∀ n : Fin s → ℤ,
      Complex.exp (2 * Real.pi * Complex.I *
          (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))
        = ∏ i : Fin s,
            Complex.exp (2 * Real.pi * Complex.I *
              ((((e i : ℕ) : ℝ) / 2) * (n i : ℝ))) := by
    intro n
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  calc (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ))))
      = ∑ n ∈ cubeShell s, ∏ i : Fin s,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((e i : ℕ) : ℝ) / 2) * (n i : ℝ))) := by
        apply Finset.sum_congr rfl
        intro n _
        exact hterm n
    _ = ∏ i : Fin s, ∑ j ∈ ({0, -1} : Finset ℤ),
          Complex.exp (2 * Real.pi * Complex.I *
            ((((e i : ℕ) : ℝ) / 2) * (j : ℝ))) := by
        exact (Finset.prod_univ_sum (fun _ : Fin s => ({0, -1} : Finset ℤ))
          (fun i j => Complex.exp (2 * Real.pi * Complex.I *
            ((((e i : ℕ) : ℝ) / 2) * (j : ℝ))))).symm
    _ = ∏ i : Fin s,
          (1 + Complex.exp (-Real.pi * Complex.I * ((e i : ℕ) : ℂ))) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ -1)]
        have h0 : Complex.exp (2 * Real.pi * Complex.I *
            ((((e i : ℕ) : ℝ) / 2) * ((0 : ℤ) : ℝ))) = 1 := by
          simp
        have hm1 : Complex.exp (2 * Real.pi * Complex.I *
            ((((e i : ℕ) : ℝ) / 2) * ((-1 : ℤ) : ℝ))) =
            Complex.exp (-Real.pi * Complex.I * ((e i : ℕ) : ℂ)) := by
          congr 1
          push_cast
          ring
        rw [h0, hm1]

theorem cubeShell_charSum_ne_zero_iff (s : ℕ) (e : Fin s → Fin 2) :
    (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))) ≠ 0 ↔ e = 0 := by
  rw [cubeShell_charSum]
  have hfac : ∀ i : Fin s,
      (1 + Complex.exp (-Real.pi * Complex.I * ((e i : ℕ) : ℂ))) ≠ 0 ↔ e i = 0 := by
    intro i
    rcases fin2_eq_zero_or_one (e i) with h | h
    · rw [h]; simp
    · rw [h]; simp [Complex.exp_neg_pi_mul_I]
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    funext i
    exact (hfac i).mp (h i (Finset.mem_univ i))
  · intro h i _
    have hi := congrFun h i
    exact (hfac i).mpr hi

theorem cubeShell_nonvanishing_card (s : ℕ) :
    (Finset.univ.filter (fun e : Fin s → Fin 2 =>
      (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))) ≠ 0)).card = 1 := by
  classical
  have hset : Finset.univ.filter (fun e : Fin s → Fin 2 =>
      (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))) ≠ 0)
      = ({0} : Finset (Fin s → Fin 2)) := by
    ext e
    rw [Finset.mem_filter, cubeShell_charSum_ne_zero_iff]
    simp
  rw [hset]
  simp

/-! ## Part D.4 — Refutation of `H₂ × diag(C_q)` for block-diagonal `HKZ` blocks -/

/-- Reindexing equivalence `Fin k × Fin 2 ≃ Fin (2 * k)` pairing `(i, 0) ↦ 2i`,
`(i, 1) ↦ 2i + 1`. -/
def blockEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  (finProdFinEquiv (m := k) (n := 2)).trans (finCongr (Nat.mul_comm k 2))

/-- Left index of block `i`. -/
def blockIdx0 (k : ℕ) (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by have := i.isLt; omega⟩

/-- Right index of block `i`. -/
def blockIdx1 (k : ℕ) (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- Block index of a coordinate `j : Fin (2 * k)`. -/
def pairIndex (k : ℕ) (j : Fin (2 * k)) : Fin k :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

lemma blockEquiv_zero (k : ℕ) (i : Fin k) : blockEquiv k (i, 0) = blockIdx0 k i := by
  apply Fin.ext
  simp [blockEquiv, blockIdx0, finProdFinEquiv]

lemma blockEquiv_one (k : ℕ) (i : Fin k) : blockEquiv k (i, 1) = blockIdx1 k i := by
  apply Fin.ext
  simp [blockEquiv, blockIdx1, finProdFinEquiv]
  omega

lemma fin_two_mul_cases (k : ℕ) (j : Fin (2 * k)) :
    j = blockIdx0 k (pairIndex k j) ∨ j = blockIdx1 k (pairIndex k j) := by
  have hlt : j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h := Nat.div_add_mod j.val 2
  rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with h0 | h1
  · left; apply Fin.ext; simp [blockIdx0, pairIndex]; omega
  · right; apply Fin.ext; simp [blockIdx1, pairIndex]; omega

/-- The `2 × 2` block entries `[[1, 1/3], [1/3, 1]]`. -/
noncomputable def blockEntry {k : ℕ} (p q : Fin k × Fin 2) : ℝ :=
  if p.1 = q.1 then (if p.2 = q.2 then 1 else 1 / 3) else 0

lemma blockEntry_comm {k : ℕ} (p q : Fin k × Fin 2) : blockEntry p q = blockEntry q p := by
  unfold blockEntry
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.2 = q.2
    · simp only [h2, ↓reduceIte]
    · have h2' : q.2 ≠ p.2 := fun h => h2 h.symm
      simp only [h2, h2', ↓reduceIte]
  · have h1' : q.1 ≠ p.1 := fun h => h1 h.symm
    simp only [h1, h1', ↓reduceIte]

/-- The block-diagonal Gram matrix with `k` copies of `[[1, 1/3], [1/3, 1]]`
on the pairs `(2i, 2i + 1)`. -/
noncomputable def blockHKZ (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  fun j₁ j₂ => blockEntry ((blockEquiv k).symm j₁) ((blockEquiv k).symm j₂)

lemma blockHKZ_blockEquiv (k : ℕ) (p q : Fin k × Fin 2) :
    blockHKZ k (blockEquiv k p) (blockEquiv k q) = blockEntry p q := by
  simp [blockHKZ]

lemma blockHKZ_isHermitian (k : ℕ) : (blockHKZ k).IsHermitian := by
  ext j₁ j₂
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact blockEntry_comm _ _

lemma blockIdx0_ne_blockIdx1 (k : ℕ) (i : Fin k) : blockIdx0 k i ≠ blockIdx1 k i := by
  intro h
  have := congrArg Fin.val h
  simp [blockIdx0, blockIdx1] at this

lemma qf_blockHKZ (k : ℕ) (x : Fin (2 * k) → ℝ) :
    qf (blockHKZ k) x =
      ∑ i : Fin k, (x (blockIdx0 k i) ^ 2 + x (blockIdx1 k i) ^ 2
        + (2 / 3) * x (blockIdx0 k i) * x (blockIdx1 k i)) := by
  classical
  rw [qf_eq_sum]
  calc (∑ j₁ : Fin (2 * k), ∑ j₂ : Fin (2 * k),
        x j₁ * blockHKZ k j₁ j₂ * x j₂)
      = ∑ p₁ : Fin k × Fin 2, ∑ j₂ : Fin (2 * k),
          x (blockEquiv k p₁) * blockHKZ k (blockEquiv k p₁) j₂ * x j₂ := by
        rw [Equiv.sum_comp (blockEquiv k)
          (fun j₁ => ∑ j₂ : Fin (2 * k), x j₁ * blockHKZ k j₁ j₂ * x j₂)]
    _ = ∑ p₁ : Fin k × Fin 2, ∑ p₂ : Fin k × Fin 2,
          x (blockEquiv k p₁) * blockHKZ k (blockEquiv k p₁) (blockEquiv k p₂)
            * x (blockEquiv k p₂) := by
        apply Finset.sum_congr rfl
        intro p₁ _
        rw [Equiv.sum_comp (blockEquiv k)
          (fun j₂ => x (blockEquiv k p₁) * blockHKZ k (blockEquiv k p₁) j₂ * x j₂)]
    _ = ∑ p₁ : Fin k × Fin 2, ∑ p₂ : Fin k × Fin 2,
          x (blockEquiv k p₁) * blockEntry p₁ p₂ * x (blockEquiv k p₂) := by
        apply Finset.sum_congr rfl; intro p₁ _
        apply Finset.sum_congr rfl; intro p₂ _
        rw [blockHKZ_blockEquiv]
    _ = ∑ i₁ : Fin k, ∑ b₁ : Fin 2, ∑ i₂ : Fin k, ∑ b₂ : Fin 2,
          x (blockEquiv k (i₁, b₁)) * blockEntry (i₁, b₁) (i₂, b₂)
            * x (blockEquiv k (i₂, b₂)) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ i₁ : Fin k, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          x (blockEquiv k (i₁, b₁)) * blockEntry (i₁, b₁) (i₁, b₂)
            * x (blockEquiv k (i₁, b₂)) := by
        apply Finset.sum_congr rfl; intro i₁ _
        apply Finset.sum_congr rfl; intro b₁ _
        rw [Finset.sum_eq_single i₁]
        · intro i₂ _ hi₂
          apply Finset.sum_eq_zero
          intro b₂ _
          have hneq : i₁ ≠ i₂ := fun h => hi₂ h.symm
          simp [blockEntry, hneq]
        · intro hi
          exact absurd (Finset.mem_univ i₁) hi
    _ = ∑ i : Fin k, (x (blockIdx0 k i) ^ 2 + x (blockIdx1 k i) ^ 2
          + (2 / 3) * x (blockIdx0 k i) * x (blockIdx1 k i)) := by
        apply Finset.sum_congr rfl; intro i _
        simp [blockEntry, Fin.sum_univ_two, blockEquiv_zero, blockEquiv_one]
        ring

lemma blockForm_nonneg (a b : ℝ) :
    0 ≤ a ^ 2 + b ^ 2 + (2 / 3) * a * b := by
  have h : a ^ 2 + b ^ 2 + (2 / 3) * a * b = (a + b / 3) ^ 2 + (8 / 9) * b ^ 2 := by ring
  rw [h]
  positivity

lemma blockForm_pos_of_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + b ^ 2 + (2 / 3) * a * b := by
  have hEq : a ^ 2 + b ^ 2 + (2 / 3) * a * b = (a + b / 3) ^ 2 + (8 / 9) * b ^ 2 := by ring
  rw [hEq]
  rcases h with ha | hb
  · by_cases hb0 : b = 0
    · subst hb0
      have hsq : 0 < a ^ 2 := by positivity
      nlinarith [sq_nonneg (a + (0 : ℝ) / 3)]
    · have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
      nlinarith [sq_nonneg (a + b / 3)]
  · have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg (a + b / 3)]

theorem blockHKZ_posDef (k : ℕ) : (blockHKZ k).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (blockHKZ_isHermitian k)
  intro x hx
  have hq : 0 < qf (blockHKZ k) x := by
    rw [qf_blockHKZ]
    have hex : ∃ i : Fin k,
        x (blockIdx0 k i) ≠ 0 ∨ x (blockIdx1 k i) ≠ 0 := by
      by_contra h
      have hzero : ∀ i : Fin k,
          x (blockIdx0 k i) = 0 ∧ x (blockIdx1 k i) = 0 := by
        intro i
        constructor
        · by_contra h1; exact h ⟨i, Or.inl h1⟩
        · by_contra h2; exact h ⟨i, Or.inr h2⟩
      apply hx
      funext j
      rcases fin_two_mul_cases k j with hj | hj
      · rw [hj]; exact (hzero (pairIndex k j)).1
      · rw [hj]; exact (hzero (pairIndex k j)).2
    rcases hex with ⟨i₀, hi₀⟩
    have hpos : 0 < x (blockIdx0 k i₀) ^ 2 + x (blockIdx1 k i₀) ^ 2
        + (2 / 3) * x (blockIdx0 k i₀) * x (blockIdx1 k i₀) :=
      blockForm_pos_of_ne_zero hi₀
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ x (blockIdx0 k i) ^ 2 + x (blockIdx1 k i) ^ 2
          + (2 / 3) * x (blockIdx0 k i) * x (blockIdx1 k i) := by
      intro i _; exact blockForm_nonneg _ _
    calc 0 < _ := hpos
      _ ≤ ∑ i : Fin k, (x (blockIdx0 k i) ^ 2 + x (blockIdx1 k i) ^ 2
            + (2 / 3) * x (blockIdx0 k i) * x (blockIdx1 k i)) :=
          Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
  simpa [qf] using hq

lemma int_sq_ge_one {a : ℤ} (ha : a ≠ 0) : (1 : ℤ) ≤ a ^ 2 := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hle : a ≤ -1 := by omega
    nlinarith
  · have hge : 1 ≤ a := by omega
    nlinarith

lemma blockForm_int_ge_one {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (2 / 3) * (a : ℝ) * (b : ℝ) := by
  have hN1 : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    have hb2 : (0 : ℤ) ≤ b ^ 2 := sq_nonneg b
    have ha2 : (0 : ℤ) ≤ a ^ 2 := sq_nonneg a
    rcases h with ha | hb
    · have ha1 := int_sq_ge_one ha
      omega
    · have hb1 := int_sq_ge_one hb
      omega
  by_cases hN : a ^ 2 + b ^ 2 = 1
  · have hab_int : a * b = 0 := by
      by_contra hab
      have ha : a ≠ 0 := by intro h0; apply hab; rw [h0, zero_mul]
      have hb : b ≠ 0 := by intro h0; apply hab; rw [h0, mul_zero]
      have ha1 := int_sq_ge_one ha
      have hb1 := int_sq_ge_one hb
      omega
    have hNR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by exact_mod_cast hN
    have habR : (a : ℝ) * (b : ℝ) = 0 := by exact_mod_cast hab_int
    have hcross : (2 / 3 : ℝ) * (a : ℝ) * (b : ℝ) = 0 := by
      have := congrArg (fun r : ℝ => (2 / 3 : ℝ) * r) habR
      simpa [mul_assoc] using this
    rw [hNR, hcross]
    norm_num
  · have hN2 : (2 : ℤ) ≤ a ^ 2 + b ^ 2 := by omega
    have hN2R : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hN2
    have h3 : 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (2 / 3) * (a : ℝ) * (b : ℝ))
        = ((a : ℝ) + (b : ℝ)) ^ 2 + 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by ring
    nlinarith [sq_nonneg ((a : ℝ) + (b : ℝ))]

theorem blockHKZ_lambda1_ge_one (k : ℕ) :
    ∀ n : Fin (2 * k) → ℤ, n ≠ 0 →
      1 ≤ qf (blockHKZ k) (fun j => (n j : ℝ)) := by
  intro n hn
  rw [qf_blockHKZ]
  have hex : ∃ i : Fin k,
      n (blockIdx0 k i) ≠ 0 ∨ n (blockIdx1 k i) ≠ 0 := by
    by_contra h
    have hzero : ∀ i : Fin k,
        n (blockIdx0 k i) = 0 ∧ n (blockIdx1 k i) = 0 := by
      intro i
      constructor
      · by_contra h1; exact h ⟨i, Or.inl h1⟩
      · by_contra h2; exact h ⟨i, Or.inr h2⟩
    apply hn
    funext j
    rcases fin_two_mul_cases k j with hj | hj
    · rw [hj]; exact (hzero (pairIndex k j)).1
    · rw [hj]; exact (hzero (pairIndex k j)).2
  rcases hex with ⟨i₀, hi₀⟩
  have hone : (1 : ℝ) ≤ (n (blockIdx0 k i₀) : ℝ) ^ 2 + (n (blockIdx1 k i₀) : ℝ) ^ 2
      + (2 / 3) * (n (blockIdx0 k i₀) : ℝ) * (n (blockIdx1 k i₀) : ℝ) :=
    blockForm_int_ge_one hi₀
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ (n (blockIdx0 k i) : ℝ) ^ 2 + (n (blockIdx1 k i) : ℝ) ^ 2
        + (2 / 3) * (n (blockIdx0 k i) : ℝ) * (n (blockIdx1 k i) : ℝ) := by
    intro i _; exact blockForm_nonneg _ _
  calc (1 : ℝ) ≤ _ := hone
    _ ≤ ∑ i : Fin k, ((n (blockIdx0 k i) : ℝ) ^ 2 + (n (blockIdx1 k i) : ℝ) ^ 2
          + (2 / 3) * (n (blockIdx0 k i) : ℝ) * (n (blockIdx1 k i) : ℝ)) :=
        Finset.single_le_sum hnonneg (Finset.mem_univ i₀)

lemma sum_fin_two_mul (k : ℕ) {M : Type*} [AddCommMonoid M] (f : Fin (2 * k) → M) :
    (∑ i : Fin k, (f (blockIdx0 k i) + f (blockIdx1 k i))) = ∑ j : Fin (2 * k), f j := by
  have h := Equiv.sum_comp (blockEquiv k) f
  rw [← h]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  rw [blockEquiv_zero, blockEquiv_one]

lemma pairIndex_blockIdx0 (k : ℕ) (i : Fin k) : pairIndex k (blockIdx0 k i) = i := by
  apply Fin.ext
  simp only [pairIndex, blockIdx0]
  omega

lemma pairIndex_blockIdx1 (k : ℕ) (i : Fin k) : pairIndex k (blockIdx1 k i) = i := by
  apply Fin.ext
  simp only [pairIndex, blockIdx1]
  omega

/-! ### The block parity shell -/

/-- Binary block choice: `ε i = 0` selects `(0, -1)` and `ε i = 1` selects `(-1, 0)`. -/
def mkBlockShell (k : ℕ) (ε : Fin k → Fin 2) : Fin (2 * k) → ℤ :=
  fun j =>
    if j.val % 2 = 0 then
      (if ε (pairIndex k j) = 0 then 0 else -1)
    else
      (if ε (pairIndex k j) = 0 then -1 else 0)

/-- The `2^k`-element parity-minimal shell of `blockHKZ k` at `R₀ = 1`. -/
def blockShell (k : ℕ) : Finset (Fin (2 * k) → ℤ) :=
  Finset.univ.image (mkBlockShell k)

lemma mkBlockShell_idx0 (k : ℕ) (ε : Fin k → Fin 2) (i : Fin k) :
    mkBlockShell k ε (blockIdx0 k i) = if ε i = 0 then 0 else -1 := by
  have hmod : (blockIdx0 k i).val % 2 = 0 := by
    change (2 * i.val) % 2 = 0
    omega
  simp only [mkBlockShell, pairIndex_blockIdx0]
  rw [hmod]
  simp

lemma mkBlockShell_idx1 (k : ℕ) (ε : Fin k → Fin 2) (i : Fin k) :
    mkBlockShell k ε (blockIdx1 k i) = if ε i = 0 then -1 else 0 := by
  have hmod : (blockIdx1 k i).val % 2 = 1 := by
    change (2 * i.val + 1) % 2 = 1
    omega
  simp only [mkBlockShell, pairIndex_blockIdx1]
  rw [hmod]
  simp

lemma mem_blockShell_iff {k : ℕ} {n : Fin (2 * k) → ℤ} :
    n ∈ blockShell k ↔ ∀ i : Fin k,
      (n (blockIdx0 k i) = 0 ∧ n (blockIdx1 k i) = -1) ∨
      (n (blockIdx0 k i) = -1 ∧ n (blockIdx1 k i) = 0) := by
  constructor
  · intro hn i
    rw [blockShell, Finset.mem_image] at hn
    rcases hn with ⟨ε, _, rfl⟩
    rw [mkBlockShell_idx0, mkBlockShell_idx1]
    by_cases h : ε i = 0
    · simp [h]
    · have h1 : ε i = 1 := by
        rcases fin2_eq_zero_or_one (ε i) with h0 | h1
        · exact absurd h0 h
        · exact h1
      simp [h1]
  · intro h
    rw [blockShell, Finset.mem_image]
    refine ⟨fun i => if n (blockIdx0 k i) = 0 then (0 : Fin 2) else 1,
      Finset.mem_univ _, ?_⟩
    funext j
    rcases fin_two_mul_cases k j with hj | hj
    · rw [hj, mkBlockShell_idx0]
      have hp := h (pairIndex k j)
      by_cases h0 : n (blockIdx0 k (pairIndex k j)) = 0
      · simp [h0]
      · have hneg : n (blockIdx0 k (pairIndex k j)) = -1 := by
          rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 h0
          · exact h1
        simp [hneg]
    · rw [hj, mkBlockShell_idx1]
      have hp := h (pairIndex k j)
      by_cases h0 : n (blockIdx0 k (pairIndex k j)) = 0
      · have h1 : n (blockIdx1 k (pairIndex k j)) = -1 := by
          rcases hp with ⟨_, h1⟩ | ⟨hm, _⟩
          · exact h1
          · rw [h0] at hm; norm_num at hm
        simp [h0, h1]
      · have h1z : n (blockIdx1 k (pairIndex k j)) = 0 := by
          rcases hp with ⟨hh, _⟩ | ⟨_, hh⟩
          · exact absurd hh h0
          · exact hh
        simp [h0, h1z]

lemma mkBlockShell_injective (k : ℕ) : Function.Injective (mkBlockShell k) := by
  intro ε δ h
  funext i
  have h0 := congrFun h (blockIdx0 k i)
  rw [mkBlockShell_idx0, mkBlockShell_idx0] at h0
  rcases fin2_eq_zero_or_one (ε i) with hε | hε <;>
    rcases fin2_eq_zero_or_one (δ i) with hδ | hδ
  · rw [hε, hδ]
  · rw [hε, hδ] at h0; norm_num at h0
  · rw [hε, hδ] at h0; norm_num at h0
  · rw [hε, hδ]

lemma card_blockShell (k : ℕ) : (blockShell k).card = 2 ^ k := by
  rw [blockShell, Finset.card_image_of_injective _ (mkBlockShell_injective k)]
  rw [Finset.card_univ, Fintype.card_fun]
  simp [Fintype.card_fin]

/-! ### Parity minimisers of `blockHKZ` -/

lemma blockForm_half_ge_third (m₀ m₁ : ℤ) :
    (1 / 3 : ℝ) ≤ ((m₀ : ℝ) + 1 / 2) ^ 2 + ((m₁ : ℝ) + 1 / 2) ^ 2
      + (2 / 3) * ((m₀ : ℝ) + 1 / 2) * ((m₁ : ℝ) + 1 / 2) := by
  let A : ℤ := 2 * m₀ + 1
  let B : ℤ := 2 * m₁ + 1
  have hA : A ≠ 0 := by dsimp [A]; omega
  have hB : B ≠ 0 := by dsimp [B]; omega
  have h1 := int_sq_ge_one hA
  have h2 := int_sq_ge_one hB
  have hsq : (0 : ℤ) ≤ (A + B) ^ 2 := sq_nonneg (A + B)
  have hid : 3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B = (A + B) ^ 2 + 2 * (A ^ 2 + B ^ 2) := by ring
  have hge4 : (4 : ℤ) ≤ 3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B := by
    rw [hid]; omega
  have hge4R : (4 : ℝ) ≤ 3 * (A : ℝ) ^ 2 + 3 * (B : ℝ) ^ 2
      + 2 * (A : ℝ) * (B : ℝ) := by exact_mod_cast hge4
  have hform : ((m₀ : ℝ) + 1 / 2) ^ 2 + ((m₁ : ℝ) + 1 / 2) ^ 2
      + (2 / 3) * ((m₀ : ℝ) + 1 / 2) * ((m₁ : ℝ) + 1 / 2)
      = (3 * (A : ℝ) ^ 2 + 3 * (B : ℝ) ^ 2 + 2 * (A : ℝ) * (B : ℝ)) / 12 := by
    dsimp [A, B]; push_cast; ring
  rw [hform]
  linarith

lemma blockForm_half_eq_third_iff (m₀ m₁ : ℤ) :
    ((m₀ : ℝ) + 1 / 2) ^ 2 + ((m₁ : ℝ) + 1 / 2) ^ 2
      + (2 / 3) * ((m₀ : ℝ) + 1 / 2) * ((m₁ : ℝ) + 1 / 2) = 1 / 3
    ↔ (m₀ = 0 ∧ m₁ = -1) ∨ (m₀ = -1 ∧ m₁ = 0) := by
  let A : ℤ := 2 * m₀ + 1
  let B : ℤ := 2 * m₁ + 1
  have hA : A ≠ 0 := by dsimp [A]; omega
  have hB : B ≠ 0 := by dsimp [B]; omega
  have hA1 := int_sq_ge_one hA
  have hB1 := int_sq_ge_one hB
  have hform : ((m₀ : ℝ) + 1 / 2) ^ 2 + ((m₁ : ℝ) + 1 / 2) ^ 2
      + (2 / 3) * ((m₀ : ℝ) + 1 / 2) * ((m₁ : ℝ) + 1 / 2)
      = ((3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B : ℤ) : ℝ) / 12 := by
    dsimp [A]; dsimp [B]; push_cast; ring
  constructor
  · intro h
    have hnumR : ((3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B : ℤ) : ℝ) / 12 = 1 / 3 := by
      rw [← hform]
      exact h
    have hnumCast : ((3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B : ℤ) : ℝ) = 4 := by linarith
    have hnum : 3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B = 4 := by exact_mod_cast hnumCast
    have hid : (A + B) ^ 2 + 2 * (A ^ 2 - 1) + 2 * (B ^ 2 - 1)
        = 3 * A ^ 2 + 3 * B ^ 2 + 2 * A * B - 4 := by ring
    have hsum : (A + B) ^ 2 + 2 * (A ^ 2 - 1) + 2 * (B ^ 2 - 1) = 0 := by
      rw [hid, hnum]; norm_num
    have hsqn : (0 : ℤ) ≤ (A + B) ^ 2 := sq_nonneg _
    have hAn : (0 : ℤ) ≤ 2 * (A ^ 2 - 1) := by omega
    have hBn : (0 : ℤ) ≤ 2 * (B ^ 2 - 1) := by omega
    have hsq0 : (A + B) ^ 2 = 0 := by omega
    have hA2eq : A ^ 2 = 1 := by omega
    have hB2eq : B ^ 2 = 1 := by omega
    have hAB0 : A + B = 0 := sq_eq_zero_iff.mp hsq0
    rcases sq_eq_one_iff.mp hA2eq with hAeq | hAeq
    · left
      have h0 : 2 * m₀ + 1 = 1 := by simpa [A] using hAeq
      have hsum' : (2 * m₀ + 1) + (2 * m₁ + 1) = 0 := by simpa [A, B] using hAB0
      have hm0 : m₀ = 0 := by omega
      have hm1 : m₁ = -1 := by omega
      exact ⟨hm0, hm1⟩
    · right
      have h0 : 2 * m₀ + 1 = -1 := by simpa [A] using hAeq
      have hsum' : (2 * m₀ + 1) + (2 * m₁ + 1) = 0 := by simpa [A, B] using hAB0
      have hm0 : m₀ = -1 := by omega
      have hm1 : m₁ = 0 := by omega
      exact ⟨hm0, hm1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

lemma qf_blockHKZ_half (k : ℕ) (m : Fin (2 * k) → ℤ) :
    qf (blockHKZ k)
      (fun j => (m j : ℝ) + parityHalfVec (fun _ : Fin (2 * k) => (1 : Fin 2)) j)
      = ∑ i : Fin k, (((m (blockIdx0 k i) : ℝ) + 1 / 2) ^ 2
          + ((m (blockIdx1 k i) : ℝ) + 1 / 2) ^ 2
          + (2 / 3) * ((m (blockIdx0 k i) : ℝ) + 1 / 2)
              * ((m (blockIdx1 k i) : ℝ) + 1 / 2)) := by
  rw [qf_blockHKZ]
  apply Finset.sum_congr rfl
  intro i _
  simp [parityHalfVec]

theorem mem_blockShell_iff_isParityMin (k : ℕ) (n : Fin (2 * k) → ℤ) :
    n ∈ blockShell k ↔
      IsParityMin (blockHKZ k) (fun _ : Fin (2 * k) => (1 : Fin 2)) n := by
  classical
  rw [mem_blockShell_iff]
  constructor
  · intro hn m
    rw [qf_blockHKZ_half k n, qf_blockHKZ_half k m]
    have hterm : ∀ i : Fin k,
        ((n (blockIdx0 k i) : ℝ) + 1 / 2) ^ 2
          + ((n (blockIdx1 k i) : ℝ) + 1 / 2) ^ 2
          + (2 / 3) * ((n (blockIdx0 k i) : ℝ) + 1 / 2)
            * ((n (blockIdx1 k i) : ℝ) + 1 / 2) = (1 / 3 : ℝ) := by
      intro i
      exact (blockForm_half_eq_third_iff
        (n (blockIdx0 k i)) (n (blockIdx1 k i))).mpr (hn i)
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    have hconst : (∑ _i : Fin k, (1 / 3 : ℝ)) = (k : ℝ) * (1 / 3) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    calc (k : ℝ) * (1 / 3) = ∑ _i : Fin k, (1 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, (((m (blockIdx0 k i) : ℝ) + 1 / 2) ^ 2
            + ((m (blockIdx1 k i) : ℝ) + 1 / 2) ^ 2
            + (2 / 3) * ((m (blockIdx0 k i) : ℝ) + 1 / 2)
                * ((m (blockIdx1 k i) : ℝ) + 1 / 2)) :=
          Finset.sum_le_sum (fun i _ =>
            blockForm_half_ge_third (m (blockIdx0 k i)) (m (blockIdx1 k i)))
  · intro hmin i
    by_contra hi
    let m' : Fin (2 * k) → ℤ := fun j =>
      if pairIndex k j = i then (if j.val % 2 = 0 then 0 else -1) else n j
    let bn : Fin k → ℝ := fun i' =>
      ((n (blockIdx0 k i') : ℝ) + 1 / 2) ^ 2
        + ((n (blockIdx1 k i') : ℝ) + 1 / 2) ^ 2
        + (2 / 3) * ((n (blockIdx0 k i') : ℝ) + 1 / 2)
          * ((n (blockIdx1 k i') : ℝ) + 1 / 2)
    let bm : Fin k → ℝ := fun i' =>
      ((m' (blockIdx0 k i') : ℝ) + 1 / 2) ^ 2
        + ((m' (blockIdx1 k i') : ℝ) + 1 / 2) ^ 2
        + (2 / 3) * ((m' (blockIdx0 k i') : ℝ) + 1 / 2)
          * ((m' (blockIdx1 k i') : ℝ) + 1 / 2)
    have hbni : bn i ≠ 1 / 3 := fun heq =>
      hi ((blockForm_half_eq_third_iff
        (n (blockIdx0 k i)) (n (blockIdx1 k i))).mp heq)
    have hgt : (1 / 3 : ℝ) < bn i :=
      lt_of_le_of_ne (blockForm_half_ge_third
        (n (blockIdx0 k i)) (n (blockIdx1 k i))) (Ne.symm hbni)
    have hbm_i : bm i = 1 / 3 := by
      have h0mod : (blockIdx0 k i).val % 2 = 0 := by
        change (2 * i.val) % 2 = 0
        omega
      have h1mod : (blockIdx1 k i).val % 2 = 1 := by
        change (2 * i.val + 1) % 2 = 1
        omega
      have h0 : m' (blockIdx0 k i) = 0 := by
        simp [m', pairIndex_blockIdx0, h0mod]
      have h1 : m' (blockIdx1 k i) = -1 := by
        simp [m', pairIndex_blockIdx1, h1mod]
      simp [bm, h0, h1]
      norm_num
    have hbm_eq : ∀ i' : Fin k, i' ≠ i → bm i' = bn i' := by
      intro i' hi'
      have h0 : m' (blockIdx0 k i') = n (blockIdx0 k i') := by
        simp [m', pairIndex_blockIdx0, hi']
      have h1 : m' (blockIdx1 k i') = n (blockIdx1 k i') := by
        simp [m', pairIndex_blockIdx1, hi']
      simp [bm, bn, h0, h1]
    have hle := hmin m'
    rw [qf_blockHKZ_half k n, qf_blockHKZ_half k m'] at hle
    change (∑ i' : Fin k, bn i') ≤ ∑ i' : Fin k, bm i' at hle
    have hdecomp_n : (∑ i' : Fin k, bn i') = bn i +
        ∑ i' ∈ Finset.univ.erase i, bn i' := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdecomp_m : (∑ i' : Fin k, bm i') = bm i +
        ∑ i' ∈ Finset.univ.erase i, bm i' := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : (∑ i' ∈ Finset.univ.erase i, bm i') =
        ∑ i' ∈ Finset.univ.erase i, bn i' := by
      apply Finset.sum_congr rfl
      intro i' hi'
      exact hbm_eq i' (Finset.mem_erase.mp hi').1
    rw [hdecomp_n, hdecomp_m, herase, hbm_i] at hle
    linarith

/-! ### Character sums over the block shell -/

lemma exp_char_mkBlockShell (k : ℕ) (h : Fin (2 * k) → ℝ) (ε : Fin k → Fin 2) :
    Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k), h j * (mkBlockShell k ε j : ℝ)))
      = ∏ i : Fin k, Complex.exp (2 * Real.pi * Complex.I *
          (if ε i = 0 then -h (blockIdx1 k i) else -h (blockIdx0 k i))) := by
  classical
  have hsum : (∑ j : Fin (2 * k), h j * (mkBlockShell k ε j : ℝ))
      = ∑ i : Fin k, (if ε i = 0 then -h (blockIdx1 k i) else -h (blockIdx0 k i)) := by
    rw [← sum_fin_two_mul k (fun j => h j * (mkBlockShell k ε j : ℝ))]
    apply Finset.sum_congr rfl
    intro i _
    rw [mkBlockShell_idx0, mkBlockShell_idx1]
    by_cases hε : ε i = 0
    · simp [hε]
    · have hε1 : ε i = 1 := by
        rcases fin2_eq_zero_or_one (ε i) with h0 | h1
        · exact absurd h0 hε
        · exact h1
      simp [hε1]
  rw [hsum]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

lemma exp_blockChar_eq (k q : ℕ)
    (e : Fin (2 * k) → Fin 2) (m : Fin q) (j : Fin (2 * k)) :
    Complex.exp (2 * Real.pi * Complex.I *
        (-(((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ))))
      = Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (q : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * ((e j : ℕ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem blockShell_charSum (k q : ℕ)
    (e : Fin (2 * k) → Fin 2) (m : Fin q) :
    (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ))))
      = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m.val : ℂ) / (q : ℂ)) *
        ∏ i : Fin k,
          (Complex.exp (-Real.pi * Complex.I * ((e (blockIdx0 k i) : ℕ) : ℂ)) +
           Complex.exp (-Real.pi * Complex.I * ((e (blockIdx1 k i) : ℕ) : ℂ))) := by
  classical
  let h : Fin (2 * k) → ℝ :=
    fun j => ((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)
  let Em : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (q : ℂ))
  let F : Fin k → ℂ := fun i =>
    Complex.exp (-Real.pi * Complex.I * ((e (blockIdx0 k i) : ℕ) : ℂ)) +
      Complex.exp (-Real.pi * Complex.I * ((e (blockIdx1 k i) : ℕ) : ℂ))
  let G : Fin k → Fin 2 → ℂ := fun i b =>
    Complex.exp (2 * Real.pi * Complex.I *
      (if b = 0 then -h (blockIdx1 k i) else -h (blockIdx0 k i)))
  have hstep1 : (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ))))
      = ∑ ε : Fin k → Fin 2, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k), h j * (mkBlockShell k ε j : ℝ))) := by
    rw [blockShell]
    exact Finset.sum_image (fun x _ y _ hxy => mkBlockShell_injective k hxy)
  have hstep2 : (∑ ε : Fin k → Fin 2, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k), h j * (mkBlockShell k ε j : ℝ))))
      = ∑ ε : Fin k → Fin 2, ∏ i : Fin k, G i (ε i) := by
    apply Finset.sum_congr rfl
    intro ε _
    exact exp_char_mkBlockShell k h ε
  have hstep3 : (∑ ε : Fin k → Fin 2, ∏ i : Fin k, G i (ε i))
      = ∏ i : Fin k, ∑ b : Fin 2, G i b := by
    have hprod := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin 2)))
      (fun i b => G i b)
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin 2)))
        = Finset.univ := by
      ext x
      simp
    rw [hpi] at hprod
    exact hprod.symm
  have hinner : ∀ i : Fin k, (∑ b : Fin 2, G i b) = Em * F i := by
    intro i
    rw [Fin.sum_univ_two]
    have h0 : G i 0 = Em *
        Complex.exp (-Real.pi * Complex.I * ((e (blockIdx1 k i) : ℕ) : ℂ)) := by
      simp only [G, ↓reduceIte]
      simpa [Em, h] using exp_blockChar_eq k q e m (blockIdx1 k i)
    have h1 : G i 1 = Em *
        Complex.exp (-Real.pi * Complex.I * ((e (blockIdx0 k i) : ℕ) : ℂ)) := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [G, h10, ↓reduceIte]
      simpa [Em, h] using exp_blockChar_eq k q e m (blockIdx0 k i)
    rw [h0, h1]
    simp only [F]
    ring
  have hmul : (∏ i : Fin k, (Em * F i)) = Em ^ k * ∏ i : Fin k, F i := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hEmk : Em ^ k =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m.val : ℂ) / (q : ℂ)) := by
    have hz : Em = Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (q : ℂ)) := rfl
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    ring
  calc (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ))))
      = ∑ ε : Fin k → Fin 2, Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Fin (2 * k), h j * (mkBlockShell k ε j : ℝ))) := hstep1
    _ = ∑ ε : Fin k → Fin 2, ∏ i : Fin k, G i (ε i) := hstep2
    _ = ∏ i : Fin k, ∑ b : Fin 2, G i b := hstep3
    _ = ∏ i : Fin k, (Em * F i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact hinner i
    _ = Em ^ k * ∏ i : Fin k, F i := hmul
    _ = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m.val : ℂ) / (q : ℂ)) *
          ∏ i : Fin k, F i := by rw [hEmk]

lemma blockFactor_ne_zero_iff (a b : Fin 2) :
    Complex.exp (-Real.pi * Complex.I * ((a : ℕ) : ℂ)) +
      Complex.exp (-Real.pi * Complex.I * ((b : ℕ) : ℂ)) ≠ 0 ↔ a = b := by
  rcases fin2_eq_zero_or_one a with ha | ha <;>
    rcases fin2_eq_zero_or_one b with hb | hb
  · rw [ha, hb]; simp
  · rw [ha, hb]; simp [Complex.exp_neg_pi_mul_I]
  · rw [ha, hb]; simp [Complex.exp_neg_pi_mul_I]
  · rw [ha, hb]; simp

theorem blockShell_charSum_ne_zero_iff (k q : ℕ)
    (e : Fin (2 * k) → Fin 2) (m : Fin q) :
    (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0
      ↔ ∀ i : Fin k, e (blockIdx0 k i) = e (blockIdx1 k i) := by
  rw [blockShell_charSum k q e m]
  have hpre : Complex.exp
      (-2 * Real.pi * Complex.I * (k : ℂ) * (m.val : ℂ) / (q : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  constructor
  · intro h i
    have hprod : (∏ i : Fin k,
        (Complex.exp (-Real.pi * Complex.I * ((e (blockIdx0 k i) : ℕ) : ℂ)) +
         Complex.exp (-Real.pi * Complex.I * ((e (blockIdx1 k i) : ℕ) : ℂ)))) ≠ 0 :=
      (mul_ne_zero_iff.mp h).2
    have hi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    exact (blockFactor_ne_zero_iff (e (blockIdx0 k i)) (e (blockIdx1 k i))).mp hi
  · intro h
    apply mul_ne_zero_iff.mpr
    refine ⟨hpre, ?_⟩
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact (blockFactor_ne_zero_iff _ _).mpr (h i)

theorem blockShell_nonvanishing_card (k q : ℕ) :
    (Finset.univ.filter (fun p : (Fin (2 * k) → Fin 2) × Fin q =>
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((p.1 j : ℕ) : ℝ) / 2 + (p.2.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0)).card
      = 2 ^ k * q := by
  classical
  let S : Finset (Fin (2 * k) → Fin 2) :=
    Finset.univ.filter (fun e : Fin (2 * k) → Fin 2 =>
      ∀ i : Fin k, e (blockIdx0 k i) = e (blockIdx1 k i))
  have hset : (Finset.univ.filter (fun p : (Fin (2 * k) → Fin 2) × Fin q =>
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((p.1 j : ℕ) : ℝ) / 2 + (p.2.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0))
      = S ×ˢ Finset.univ := by
    ext p
    rcases p with ⟨e, mv⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_product]
    exact blockShell_charSum_ne_zero_iff k q e mv
  have hScard : S.card = 2 ^ k := by
    let constExt : (Fin k → Fin 2) → (Fin (2 * k) → Fin 2) :=
      fun f j => f (pairIndex k j)
    have himg : S = Finset.univ.image constExt := by
      ext e
      constructor
      · intro he
        have hpair : ∀ i : Fin k, e (blockIdx0 k i) = e (blockIdx1 k i) := by
          simpa [S] using he
        refine Finset.mem_image.mpr
          ⟨fun i => e (blockIdx0 k i), Finset.mem_univ _, ?_⟩
        funext j
        rcases fin_two_mul_cases k j with hj | hj
        · rw [hj]; simp [constExt, pairIndex_blockIdx0]
        · rw [hj]; simp only [constExt, pairIndex_blockIdx1]
          exact hpair (pairIndex k j)
      · intro he
        rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        simp [constExt, pairIndex_blockIdx0, pairIndex_blockIdx1]
    have hinj : Function.Injective constExt := by
      intro f g h
      funext i
      have h0 := congrFun h (blockIdx0 k i)
      simpa [constExt, pairIndex_blockIdx0] using h0
    rw [himg, Finset.card_image_of_injective _ hinj]
    rw [Finset.card_univ, Fintype.card_fun]
    simp [Fintype.card_fin]
  rw [hset, Finset.card_product, hScard, Finset.card_univ, Fintype.card_fin]

theorem blockShell_nonvanishing_fraction (k q : ℕ) (hq : 1 ≤ q) :
    ((Finset.univ.filter (fun p : (Fin (2 * k) → Fin 2) × Fin q =>
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((p.1 j : ℕ) : ℝ) / 2 + (p.2.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0)).card : ℝ) /
      (Fintype.card ((Fin (2 * k) → Fin 2) × Fin q) : ℝ) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [blockShell_nonvanishing_card k q]
  have htotal : Fintype.card ((Fin (2 * k) → Fin 2) × Fin q) = 2 ^ (2 * k) * q := by
    rw [Fintype.card_prod, Fintype.card_fun]
    simp [Fintype.card_fin]
  rw [htotal]
  have hnum : ((2 ^ k * q : ℕ) : ℝ) = (2 : ℝ) ^ k * (q : ℝ) := by
    push_cast; ring
  have hden : ((2 ^ (2 * k) * q : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k) * (q : ℝ) := by
    push_cast; ring
  rw [hnum, hden]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [mul_div_mul_right ((2 : ℝ) ^ k) ((2 : ℝ) ^ (2 * k)) hqR]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℝ) k, ← zpow_natCast (2 : ℝ) (2 * k)]
  rw [← zpow_sub₀ h2ne (k : ℤ) ((2 * k : ℕ) : ℤ)]
  congr 1
  push_cast
  ring

/-! ## Headline refutation theorems -/

theorem refute_H2_identity (s : ℕ) :
    (∀ n : Fin s → ℤ, n ∈ cubeShell s ↔
      IsParityMin (1 : Matrix (Fin s) (Fin s) ℝ) (fun _ : Fin s => (1 : Fin 2)) n) ∧
    (∀ e : Fin s → Fin 2,
      (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ))))
        = ∏ i : Fin s,
            (1 + Complex.exp (-Real.pi * Complex.I * ((e i : ℕ) : ℂ)))) ∧
    (∀ e : Fin s → Fin 2,
      ((∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))) ≠ 0 ↔ e = 0)) ∧
    (Finset.univ.filter (fun e : Fin s → Fin 2 =>
      (∑ n ∈ cubeShell s, Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin s, (((e i : ℕ) : ℝ) / 2) * (n i : ℝ)))) ≠ 0)).card = 1 :=
  ⟨cubeShell_iff_isParityMin s, cubeShell_charSum s, cubeShell_charSum_ne_zero_iff s,
    cubeShell_nonvanishing_card s⟩

theorem refute_H2_plus_diag_Cq_blockHKZ (k q : ℕ) (hq : 1 ≤ q) :
    (blockHKZ k).PosDef ∧
    (∀ n : Fin (2 * k) → ℤ, n ≠ 0 →
      1 ≤ qf (blockHKZ k) (fun j => (n j : ℝ))) ∧
    (blockShell k).card = 2 ^ k ∧
    (∀ n : Fin (2 * k) → ℤ, n ∈ blockShell k ↔
      IsParityMin (blockHKZ k) (fun _ : Fin (2 * k) => (1 : Fin 2)) n) ∧
    (∀ e : Fin (2 * k) → Fin 2, ∀ m : Fin q,
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ))))
        = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m.val : ℂ) / (q : ℂ)) *
          ∏ i : Fin k,
            (Complex.exp (-Real.pi * Complex.I * ((e (blockIdx0 k i) : ℕ) : ℂ)) +
             Complex.exp (-Real.pi * Complex.I * ((e (blockIdx1 k i) : ℕ) : ℂ)))) ∧
    (∀ e : Fin (2 * k) → Fin 2, ∀ m : Fin q,
      ((∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((e j : ℕ) : ℝ) / 2 + (m.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0
        ↔ ∀ i : Fin k, e (blockIdx0 k i) = e (blockIdx1 k i))) ∧
    (Finset.univ.filter (fun p : (Fin (2 * k) → Fin 2) × Fin q =>
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((p.1 j : ℕ) : ℝ) / 2 + (p.2.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0)).card
        = 2 ^ k * q ∧
    (((Finset.univ.filter (fun p : (Fin (2 * k) → Fin 2) × Fin q =>
      (∑ n ∈ blockShell k, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin (2 * k),
          (((p.1 j : ℕ) : ℝ) / 2 + (p.2.val : ℝ) / (q : ℝ)) * (n j : ℝ)))) ≠ 0)).card : ℝ) /
      (Fintype.card ((Fin (2 * k) → Fin 2) × Fin q) : ℝ)) = (2 : ℝ) ^ (-(k : ℤ)) :=
  ⟨blockHKZ_posDef k, blockHKZ_lambda1_ge_one k, card_blockShell k,
    mem_blockShell_iff_isParityMin k, blockShell_charSum k q,
    blockShell_charSum_ne_zero_iff k q, blockShell_nonvanishing_card k q,
    blockShell_nonvanishing_fraction k q hq⟩

#print axioms chebotarev_sparse_nonvanishing
#print axioms tie_free_SPD_cyclic_subgroup_ge_half
#print axioms binary_box_explicit_cyclic_subgroup_ge_half
#print axioms voronoi_parity_shell_mod2_injective
#print axioms voronoi_parity_diff_mem_L2
#print axioms odd_prime_not_dvd_L2_nonzero
#print axioms Yv_parityMin_iff
#print axioms universal_subgroup_card_ge_two_pow
#print axioms refute_H2_identity
#print axioms refute_H2_plus_diag_Cq_blockHKZ

end ClosedOrbitDupLean4
