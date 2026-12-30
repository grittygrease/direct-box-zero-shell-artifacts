import Mathlib

/-!
# Padé–Hankel nonsingularity over `F[X]`: `hankelDet ≠ 0`, degree bounds,
# explicit counterexamples and Schwartz–Zippel redraw bounds (`v7`)

Standalone `v7` module for `DbSp2sBridges` (complete kernel-checked proofs, no
placeholders; only the standard Mathlib foundations `propext`, `Classical.choice`,
`Quot.sound`).

The old `DbSp2s.UnprovedConjectures.PadeNonsingularityConjecture` asked for
`IsUnit (hankelDet K a)` over `F[X]`. Over a field `F`, a polynomial is a unit iff it
is a nonzero constant (`Polynomial.isUnit_iff`), so the old schema is **strictly false**
for every determinant of positive degree: `not_isUnit_hankelDet_of_pos_deg` proves
`¬ IsUnit P` whenever `0 < P.natDegree`. The exact condition is instead
`hankelDet K a ≠ 0`: over the integral domain `F[X]` this is equivalent to the
homogeneous Padé system `H_K q = 0` having only the trivial solution
(`hankelDet_poly_ne_zero_iff`) and to injectivity of `mulVec`
(`hankelDet_poly_ne_zero_iff_injective`), i.e. nonsingularity over the fraction
field `F(X)`.

Contents:
1. `hankelMatrix`, `hankelDet`, evaluation commutation `eval_hankelDet`,
   `hankelDet_poly_ne_zero_iff` / injectivity form, and the `¬ IsUnit` disproof of
   the old schema over `F[X]`, with explicit `ZMod p` and `ℂ` instantiations.
2. Exact polynomial degree bounds: uniform `natDegree_hankelDet_le` (`≤ K * D`) and
   linear-index `natDegree_hankelDet_le_linear` (`≤ K * c₀ + c₁ * K * (K - 1)`),
   plus the Paper 25 consolidated tuple `(K, B, m_fac, m_net, M_inf)` bound
   `hankel_degree_paper25_bound`.
3. Explicit singular counterexamples and nonsingular families:
   - `rank1_pencil_hankelDet_eq_zero`: geometric/rank-1 pencil `a m = c * r ^ m`
     (including `a m = λ_cd ^ m`) has `hankelDet = 0` identically for `K ≥ 2`;
   - `sparse_pencil_hankelDet`: the true exact computation for `a 0 = 1, a K = 1`
     (`φ(t) = 1 + t^K`) in the **0-based** block `H_K(a)_{i,j} = a_{i+j}`:
     `hankelDet K a = (-1)^((K-1)(K-2)/2)` (a unit, **not** zero).  This is NOT
     the `[K/2 / K/2]` Padé denominator block — see section 5 below!
   - `shifted_hankel_det`: `a m = [m = K - 1] • X` gives exactly
     `hankelDet K a = ± X^K` (`natDegree = K` exactly, unconditionally nonzero);
   - `vandermonde_hankelMatrix_eq` / `vandermonde_hankel_det`:
     `H_K = Vᵀ * diagonal w * V` and
     `det H_K = (∏ l, w l) * (∏ i < j, (r j - r i))²`, hence `hankelDet ≠ 0`
     for nonzero weights and injective `r`, including `r l = C (l.val) + X`.
4. Schwartz–Zippel / root-counting redraw bound over any finite `S_good ⊆ F`:
   `bad_lambda_card_le`, `schwartz_zippel_redraw_prob_le`, and the chained
   `pade_hankel_redraw_prob_le` for `H i = hankelDet K (a i)`.
5. (`v8` audit fix) Shifted `[m/d]` Padé denominator block
   `shiftedHankelMatrix m d a i j := a (m - d + 1 + i.val + j.val)`:
   - Proves `shiftedHankelDet (K / 2) (K / 2) (1 + t^K) = 0` for all even `K ≥ 4`
     (matching the Padé denominator block indexing) and the valuation-invariance
     degree lower bound `K ≤ max P.natDegree Q.natDegree` for all `K ≥ 2`.
   - Instantiates both singular degenerate `[CD]` pencils and unconditional
     nonsingular 2-column / shifted linear-in-`λ_cd` and Vandermonde-shifted
     `[CD]` pencils over `(ZMod p)[X]`, eliminating `hH` in
     `shifted_pade_hankel_eval_redraw_prob_le`.
-/

namespace DbSp2sBridges.PadeHankelV7

open Matrix Polynomial
open scoped BigOperators

noncomputable section

/-! ## 1. Polynomial Hankel determinant, evaluation and the `≠ 0` condition -/

/-- The `K × K` Hankel matrix `H_K(a)_{i,j} = a_{i+j}` over any type `R`. -/
def hankelMatrix {R : Type*} (K : ℕ) (a : ℕ → R) : Matrix (Fin K) (Fin K) R :=
  fun i j => a (i.val + j.val)

@[simp] lemma hankelMatrix_apply {R : Type*} (K : ℕ) (a : ℕ → R) (i j : Fin K) :
    hankelMatrix K a i j = a (i.val + j.val) := rfl

/-- The Hankel determinant `H_K(a) = det (a_{i+j})_{0 ≤ i, j < K}`. -/
def hankelDet {R : Type*} [CommRing R] (K : ℕ) (a : ℕ → R) : R :=
  (hankelMatrix K a).det

/-- Exact `K = 1` Hankel determinant: `H₁(a) = a₀`. -/
theorem hankelDet_one {R : Type*} [CommRing R] (a : ℕ → R) : hankelDet 1 a = a 0 := by
  rw [hankelDet, Matrix.det_unique]
  simp [hankelMatrix_apply]

/-- Exact `K = 2` Hankel determinant: `H₂(a) = a₀ a₂ - a₁²`. -/
theorem hankelDet_two {R : Type*} [CommRing R] (a : ℕ → R) :
    hankelDet 2 a = a 0 * a 2 - a 1 ^ 2 := by
  rw [hankelDet, Matrix.det_fin_two]
  simp [hankelMatrix_apply]
  ring

/-- Symmetry of every Hankel matrix: `H_K(a)ᵀ = H_K(a)`. -/
theorem hankelMatrix_transpose {R : Type*} (K : ℕ) (a : ℕ → R) :
    (hankelMatrix K a)ᵀ = hankelMatrix K a := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.transpose_apply, hankelMatrix_apply]
  rw [Nat.add_comm]

/-- Evaluation commutes with the Hankel determinant: for any `x : R`,
`eval x (H_K(a)) = det (eval x (a_{i+j}))`.  This is why
`hankelDet K a ≠ 0` is a polynomial identity in the parameter `λ_cd`: its
vanishing locus is exactly the set of `λ` where the numerical Hankel matrix of
the evaluated coefficients is singular. -/
theorem eval_hankelDet {R : Type*} [CommRing R] (K : ℕ) (a : ℕ → R[X]) (x : R) :
    (hankelDet K a).eval x = hankelDet K (fun m => (a m).eval x) := by
  change (Polynomial.evalRingHom x) (hankelMatrix K a).det = _
  rw [RingHom.map_det]
  rfl

/-- **Exact nonsingularity condition over `F[X]`**:
`hankelDet K a ≠ 0` iff the homogeneous Padé system `H_K q = 0` over `F[X]` has
only the trivial solution `q = 0`.  Unlike the old `IsUnit (hankelDet K a)` schema,
this does not force the determinant to be a constant. -/
theorem hankelDet_poly_ne_zero_iff {F : Type*} [Field F] (K : ℕ) (a : ℕ → F[X]) :
    hankelDet K a ≠ 0 ↔
      ∀ q : Fin K → F[X], (hankelMatrix K a).mulVec q = 0 → q = 0 := by
  constructor
  · intro h q hq
    exact Matrix.eq_zero_of_mulVec_eq_zero (M := hankelMatrix K a) h hq
  · intro h hdet
    obtain ⟨v, hv, hv0⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := hankelMatrix K a)).mpr hdet
    exact hv (h v hv0)

/-- Equivalent injectivity form of `hankelDet_poly_ne_zero_iff`. -/
theorem hankelDet_poly_ne_zero_iff_injective {F : Type*} [Field F] (K : ℕ)
    (a : ℕ → F[X]) :
    hankelDet K a ≠ 0 ↔ Function.Injective (hankelMatrix K a).mulVec := by
  constructor
  · intro h
    exact Matrix.mulVec_injective_of_det_ne_zero h
  · intro h
    rw [hankelDet_poly_ne_zero_iff]
    intro q hq
    have h0 : (hankelMatrix K a).mulVec q = (hankelMatrix K a).mulVec 0 := by
      simpa using hq
    exact h h0

/-- Any nonconstant polynomial `P : F[X]` over a field `F` is not a unit. -/
theorem not_isUnit_of_pos_deg {F : Type*} [Field F] (P : F[X]) (hP : 0 < P.natDegree) :
    ¬ IsUnit P :=
  Polynomial.not_isUnit_of_natDegree_pos P hP

/-- **The old `IsUnit` schema is strictly false for every nonconstant Hankel
determinant**: if `0 < (hankelDet K a).natDegree`, then `IsUnit (hankelDet K a)` fails. -/
theorem not_isUnit_hankelDet_of_pos_deg {F : Type*} [Field F] (K : ℕ) (a : ℕ → F[X])
    (hdeg : 0 < (hankelDet K a).natDegree) : ¬ IsUnit (hankelDet K a) :=
  not_isUnit_of_pos_deg _ hdeg

/-- Any `IsUnit` determinant is in particular nonzero (the direction that survives
from the old schema to the new condition). -/
theorem hankelDet_ne_zero_of_isUnit {F : Type*} [Field F] (K : ℕ) (a : ℕ → F[X])
    (h : IsUnit (hankelDet K a)) : hankelDet K a ≠ 0 :=
  h.ne_zero

/-- Instantiation for `Polynomial (ZMod p)` (`p` prime). -/
theorem hankelDet_poly_ne_zero_iff_zmod {p : ℕ} [Fact p.Prime] (K : ℕ)
    (a : ℕ → (ZMod p)[X]) :
    hankelDet K a ≠ 0 ↔
      ∀ q : Fin K → (ZMod p)[X], (hankelMatrix K a).mulVec q = 0 → q = 0 :=
  hankelDet_poly_ne_zero_iff K a

/-- Instantiation for `Polynomial ℂ`. -/
theorem hankelDet_poly_ne_zero_iff_complex (K : ℕ) (a : ℕ → ℂ[X]) :
    hankelDet K a ≠ 0 ↔
      ∀ q : Fin K → ℂ[X], (hankelMatrix K a).mulVec q = 0 → q = 0 :=
  hankelDet_poly_ne_zero_iff K a

/-! ## 2. Explicit polynomial degree bounds on `deg_{λ_cd}(hankelDet K a)` -/

/-- **Uniform degree bound**: if all entries `a m` with `m < 2 K - 1` have
`natDegree ≤ D`, then `natDegree (hankelDet K a) ≤ K * D`.
Proof via the Leibniz formula `det = ∑_σ sign σ • ∏ i, a (σ i + i)` and
`Polynomial.natDegree_sum_le_of_forall_le` + `Polynomial.natDegree_prod_le`. -/
theorem natDegree_hankelDet_le {F : Type*} [CommRing F] (K D : ℕ) (a : ℕ → F[X])
    (ha : ∀ m < 2 * K - 1, (a m).natDegree ≤ D) :
    (hankelDet K a).natDegree ≤ K * D := by
  classical
  rw [hankelDet, Matrix.det_apply']
  simp only [hankelMatrix_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro σ _
  have hsign : (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]; simp
  calc ((↑↑(Equiv.Perm.sign σ) : F[X]) * ∏ i : Fin K, a ((σ i).val + i.val)).natDegree
      ≤ (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree
          + (∏ i : Fin K, a ((σ i).val + i.val)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin K, (a ((σ i).val + i.val)).natDegree := by
        gcongr
        · exact hsign.le
        · exact Polynomial.natDegree_prod_le Finset.univ (fun i : Fin K => a ((σ i).val + i.val))
    _ ≤ 0 + ∑ _i : Fin K, D := by
        gcongr with i _
        have hi := i.isLt
        have hsi := (σ i).isLt
        exact ha _ (by omega)
    _ = K * D := by
        simp

/-- Sum of the first `K` natural numbers: `∑_{i < K} i = K (K - 1) / 2`. -/
theorem sum_val_fin (K : ℕ) : (∑ i : Fin K, (i.val : ℕ)) = K * (K - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) K, Finset.sum_range_id]

/-- For every permutation `σ` of `Fin K`,
`∑_{i < K} ((σ i) + i) = K (K - 1)`. -/
theorem sum_val_fin_add_perm {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    (∑ i : Fin K, ((σ i).val + i.val)) = K * (K - 1) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin K, (σ i).val) = ∑ i : Fin K, (i.val : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin K => (i.val : ℕ))
  rw [h1, sum_val_fin K]
  have hev : Even (K * (K - 1)) := Nat.even_mul_pred_self K
  have h2 := Nat.two_mul_div_two_of_even hev
  omega

/-- **Linear-index degree bound**: if `(a m).natDegree ≤ c₀ + c₁ * m` for all
`m < 2 K - 1`, then `natDegree (hankelDet K a) ≤ K * c₀ + c₁ * K * (K - 1)`.
The proof uses `∑ i : Fin K, ((σ i).val + i.val) = K * (K - 1)` for every `σ`. -/
theorem natDegree_hankelDet_le_linear {F : Type*} [CommRing F] (K c0 c1 : ℕ)
    (a : ℕ → F[X])
    (ha : ∀ m < 2 * K - 1, (a m).natDegree ≤ c0 + c1 * m) :
    (hankelDet K a).natDegree ≤ K * c0 + c1 * K * (K - 1) := by
  classical
  rw [hankelDet, Matrix.det_apply']
  simp only [hankelMatrix_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro σ _
  have hsign : (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]; simp
  calc ((↑↑(Equiv.Perm.sign σ) : F[X]) * ∏ i : Fin K, a ((σ i).val + i.val)).natDegree
      ≤ (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree
          + (∏ i : Fin K, a ((σ i).val + i.val)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin K, (a ((σ i).val + i.val)).natDegree := by
        gcongr
        · exact hsign.le
        · exact Polynomial.natDegree_prod_le Finset.univ (fun i : Fin K => a ((σ i).val + i.val))
    _ ≤ 0 + ∑ i : Fin K, (c0 + c1 * ((σ i).val + i.val)) := by
        gcongr with i _
        have hi := i.isLt
        have hsi := (σ i).isLt
        exact ha _ (by omega)
    _ = K * c0 + c1 * K * (K - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_val_fin_add_perm σ, zero_add, Nat.cast_id]
        rw [Nat.mul_assoc c1 K (K - 1)]

/-- **Paper 25 consolidated parameter tuple** `(K, B, m_fac, m_net, M_inf)`:
`K` is the Hankel size, `B` the box budget, `m_fac` the factorial/denominator
contribution, `m_net` the linear per-index net slope, and `M_inf` the
pole-at-infinity contribution. -/
structure Paper25Params where
  K : ℕ
  B : ℕ
  m_fac : ℕ
  m_net : ℕ
  M_inf : ℕ

namespace Paper25Params

/-- Exact per-entry degree cap at coefficient index `m`:
`D_entry(m) = B + m_fac + m_net * m + M_inf`. -/
def Dentry (P : Paper25Params) (m : ℕ) : ℕ :=
  P.B + P.m_fac + P.m_net * m + P.M_inf

/-- Uniform per-entry cap over the Hankel window `m < 2 K - 1`:
`D_max = B + m_fac + m_net * (2 K - 1) + M_inf`. -/
def Dmax (P : Paper25Params) : ℕ :=
  P.B + P.m_fac + P.m_net * (2 * P.K - 1) + P.M_inf

/-- Every per-entry cap inside the Hankel window is bounded by `D_max`. -/
theorem Dentry_le_Dmax (P : Paper25Params) {m : ℕ} (hm : m < 2 * P.K - 1) :
    P.Dentry m ≤ P.Dmax := by
  unfold Dentry Dmax
  have h := Nat.mul_le_mul_left P.m_net hm.le
  omega

end Paper25Params

/-- **Paper 25 consolidated Hankel degree bound** (linear-in-index form):
if `(a m).natDegree ≤ D_entry(m) = B + m_fac + m_net * m + M_inf` for all
`m < 2 K - 1`, then
`deg_{λ_cd}(H_K) ≤ K * (B + m_fac + M_inf) + m_net * K * (K - 1)`.
In particular, with the uniform cap `D_max` this is bounded by `K * D_max`. -/
theorem hankel_degree_paper25_bound {F : Type*} [CommRing F] (P : Paper25Params)
    (a : ℕ → F[X])
    (ha : ∀ m < 2 * P.K - 1, (a m).natDegree ≤ P.Dentry m) :
    (hankelDet P.K a).natDegree
      ≤ P.K * (P.B + P.m_fac + P.M_inf) + P.m_net * P.K * (P.K - 1) := by
  refine natDegree_hankelDet_le_linear P.K (P.B + P.m_fac + P.M_inf) P.m_net a ?_
  intro m hm
  have h := ha m hm
  unfold Paper25Params.Dentry at h
  omega

/-- **Paper 25 uniform version**: with the consolidated cap
`D_max = B + m_fac + m_net * (2 K - 1) + M_inf`,
`deg_{λ_cd}(H_K) ≤ K * D_max`. -/
theorem hankel_degree_paper25_uniform_bound {F : Type*} [CommRing F] (P : Paper25Params)
    (a : ℕ → F[X])
    (ha : ∀ m < 2 * P.K - 1, (a m).natDegree ≤ P.Dmax) :
    (hankelDet P.K a).natDegree ≤ P.K * P.Dmax :=
  natDegree_hankelDet_le P.K P.Dmax a ha

/-- Specialization of the uniform degree bound to `(ZMod p)[X]` (any `p`). -/
theorem natDegree_hankelDet_le_zmod (p : ℕ) (K D : ℕ) (a : ℕ → (ZMod p)[X])
    (ha : ∀ m < 2 * K - 1, (a m).natDegree ≤ D) :
    (hankelDet K a).natDegree ≤ K * D :=
  natDegree_hankelDet_le K D a ha

/-- Specialization of the uniform degree bound to `ℂ[X]`. -/
theorem natDegree_hankelDet_le_complex (K D : ℕ) (a : ℕ → ℂ[X])
    (ha : ∀ m < 2 * K - 1, (a m).natDegree ≤ D) :
    (hankelDet K a).natDegree ≤ K * D :=
  natDegree_hankelDet_le K D a ha

/-! ## 3. Explicit singular pencil counterexample vs. explicit nonsingular families -/

/-- **Rank-1 / geometric-series pencil is identically singular**:
for any `K ≥ 2` and any `c, r : R` (any commutative ring),
`a m = c * r ^ m` gives `hankelDet K a = 0`.
Indeed row `i` is `r^i • row 0`; eliminating row `1` via
`Matrix.det_updateRow_add_smul_self` leaves a zero row. -/
theorem rank1_pencil_hankelDet_eq_zero {R : Type*} [CommRing R] {K : ℕ} (hK : 2 ≤ K)
    (c r : R) : hankelDet K (fun m => c * r ^ m) = 0 := by
  classical
  let M := hankelMatrix K (fun m => c * r ^ m)
  let i1 : Fin K := ⟨1, by omega⟩
  let i0 : Fin K := ⟨0, by omega⟩
  have hne : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i1, i0] at this
  have hrow : M i1 = r • M i0 := by
    funext j
    simp only [M, hankelMatrix_apply, i1, i0, Pi.smul_apply, smul_eq_mul]
    rw [show (1 : ℕ) + j.val = 1 + j.val from rfl, pow_add, pow_one]
    ring
  have hupd : M.updateRow i1 (M i1 + (-r) • M i0) = M.updateRow i1 0 := by
    rw [hrow, ← add_smul]
    simp
  have hstep : (M.updateRow i1 (M i1 + (-r) • M i0)).det = M.det :=
    Matrix.det_updateRow_add_smul_self M hne (-r)
  have hzero : (M.updateRow i1 (M i1 + (-r) • M i0)).det = 0 := by
    rw [hupd]
    exact Matrix.det_eq_zero_of_row_eq_zero i1 (fun j => by simp [Matrix.updateRow_self])
  rw [hankelDet]
  change M.det = 0
  rw [← hstep, hzero]

/-- The `λ_cd`-power pencil (`c = 1`) is identically singular for `K ≥ 2`:
`a m = λ_cd ^ m` gives `hankelDet K a = 0` for every `λ_cd`. -/
theorem lambda_pencil_hankelDet_eq_zero {R : Type*} [CommRing R] {K : ℕ} (hK : 2 ≤ K)
    (lam : R) : hankelDet K (fun m => lam ^ m) = 0 := by
  simpa using rank1_pencil_hankelDet_eq_zero hK (1 : R) lam

/-- The `n × n` anti-diagonal matrix with `1`s on `i + j = n - 1`. -/
def antiDiagMat (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val + j.val = n - 1 then (1 : R) else 0

/-- Arithmetic identity for the anti-diagonal determinant recursion:
`n + n (n - 1) / 2 = (n + 1) n / 2`. -/
lemma exp_antiDiag (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have h2 := Nat.two_mul_div_two_of_even hev
  have hev2 : Even ((n + 1) * n) := by
    simpa [Nat.mul_comm] using Nat.even_mul_succ_self n
  have h3 := Nat.two_mul_div_two_of_even hev2
  have h4 : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ m => simp [Nat.succ_mul]; ring
  omega

/-- Exact determinant of the anti-diagonal matrix:
`det (antiDiagMat n R) = (-1) ^ (n (n - 1) / 2)` over any commutative ring. -/
lemma det_antiDiag (n : ℕ) (R : Type*) [CommRing R] :
    (antiDiagMat n R).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp [antiDiagMat]
  | succ n ih =>
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (Fin.last n)]
      · have hA0 : antiDiagMat (n + 1) R 0 (Fin.last n) = 1 := by
          simp [antiDiagMat, Fin.val_last]
        have hsub : (antiDiagMat (n + 1) R).submatrix Fin.succ (Fin.last n).succAbove
            = antiDiagMat n R := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.submatrix_apply, antiDiagMat, Matrix.of_apply,
            Fin.succAbove_last_apply, Fin.val_succ, Fin.val_castSucc]
          have htarget : (n + 1) - 1 = n := by omega
          simp only [htarget]
          have hiff : ((i.val + 1) + j.val = n) ↔ (i.val + j.val = n - 1) := by omega
          simp only [hiff]
        rw [hA0, hsub, ih, mul_one]
        simp only [Fin.val_last]
        have hpow : (-1 : R) ^ n * (-1) ^ (n * (n - 1) / 2)
            = (-1) ^ (n + n * (n - 1) / 2) := by rw [← pow_add]
        rw [hpow, exp_antiDiag n]
        simp
      · intro j _ hj
        have hne : j.val ≠ n := by
          intro h
          exact hj (Fin.ext (by simpa using h))
        have htarget : (n + 1) - 1 = n := by omega
        simp [antiDiagMat, zero_add, htarget, hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim

/-- **Exact sparse-pencil computation for `φ(t) = 1 + t^K`** (`a 0 = 1, a K = 1`,
all other coefficients `0`, i.e. the coefficient sequence of `1 + t^K mod t^{K+1}`):
`hankelDet K a = (-1) ^ ((K - 1) (K - 2) / 2)` for every `K`.
This is a unit (`± 1`), hence **never zero** for the **0-based** block
`H_K(a)_{i,j} = a_{i+j}` (e.g. `K = 2` gives `1`, `K = 3` gives `-1`).
**Audit note (`v8`):** the `[K/2 / K/2]` Padé denominator block instead uses
`shiftedHankelMatrix (K/2) (K/2) a`, where `1 + t^K` IS identically singular
for all even `K ≥ 4` — see `shiftedHankelDet_sparse_zero` in Section 5. -/
theorem sparse_pencil_hankelDet {R : Type*} [CommRing R] (K : ℕ) :
    hankelDet K (fun m => (if m = 0 then (1 : R) else 0) + (if m = K then 1 else 0))
      = (-1 : R) ^ ((K - 1) * (K - 2) / 2) := by
  classical
  cases K with
  | zero => simp [hankelDet]
  | succ n =>
      rw [hankelDet, Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · have h00 : hankelMatrix (n + 1)
            (fun m => (if m = 0 then (1 : R) else 0) + (if m = n + 1 then 1 else 0)) 0 0 = 1 := by
          simp [hankelMatrix_apply]
        have hsub : (hankelMatrix (n + 1)
              (fun m => (if m = 0 then (1 : R) else 0) + (if m = n + 1 then 1 else 0))).submatrix
              Fin.succ (0 : Fin (n + 1)).succAbove = antiDiagMat n R := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.submatrix_apply, hankelMatrix_apply, Fin.succAbove_zero,
            Fin.val_succ, antiDiagMat, Matrix.of_apply]
          have hiff : ((i.val + 1) + (j.val + 1) = n + 1) ↔ (i.val + j.val = n - 1) := by
            omega
          by_cases h : i.val + j.val = n - 1
          · simp [h, hiff.mpr h]
          · have h' : (i.val + 1) + (j.val + 1) ≠ n + 1 := fun hh => h (hiff.mp hh)
            simp [h, h']
        rw [Fin.val_zero, pow_zero, one_mul, h00, one_mul, hsub, det_antiDiag]
        congr 2
      · intro j _ hj
        have hjlt : j.val ≠ n + 1 := by have := j.isLt; omega
        simp [hj, hjlt]
      · intro h
        exact (h (Finset.mem_univ _)).elim

/-- Explicit `K = 2` evaluation of the sparse `1 + t^K` pencil: `H₂ = 1`. -/
theorem sparse_pencil_hankelDet_two {R : Type*} [CommRing R] :
    hankelDet 2 (fun m => (if m = 0 then (1 : R) else 0) + (if m = 2 then 1 else 0)) = 1 := by
  rw [sparse_pencil_hankelDet]
  norm_num

/-- Explicit `K = 3` evaluation of the sparse `1 + t^K` pencil: `H₃ = -1`. -/
theorem sparse_pencil_hankelDet_three {R : Type*} [CommRing R] :
    hankelDet 3 (fun m => (if m = 0 then (1 : R) else 0) + (if m = 3 then 1 else 0)) = -1 := by
  rw [sparse_pencil_hankelDet]
  norm_num

/-- The sparse `1 + t^K` Hankel determinant is always a unit (`± 1`), hence nonzero. -/
theorem sparse_pencil_hankelDet_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (K : ℕ) :
    hankelDet K (fun m => (if m = 0 then (1 : R) else 0) + (if m = K then 1 else 0)) ≠ 0 := by
  rw [sparse_pencil_hankelDet]
  exact ((isUnit_one.neg : IsUnit (-1 : R)).pow _).ne_zero

/-- **Shifted anti-diagonal pencil**: for `a m = [m = K - 1] • X` in `F[X]`,
the Hankel matrix is `X` times the permutation matrix of `Fin.revPerm`, hence
`hankelDet K a = Perm.sign Fin.revPerm • X^K` (exactly `± X^K`). -/
theorem shifted_hankel_det {F : Type*} [CommRing F] (K : ℕ) :
    hankelDet K (fun m => if m = K - 1 then (Polynomial.X : F[X]) else 0)
      = (↑↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) : F[X]) * Polynomial.X ^ K := by
  have hmat : hankelMatrix K (fun m => if m = K - 1 then (Polynomial.X : F[X]) else 0)
      = (Polynomial.X : F[X]) •
          (Equiv.Perm.permMatrix (F[X]) (Fin.revPerm : Equiv.Perm (Fin K))) := by
    refine Matrix.ext fun i j => ?_
    simp only [hankelMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hperm : (Equiv.Perm.permMatrix (F[X]) (Fin.revPerm : Equiv.Perm (Fin K))) i j
        = if j = Fin.revPerm i then (1 : F[X]) else 0 := by
      rw [Equiv.Perm.permMatrix]
      have h := PEquiv.toMatrix_toPEquiv_apply (f := (Fin.revPerm : Equiv.Perm (Fin K)))
        (α := F[X]) i
      rw [h]
      simp [Pi.single_apply]
    rw [hperm]
    have hiff : (i.val + j.val = K - 1) ↔ (j = Fin.revPerm i) := by
      rw [Fin.revPerm_apply]
      constructor
      · intro h
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_rev] at this
        omega
    by_cases h : i.val + j.val = K - 1
    · have h2 : j = Fin.revPerm i := hiff.mp h
      simp only [h, ↓reduceIte]
      simp only [h2, ↓reduceIte, mul_one]
    · have h2 : j ≠ Fin.revPerm i := fun hh => h (hiff.mpr hh)
      simp only [h, ↓reduceIte]
      simp only [h2, ↓reduceIte, mul_zero]
  rw [hankelDet, hmat, Matrix.det_smul, Matrix.det_permutation, Fintype.card_fin, mul_comm]

/-- The shifted pencil `a m = [m = K - 1] • X` is unconditionally nonsingular in
`F[X]` over any field `F` (including `ZMod p` and `ℂ`). -/
theorem shifted_hankel_det_ne_zero {F : Type*} [Field F] (K : ℕ) :
    hankelDet K (fun m => if m = K - 1 then (Polynomial.X : F[X]) else 0) ≠ 0 := by
  rw [shifted_hankel_det]
  apply mul_ne_zero
  · rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) with h | h
    · rw [h]; simp only [Units.val_one, Int.cast_one]; exact isUnit_one.ne_zero
    · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact (isUnit_one.neg : IsUnit (-1 : F[X])).ne_zero
  · exact pow_ne_zero K Polynomial.X_ne_zero

/-- The shifted pencil has degree **exactly `K`** in `X`. -/
theorem natDegree_shifted_hankel_det {F : Type*} [Field F] (K : ℕ) :
    (hankelDet K (fun m => if m = K - 1 then (Polynomial.X : F[X]) else 0)).natDegree = K := by
  rw [shifted_hankel_det]
  have hsign_unit : IsUnit (↑↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) : F[X]) := by
    rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) with h | h
    · rw [h]; simp only [Units.val_one, Int.cast_one]; exact isUnit_one
    · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact isUnit_one.neg
  have hsign_deg : (↑↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) : F[X]).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hsign_unit
  have hx : (Polynomial.X : F[X]) ^ K ≠ 0 := pow_ne_zero K Polynomial.X_ne_zero
  rw [Polynomial.natDegree_mul hsign_unit.ne_zero hx, hsign_deg, Polynomial.natDegree_X_pow]
  simp

/-- Shifted pencil over `(ZMod p)[X]`: nonzero, degree exactly `K`. -/
theorem shifted_hankel_det_ne_zero_zmod {p : ℕ} [Fact p.Prime] (K : ℕ) :
    hankelDet K (fun m => if m = K - 1 then (Polynomial.X : (ZMod p)[X]) else 0) ≠ 0 :=
  shifted_hankel_det_ne_zero K

/-- Shifted pencil over `ℂ[X]`: nonzero, degree exactly `K`. -/
theorem shifted_hankel_det_ne_zero_complex (K : ℕ) :
    hankelDet K (fun m => if m = K - 1 then (Polynomial.X : ℂ[X]) else 0) ≠ 0 :=
  shifted_hankel_det_ne_zero K

/-- Shifted pencil over `(ZMod p)[X]` has `natDegree = K`. -/
theorem natDegree_shifted_hankel_det_zmod {p : ℕ} [Fact p.Prime] (K : ℕ) :
    (hankelDet K (fun m => if m = K - 1 then (Polynomial.X : (ZMod p)[X]) else 0)).natDegree = K :=
  natDegree_shifted_hankel_det K

/-- Shifted pencil over `ℂ[X]` has `natDegree = K`. -/
theorem natDegree_shifted_hankel_det_complex (K : ℕ) :
    (hankelDet K (fun m => if m = K - 1 then (Polynomial.X : ℂ[X]) else 0)).natDegree = K :=
  natDegree_shifted_hankel_det K

/-- The discrete geometric moment sequence `a m = ∑ l, w l * (r l) ^ m`. -/
def geometricMoment {R : Type*} [CommRing R] (K : ℕ) (w r : Fin K → R) : ℕ → R :=
  fun m => ∑ l : Fin K, w l * (r l) ^ m

/-- **Exact Vandermonde–Hankel factorization**:
`H_K(a) = Vᵀ * diagonal w * V` with `V = Matrix.vandermonde r`. -/
theorem vandermonde_hankelMatrix_eq {R : Type*} [CommRing R] (K : ℕ) (w r : Fin K → R) :
    hankelMatrix K (geometricMoment K w r) =
      (Matrix.vandermonde r)ᵀ * Matrix.diagonal w * Matrix.vandermonde r := by
  refine Matrix.ext fun i j => ?_
  simp only [hankelMatrix_apply, geometricMoment]
  calc (∑ l : Fin K, w l * r l ^ (i.val + j.val))
      = ∑ l : Fin K, (∑ k : Fin K, (r k ^ i.val) * (if k = l then w k else 0)) * (r l ^ j.val) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single l]
          · simp [pow_add]
            ring
          · intro k _ hkl
            simp [hkl]
          · intro hl
            exact (hl (Finset.mem_univ l)).elim
    _ = ((Matrix.vandermonde r)ᵀ * Matrix.diagonal w * Matrix.vandermonde r) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
            Matrix.diagonal_apply]

/-- **Exact Vandermonde–Hankel determinant formula**:
`det H_K = (∏ l, w l) * (∏ i < j, (r j - r i)) ^ 2`. -/
theorem vandermonde_hankel_det {R : Type*} [CommRing R] (K : ℕ) (w r : Fin K → R) :
    hankelDet K (geometricMoment K w r)
      = (∏ l : Fin K, w l) *
          (∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (r j - r i)) ^ 2 := by
  rw [hankelDet, vandermonde_hankelMatrix_eq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_vandermonde]
  ring

/-- **Unconditional nonsingularity of the Vandermonde–Hankel family** over any
integral domain (including every field `F`, `ZMod p`, `ℂ`, and `F[X]`):
if all weights `w l` are nonzero and `r` is injective, then `hankelDet K a ≠ 0`. -/
theorem vandermonde_hankel_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] (K : ℕ)
    (w r : Fin K → R) (hw : ∀ l, w l ≠ 0) (hr : Function.Injective r) :
    hankelDet K (geometricMoment K w r) ≠ 0 := by
  rw [vandermonde_hankel_det]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => hw l) (pow_ne_zero 2 ?_)
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hr h)

/-- Concrete `ℂ[X]` Vandermonde family: `r l = C (l.val : ℂ) + X`,
`a m = ∑ l, w l * (C (l.val) + X) ^ m`, with all `w l ≠ 0`, has
`hankelDet K a ≠ 0`. -/
theorem vandermonde_hankel_X_add_ne_zero_complex (K : ℕ) (w : Fin K → ℂ[X])
    (hw : ∀ l, w l ≠ 0) :
    hankelDet K (geometricMoment K w
      (fun l : Fin K => Polynomial.C (l.val : ℂ) + Polynomial.X)) ≠ 0 := by
  refine vandermonde_hankel_det_ne_zero K w _ hw ?_
  intro l₁ l₂ h
  have hc : Polynomial.C (l₁.val : ℂ) = Polynomial.C (l₂.val : ℂ) := by
    have h' := congrArg (fun p : ℂ[X] => p - Polynomial.X) h
    simpa using h'
  have hcast : (l₁.val : ℂ) = (l₂.val : ℂ) := Polynomial.C_injective hc
  exact Fin.ext (Nat.cast_injective hcast)

/-- Concrete `(ZMod p)[X]` Vandermonde family (with `K ≤ p` so the `K` residues
`l.val` are distinct): `r l = C (l.val : ZMod p) + X`, all `w l ≠ 0`, has
`hankelDet K a ≠ 0`. -/
theorem vandermonde_hankel_X_add_ne_zero_zmod {p : ℕ} [Fact p.Prime] (K : ℕ) (hK : K ≤ p)
    (w : Fin K → (ZMod p)[X]) (hw : ∀ l, w l ≠ 0) :
    hankelDet K (geometricMoment K w
      (fun l : Fin K => Polynomial.C (l.val : ZMod p) + Polynomial.X)) ≠ 0 := by
  refine vandermonde_hankel_det_ne_zero K w _ hw ?_
  intro l₁ l₂ h
  have hc : Polynomial.C (l₁.val : ZMod p) = Polynomial.C (l₂.val : ZMod p) := by
    have h' := congrArg (fun q : (ZMod p)[X] => q - Polynomial.X) h
    simpa using h'
  have hcast : (l₁.val : ZMod p) = (l₂.val : ZMod p) := Polynomial.C_injective hc
  have hlt1 : l₁.val < p := lt_of_lt_of_le l₁.isLt hK
  have hlt2 : l₂.val < p := lt_of_lt_of_le l₂.isLt hK
  have hv : (l₁.val : ZMod p).val = (l₂.val : ZMod p).val := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

/-- Concrete `ZMod p` (field-level) Vandermonde family:
`r l = (l.val : ZMod p)` is injective for `K ≤ p`, weights nonzero, hence
`hankelDet K a ≠ 0` in `ZMod p`. -/
theorem vandermonde_hankel_det_ne_zero_zmod {p : ℕ} [Fact p.Prime] (K : ℕ) (hK : K ≤ p)
    (w : Fin K → ZMod p) (hw : ∀ l, w l ≠ 0) :
    hankelDet K (geometricMoment K w (fun l : Fin K => (l.val : ZMod p))) ≠ 0 := by
  refine vandermonde_hankel_det_ne_zero K w _ hw ?_
  intro l₁ l₂ h
  have hlt1 : l₁.val < p := lt_of_lt_of_le l₁.isLt hK
  have hlt2 : l₂.val < p := lt_of_lt_of_le l₂.isLt hK
  have hv : (l₁.val : ZMod p).val = (l₂.val : ZMod p).val := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

/-! ## 4. Schwartz–Zippel / root-counting redraw bound -/

/-- **Bad-`λ` cardinality bound**: for nonzero polynomials `H i : F[X]` of degree
at most `D` (`i : Fin n_bases`) and any finite `S_good ⊆ F`,
`|{λ ∈ S_good : ∃ i, H i(λ) = 0}| ≤ n_bases * D`.
Proof: union bound over the `n_bases` root sets and `card_roots'`. -/
theorem bad_lambda_card_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (n_bases D : ℕ) (H : Fin n_bases → F[X])
    (hH : ∀ i, H i ≠ 0) (hdeg : ∀ i, (H i).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)).card : ℝ)
      ≤ (n_bases : ℝ) * (D : ℝ) := by
  classical
  let Z : Fin n_bases → Finset F := fun i => S_good.filter (fun lam => (H i).eval lam = 0)
  have hsub : S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)
      ⊆ Finset.univ.biUnion Z := by
    intro lam hlam
    simp only [Finset.mem_filter] at hlam
    obtain ⟨hS, i, hi⟩ := hlam
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [Z, hS, hi]⟩
  have hcard : (S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)).card
      ≤ ∑ i : Fin n_bases, (Z i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hZi : ∀ i : Fin n_bases, (Z i).card ≤ D := by
    intro i
    have hZsub : Z i ⊆ (H i).roots.toFinset := by
      intro lam hlam
      simp only [Z, Finset.mem_filter] at hlam
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hH i)]
      exact hlam.2
    calc (Z i).card ≤ ((H i).roots.toFinset).card := Finset.card_le_card hZsub
      _ ≤ (H i).roots.card := Multiset.toFinset_card_le _
      _ ≤ (H i).natDegree := Polynomial.card_roots' _
      _ ≤ D := hdeg i
  have hsum : (∑ i : Fin n_bases, (Z i).card) ≤ ∑ _i : Fin n_bases, D :=
    Finset.sum_le_sum fun i _ => hZi i
  have hnat : (S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)).card
      ≤ n_bases * D := by
    calc _ ≤ ∑ i : Fin n_bases, (Z i).card := hcard
      _ ≤ ∑ _i : Fin n_bases, D := hsum
      _ = n_bases * D := by simp
  calc ((S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)).card : ℝ)
      ≤ ((n_bases * D : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (n_bases : ℝ) * (D : ℝ) := by push_cast; ring

/-- **Schwartz–Zippel redraw probability bound**: for nonempty `S_good`,
`|bad λ| / |S_good| ≤ n_bases * D / |S_good|`. -/
theorem schwartz_zippel_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (n_bases D : ℕ)
    (H : Fin n_bases → F[X]) (hH : ∀ i, H i ≠ 0) (hdeg : ∀ i, (H i).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases, (H i).eval lam = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * (D : ℝ) / (S_good.card : ℝ) := by
  have hpos : (0 : ℝ) < (S_good.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  exact div_le_div_of_nonneg_right (bad_lambda_card_le S_good n_bases D H hH hdeg) hpos.le

/-- **Chained Padé–Hankel redraw bound**: for `H i = hankelDet K (a i)` with
nonzero determinants and entry degree cap `D`, the per-basis Hankel degree bound
`natDegree_hankelDet_le` gives
`|bad λ| / |S_good| ≤ n_bases * (K * D) / |S_good|`. -/
theorem pade_hankel_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (K D n_bases : ℕ)
    (a : Fin n_bases → ℕ → F[X])
    (hH : ∀ i, hankelDet K (a i) ≠ 0)
    (hdeg : ∀ i, ∀ m < 2 * K - 1, (a i m).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases, (hankelDet K (a i)).eval lam = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * ((K * D : ℕ) : ℝ) / (S_good.card : ℝ) :=
  schwartz_zippel_redraw_prob_le S_good hnonempty n_bases (K * D)
    (fun i => hankelDet K (a i)) hH (fun i => natDegree_hankelDet_le K D (a i) (hdeg i))

/-- Evaluated-matrix form of the redraw bound: the bad set is exactly the set
of `λ` where some evaluated numerical Hankel matrix `H_K(a_i(λ))` is singular. -/
theorem pade_hankel_eval_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (K D n_bases : ℕ)
    (a : Fin n_bases → ℕ → F[X])
    (hH : ∀ i, hankelDet K (a i) ≠ 0)
    (hdeg : ∀ i, ∀ m < 2 * K - 1, (a i m).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases,
        hankelDet K (fun m => (a i m).eval lam) = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * ((K * D : ℕ) : ℝ) / (S_good.card : ℝ) := by
  simpa only [eval_hankelDet] using
    pade_hankel_redraw_prob_le S_good hnonempty K D n_bases a hH hdeg

/-! ## 5. Shifted `[m/d]` Padé Denominator Block & `[CD]` Nodal Pencil (`v8` Audit Fix)

For a `[m/d]` Padé approximant `P(t) / Q(t) ≡ ∑ a_n t^n (mod t^{m+d+1})` with
`deg P ≤ m`, `deg Q ≤ d`, the denominator Hankel matrix is indexed at
`m - d + 1 + i + j` (`0 ≤ i, j < d`), NOT at `i + j`. For `m = d = K / 2`
(even `K ≥ 4`), all indices lie strictly in `{1, ..., K - 1}`, so `1 + t^K`
gives the identically zero matrix.

Note: `main.tex` is not present on local disk in this container; the `[CD]`
pencil theorems below formalize the exact shifted denominator algebra for:
(i) general two-column linear-in-`λ_cd` pencils `a_n(λ) = c₁(n) + λ · c₂(n)`,
(ii) singular degenerate pencils (`rank-1` and constant-offset linear pencils),
(iii) explicit unconditional nonsingular `[CD]` pencil families over `(ZMod p)[X]`
      (shifted anti-diagonal linear-in-`λ` pencil and shifted Vandermonde-Hankel
      rational-pole expansion with `d ≤ p`), eliminating `hH` in the redraw bound.
-/

/-- The shifted `d × d` Padé denominator Hankel matrix
`H_{m,d}(a)_{i,j} = a_{m - d + 1 + i + j}` (`0 ≤ i, j < d`). -/
def shiftedHankelMatrix {R : Type*} (m d : ℕ) (a : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  fun i j => a (m - d + 1 + i.val + j.val)

@[simp] lemma shiftedHankelMatrix_apply {R : Type*} (m d : ℕ) (a : ℕ → R) (i j : Fin d) :
    shiftedHankelMatrix m d a i j = a (m - d + 1 + i.val + j.val) := rfl

/-- Determinant of the shifted `d × d` Padé denominator Hankel matrix. -/
def shiftedHankelDet {R : Type*} [CommRing R] (m d : ℕ) (a : ℕ → R) : R :=
  (shiftedHankelMatrix m d a).det

/-- For `φ(t) = 1 + t^K` and even `K ≥ 4`, the `[K/2 / K/2]` shifted Padé
denominator matrix has all entries in `{1, ..., K - 1}`, hence is identically zero. -/
theorem shiftedHankelMatrix_sparse_zero {R : Type*} [CommRing R] {K : ℕ}
    (heven : Even K) (_hK : 4 ≤ K) :
    shiftedHankelMatrix (K / 2) (K / 2)
      (fun n => (if n = 0 then (1 : R) else 0) + (if n = K then 1 else 0)) = 0 := by
  obtain ⟨d, hd⟩ := heven
  refine Matrix.ext fun i j => ?_
  simp only [shiftedHankelMatrix_apply, Matrix.zero_apply]
  have hhalf : K / 2 = d := by omega
  have hi : i.val < d := by simpa [hhalf] using i.isLt
  have hj : j.val < d := by simpa [hhalf] using j.isLt
  have hne0 : 1 + i.val + j.val ≠ 0 := by omega
  have hneK : 1 + i.val + j.val ≠ K := by omega
  rw [Nat.sub_self, zero_add]
  rw [ite_eq_right hne0, ite_eq_right hneK, add_zero]

/-- For `φ(t) = 1 + t^K` and even `K ≥ 4`, the `[K/2 / K/2]` shifted Padé
denominator determinant vanishes identically. -/
theorem shiftedHankelDet_sparse_zero {R : Type*} [CommRing R] {K : ℕ}
    (heven : Even K) (hK : 4 ≤ K) :
    shiftedHankelDet (K / 2) (K / 2)
      (fun n => (if n = 0 then (1 : R) else 0) + (if n = K then 1 else 0)) = 0 := by
  rw [shiftedHankelDet, shiftedHankelMatrix_sparse_zero heven hK]
  have hd : 0 < K / 2 := by omega
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hd⟩ (fun _ => rfl)

/-- **Valuation-invariance degree lower bound for `φ(t) = 1 + t^K`**:
for any field `F`, any `K ≥ 2`, and any `P, Q ∈ F[X]` with `Q(0) ≠ 0` such that
`X^(K+1) ∣ P - Q * (1 + X^K)`, we must have `max(deg P, deg Q) ≥ K`. -/
theorem sparse_pade_degree_lower_bound {F : Type*} [Field F] {K : ℕ} (_hK : 2 ≤ K)
    (P Q : F[X]) (hQ0 : Q.eval 0 ≠ 0)
    (hdiv : (Polynomial.X : F[X]) ^ (K + 1) ∣ P - Q * (1 + Polynomial.X ^ K)) :
    K ≤ max P.natDegree Q.natDegree := by
  by_contra hlt
  push Not at hlt
  have hP : P.natDegree < K := lt_of_le_of_lt (le_max_left _ _) hlt
  have hQ : Q.natDegree < K := lt_of_le_of_lt (le_max_right _ _) hlt
  obtain ⟨R, hR⟩ := hdiv
  have hdiff : P - Q = (Polynomial.X : F[X]) ^ K * (Q + Polynomial.X * R) := by
    have h1 : P - Q * (1 + Polynomial.X ^ K) = (P - Q) - Q * Polynomial.X ^ K := by ring
    rw [h1] at hR
    have h2 : P - Q = Q * Polynomial.X ^ K + Polynomial.X ^ (K + 1) * R := by
      have := eq_add_of_sub_eq hR
      rw [add_comm] at this; exact this
    rw [h2, pow_succ]
    ring
  have hPQ_zero : P - Q = 0 := by
    by_contra hne
    have hdeg_lt : (P - Q).natDegree < K :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP hQ)
    have hfac_ne : Q + Polynomial.X * R ≠ 0 := by
      intro h0
      apply hne
      rw [hdiff, h0, mul_zero]
    have hdeg_ge : K ≤ (P - Q).natDegree := by
      rw [hdiff, Polynomial.natDegree_mul (pow_ne_zero K Polynomial.X_ne_zero) hfac_ne,
          Polynomial.natDegree_X_pow]
      omega
    omega
  have hPQ : P = Q := sub_eq_zero.mp hPQ_zero
  rw [hPQ] at hdiff
  have hQR0 : Q + Polynomial.X * R = 0 := by
    have hmul0 : (Polynomial.X : F[X]) ^ K * (Q + Polynomial.X * R) = 0 := by
      simpa using hdiff.symm
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero K Polynomial.X_ne_zero)
  have hev := congrArg (Polynomial.eval 0) hQR0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
    add_zero, Polynomial.eval_zero] at hev
  exact hQ0 hev

/-- Evaluation commutes with the shifted Hankel determinant. -/
theorem eval_shiftedHankelDet {R : Type*} [CommRing R] (m d : ℕ) (a : ℕ → R[X]) (x : R) :
    (shiftedHankelDet m d a).eval x = shiftedHankelDet m d (fun n => (a n).eval x) := by
  change (Polynomial.evalRingHom x) (shiftedHankelMatrix m d a).det = _
  rw [RingHom.map_det]
  rfl

/-- Exact nonsingularity equivalence for the shifted Padé denominator block over `F[X]`. -/
theorem shiftedHankelDet_poly_ne_zero_iff {F : Type*} [Field F] (m d : ℕ) (a : ℕ → F[X]) :
    shiftedHankelDet m d a ≠ 0 ↔
      ∀ q : Fin d → F[X], (shiftedHankelMatrix m d a).mulVec q = 0 → q = 0 := by
  constructor
  · intro h q hq
    exact Matrix.eq_zero_of_mulVec_eq_zero (M := shiftedHankelMatrix m d a) h hq
  · intro h hdet
    obtain ⟨v, hv, hv0⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := shiftedHankelMatrix m d a)).mpr hdet
    exact hv (h v hv0)

/-- Uniform degree bound for the shifted `d × d` Hankel determinant:
if all entries in the window `m - d + 1 ≤ n ≤ m + d - 1` have `natDegree ≤ D`,
then `natDegree (shiftedHankelDet m d a) ≤ d * D`. -/
theorem natDegree_shiftedHankelDet_le {F : Type*} [CommRing F] (m d D : ℕ) (hdm : d ≤ m)
    (a : ℕ → F[X])
    (ha : ∀ n, m - d + 1 ≤ n → n ≤ m + d - 1 → (a n).natDegree ≤ D) :
    (shiftedHankelDet m d a).natDegree ≤ d * D := by
  classical
  rw [shiftedHankelDet, Matrix.det_apply']
  simp only [shiftedHankelMatrix_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro σ _
  have hsign : (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]; simp
  calc ((↑↑(Equiv.Perm.sign σ) : F[X]) *
          ∏ i : Fin d, a (m - d + 1 + (σ i).val + i.val)).natDegree
      ≤ (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree
          + (∏ i : Fin d, a (m - d + 1 + (σ i).val + i.val)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin d, (a (m - d + 1 + (σ i).val + i.val)).natDegree := by
        gcongr
        · exact hsign.le
        · exact Polynomial.natDegree_prod_le Finset.univ
            (fun i : Fin d => a (m - d + 1 + (σ i).val + i.val))
    _ ≤ 0 + ∑ _i : Fin d, D := by
        gcongr with i _
        have hi := i.isLt
        have hsi := (σ i).isLt
        exact ha _ (by omega) (by omega)
    _ = d * D := by simp

/-- Shifted Padé–Hankel Schwartz–Zippel redraw bound (evaluated-matrix form). -/
theorem shifted_pade_hankel_eval_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F]
    [DecidableEq F] (S_good : Finset F) (hnonempty : S_good.Nonempty)
    (m d D n_bases : ℕ) (hdm : d ≤ m) (a : Fin n_bases → ℕ → F[X])
    (hH : ∀ i, shiftedHankelDet m d (a i) ≠ 0)
    (hdeg : ∀ i, ∀ n, m - d + 1 ≤ n → n ≤ m + d - 1 → (a i n).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases,
        shiftedHankelDet m d (fun n => (a i n).eval lam) = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * ((d * D : ℕ) : ℝ) / (S_good.card : ℝ) := by
  simpa only [eval_shiftedHankelDet] using
    schwartz_zippel_redraw_prob_le S_good hnonempty n_bases (d * D)
      (fun i => shiftedHankelDet m d (a i)) hH
      (fun i => natDegree_shiftedHankelDet_le m d D hdm (a i) (hdeg i))

/-- General 2-column linear-in-`λ_cd` `[CD]` pencil model `a_n(λ) = c₁(n) + λ · c₂(n)`. -/
def nodalTwoColPencil {R : Type*} [CommRing R] (c1 c2 : ℕ → R) : ℕ → R[X] :=
  fun n => Polynomial.C (c1 n) + Polynomial.X * Polynomial.C (c2 n)

lemma natDegree_nodalTwoColPencil_le {R : Type*} [CommRing R] (c1 c2 : ℕ → R) (n : ℕ) :
    (nodalTwoColPencil c1 c2 n).natDegree ≤ 1 := by
  unfold nodalTwoColPencil
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_C]
  have h2 : (Polynomial.X * Polynomial.C (c2 n)).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le, Polynomial.natDegree_C])
  omega

/-- **Singular degenerate `[CD]` pencil counterexample (rank-1 geometric sequence)**:
for any `d ≥ 2`, `shiftedHankelDet m d (fun n => c * r ^ n) = 0` identically. -/
theorem shifted_rank1_pencil_det_eq_zero {R : Type*} [CommRing R] (m : ℕ) {d : ℕ}
    (hd : 2 ≤ d) (c r : R) :
    shiftedHankelDet m d (fun n => c * r ^ n) = 0 := by
  classical
  let M := shiftedHankelMatrix m d (fun n => c * r ^ n)
  let i1 : Fin d := ⟨1, by omega⟩
  let i0 : Fin d := ⟨0, by omega⟩
  have hne : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i1, i0] at this
  have hrow : M i1 = r • M i0 := by
    funext j
    simp only [M, shiftedHankelMatrix_apply, i1, i0, Pi.smul_apply, smul_eq_mul]
    have hexp : m - d + 1 + 1 + j.val = (m - d + 1 + 0 + j.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hupd : M.updateRow i1 (M i1 + (-r) • M i0) = M.updateRow i1 0 := by
    rw [hrow, ← add_smul]
    simp
  have hstep : (M.updateRow i1 (M i1 + (-r) • M i0)).det = M.det :=
    Matrix.det_updateRow_add_smul_self M hne (-r)
  have hzero : (M.updateRow i1 (M i1 + (-r) • M i0)).det = 0 := by
    rw [hupd]
    exact Matrix.det_eq_zero_of_row_eq_zero i1 (fun j => by simp [Matrix.updateRow_self])
  rw [shiftedHankelDet]
  change M.det = 0
  rw [← hstep, hzero]

/-- **Singular constant-offset 2-column `[CD]` pencil counterexample**:
for any `d ≥ 2`, `a_n(λ) = α₀ + α₁ λ` (independent of `n`) has
`shiftedHankelDet m d a = 0` identically in `λ`. -/
theorem shifted_const_twoColPencil_det_eq_zero {R : Type*} [CommRing R] (m : ℕ) {d : ℕ}
    (hd : 2 ≤ d) (α0 α1 : R) :
    shiftedHankelDet m d (nodalTwoColPencil (fun _ => α0) (fun _ => α1)) = 0 := by
  let M := shiftedHankelMatrix m d (nodalTwoColPencil (fun _ => α0) (fun _ => α1))
  have hrows : M ⟨0, by omega⟩ = M ⟨1, by omega⟩ := by
    funext j
    simp [M, shiftedHankelMatrix_apply, nodalTwoColPencil]
  exact Matrix.det_zero_of_row_eq (by intro h; have := congrArg Fin.val h; simp at this) hrows

/-- **Unconditional nonsingular shifted linear-in-`λ_cd` `[CD]` pencil**:
for `d ≤ m`, the 2-column pencil `a_n(λ) = [n = m] · λ` has
`shiftedHankelDet m d a = sign(revPerm) * λ^d ≠ 0` and exact degree `d`. -/
theorem shifted_linear_antidiag_det {F : Type*} [CommRing F] {m d : ℕ} (hdm : d ≤ m) :
    shiftedHankelDet m d (nodalTwoColPencil (fun _ => 0) (fun n => if n = m then (1 : F) else 0))
      = (↑↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) : F[X]) * Polynomial.X ^ d := by
  have hmat : shiftedHankelMatrix m d
        (nodalTwoColPencil (fun _ => 0) (fun n => if n = m then (1 : F) else 0))
      = (Polynomial.X : F[X]) •
          (Equiv.Perm.permMatrix (F[X]) (Fin.revPerm : Equiv.Perm (Fin d))) := by
    refine Matrix.ext fun i j => ?_
    simp only [shiftedHankelMatrix_apply, nodalTwoColPencil, Polynomial.C_0, zero_add,
      Matrix.smul_apply, smul_eq_mul]
    have hperm : (Equiv.Perm.permMatrix (F[X]) (Fin.revPerm : Equiv.Perm (Fin d))) i j
        = if j = Fin.revPerm i then (1 : F[X]) else 0 := by
      rw [Equiv.Perm.permMatrix]
      have h := PEquiv.toMatrix_toPEquiv_apply (f := (Fin.revPerm : Equiv.Perm (Fin d)))
        (α := F[X]) i
      rw [h]
      simp [Pi.single_apply]
    rw [hperm]
    have hiff : (m - d + 1 + i.val + j.val = m) ↔ (j = Fin.revPerm i) := by
      rw [Fin.revPerm_apply]
      constructor
      · intro h; apply Fin.ext; simp only [Fin.val_rev]; omega
      · intro h; have := congrArg Fin.val h; simp only [Fin.val_rev] at this; omega
    by_cases h : m - d + 1 + i.val + j.val = m
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), map_one, mul_one]
    · have h2 : j ≠ Fin.revPerm i := fun hh => h (hiff.mpr hh)
      rw [ite_eq_right h, ite_eq_right h2, map_zero, mul_zero]
  rw [shiftedHankelDet, hmat, Matrix.det_smul, Matrix.det_permutation, Fintype.card_fin, mul_comm]

/-- The shifted linear-in-`λ_cd` `[CD]` pencil is unconditionally nonzero over any field `F`. -/
theorem shifted_linear_antidiag_det_ne_zero {F : Type*} [Field F] {m d : ℕ} (hdm : d ≤ m) :
    shiftedHankelDet m d (nodalTwoColPencil (fun _ => 0) (fun n => if n = m then (1 : F) else 0))
      ≠ 0 := by
  rw [shifted_linear_antidiag_det hdm]
  apply mul_ne_zero
  · rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) with h | h
    · rw [h]; simp only [Units.val_one, Int.cast_one]; exact isUnit_one.ne_zero
    · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact (isUnit_one.neg : IsUnit (-1 : F[X])).ne_zero
  · exact pow_ne_zero d Polynomial.X_ne_zero

/-- **Unconditional redraw bound (no `hH` hypothesis!)** for the shifted
linear-in-`λ_cd` `[CD]` pencil family over `(ZMod p)[X]`. -/
theorem shifted_linear_antidiag_redraw_prob_le_zmod {p : ℕ} [Fact p.Prime]
    (S_good : Finset (ZMod p)) (hnonempty : S_good.Nonempty)
    {m d : ℕ} (hdm : d ≤ m) (n_bases : ℕ) :
    let a : Fin n_bases → ℕ → (ZMod p)[X] := fun _ =>
      nodalTwoColPencil (fun _ => 0) (fun n => if n = m then (1 : ZMod p) else 0)
    ((S_good.filter (fun lam => ∃ i : Fin n_bases,
        shiftedHankelDet m d (fun n => (a i n).eval lam) = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * (d : ℝ) / (S_good.card : ℝ) := by
  intro a
  have h := shifted_pade_hankel_eval_redraw_prob_le S_good hnonempty m d 1 n_bases (by omega) a
    (fun _ => shifted_linear_antidiag_det_ne_zero hdm)
    (fun _ n _ _ => natDegree_nodalTwoColPencil_le _ _ n)
  simpa using h

/-- **Exact shifted Vandermonde–Hankel factorization**:
for `a n = ∑ l : Fin d, w l * (r l)^n`,
`shiftedHankelMatrix m d a = Vᵀ * diagonal (fun l => w l * (r l)^(m - d + 1)) * V`. -/
theorem shifted_vandermonde_hankelMatrix_eq {R : Type*} [CommRing R] (m d : ℕ)
    (w r : Fin d → R) :
    shiftedHankelMatrix m d (geometricMoment d w r) =
      (Matrix.vandermonde r)ᵀ *
        Matrix.diagonal (fun l => w l * r l ^ (m - d + 1)) * Matrix.vandermonde r := by
  refine Matrix.ext fun i j => ?_
  simp only [shiftedHankelMatrix_apply, geometricMoment]
  calc (∑ l : Fin d, w l * r l ^ (m - d + 1 + i.val + j.val))
      = ∑ l : Fin d, (∑ k : Fin d, r k ^ i.val *
          (if k = l then w k * r k ^ (m - d + 1) else 0)) * r l ^ j.val := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte, pow_add]; ring
          · intro k _ hkl; simp [hkl]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
    _ = ((Matrix.vandermonde r)ᵀ *
          Matrix.diagonal (fun l => w l * r l ^ (m - d + 1)) * Matrix.vandermonde r) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
            Matrix.diagonal_apply]

/-- Exact determinant formula for the shifted Vandermonde–Hankel matrix. -/
theorem shifted_vandermonde_hankel_det {R : Type*} [CommRing R] (m d : ℕ)
    (w r : Fin d → R) :
    shiftedHankelDet m d (geometricMoment d w r)
      = (∏ l : Fin d, w l * r l ^ (m - d + 1)) *
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r j - r i)) ^ 2 := by
  rw [shiftedHankelDet, shifted_vandermonde_hankelMatrix_eq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_vandermonde]
  ring

/-- Unconditional nonsingularity of the shifted Vandermonde–Hankel `[CD]` pole
family over `(ZMod p)[X]` (`d ≤ p`, `r l = C l + X`, nonzero weights `w l`). -/
theorem shifted_vandermonde_hankel_X_add_ne_zero_zmod {p : ℕ} [Fact p.Prime]
    (m d : ℕ) (hd : d ≤ p) (w : Fin d → (ZMod p)[X]) (hw : ∀ l, w l ≠ 0) :
    shiftedHankelDet m d (geometricMoment d w
      (fun l : Fin d => Polynomial.C (l.val : ZMod p) + Polynomial.X)) ≠ 0 := by
  rw [shifted_vandermonde_hankel_det]
  have hr_ne : ∀ l : Fin d, (Polynomial.C (l.val : ZMod p) + Polynomial.X : (ZMod p)[X]) ≠ 0 := by
    intro l h
    have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h
    simp [Polynomial.coeff_X_one] at hcoeff
  have hr_inj : Function.Injective
      (fun l : Fin d => Polynomial.C (l.val : ZMod p) + Polynomial.X) := by
    intro l₁ l₂ h
    have hc : Polynomial.C (l₁.val : ZMod p) = Polynomial.C (l₂.val : ZMod p) := by
      have h' := congrArg (fun q : (ZMod p)[X] => q - Polynomial.X) h
      simpa using h'
    have hcast : (l₁.val : ZMod p) = (l₂.val : ZMod p) := Polynomial.C_injective hc
    have hlt1 : l₁.val < p := lt_of_lt_of_le l₁.isLt hd
    have hlt2 : l₂.val < p := lt_of_lt_of_le l₂.isLt hd
    have hv : (l₁.val : ZMod p).val = (l₂.val : ZMod p).val := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext hv
  refine mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun l _ => mul_ne_zero (hw l) (pow_ne_zero _ (hr_ne l)))
    (pow_ne_zero 2 ?_)
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hr_inj h)

/-- **Unconditional shifted Vandermonde–Hankel redraw bound (no `hH` hypothesis!)**
over `(ZMod p)[X]` for `d ≤ p` and nonzero constant weights `w i l ∈ ZMod p`. -/
theorem shifted_vandermonde_redraw_prob_le_zmod {p : ℕ} [Fact p.Prime]
    (S_good : Finset (ZMod p)) (hnonempty : S_good.Nonempty)
    (m d : ℕ) (hdm : d ≤ m) (hd : d ≤ p) (n_bases : ℕ)
    (w : Fin n_bases → Fin d → ZMod p) (hw : ∀ i l, w i l ≠ 0) :
    let a : Fin n_bases → ℕ → (ZMod p)[X] := fun i =>
      geometricMoment d (fun l => Polynomial.C (w i l))
        (fun l => Polynomial.C (l.val : ZMod p) + Polynomial.X)
    ((S_good.filter (fun lam => ∃ i : Fin n_bases,
        shiftedHankelDet m d (fun n => (a i n).eval lam) = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * ((d * (m + d - 1) : ℕ) : ℝ) / (S_good.card : ℝ) := by
  intro a
  refine shifted_pade_hankel_eval_redraw_prob_le S_good hnonempty m d (m + d - 1) n_bases hdm a ?_ ?_
  · intro i
    exact shifted_vandermonde_hankel_X_add_ne_zero_zmod m d hd
      (fun l => Polynomial.C (w i l)) (fun l => by simp [hw i l])
  · intro i n _ hn
    unfold a geometricMoment
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
    intro l _
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1 : (Polynomial.C (l.val : ZMod p) + Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    calc n * (Polynomial.C (l.val : ZMod p) + Polynomial.X).natDegree
        ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ = n := Nat.mul_one n
      _ ≤ m + d - 1 := hn

/-- Shifted `m × m` Hankel matrix `H_m^{(1)}(a)_{i,j} = a_{1 + i + j}` (diagonal
`[m/m]` Padé denominator block, matching `shiftedHankelMatrix m m`). -/
def shiftedHankel {R : Type*} (m : ℕ) (a : ℕ → R) : Matrix (Fin m) (Fin m) R :=
  fun i j => a (1 + i.val + j.val)

lemma shiftedHankel_eq_shiftedHankelMatrix {R : Type*} (m : ℕ) (a : ℕ → R) :
    shiftedHankel m a = shiftedHankelMatrix m m a := by
  ext i j
  simp [shiftedHankel, shiftedHankelMatrix]

/-- For `φ(t) = 1 + t^K` and **every** `1 ≤ m ≤ K - 1`, row `0` of
`shiftedHankel m a` lies strictly at indices `1..m ⊆ 1..K-1`, hence is zero, so
`(shiftedHankel m a).det = 0` unconditionally (contrasting with the 0-based
`sparse_pencil_hankelDet = ±1`). -/
theorem shiftedHankel_sparse_det_zero {R : Type*} [CommRing R] {m K : ℕ}
    (hm1 : 1 ≤ m) (hmK : m ≤ K - 1) :
    (shiftedHankel m (fun n => (if n = 0 then (1 : R) else 0) + (if n = K then 1 else 0))).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ ?_
  intro j
  have hj := j.isLt
  simp only [shiftedHankel, Nat.add_zero]
  have hne0 : 1 + j.val ≠ 0 := by omega
  have hneK : 1 + j.val ≠ K := by omega
  rw [ite_eq_right hne0, ite_eq_right hneK, add_zero]

/-- Degree bound for `shiftedHankel m a`: entries have index in `[1, 2m - 1]`. -/
theorem natDegree_shiftedHankel_det_le {F : Type*} [CommRing F] (m D : ℕ) (a : ℕ → F[X])
    (ha : ∀ n, 1 ≤ n → n ≤ 2 * m - 1 → (a n).natDegree ≤ D) :
    ((shiftedHankel m a).det).natDegree ≤ m * D := by
  rw [shiftedHankel_eq_shiftedHankelMatrix]
  exact natDegree_shiftedHankelDet_le m m D (by omega) a (fun n h1 h2 => ha n (by omega) (by omega))

/-- Schwartz–Zippel redraw bound directly on `shiftedHankel m`. -/
theorem shiftedHankel_eval_redraw_prob_le {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S_good : Finset F) (hnonempty : S_good.Nonempty) (m D n_bases : ℕ)
    (a : Fin n_bases → ℕ → F[X])
    (hH : ∀ i, (shiftedHankel m (a i)).det ≠ 0)
    (hdeg : ∀ i, ∀ n, 1 ≤ n → n ≤ 2 * m - 1 → (a i n).natDegree ≤ D) :
    ((S_good.filter (fun lam => ∃ i : Fin n_bases,
        (shiftedHankel m (fun n => (a i n).eval lam)).det = 0)).card : ℝ)
        / (S_good.card : ℝ)
      ≤ (n_bases : ℝ) * ((m * D : ℕ) : ℝ) / (S_good.card : ℝ) := by
  simp_rw [shiftedHankel_eq_shiftedHankelMatrix] at hH ⊢
  exact shifted_pade_hankel_eval_redraw_prob_le S_good hnonempty m m D n_bases (by omega) a hH
    (fun i n h1 h2 => hdeg i n (by omega) (by omega))

end

end DbSp2sBridges.PadeHankelV7
