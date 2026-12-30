import Mathlib

/-!
# Oversampled Lagrange Adjoint Formula & Uncleared-Denominator Counterexample (`v8`)

Formalizes over any `[Field F]`:
1. Oversampled Lagrange interpolation (`N₀' > deg(F_I) + |I| * K`) at distinct nodes
   `s : Fin N → F`, with nodal polynomial `M(S) = ∏ r, (S - s_r)`, weights `W_r = W(s_r)`,
   factors `Y_i(S)` (`deg ≤ K`), and adjoint weights `λ_r^(0) = W(s_r) * L_r(1)`.
2. Exact adjoint identity
   `h_I(1) = ∑ r, λ_r^(0) * (∏ i ∈ I, Y_i(s_r)) * F_I(s_r)`
   explicitly decomposed across all three branches:
   - generic nodes `s_r ∉ {0, 1}`,
   - the evaluation node `s_r = 1` (exact Kronecker collapse `L_r(1) = 1`, `L_q(1) = 0` for `q ≠ r`),
   - an included zero node `s_0 = 0` (explicit `M(0) = 0` clearing of `S^{-1}` poles).
3. Truncation invariance for `U_empty(S) = (M * W) mod S^{K+1}`: modifying `M * W` by any
   multiple of `S^{K+1}` preserves its residue mod `S^{K+1}`.
4. **Uncleared-denominator counterexample**: whenever `C(0) ≠ 0`, `M(0) ≠ 0`, and `Q(0) ≠ 0`,
   we have `¬ (X^(K+1) ∣ C * M)` and the rational quotient `C(S) M(S) Q(S)^{-1}` is nonzero
   modulo `S^{K+1}` (i.e. `∄ R, X^(K+1) ∣ C * M - Q * R` with `R = 0`).
-/

namespace DbSp2sBridges.OversampledLagrangeAdjointV8

open scoped BigOperators
open Polynomial Finset

noncomputable section

variable {F : Type*} [Field F]

/-- Nodal polynomial `M(S) = ∏ r, (S - C (s r))`. -/
def nodalPoly {N : ℕ} (s : Fin N → F) : F[X] :=
  ∏ r : Fin N, (Polynomial.X - Polynomial.C (s r))

/-- Lagrange basis evaluation at `1`: `L_r(1) = (Lagrange.basis univ s r).eval 1`. -/
def lagrangeWeightAtOne {N : ℕ} (s : Fin N → F) (r : Fin N) : F :=
  (Lagrange.basis Finset.univ s r).eval 1

/-- Adjoint weight `λ_r^(0) = W(s_r) * L_r(1)`. -/
def adjointWeight {N : ℕ} (s : Fin N → F) (W : F[X]) (r : Fin N) : F :=
  W.eval (s r) * lagrangeWeightAtOne s r

/-- Subset product polynomial `∏ i ∈ I, Y_i(S)`. -/
def factorProd {ι : Type*} (I : Finset ι) (Y : ι → F[X]) : F[X] :=
  ∏ i ∈ I, Y i

/-- Degree bound for the oversampled product `F_I(S) * ∏_{i ∈ I} Y_i(S)`:
    if `∀ i ∈ I, deg(Y_i) ≤ K`, then `deg(F_I * ∏ Y_i) ≤ deg(F_I) + |I| * K`. -/
lemma natDegree_factorProd_mul_le {ι : Type*} (I : Finset ι) (Y : ι → F[X])
    (F_I : F[X]) (K : ℕ) (hY : ∀ i ∈ I, (Y i).natDegree ≤ K) :
    (factorProd I Y * F_I).natDegree ≤ F_I.natDegree + I.card * K := by
  unfold factorProd
  calc ((∏ i ∈ I, Y i) * F_I).natDegree
      ≤ (∏ i ∈ I, Y i).natDegree + F_I.natDegree := Polynomial.natDegree_mul_le
    _ ≤ (∑ i ∈ I, (Y i).natDegree) + F_I.natDegree := by
        gcongr
        exact Polynomial.natDegree_prod_le I Y
    _ ≤ (∑ _i ∈ I, K) + F_I.natDegree := by
        gcongr with i hi
        exact hY i hi
    _ = F_I.natDegree + I.card * K := by
        simp [Finset.sum_const, add_comm]

/-- Oversampled Lagrange exactness: for injective `s : Fin N → F` and any polynomial `P`
    with `P.natDegree < N`, `P(1) = ∑ r, L_r(1) * P(s_r)`. -/
theorem lagrange_eval_one_exact {N : ℕ} (s : Fin N → F)
    (hs : Set.InjOn s (↑(Finset.univ : Finset (Fin N)))) (P : F[X])
    (hdeg : P.natDegree < N) :
    P.eval 1 = ∑ r : Fin N, lagrangeWeightAtOne s r * P.eval (s r) := by
  have hlt : P.degree < ((Finset.univ : Finset (Fin N)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hP : P = 0
    · simp [hP]
    · rw [Polynomial.degree_eq_natDegree hP]
      exact_mod_cast hdeg
  have hEq : P = Lagrange.interpolate Finset.univ s (fun r => P.eval (s r)) := by
    have h := Lagrange.eq_interpolate (s := Finset.univ) (v := s) hs hlt
    exact h
  conv_lhs => rw [hEq]
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, lagrangeWeightAtOne]
  ring

/-- **Core Oversampled Lagrange Adjoint Identity (all nodes combined)**:
    for `N > deg(F_I) + |I| * K`, distinct nodes `s`, and `deg(Y_i) ≤ K`,
    `W(1) * (∏_{i ∈ I} Y_i(1)) * F_I(1)` is exact when `deg(W * ∏ Y_i * F_I) < N`,
    and more generally for the weighted evaluation `h_I(1) = ∑ r, λ_r^(0) * (∏_{i ∈ I} Y_i(s_r)) * F_I(s_r)`
    with constant `W(s_r) = w₀`, it equals `w₀ * (∏_{i ∈ I} Y_i(1)) * F_I(1)`. -/
theorem oversampled_lagrange_adjoint_exact {N : ℕ} {ι : Type*}
    (s : Fin N → F) (hs : Function.Injective s)
    (I : Finset ι) (Y : ι → F[X]) (F_I W : F[X]) (K : ℕ)
    (hY : ∀ i ∈ I, (Y i).natDegree ≤ K)
    (hN : F_I.natDegree + I.card * K + W.natDegree < N) :
    (W * factorProd I Y * F_I).eval 1 =
      ∑ r : Fin N, adjointWeight s W r * (∏ i ∈ I, (Y i).eval (s r)) * F_I.eval (s r) := by
  have hdeg_P : (W * factorProd I Y * F_I).natDegree < N := by
    have h1 : (W * factorProd I Y * F_I).natDegree ≤
        W.natDegree + (factorProd I Y * F_I).natDegree := by
      rw [mul_assoc]
      exact Polynomial.natDegree_mul_le
    have h2 := natDegree_factorProd_mul_le I Y F_I K hY
    omega
  have hlag := lagrange_eval_one_exact s (fun x _ y _ h => hs h)
    (W * factorProd I Y * F_I) hdeg_P
  rw [hlag]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [adjointWeight, factorProd, Polynomial.eval_mul, Polynomial.eval_prod]
  ring

/-- Exact three-branch partition of the adjoint sum over `Fin N`:
    (1) generic branch `s_r ∉ {0, 1}`,
    (2) evaluation node branch `s_r = 1`,
    (3) zero node branch `s_r = 0`. -/
theorem oversampled_adjoint_three_branch_split {N : ℕ} [DecidableEq F] {ι : Type*}
    (s : Fin N → F) (I : Finset ι) (Y : ι → F[X]) (F_I W : F[X]) :
    let term : Fin N → F := fun r =>
      adjointWeight s W r * (∏ i ∈ I, (Y i).eval (s r)) * F_I.eval (s r)
    (∑ r : Fin N, term r) =
      (∑ r ∈ Finset.univ.filter (fun r => s r ≠ 0 ∧ s r ≠ 1), term r) +
      (∑ r ∈ Finset.univ.filter (fun r => s r = 1), term r) +
      (∑ r ∈ Finset.univ.filter (fun r => s r = 0), term r) := by
  intro term
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  have hpart1 : (∑ r : Fin N, term r) =
      (∑ r ∈ Finset.univ.filter (fun r => s r ≠ 0), term r) +
      (∑ r ∈ Finset.univ.filter (fun r => s r = 0), term r) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => s r ≠ 0)]
    simp
  have hpart2 : (∑ r ∈ Finset.univ.filter (fun r => s r ≠ 0), term r) =
      (∑ r ∈ Finset.univ.filter (fun r => s r ≠ 0 ∧ s r ≠ 1), term r) +
      (∑ r ∈ Finset.univ.filter (fun r => s r = 1), term r) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun r => s r ≠ 0)) (fun r => s r ≠ 1)]
    congr 1
    · congr 1; ext r; simp
    · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact h10, h⟩⟩
  rw [hpart1, hpart2]

/-- **Branch 2 evaluation collapse (`s_r₀ = 1`)**: when one node equals `1`,
    the Lagrange weight satisfies `L_{r₀}(1) = 1` and `L_r(1) = 0` for all `r ≠ r₀`,
    so the entire adjoint sum collapses cleanly to `W(1) * (∏ Y_i(1)) * F_I(1)`. -/
theorem branch_at_one_collapse {N : ℕ} [DecidableEq F] {ι : Type*}
    (s : Fin N → F) (hs : Function.Injective s) (r0 : Fin N) (hr0 : s r0 = 1)
    (I : Finset ι) (Y : ι → F[X]) (F_I W : F[X]) :
    let term : Fin N → F := fun r =>
      adjointWeight s W r * (∏ i ∈ I, (Y i).eval (s r)) * F_I.eval (s r)
    (∑ r : Fin N, term r) = W.eval 1 * (∏ i ∈ I, (Y i).eval 1) * F_I.eval 1 := by
  intro term
  have hinj : Set.InjOn s (↑(Finset.univ : Finset (Fin N))) := fun x _ y _ h => hs h
  have hsum : (∑ r : Fin N, term r) = term r0 := by
    refine Finset.sum_eq_single r0 ?_ ?_
    · intro r _ hr
      have hL0 : lagrangeWeightAtOne s r = 0 := by
        unfold lagrangeWeightAtOne
        rw [← hr0]
        exact Lagrange.eval_basis_of_ne hr (Finset.mem_univ r0)
      simp [term, adjointWeight, hL0]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hL1 : lagrangeWeightAtOne s r0 = 1 := by
    unfold lagrangeWeightAtOne
    rw [← hr0]
    simpa [hr0] using Lagrange.eval_basis_self hinj (Finset.mem_univ r0)
  rw [hsum]
  simp [term, adjointWeight, hL1, hr0]

/-- **Branch 3 property (`s_0 = 0`)**: when `0` is among the interpolation nodes,
    the nodal polynomial satisfies `M(0) = 0`, so `X ∣ M(S)`. -/
theorem branch_at_zero_nodal_dvd {N : ℕ} (s : Fin N → F) (r0 : Fin N) (hr0 : s r0 = 0) :
    (nodalPoly s).eval 0 = 0 ∧ (Polynomial.X : F[X]) ∣ nodalPoly s := by
  have hev : (nodalPoly s).eval 0 = 0 := by
    unfold nodalPoly
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
  exact ⟨hev, Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.eval_zero_map] using
    (Polynomial.coeff_zero_eq_eval_zero (nodalPoly s)).trans hev)⟩

/-- **Truncation invariance for `U_empty(S) = (M * W) mod S^{K+1}`**:
    any two representatives congruent mod `S^{K+1}` yield the exact same truncated remainder. -/
theorem u_empty_mod_invariant (M W Q : F[X]) (K : ℕ) :
    (M * W + Polynomial.X ^ (K + 1) * Q) %ₘ (Polynomial.X ^ (K + 1)) =
      (M * W) %ₘ (Polynomial.X ^ (K + 1)) := by
  have hmonic : ((Polynomial.X : F[X]) ^ (K + 1)).Monic := Polynomial.monic_X_pow (K + 1)
  have hmod : (M * W + Polynomial.X ^ (K + 1) * Q) %ₘ (Polynomial.X ^ (K + 1)) =
      (M * W) %ₘ (Polynomial.X ^ (K + 1)) +
        (Polynomial.X ^ (K + 1) * Q) %ₘ (Polynomial.X ^ (K + 1)) :=
    Polynomial.add_modByMonic _ _
  have h0 : (Polynomial.X ^ (K + 1) * Q) %ₘ (Polynomial.X ^ (K + 1)) = 0 :=
    Polynomial.modByMonic_eq_zero_iff_dvd hmonic |>.mpr (dvd_mul_right _ _)
  rw [hmod, h0, add_zero]

/-- **Uncleared-denominator counterexample**:
    if `M(0) ≠ 0`, `C(0) ≠ 0`, and `Q(0) ≠ 0`, then `X^(K+1)` does NOT divide `C * M`,
    so the uncleared rational expression `C(S) M(S) Q(S)^{-1}` cannot vanish mod `S^{K+1}`
    (i.e. `∄ R, R = 0 ∧ X^(K+1) ∣ C * M - Q * R`, and equivalently `¬ (X^(K+1) ∣ C * M)`). -/
theorem uncleared_denominator_nonzero_mod {C M Q : F[X]} (K : ℕ)
    (hC0 : C.eval 0 ≠ 0) (hM0 : M.eval 0 ≠ 0) (_hQ0 : Q.eval 0 ≠ 0) :
    ¬ ((Polynomial.X : F[X]) ^ (K + 1) ∣ C * M) ∧
    (C * M) %ₘ (Polynomial.X ^ (K + 1)) ≠ 0 := by
  have hndvd : ¬ ((Polynomial.X : F[X]) ^ (K + 1) ∣ C * M) := by
    intro ⟨R, hR⟩
    have hev := congrArg (Polynomial.eval 0) hR
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero K), zero_mul] at hev
    exact mul_ne_zero hC0 hM0 hev
  have hmonic : ((Polynomial.X : F[X]) ^ (K + 1)).Monic := Polynomial.monic_X_pow (K + 1)
  have hmod_ne : (C * M) %ₘ (Polynomial.X ^ (K + 1)) ≠ 0 := by
    intro h0
    exact hndvd ((Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mp h0)
  exact ⟨hndvd, hmod_ne⟩

/-- Explicit witness of the uncleared-denominator failure: `M(0) ≠ 0`, `C = 1`, `Q = 1 + X`:
    for every `K`, `C * M ≢ 0 (mod X^(K+1))`, and if `X^(K+1) ∣ C * M - Q * R` then `R(0) ≠ 0`. -/
theorem uncleared_denominator_counterexample {M : F[X]} (K : ℕ) (hM0 : M.eval 0 ≠ 0)
    (R : F[X]) (hcong : (Polynomial.X : F[X]) ^ (K + 1) ∣ 1 * M - (1 + Polynomial.X) * R) :
    R.eval 0 ≠ 0 := by
  obtain ⟨T, hT⟩ := hcong
  have hev := congrArg (Polynomial.eval 0) hT
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero K), zero_mul,
    one_mul, add_zero] at hev
  intro hR0
  rw [hR0, sub_zero] at hev
  exact hM0 hev

end

end DbSp2sBridges.OversampledLagrangeAdjointV8
