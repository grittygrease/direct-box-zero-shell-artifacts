import Mathlib

open Polynomial

namespace OddDegreeDisc

/-- If `f` has odd degree, then `1 + 4 f` has the same odd degree (char ≠ 2). -/
lemma natDegree_one_add_four_mul {K : Type*} [Field K] [NeZero (2 : K)]
    (f : Polynomial K) (hf : Odd f.natDegree) :
    (1 + 4 * f).natDegree = f.natDegree := by
  have h2 : (2 : K) ≠ 0 := NeZero.out
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]; exact mul_ne_zero h2 h2
  have h4poly : (4 : Polynomial K) = Polynomial.C (4 : K) := by
    have h := map_ofNat (Polynomial.C : K →+* Polynomial K) 4
    simpa using h.symm
  have hpos : 0 < f.natDegree := by
    rcases hf with ⟨m, hm⟩
    omega
  have hdeg4 : (4 * f).natDegree = f.natDegree := by
    rw [h4poly, Polynomial.natDegree_C_mul h4]
  have hlt : (1 : Polynomial K).natDegree < (4 * f).natDegree := by
    rw [Polynomial.natDegree_one, hdeg4]
    omega
  have htmp := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  simpa [add_comm] using htmp.trans hdeg4

/-- **Public odd-degree discriminant irreducibility**:
over any field `K` with `2 ≠ 0`, for any `f ∈ K[X]` of odd degree, the quadratic
`Y² + Y - f(X)` is irreducible in `K[X][Y]`.  Equivalently,
`K[X,Y]/(Y² + Y - f(X))` is a domain. -/
theorem odd_degree_disc_irreducible {K : Type*} [Field K] [NeZero (2 : K)]
    (f : Polynomial K) (hf : Odd f.natDegree) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C f :
      Polynomial (Polynomial K)) := by
  let B := Polynomial K
  let F : Polynomial B := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C f
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hf
    simp at hf
  have hqdeg : (Polynomial.X - Polynomial.C f : Polynomial B).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_sub_le (Polynomial.X : Polynomial B) (Polynomial.C f)
    simpa using h
  have hFdeg : F.natDegree = 2 := by
    have hsplit : F = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C f) := by
      dsimp [F]; ring
    rw [hsplit]
    have hlt : (Polynomial.X - Polynomial.C f : Polynomial B).natDegree <
        (Polynomial.X ^ 2 : Polynomial B).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans
      (Polynomial.natDegree_X_pow 2)
  have hFmonic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hFdeg]
    dsimp [F]
    simp [Polynomial.coeff_X]
  have hFne : F ≠ 0 := by
    intro h
    rw [h] at hFdeg
    simp at hFdeg
  have hroots : F.roots = 0 := by
    rw [Polynomial.roots_eq_zero_iff_not_isRoot hFne]
    intro r hr
    have hmain : r ^ 2 + r = f := by
      have h := hr
      simp only [F, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    have hsq : (2 * r + 1) ^ 2 = 1 + 4 * f := by
      calc (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
        _ = 1 + 4 * f := by rw [hmain]; ring
    have hne : 2 * r + 1 ≠ 0 := by
      intro h0
      have hzero : (1 + 4 * f : Polynomial K) = 0 := by
        rw [← hsq, h0]
        ring
      have hdeg := natDegree_one_add_four_mul f hf
      rw [hzero, Polynomial.natDegree_zero] at hdeg
      rcases hf with ⟨m, hm⟩
      omega
    have hdegL : ((2 * r + 1) ^ 2 : Polynomial K).natDegree =
        2 * (2 * r + 1).natDegree := by
      rw [Polynomial.natDegree_pow]
    have hdegR : (1 + 4 * f).natDegree = f.natDegree :=
      natDegree_one_add_four_mul f hf
    have heven : 2 * (2 * r + 1).natDegree = f.natDegree := by
      rw [← hdegL, hsq, hdegR]
    rcases hf with ⟨m, hm⟩
    omega
  exact (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    hFmonic (by omega) (by omega)).mpr hroots

/-- **Odd-degree square-root irreducibility**: over any field `K` (arbitrary characteristic),
if `g ∈ K[X]` has odd degree, then `Y² - g(X)` is irreducible in `K[X][Y]`. -/
theorem odd_degree_sqrt_irreducible {K : Type*} [Field K]
    (g : Polynomial K) (hg : Odd g.natDegree) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C g :
      Polynomial (Polynomial K)) := by
  let B := Polynomial K
  let F : Polynomial B := Polynomial.X ^ 2 - Polynomial.C g
  have hgne : g ≠ 0 := by
    intro h
    rw [h] at hg
    simp at hg
  have hCdeg : (Polynomial.C g : Polynomial B).natDegree = 0 := by
    rw [Polynomial.natDegree_C]
  have hFdeg : F.natDegree = 2 := by
    have hsplit : F = Polynomial.X ^ 2 + (0 - Polynomial.C g) := by
      dsimp [F]; ring
    rw [hsplit]
    have hqdeg : (0 - Polynomial.C g : Polynomial B).natDegree ≤ 1 := by
      have hneg : (0 - Polynomial.C g : Polynomial B) = - Polynomial.C g := by ring
      rw [hneg, Polynomial.natDegree_neg, hCdeg]
      omega
    have hlt : (0 - Polynomial.C g : Polynomial B).natDegree <
        (Polynomial.X ^ 2 : Polynomial B).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans
      (Polynomial.natDegree_X_pow 2)
  have hFmonic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hFdeg]
    dsimp [F]
    simp
  have hFne : F ≠ 0 := by
    intro h
    rw [h] at hFdeg
    simp at hFdeg
  have hroots : F.roots = 0 := by
    rw [Polynomial.roots_eq_zero_iff_not_isRoot hFne]
    intro r hr
    have hmain : r ^ 2 = g := by
      have h := hr
      simp only [F, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    have hrne : r ≠ 0 := by
      intro h0
      rw [h0] at hmain
      have : g = 0 := by simpa using hmain.symm
      exact hgne this
    have hdeg : (r ^ 2 : Polynomial K).natDegree = g.natDegree := by rw [hmain]
    rw [Polynomial.natDegree_pow] at hdeg
    rcases hg with ⟨m, hm⟩
    omega
  exact (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    hFmonic (by omega) (by omega)).mpr hroots

end OddDegreeDisc

#print axioms OddDegreeDisc.odd_degree_disc_irreducible
#print axioms OddDegreeDisc.odd_degree_sqrt_irreducible
