import AbelianVarieties.EllipticCurves.VeluSum

/-!
# General Odd-Order Vélu `hr'_fac`, Smoothness, and Discriminant-Ratio Descent

Bridges `constantterm/gln`'s `AbelianVarieties.EllipticCurves.VeluSum` (ported to Lean `v4.36.0`)
to the Paper 25 `FourFactorVeluLink` / `hr'_fac` interface from `CleanAlgebraicNarrowingV6.lean`:

1. **Short-Weierstrass correspondence** (`veluCurve_short`, `veluX_eq_veluXMap`, `veluY_eq_veluYMap`):
   for `W = ⟨0, 0, 0, a, b⟩` and any finite odd-order subgroup `G` (`∀ Q ∈ G, 2 • Q = 0 → Q = 0`)
   represented by `S` (`hS`, `hG`), `Map.veluCurve S`, `Map.veluX S`, and `Map.veluY S` agree
   identically with the explicit short-Weierstrass Vélu formulas `veluXMap` and `veluYMap`.
2. **Function-field specialization of `Map.velu_equation`** (`velu_short_poly_eq`,
   `velu_short_two_torsion_root`): clears denominators in `RatFunc M` and evaluates at any
   `2`-torsion root `r i` to prove `(veluXMap a b S_x (r i))` is a root of `cubicPoly a' b'`.
3. **Exact fiber factorization & injectivity on `E[2]`** (`velu_short_NX_sub_eq_prod`,
   `velu_short_xMap_injective`): using `Map.velu_add` and the polynomial quotient-rule identity
   `N_X' D₂ - N_X D₂' = D N_D`, proves `N_X - X₀ D₂ = (X - r i) ∏_{Q ∈ S} (X - xc(P_i + Q))²`
   and deduces pairwise distinctness of the three image `2`-torsion roots.
4. **Unconditional `hr'_fac` & smoothness** (`velu_short_hr'_fac_and_smooth`): proves both
   the exact factorization `hr'_fac` of `cubicPoly a' b'` and `shortDelta a' b' ≠ 0`.
5. **Galois descent & `FourFactorVeluLink`** (`odd_velu_disc_ratio_isSquare_of_subgroup`,
   `odd_prime_velu_fourFactorLink_zmod`): descends `a', b'` and `c = δ(ψ ∘ r) / δ(r)` to `K`
   (and `ZMod p`, `p ≥ 5`), proving `IsSquare (Δ(E') / Δ(E))` and constructing an explicit
   `FourFactorVeluLink` with `hr'_fac` discharged internally.
-/

namespace ConstantTermVeluPort

open WeierstrassCurve Polynomial Finset
open scoped Classical

/-! ## Section 1: Mirror of `DbSp2sClean` Definitions -/

/-- Short Weierstrass discriminant `Δ(a, b) = -16 (4 a³ + 27 b²)`. -/
def shortDelta {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Short Weierstrass cubic RHS `f(X) = X³ + a X + b`. -/
noncomputable def cubicPoly {R : Type*} [CommRing R] (a b : R) : R[X] :=
  X ^ 3 + C a * X + C b

/-- Vandermonde factor `δ(r) = (r₀ - r₁)(r₁ - r₂)(r₂ - r₀)`. -/
def cubicVand {R : Type*} [CommRing R] (r : Fin 3 → R) : R :=
  (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)

/-- Short-Weierstrass Vélu `x`-coordinate map. -/
def veluXMap {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) : L :=
  x + ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) + 4 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 2)

/-- Short-Weierstrass Vélu `y`-coordinate map. -/
def veluYMap {L : Type*} [Field L] (a b : L) (S : Finset L) (x y : L) : L :=
  y * (1 - ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) ^ 2 + 8 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 3))

/-- Explicit Paper 25 interface for the four-factor degree-4 leading term `c₄`. -/
structure FourFactorVeluLink (K : Type*) [Field K] where
  a : K
  b : K
  a' : K
  b' : K
  ell : K
  c4 : K
  smooth : shortDelta a b ≠ 0
  smooth' : shortDelta a' b' ≠ 0
  ell_ne_zero : ell ≠ 0
  c4_sq_eq : c4 ^ 2 = ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)

/-! ## Section 2: Cubic Discriminant, Separability, and Galois Sign Cancellation -/

private lemma cubicPoly_monic {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (cubicPoly a b).Monic := by
  unfold cubicPoly
  rw [show (X ^ 3 + C a * X + C b : R[X]) = X ^ 3 + (C a * X + C b) by ring]
  have hd : (C a * X + C b : R[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  exact (monic_X_pow 3).add_of_left
    ((degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hd (by norm_num : 1 < 3)))).trans_eq
      (degree_X_pow 3).symm)

private lemma cubicPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (cubicPoly a b).natDegree = 3 := by
  unfold cubicPoly
  rw [show (X ^ 3 + C a * X + C b : R[X]) = X ^ 3 + (C a * X + C b) by ring]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 3
  · rw [natDegree_X_pow 3]
    exact ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))).trans_lt (by norm_num)

private lemma cubicPoly_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (a b : K) :
    (cubicPoly a b).map f = cubicPoly (f a) (f b) := by
  unfold cubicPoly
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma shortDelta_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (a b : K) :
    f (shortDelta a b) = shortDelta (f a) (f b) := by
  unfold shortDelta
  simp [map_mul, map_add, map_neg, map_pow, map_ofNat]

private lemma cubicPoly_derivative {R : Type*} [CommRing R] (a b : R) :
    (cubicPoly a b).derivative = 3 * X ^ 2 + C a := by
  unfold cubicPoly
  simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat]
  rw [map_ofNat]

theorem cubicPoly_separable_of_smooth {K : Type*} [Field K] (a b : K)
    (hsmooth : shortDelta a b ≠ 0) : (cubicPoly a b).Separable := by
  have hdis : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := fun h => hsmooth (by unfold shortDelta; rw [h, mul_zero])
  set d : K := 4 * a ^ 3 + 27 * b ^ 2
  refine ⟨C d⁻¹ * (-18 * C a * X + C (27 * b)),
    C d⁻¹ * (6 * C a * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)), ?_⟩
  rw [cubicPoly_derivative]
  unfold cubicPoly
  have hd : C d⁻¹ * C d = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hdis, map_one]
  calc
    C d⁻¹ * (-18 * C a * X + C (27 * b)) * (X ^ 3 + C a * X + C b) +
        C d⁻¹ * (6 * C a * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * (3 * X ^ 2 + C a)
      = C d⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
    _ = 1 := hd

private lemma depressed_cubic_vieta {R : Type*} [CommRing R] (a b : R) (r : Fin 3 → R)
    (hfac : cubicPoly a b = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    r 0 + r 1 + r 2 = 0 ∧
    r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = a ∧
    -(r 0 * r 1 * r 2) = b := by
  have hexp : (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) =
      X ^ 3 - C (r 0 + r 1 + r 2) * X ^ 2 +
      C (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * X - C (r 0 * r 1 * r 2) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hfac
  have hc2 := congrArg (fun p : R[X] => p.coeff 2) hfac
  have hc1 := congrArg (fun p : R[X] => p.coeff 1) hfac
  have hc0 := congrArg (fun p : R[X] => p.coeff 0) hfac
  have h2' : 0 = -(r 0 + r 1 + r 2) := by
    simpa only [cubicPoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      ↓reduceIte, zero_add, add_zero, mul_zero, mul_one, sub_zero, zero_sub,
      (by norm_num : (2 : ℕ) ≠ 3), (by norm_num : (2 : ℕ) ≠ 1), (by norm_num : (2 : ℕ) ≠ 0),
      (by norm_num : (1 : ℕ) ≠ 2)] using hc2
  have h1' : a = r 0 * r 1 + r 1 * r 2 + r 2 * r 0 := by
    simpa only [cubicPoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      ↓reduceIte, zero_add, add_zero, mul_zero, mul_one, sub_zero,
      (by norm_num : (1 : ℕ) ≠ 3), (by norm_num : (1 : ℕ) ≠ 2), (by norm_num : (1 : ℕ) ≠ 0)] using hc1
  have h0' : b = -(r 0 * r 1 * r 2) := by
    simpa [cubicPoly, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] using hc0
  exact ⟨by linear_combination h2', h1'.symm, h0'.symm⟩

private lemma shortDelta_eq_sixteen_mul_vand_sq {R : Type*} [CommRing R] (a b : R) (r : Fin 3 → R)
    (hsum : r 0 + r 1 + r 2 = 0)
    (ha : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = a)
    (hb : -(r 0 * r 1 * r 2) = b) :
    shortDelta a b = 16 * (cubicVand r) ^ 2 := by
  have hr2 : r 2 = -(r 0 + r 1) := by linear_combination hsum
  unfold shortDelta cubicVand
  rw [← ha, ← hb, hr2]
  ring

private lemma cubicVand_comp_perm {R : Type*} [CommRing R] (r : Fin 3 → R) (π : Equiv.Perm (Fin 3)) :
    cubicVand (r ∘ π) = ((Equiv.Perm.sign π : ℤ) : R) * cubicVand r := by
  have hcases : (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨
                (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
                (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) := by
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    have : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases this (π 0) with ha | ha | ha <;>
    rcases this (π 1) with hb | hb | hb <;>
    rcases this (π 2) with hc | hc | hc <;>
    simp_all
  have heq_perm : ∀ (σ : Equiv.Perm (Fin 3)),
      π 0 = σ 0 → π 1 = σ 1 → π 2 = σ 2 → π = σ := by
    intro σ ha hb hc
    apply Equiv.ext; intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
                     ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have hπ := heq_perm 1 ha hb hc; subst hπ; simp [cubicVand]
  · have hπ := heq_perm (Equiv.swap 1 2) ha hb hc; subst hπ
    simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]; ring
  · have hπ := heq_perm (Equiv.swap 0 1) ha hb hc; subst hπ
    simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]; ring
  · have hπ := heq_perm (Equiv.swap 0 1 * Equiv.swap 1 2) ha hb hc; subst hπ
    simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), mul_neg, mul_one, neg_neg,
      Units.val_one, Int.cast_one, one_mul, cubicVand, Function.comp_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · have hπ := heq_perm (Equiv.swap 0 2 * Equiv.swap 1 2) ha hb hc; subst hπ
    simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), mul_neg, mul_one, neg_neg,
      Units.val_one, Int.cast_one, one_mul, cubicVand, Function.comp_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    ring
  · have hπ := heq_perm (Equiv.swap 0 2) ha hb hc; subst hπ
    simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]; ring

private lemma equivariant_vandermonde_ratio_fixed {L : Type*} [Field L]
    (σ : L →+* L) (ψ : L → L) (r : Fin 3 → L) (π : Equiv.Perm (Fin 3))
    (hperm : ∀ i, σ (r i) = r (π i))
    (hcomm : ∀ i, σ (ψ (r i)) = ψ (σ (r i))) :
    σ (cubicVand (ψ ∘ r) / cubicVand r) = cubicVand (ψ ∘ r) / cubicVand r := by
  have hmap_vand : ∀ (f : Fin 3 → L), σ (cubicVand f) = cubicVand (σ ∘ f) := by
    intro f; unfold cubicVand; simp [map_mul, map_sub]
  have hsign_ne : ((Equiv.Perm.sign π : ℤ) : L) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
  have hnum : σ (cubicVand (ψ ∘ r)) = ((Equiv.Perm.sign π : ℤ) : L) * cubicVand (ψ ∘ r) := by
    rw [hmap_vand]
    have heq : σ ∘ (ψ ∘ r) = (ψ ∘ r) ∘ π := by ext i; simp [hcomm i, hperm i]
    rw [heq, cubicVand_comp_perm]
  have hden : σ (cubicVand r) = ((Equiv.Perm.sign π : ℤ) : L) * cubicVand r := by
    rw [hmap_vand]
    have heq : σ ∘ r = r ∘ π := by ext i; exact hperm i
    rw [heq, cubicVand_comp_perm]
  rw [map_div₀, hnum, hden, mul_div_mul_left _ _ hsign_ne]

theorem veluXMap_equivariant {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a b : K) (S : Finset L) (hS : S.image σ = S) (x : L) :
    σ (veluXMap (algebraMap K L a) (algebraMap K L b) S x) =
      veluXMap (algebraMap K L a) (algebraMap K L b) S (σ x) := by
  unfold veluXMap
  rw [map_add, map_sum]
  congr 1
  conv_rhs => rw [← hS]
  rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
  refine Finset.sum_congr rfl fun xQ _ => ?_
  simp only [map_add, map_mul, map_div₀, map_pow, map_sub, map_ofNat, AlgEquiv.commutes]

theorem kernel_roots_stable_under_galois {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (h : K[X]) (S : Finset L)
    (hS : ∀ x : L, x ∈ S ↔ (h.map (algebraMap K L)).eval x = 0) :
    S.image σ = S := by
  ext y
  simp only [Finset.mem_image, hS]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := Polynomial.aeval_algHom_apply σ.toAlgHom x h
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    change Polynomial.aeval (σ.toAlgHom x) h = 0
    rw [this, Polynomial.aeval_def, ← Polynomial.eval_map, hx, map_zero]
  · intro hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    have := Polynomial.aeval_algHom_apply σ.symm.toAlgHom y h
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    change Polynomial.aeval (σ.symm.toAlgHom y) h = 0
    rw [this, Polynomial.aeval_def, ← Polynomial.eval_map, hy, map_zero]

private lemma cubicPoly_eq_prod_of_three_distinct_roots {L : Type*} [Field L]
    (a' b' : L) (s : Fin 3 → L)
    (hroots : ∀ i : Fin 3, (cubicPoly a' b').eval (s i) = 0)
    (hinj : Function.Injective s) :
    cubicPoly a' b' = (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2)) := by
  set Q : L[X] := (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2))
  have hD_deg : (cubicPoly a' b' - Q).natDegree < 3 := by
    have hlead : cubicPoly a' b' - Q =
        C (s 0 + s 1 + s 2) * X ^ 2 +
        C (a' - (s 0 * s 1 + s 0 * s 2 + s 1 * s 2)) * X +
        C (b' + s 0 * s 1 * s 2) := by
      simp only [cubicPoly, Q, map_add, map_sub, map_mul]
      ring
    rw [hlead]
    compute_degree!
  have hD_eval : ∀ i : Fin 3, (cubicPoly a' b' - Q).eval (s i) = 0 := by
    intro i
    rw [eval_sub, hroots i]
    simp only [Q, eval_mul, eval_sub, eval_X, eval_C]
    fin_cases i <;> simp
  have hD_zero : cubicPoly a' b' - Q = 0 := by
    by_contra hne
    have hsub : Finset.univ.image s ⊆ (cubicPoly a' b' - Q).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hD_eval i
    have hcard : 3 ≤ (cubicPoly a' b' - Q).natDegree := by
      calc 3 = (Finset.univ.image s).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ (cubicPoly a' b' - Q).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (cubicPoly a' b' - Q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (cubicPoly a' b' - Q).natDegree := Polynomial.card_roots' _
    omega
  exact sub_eq_zero.mp hD_zero

/-! ## Section 3: Short-Weierstrass Correspondence with `Map.VeluSum` -/

section ShortVelu

variable {M : Type*} [Field M] {W : WeierstrassCurve M} [W.IsElliptic]
  (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
  {G : AddSubgroup W.toAffine.Point} {S : Finset W.toAffine.Point}
  (hS : ∀ Q ∈ S, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S → -Q = Q))
  (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S ∨ -Q ∈ S)
  (hodd : ∀ Q ∈ G, 2 • Q = 0 → Q = 0)

include ha1 ha2 ha3 in
private lemma short_equation_eq {P : W.toAffine.Point} (hP : P ≠ 0) :
    Map.yc P ^ 2 = Map.xc P ^ 3 + W.a₄ * Map.xc P + W.a₆ := by
  have he := Map.equation hP
  simp only [ha1, ha2, ha3, zero_mul, add_zero, zero_add] at he
  exact he

include hS hodd in
private lemma two_nsmul_ne_zero_of_mem_S {Q : W.toAffine.Point} (hQ : Q ∈ S) :
    2 • Q ≠ 0 :=
  fun h => (hS Q hQ).2.1 (hodd Q (hS Q hQ).1 h)

include hS hodd in
private lemma xc_injOn_S : Set.InjOn Map.xc (S : Set W.toAffine.Point) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hx
  rcases Map.eq_or_eq_neg (hS Q₁ hQ₁).2.1 (hS Q₂ hQ₂).2.1 hx with rfl | hneg
  · rfl
  · have hmem : -Q₂ ∈ S := hneg ▸ hQ₁
    have hself : -Q₂ = Q₂ := (hS Q₂ hQ₂).2.2 hmem
    have h2 : 2 • Q₂ = 0 := by rw [two_nsmul, add_eq_zero_iff_neg_eq]; exact hself
    exact (two_nsmul_ne_zero_of_mem_S hS hodd hQ₂ h2).elim

include ha1 ha2 ha3 hS hodd in
private lemma veluV_short {Q : W.toAffine.Point} (hQ : Q ∈ S) :
    Map.veluV Q = 2 * (3 * Map.xc Q ^ 2 + W.a₄) := by
  have h2 := two_nsmul_ne_zero_of_mem_S hS hodd hQ
  simp only [Map.veluV, ite_eq_right h2, Map.veluGx, ha1, ha2, mul_zero, zero_mul, add_zero, sub_zero]

include ha1 ha2 ha3 hS hodd in
private lemma veluU_short {Q : W.toAffine.Point} (hQ : Q ∈ S) :
    Map.veluU Q = 4 * (Map.xc Q ^ 3 + W.a₄ * Map.xc Q + W.a₆) := by
  have he := short_equation_eq ha1 ha2 ha3 (hS Q hQ).2.1
  simp only [Map.veluU, Map.veluGy, ha1, ha3, zero_mul, sub_zero]
  linear_combination 4 * he

include ha1 ha2 ha3 hS hodd in
lemma veluCurve_short :
    Map.veluCurve S =
      ⟨0, 0, 0,
        W.a₄ - 5 * ∑ xQ ∈ S.image Map.xc, 2 * (3 * xQ ^ 2 + W.a₄),
        W.a₆ - 7 * ∑ xQ ∈ S.image Map.xc,
          (4 * (xQ ^ 3 + W.a₄ * xQ + W.a₆) + xQ * (2 * (3 * xQ ^ 2 + W.a₄)))⟩ := by
  have hinj := xc_injOn_S hS hodd
  simp only [Map.veluCurve, ha1, ha2, ha3, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul,
    sub_zero]
  congr 1
  · congr 2
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun Q hQ => veluV_short ha1 ha2 ha3 hS hodd hQ
  · congr 2
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun Q hQ => by
      rw [veluU_short ha1 ha2 ha3 hS hodd hQ, veluV_short ha1 ha2 ha3 hS hodd hQ]

include ha1 ha2 ha3 hS hodd in
lemma veluX_eq_veluXMap (x : M) :
    Map.veluX S x = veluXMap W.a₄ W.a₆ (S.image Map.xc) x := by
  have hinj := xc_injOn_S hS hodd
  unfold Map.veluX veluXMap
  congr 1
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [veluV_short ha1 ha2 ha3 hS hodd hQ, veluU_short ha1 ha2 ha3 hS hodd hQ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, div_eq_mul_inv]

include ha1 ha2 ha3 hS hodd in
lemma veluY_eq_mul_deriv {F : Type*} [Field F] [Algebra M F] (x y : F) :
    Map.veluY S x y = y * (1 - ∑ Q ∈ S,
      (algebraMap M F (Map.veluV Q) / (x - algebraMap M F (Map.xc Q)) ^ 2 +
        2 * algebraMap M F (Map.veluU Q) / (x - algebraMap M F (Map.xc Q)) ^ 3)) := by
  unfold Map.veluY
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have h2 := two_nsmul_ne_zero_of_mem_S hS hodd hQ
  have hv : Map.veluV Q = 2 * Map.veluGx Q := by
    simp only [Map.veluV, ite_eq_right h2, ha1, zero_mul, sub_zero]
  have hgy : Map.veluGy Q = -2 * Map.yc Q := by
    simp only [Map.veluGy, ha1, ha3, zero_mul, sub_zero]
  simp only [ha1, ha3, zero_smul, zero_add, map_zero, add_zero, zero_mul, zero_sub,
    Algebra.smul_def, hv, hgy, map_mul, map_neg, map_ofNat]
  ring

include ha1 ha2 ha3 hS hodd in
lemma veluY_eq_veluYMap (x y : M) :
    Map.veluY S x y = veluYMap W.a₄ W.a₆ (S.image Map.xc) x y := by
  rw [veluY_eq_mul_deriv ha1 ha2 ha3 hS hodd]
  have hinj := xc_injOn_S hS hodd
  unfold veluYMap
  congr 2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [veluV_short ha1 ha2 ha3 hS hodd hQ, veluU_short ha1 ha2 ha3 hS hodd hQ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-! ## Section 4: Denominator-Cleared Vélu Polynomials, `hr'_fac`, and Smoothness -/

private noncomputable def veluD (S : Finset W.toAffine.Point) : M[X] :=
  ∏ Q ∈ S, (X - C (Map.xc Q))

private noncomputable def veluNX (S : Finset W.toAffine.Point) : M[X] :=
  X * veluD S ^ 2 +
    ∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
      (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2

private noncomputable def veluND (S : Finset W.toAffine.Point) : M[X] :=
  veluD S ^ 3 -
    ∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (2 * Map.veluU Q)) *
      (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3

private lemma veluD_eq_mul_erase {Q : W.toAffine.Point} (hQ : Q ∈ S) :
    veluD S = (X - C (Map.xc Q)) * ∏ R ∈ S.erase Q, (X - C (Map.xc R)) := by
  unfold veluD
  rw [mul_comm, Finset.prod_erase_mul _ _ hQ]

private lemma veluD_monic : (veluD S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun Q _ => Polynomial.monic_X_sub_C _

private lemma veluD_natDegree : (veluD S).natDegree = S.card := by
  unfold veluD
  rw [Polynomial.natDegree_prod_of_monic _ _ fun Q _ => Polynomial.monic_X_sub_C _]
  simp [Polynomial.natDegree_X_sub_C]

private lemma veluD_eval_ne_zero {x : M} (hx : ∀ Q ∈ S, x ≠ Map.xc Q) :
    (veluD S).eval x ≠ 0 := by
  unfold veluD
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun Q hQ => by
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hx Q hQ)

private lemma veluNX_eval {x : M} (hx : ∀ Q ∈ S, x ≠ Map.xc Q) :
    (veluNX S).eval x = (veluD S).eval x ^ 2 * Map.veluX S x := by
  unfold veluNX Map.veluX
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [show eval x (∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) =
      ∑ Q ∈ S, eval x ((C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) from map_sum (evalRingHom x) _ _]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    have hD := congrArg (Polynomial.eval x) (veluD_eq_mul_erase hQ)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hD
    have hne : x - Map.xc Q ≠ 0 := sub_ne_zero.mpr (hx Q hQ)
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
    rw [hD]
    field_simp [hne]

private lemma veluND_eval {x : M} (hx : ∀ Q ∈ S, x ≠ Map.xc Q) :
    (veluND S).eval x =
      (veluD S).eval x ^ 3 * (1 - ∑ Q ∈ S,
        (Map.veluV Q / (x - Map.xc Q) ^ 2 + 2 * Map.veluU Q / (x - Map.xc Q) ^ 3)) := by
  unfold veluND
  rw [eval_sub, eval_pow, mul_sub, mul_one, Finset.mul_sum]
  rw [show eval x (∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (2 * Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3) =
      ∑ Q ∈ S, eval x ((C (Map.veluV Q) * (X - C (Map.xc Q)) + C (2 * Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3) from map_sum (evalRingHom x) _ _]
  congr 1
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hD := congrArg (Polynomial.eval x) (veluD_eq_mul_erase hQ)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hD
  have hne : x - Map.xc Q ≠ 0 := sub_ne_zero.mpr (hx Q hQ)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  rw [hD]
  field_simp [hne]

private lemma veluNX_eval_ratFunc {F : Type*} [Field F] [Algebra M F]
    {x : F} (hx : ∀ Q ∈ S, x ≠ algebraMap M F (Map.xc Q)) :
    ((veluNX S).map (algebraMap M F)).eval x =
      ((veluD S).map (algebraMap M F)).eval x ^ 2 * Map.veluX S x := by
  unfold veluNX Map.veluX
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_sub, Polynomial.map_C,
    eval_add, eval_mul, eval_pow, eval_X, Algebra.smul_def, mul_add, Finset.mul_sum]
  rw [show eval x (∑ Q ∈ S,
        (C ((algebraMap M F) (Map.veluV Q)) * (X - C ((algebraMap M F) (Map.xc Q))) +
          C ((algebraMap M F) (Map.veluU Q))) *
        Polynomial.map (algebraMap M F) (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) =
      ∑ Q ∈ S, eval x (
        (C ((algebraMap M F) (Map.veluV Q)) * (X - C ((algebraMap M F) (Map.xc Q))) +
          C ((algebraMap M F) (Map.veluU Q))) *
        Polynomial.map (algebraMap M F) (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) from
    map_sum (evalRingHom x) _ _]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    have hD := congrArg (fun p : M[X] => (p.map (algebraMap M F)).eval x) (veluD_eq_mul_erase hQ)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_mul, eval_sub, eval_X, eval_C] at hD
    have hne : x - algebraMap M F (Map.xc Q) ≠ 0 := sub_ne_zero.mpr (hx Q hQ)
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
    rw [hD]
    field_simp [hne]

private lemma veluND_eval_ratFunc {F : Type*} [Field F] [Algebra M F]
    {x : F} (hx : ∀ Q ∈ S, x ≠ algebraMap M F (Map.xc Q)) :
    ((veluND S).map (algebraMap M F)).eval x =
      ((veluD S).map (algebraMap M F)).eval x ^ 3 * (1 - ∑ Q ∈ S,
        (algebraMap M F (Map.veluV Q) / (x - algebraMap M F (Map.xc Q)) ^ 2 +
          2 * algebraMap M F (Map.veluU Q) / (x - algebraMap M F (Map.xc Q)) ^ 3)) := by
  unfold veluND
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat,
    eval_sub, eval_pow, mul_sub, mul_one, Finset.mul_sum, map_mul, map_ofNat]
  rw [show eval x (∑ Q ∈ S, (C (algebraMap M F (Map.veluV Q)) * X -
        C (algebraMap M F (Map.veluV Q)) * C (algebraMap M F (Map.xc Q)) +
        2 * C (algebraMap M F (Map.veluU Q))) *
        Polynomial.map (algebraMap M F) (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3) =
      ∑ Q ∈ S, eval x ((C (algebraMap M F (Map.veluV Q)) * X -
        C (algebraMap M F (Map.veluV Q)) * C (algebraMap M F (Map.xc Q)) +
        2 * C (algebraMap M F (Map.veluU Q))) *
        Polynomial.map (algebraMap M F) (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3) from
    map_sum (evalRingHom x) _ _]
  congr 1
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hD := congrArg (fun p : M[X] => (p.map (algebraMap M F)).eval x) (veluD_eq_mul_erase hQ)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    eval_mul, eval_sub, eval_X, eval_C] at hD
  have hne : x - algebraMap M F (Map.xc Q) ≠ 0 := sub_ne_zero.mpr (hx Q hQ)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat]
  rw [hD]
  field_simp [hne]

/-- Polynomial quotient-rule identity `N_X' D² - N_X (D²)' = D N_D` in `M[X]`. -/
private lemma veluNX_deriv_identity :
    (veluNX S).derivative * veluD S ^ 2 - veluNX S * (veluD S ^ 2).derivative =
      veluD S * veluND S := by
  have hterm : ∀ Q ∈ S,
      let EQ := ∏ R ∈ S.erase Q, (X - C (Map.xc R))
      let PQ := C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)
      let P'Q := C (Map.veluV Q) * (X - C (Map.xc Q)) + C (2 * Map.veluU Q)
      (PQ * EQ ^ 2).derivative * veluD S ^ 2 - (PQ * EQ ^ 2) * (veluD S ^ 2).derivative =
        -(veluD S * (P'Q * EQ ^ 3)) := by
    intro Q hQ
    dsimp only
    set EQ : M[X] := ∏ R ∈ S.erase Q, (X - C (Map.xc R))
    have hD : veluD S = (X - C (Map.xc Q)) * EQ := veluD_eq_mul_erase hQ
    have hD_der : (veluD S).derivative = EQ + (X - C (Map.xc Q)) * EQ.derivative := by
      rw [hD, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have hPQ_der : (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)).derivative =
        C (Map.veluV Q) := by
      simp [derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X]
    rw [derivative_mul, hPQ_der, derivative_pow, derivative_pow, hD_der, hD, map_mul, map_ofNat]
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, C_ofNat]
    ring
  unfold veluNX veluND
  rw [derivative_add, derivative_mul, derivative_X, one_mul, derivative_sum]
  rw [add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, mul_sub, Finset.mul_sum]
  have hsum :
      (∑ Q ∈ S, ((C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
          (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2).derivative * veluD S ^ 2) -
      (∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
          (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2 * (veluD S ^ 2).derivative) =
      -(∑ Q ∈ S, veluD S * ((C (Map.veluV Q) * (X - C (Map.xc Q)) + C (2 * Map.veluU Q)) *
          (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 3)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun Q hQ => hterm Q hQ
  linear_combination hsum

private lemma veluNX_sub_monic_and_deg (X₀ : M) :
    (veluNX S - C X₀ * veluD S ^ 2).Monic ∧
    (veluNX S - C X₀ * veluD S ^ 2).natDegree = 2 * S.card + 1 := by
  have hD2_mon : (veluD S ^ 2).Monic := (veluD_monic (S := S)).pow 2
  have hD2_deg : (veluD S ^ 2).natDegree = 2 * S.card := by
    rw [Polynomial.natDegree_pow, veluD_natDegree]
  have hlead_mon : (X * veluD S ^ 2).Monic := Polynomial.monic_X.mul hD2_mon
  have hlead_deg : (X * veluD S ^ 2).natDegree = 2 * S.card + 1 := by
    rw [Polynomial.monic_X.natDegree_mul hD2_mon, Polynomial.natDegree_X, hD2_deg, add_comm]
  have htail_lt :
      ((∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
          (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) - C X₀ * veluD S ^ 2).natDegree <
        2 * S.card + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun Q hQ => ?_⟩
      have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨Q, hQ⟩
      have hlin_deg : (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)).natDegree ≤ 1 := by
        compute_degree!
      have hE_deg : (∏ R ∈ S.erase Q, (X - C (Map.xc R))).natDegree = S.card - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun R _ => Polynomial.monic_X_sub_C _]
        simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem hQ]
      have hE2_deg : ((∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2).natDegree = 2 * (S.card - 1) := by
        rw [Polynomial.natDegree_pow, hE_deg]
      refine Polynomial.natDegree_mul_le.trans_lt ?_
      omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      omega
  have hrewrite : veluNX S - C X₀ * veluD S ^ 2 =
      X * veluD S ^ 2 +
        ((∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
          (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) - C X₀ * veluD S ^ 2) := by
    unfold veluNX; ring
  rw [hrewrite]
  have hdeg : (X * veluD S ^ 2 +
      ((∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) - C X₀ * veluD S ^ 2)).natDegree =
      2 * S.card + 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hlead_deg]), hlead_deg]
  have hmon : (X * veluD S ^ 2 +
      ((∑ Q ∈ S, (C (Map.veluV Q) * (X - C (Map.xc Q)) + C (Map.veluU Q)) *
        (∏ R ∈ S.erase Q, (X - C (Map.xc R))) ^ 2) - C X₀ * veluD S ^ 2)).Monic :=
    hlead_mon.add_of_left (Polynomial.degree_lt_degree (by rwa [hlead_deg]))
  exact ⟨hmon, hdeg⟩

include ha1 ha2 ha3 hS hG hodd in
/-- **Function-field specialization of `Map.velu_equation`**:
the exact denominator-cleared short-Weierstrass Vélu curve identity holds in `M[X]`. -/
theorem velu_short_poly_eq :
    veluNX S ^ 3 + C (Map.veluCurve S).a₄ * veluNX S * veluD S ^ 4 +
      C (Map.veluCurve S).a₆ * veluD S ^ 6 =
    cubicPoly W.a₄ W.a₆ * veluND S ^ 2 := by
  let f : M[X] := cubicPoly W.a₄ W.a₆
  let g : (RatFunc M)[X] := X ^ 2 - C (algebraMap M[X] (RatFunc M) f)
  have hf_mon : f.Monic := by
    change (X ^ 3 + C W.a₄ * X + C W.a₆).Monic
    monicity!
  have hf_deg : f.natDegree = 3 := by
    change (X ^ 3 + C W.a₄ * X + C W.a₆).natDegree = 3
    compute_degree!
  have hg_mon : g.Monic := by
    change Monic (X ^ 2 - C (algebraMap M[X] (RatFunc M) f) : (RatFunc M)[X])
    monicity!
  have hg_deg : g.natDegree = 2 := by
    change natDegree (X ^ 2 - C (algebraMap M[X] (RatFunc M) f) : (RatFunc M)[X]) = 2
    compute_degree!
  have hg_irred : Irreducible g := by
    rw [Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hg_mon (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun u hu => ?_
    have hroot : u ^ 2 = algebraMap M[X] (RatFunc M) f := by
      have h := (Polynomial.mem_roots hg_mon.ne_zero).mp hu
      simp only [g, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
      exact h
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M[X]) u
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
    have hq_map : algebraMap M[X] (RatFunc M) q ≠ 0 := by
      simpa using (IsFractionRing.injective M[X] (RatFunc M)).ne hq0
    have hpoly : p ^ 2 = f * q ^ 2 := by
      apply IsFractionRing.injective M[X] (RatFunc M)
      simp only [map_pow, map_mul]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hq_map)] at hroot
      exact hroot
    have hp0 : p ≠ 0 := by
      intro hp
      rw [hp, zero_pow two_ne_zero] at hpoly
      exact (mul_ne_zero hf_mon.ne_zero (pow_ne_zero 2 hq0)) hpoly.symm
    have hdeg_eq := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hf_mon.ne_zero (pow_ne_zero 2 hq0),
      Polynomial.natDegree_pow, hf_deg] at hdeg_eq
    omega
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let F := AdjoinRoot g
  let φ_MF : M →+* F := (algebraMap (RatFunc M) F).comp (algebraMap M (RatFunc M))
  letI : Algebra M F := Algebra.compHom F φ_MF
  let x_gen : F := algebraMap (RatFunc M) F RatFunc.X
  let y_gen : F := AdjoinRoot.root g
  have hmap_RF : ∀ q : M[X],
      algebraMap (RatFunc M) F (algebraMap M[X] (RatFunc M) q) =
        (q.map (algebraMap M F)).eval x_gen := by
    intro q
    induction q using Polynomial.induction_on' with
    | add r s hr hs =>
      simp only [map_add, Polynomial.map_add, eval_add, hr, hs]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, eval_mul, eval_pow, eval_C, eval_X, x_gen]
      rfl
  have hx_trans : Transcendental M x_gen := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := halg
    have hinjF : Function.Injective (algebraMap (RatFunc M) F) := RingHom.injective _
    have hp_ev : (p.map (algebraMap M F)).eval x_gen = 0 := by
      rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
    have hp_rat : algebraMap M[X] (RatFunc M) p = 0 :=
      hinjF (by rw [hmap_RF p, hp_ev, map_zero])
    exact hp0 (IsFractionRing.injective M[X] (RatFunc M) (by rwa [map_zero]))
  have hx_ne : ∀ Q ∈ S, x_gen ≠ algebraMap M F (Map.xc Q) := by
    intro Q _ h
    exact hx_trans (h ▸ isAlgebraic_algebraMap _)
  have hy_sq : y_gen ^ 2 = x_gen ^ 3 + algebraMap M F W.a₄ * x_gen + algebraMap M F W.a₆ := by
    have hroot : g.eval₂ (algebraMap (RatFunc M) F) y_gen = 0 := AdjoinRoot.eval₂_root g
    simp only [g, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot
    rw [hroot, hmap_RF f, show f = cubicPoly W.a₄ W.a₆ from rfl, cubicPoly_map]
    unfold cubicPoly
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have heq_base : (W.baseChange F).toAffine.Equation x_gen y_gen := by
    rw [Affine.equation_iff]
    simp only [Map.baseChange_a, ha1, ha2, ha3, map_zero, zero_mul, add_zero, zero_add]
    exact hy_sq
  let P_gen : Map.Pt W F :=
    .some x_gen y_gen (Affine.equation_iff_nonsingular.mp heq_base)
  have hve := Map.velu_equation hS hG (P := P_gen) hx_trans
  rw [Affine.equation_iff] at hve
  have hcs := veluCurve_short ha1 ha2 ha3 hS hodd
  have hca1 : (Map.veluCurve S).a₁ = 0 := by rw [hcs]
  have hca2 : (Map.veluCurve S).a₂ = 0 := by rw [hcs]
  have hca3 : (Map.veluCurve S).a₃ = 0 := by rw [hcs]
  simp only [Map.baseChange_a, hca1, hca2, hca3, map_zero, zero_mul, add_zero, zero_add] at hve
  have hY := veluY_eq_mul_deriv ha1 ha2 ha3 hS hodd x_gen y_gen
  change Map.veluY S x_gen y_gen ^ 2 =
      Map.veluX S x_gen ^ 3 + algebraMap M F (Map.veluCurve S).a₄ * Map.veluX S x_gen +
        algebraMap M F (Map.veluCurve S).a₆ at hve
  rw [hY, mul_pow, hy_sq] at hve
  have hNX_ev := veluNX_eval_ratFunc hx_ne
  have hND_ev := veluND_eval_ratFunc hx_ne
  have hcleared :
      ((veluNX S ^ 3 + C (Map.veluCurve S).a₄ * veluNX S * veluD S ^ 4 +
        C (Map.veluCurve S).a₆ * veluD S ^ 6).map (algebraMap M F)).eval x_gen =
      ((cubicPoly W.a₄ W.a₆ * veluND S ^ 2).map (algebraMap M F)).eval x_gen := by
    set d : F := ((veluD S).map (algebraMap M F)).eval x_gen
    set sY : F := 1 - ∑ Q ∈ S,
      (algebraMap M F (Map.veluV Q) / (x_gen - algebraMap M F (Map.xc Q)) ^ 2 +
        2 * algebraMap M F (Map.veluU Q) / (x_gen - algebraMap M F (Map.xc Q)) ^ 3)
    have h1 : ((veluNX S ^ 3 + C (Map.veluCurve S).a₄ * veluNX S * veluD S ^ 4 +
          C (Map.veluCurve S).a₆ * veluD S ^ 6).map (algebraMap M F)).eval x_gen =
        d ^ 6 * (Map.veluX S x_gen ^ 3 + algebraMap M F (Map.veluCurve S).a₄ * Map.veluX S x_gen +
          algebraMap M F (Map.veluCurve S).a₆) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        eval_add, eval_mul, eval_pow, eval_C, hNX_ev]
      change (d ^ 2 * Map.veluX S x_gen) ^ 3 +
          algebraMap M F (Map.veluCurve S).a₄ * (d ^ 2 * Map.veluX S x_gen) * d ^ 4 +
          algebraMap M F (Map.veluCurve S).a₆ * d ^ 6 = _
      ring
    have h2 : ((cubicPoly W.a₄ W.a₆ * veluND S ^ 2).map (algebraMap M F)).eval x_gen =
        d ^ 6 * ((x_gen ^ 3 + algebraMap M F W.a₄ * x_gen + algebraMap M F W.a₆) * sY ^ 2) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, hND_ev, cubicPoly_map]
      unfold cubicPoly
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      change (x_gen ^ 3 + algebraMap M F W.a₄ * x_gen + algebraMap M F W.a₆) * (d ^ 3 * sY) ^ 2 = _
      ring
    rw [h1, h2, hve]
  set diff : M[X] :=
    (veluNX S ^ 3 + C (Map.veluCurve S).a₄ * veluNX S * veluD S ^ 4 +
      C (Map.veluCurve S).a₆ * veluD S ^ 6) - cubicPoly W.a₄ W.a₆ * veluND S ^ 2
  have hdiff_ev : Polynomial.aeval x_gen diff = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_sub, eval_sub]
    exact sub_eq_zero.mpr hcleared
  by_contra hne
  exact hx_trans ⟨diff, sub_ne_zero.mpr hne, hdiff_ev⟩

include ha1 ha2 ha3 hS hG hodd in
/-- Every non-kernel `2`-torsion root `x` of `cubicPoly W.a₄ W.a₆` maps under `veluXMap`
to a root of `cubicPoly (Map.veluCurve S).a₄ (Map.veluCurve S).a₆`. -/
theorem velu_short_two_torsion_root {x : M}
    (hx_root : (cubicPoly W.a₄ W.a₆).eval x = 0)
    (hx_ne : ∀ Q ∈ S, x ≠ Map.xc Q) :
    (cubicPoly (Map.veluCurve S).a₄ (Map.veluCurve S).a₆).eval
      (veluXMap W.a₄ W.a₆ (S.image Map.xc) x) = 0 := by
  have hev := congrArg (Polynomial.eval x) (velu_short_poly_eq ha1 ha2 ha3 hS hG hodd)
  have hDne : (veluD S).eval x ≠ 0 := veluD_eval_ne_zero hx_ne
  simp only [eval_add, eval_mul, eval_pow, eval_C, hx_root, zero_mul,
    veluNX_eval hx_ne] at hev
  rw [← veluX_eq_veluXMap ha1 ha2 ha3 hS hodd]
  unfold cubicPoly
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  exact mul_left_cancel₀ (pow_ne_zero 6 hDne) (by linear_combination hev)

include ha1 ha2 ha3 hS hG hodd in
/-- Exact monic degree-`|G|` factorization of `veluNX S - X₀ * veluD S ^ 2` at the image `X₀`
of any nonzero `2`-torsion point `P` on `W` (with `yc P = 0`). -/
theorem velu_short_NX_sub_eq_prod {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (h2P : 2 • P = 0) (hPy0 : Map.yc P = 0) :
    veluNX S - C (Map.veluX S (Map.xc P)) * veluD S ^ 2 =
      (X - C (Map.xc P)) * ∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2 := by
  set x₀ : M := Map.xc P
  have hP_not_mem : P ∉ G := fun hPG => hP0 (hodd P hPG h2P)
  have hP_not_map : P ∉ G.map (Map.incl M W) := by
    intro ⟨Q, hQ, hQP⟩
    have hQP' : Q = P := by
      have hid : ∀ R : W.toAffine.Point, Map.incl M W R = R := fun R => by cases R <;> rfl
      rwa [hid Q] at hQP
    exact hP_not_mem (hQP' ▸ hQ)
  have hPQ_ne0 : ∀ Q ∈ S, P + Q ≠ 0 := fun Q hQ h =>
    hP_not_mem (by rw [eq_neg_of_add_eq_zero_left h]; exact G.neg_mem (hS Q hQ).1)
  have hPQ_not_mem_S : ∀ Q ∈ S, ∀ R ∈ S, Map.xc (P + Q) ≠ Map.xc R := by
    intro Q hQ R hR heq
    rcases Map.eq_or_eq_neg (hPQ_ne0 Q hQ) (hS R hR).2.1 heq with h | h
    · exact hP_not_mem (by
        have : P = R - Q := eq_sub_of_add_eq h
        rw [this]; exact G.sub_mem (hS R hR).1 (hS Q hQ).1)
    · exact hP_not_mem (by
        have : P = -R - Q := eq_sub_of_add_eq h
        rw [this]; exact G.sub_mem (G.neg_mem (hS R hR).1) (hS Q hQ).1)
  have hx₀_not_S : ∀ Q ∈ S, x₀ ≠ Map.xc Q :=
    ((Map.not_mem_iff hS hG).mp hP_not_map).2
  set Fpoly : M[X] := veluNX S - C (Map.veluX S x₀) * veluD S ^ 2
  have hF_root0 : X - C x₀ ∣ Fpoly := by
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_C, eval_pow,
      veluNX_eval hx₀_not_S]
    ring
  have hF_rootQ : ∀ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2 ∣ Fpoly := by
    intro Q hQ
    set xQ := Map.xc (P + Q)
    have hDne : (veluD S).eval xQ ≠ 0 := veluD_eval_ne_zero (hPQ_not_mem_S Q hQ)
    have hQ_mem_map : Q ∈ G.map (Map.incl M W) := ⟨Q, (hS Q hQ).1, by cases Q <;> rfl⟩
    have hadd := Map.velu_add hS hG hP_not_map hQ_mem_map
    have hWbc : W = W.baseChange M := by cases W; rfl
    have hPQ_heq : (P + Q : W.toAffine.Point) ≍ (P + Q : (W.baseChange M).toAffine.Point) := by
      have : ∀ (V : WeierstrassCurve M) (p q : V.toAffine.Point),
          (p + q : V.toAffine.Point) ≍ (p + q : (V.baseChange M).toAffine.Point) := by
        intro V p q; cases V; rfl
      exact this W P Q
    have hF0 : Fpoly.eval xQ = 0 := by
      rw [show Fpoly = veluNX S - C (Map.veluX S x₀) * veluD S ^ 2 from rfl,
        eval_sub, eval_mul, eval_C, eval_pow, veluNX_eval (hPQ_not_mem_S Q hQ)]
      have h1 : Map.veluX S xQ = Map.veluX S x₀ := by
        convert hadd.1
        all_goals first | rfl | exact hWbc | exact hPQ_heq
      rw [h1]; ring
    have hveluY0 : Map.veluY S xQ (Map.yc (P + Q)) = 0 := by
      have h2 : Map.veluY S xQ (Map.yc (P + Q)) = Map.veluY S x₀ 0 := by
        rw [← hPy0]
        convert hadd.2
        all_goals first | rfl | exact hWbc | exact hPQ_heq
      rw [h2, veluY_eq_mul_deriv ha1 ha2 ha3 hS hodd, zero_mul]
    have hyQ_ne : Map.yc (P + Q) ≠ 0 := by
      intro hy
      have h2PQ : 2 • (P + Q) = 0 := by
        rw [← Map.veluGy_eq_zero_iff (hPQ_ne0 Q hQ)]
        simp [Map.veluGy, ha1, ha3, hy]
      rw [nsmul_add, h2P, zero_add] at h2PQ
      exact two_nsmul_ne_zero_of_mem_S hS hodd hQ h2PQ
    have hderiv0 : (1 - ∑ R ∈ S,
        (Map.veluV R / (xQ - Map.xc R) ^ 2 + 2 * Map.veluU R / (xQ - Map.xc R) ^ 3)) = 0 := by
      rw [veluY_eq_mul_deriv ha1 ha2 ha3 hS hodd] at hveluY0
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        (mul_eq_zero.mp hveluY0).resolve_left hyQ_ne
    have hND0 : (veluND S).eval xQ = 0 := by
      rw [veluND_eval (hPQ_not_mem_S Q hQ), hderiv0, mul_zero]
    have hFder_eq : Fpoly.derivative * veluD S ^ 2 - Fpoly * (veluD S ^ 2).derivative =
        veluD S * veluND S := by
      rw [show Fpoly = veluNX S - C (Map.veluX S x₀) * veluD S ^ 2 from rfl,
        derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      linear_combination veluNX_deriv_identity (S := S)
    have hFder0 : Fpoly.derivative.eval xQ = 0 := by
      have hev := congrArg (Polynomial.eval xQ) hFder_eq
      simp only [eval_sub, eval_mul, eval_pow, hF0, zero_mul, sub_zero, hND0, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hDne)
    obtain ⟨H, hH⟩ := (Polynomial.dvd_iff_isRoot.mpr hF0)
    have hH0 : H.eval xQ = 0 := by
      have hd := congrArg (fun p : M[X] => p.derivative.eval xQ) hH
      rw [hFder0, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
      exact hd.symm
    obtain ⟨K, hK⟩ := (Polynomial.dvd_iff_isRoot.mpr hH0)
    exact ⟨K, by rw [hH, hK]; ring⟩
  have hPQ_inj : Set.InjOn (fun Q => Map.xc (P + Q)) (S : Set W.toAffine.Point) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    rcases Map.eq_or_eq_neg (hPQ_ne0 Q₁ hQ₁) (hPQ_ne0 Q₂ hQ₂) heq with h | h
    · exact add_left_cancel h
    · have hsum0 : Q₁ + Q₂ = 0 := by
        have h' : P + Q₁ + (P + Q₂) = 0 := by rw [h, neg_add_cancel]
        have h'' : 2 • P + (Q₁ + Q₂) = 0 := by rw [two_nsmul]; abel_nf at h' ⊢; exact h'
        rwa [h2P, zero_add] at h''
      have hneg : -Q₂ = Q₁ := (eq_neg_of_add_eq_zero_left hsum0).symm
      have hself : -Q₂ = Q₂ := (hS Q₂ hQ₂).2.2 (hneg ▸ hQ₁)
      exact (two_nsmul_ne_zero_of_mem_S hS hodd hQ₂
        (by rw [two_nsmul, add_eq_zero_iff_neg_eq]; exact hself)).elim
  have hPQ_ne_x0 : ∀ Q ∈ S, x₀ ≠ Map.xc (P + Q) := by
    intro Q hQ heq
    rcases Map.eq_or_eq_neg hP0 (hPQ_ne0 Q hQ) heq with h | h
    · exact (hS Q hQ).2.1 (by
        have : P + 0 = P + Q := by simpa using h
        exact (add_left_cancel this).symm)
    · have h' : 2 • P + Q = 0 := by
        have : P + (P + Q) = 0 := by
          have := congrArg (· + (P + Q)) h
          simpa [neg_add_cancel] using this
        rw [two_nsmul, add_assoc]
        exact this
      rw [h2P, zero_add] at h'
      exact (hS Q hQ).2.1 h'
  have hcop_lin : ∀ a b : M, a ≠ b → IsCoprime (X - C a : M[X]) (X - C b) := fun a b hab =>
    ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
          = C (b - a)⁻¹ * C (b - a) := by simp only [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]⟩
  have hprod_dvd : (∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2) ∣ Fpoly :=
    Finset.prod_dvd_of_coprime
      (fun Q₁ hQ₁ Q₂ hQ₂ hne =>
        (hcop_lin _ _ (fun h => hne (hPQ_inj hQ₁ hQ₂ h))).pow (m := 2) (n := 2))
      hF_rootQ
  have hcop0 : IsCoprime (X - C x₀ : M[X]) (∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2) :=
    IsCoprime.prod_right fun Q hQ => (hcop_lin _ _ (hPQ_ne_x0 Q hQ)).pow_right
  have hdvd : (X - C x₀) * ∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2 ∣ Fpoly :=
    hcop0.mul_dvd hF_root0 hprod_dvd
  have hF_md := veluNX_sub_monic_and_deg (S := S) (Map.veluX S x₀)
  have hR_mon : ((X - C x₀) * ∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2).Monic :=
    (Polynomial.monic_X_sub_C _).mul
      (Polynomial.monic_prod_of_monic _ _ fun Q _ => (Polynomial.monic_X_sub_C _).pow 2)
  have hR_deg : ((X - C x₀) * ∏ Q ∈ S, (X - C (Map.xc (P + Q))) ^ 2).natDegree = 2 * S.card + 1 := by
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul
        (Polynomial.monic_prod_of_monic _ _ fun Q _ => (Polynomial.monic_X_sub_C _).pow 2),
      Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ fun Q _ => (Polynomial.monic_X_sub_C _).pow 2]
    simp [Polynomial.natDegree_pow, mul_comm, add_comm]
  exact (Polynomial.eq_of_monic_of_associated hR_mon hF_md.1
    (associated_of_dvd_of_natDegree_le hdvd hF_md.1.ne_zero (by omega))).symm

include ha1 ha2 ha3 hS hG hodd in
private lemma velu_short_xMap_inj_aux (r : Fin 3 → M)
    (hinj_r : Function.Injective r)
    (hroot_r : ∀ i : Fin 3, (cubicPoly W.a₄ W.a₆).eval (r i) = 0) :
    Function.Injective (fun i : Fin 3 => veluXMap W.a₄ W.a₆ (S.image Map.xc) (r i)) ∧
    ∀ i : Fin 3, ∀ Q ∈ S, r i ≠ Map.xc Q := by
  have hns_r : ∀ i : Fin 3, W.toAffine.Nonsingular (r i) 0 := fun i =>
    Affine.equation_iff_nonsingular.mp (by
      rw [Affine.equation_iff]
      simp only [ha1, ha2, ha3, zero_mul, add_zero]
      have h := hroot_r i
      unfold cubicPoly at h
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
      simpa using h.symm)
  let P : Fin 3 → W.toAffine.Point := fun i => .some (r i) 0 (hns_r i)
  have hP0 : ∀ i : Fin 3, P i ≠ 0 := fun _ h => by cases h
  have h2P : ∀ i : Fin 3, 2 • P i = 0 := fun i => by
    rw [← Map.veluGy_eq_zero_iff (hP0 i)]
    simp only [Map.veluGy, ha1, ha3, zero_mul, sub_zero]
    change -2 * (0 : M) = 0
    ring
  have hP_not_S : ∀ i : Fin 3, ∀ Q ∈ S, r i ≠ Map.xc Q := fun i Q hQ heq => by
    rcases Map.eq_or_eq_neg (hP0 i) (hS Q hQ).2.1 heq with h | h
    · exact two_nsmul_ne_zero_of_mem_S hS hodd hQ (h ▸ h2P i)
    · have h2Q : 2 • Q = 0 := by
        have hp := h2P i; rw [h, smul_neg, neg_eq_zero] at hp; exact hp
      exact two_nsmul_ne_zero_of_mem_S hS hodd hQ h2Q
  refine ⟨fun i j hij => ?_, hP_not_S⟩
  by_contra hne
  have heq_velu : Map.veluX S (r j) = Map.veluX S (r i) := by
    rw [veluX_eq_veluXMap ha1 ha2 ha3 hS hodd, veluX_eq_veluXMap ha1 ha2 ha3 hS hodd]
    exact hij.symm
  have hfacF :
      veluNX S - C (Map.veluX S (r i)) * veluD S ^ 2 =
        (X - C (r i)) * ∏ Q ∈ S, (X - C (Map.xc (P i + Q))) ^ 2 :=
    velu_short_NX_sub_eq_prod ha1 ha2 ha3 hS hG hodd (P := P i) (hP0 i) (h2P i) rfl
  have hFeval0 : (veluNX S - C (Map.veluX S (r i)) * veluD S ^ 2).eval (r j) = 0 := by
    rw [eval_sub, eval_mul, eval_C, eval_pow, veluNX_eval (hP_not_S j), heq_velu]; ring
  rw [hfacF, eval_mul, eval_sub, eval_X, eval_C,
    show eval (r j) (∏ Q ∈ S, (X - C (Map.xc (P i + Q))) ^ 2) =
      ∏ Q ∈ S, eval (r j) ((X - C (Map.xc (P i + Q))) ^ 2) from map_prod (evalRingHom (r j)) _ _]
    at hFeval0
  rcases mul_eq_zero.mp hFeval0 with h0 | hprod0
  · exact hne (hinj_r (sub_eq_zero.mp h0)).symm
  · obtain ⟨Q, hQ, hQ0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    rw [eval_pow, eval_sub, eval_X, eval_C, sq_eq_zero_iff, sub_eq_zero] at hQ0
    have hPQ0 : P i + Q ≠ 0 := fun h => by
      have hPiQ : P i = -Q := eq_neg_of_add_eq_zero_left h
      have h2Q : 2 • Q = 0 := by
        have hp := h2P i; rw [hPiQ, smul_neg, neg_eq_zero] at hp; exact hp
      exact two_nsmul_ne_zero_of_mem_S hS hodd hQ h2Q
    have h2Q : 2 • Q = 0 := by
      rcases Map.eq_or_eq_neg (hP0 j) hPQ0 hQ0 with h | h
      · have h' : 2 • (P i + Q) = 2 • P j := by rw [← h]
        rw [nsmul_add, h2P i, h2P j, zero_add] at h'; exact h'
      · have h' : P j + (P i + Q) = 0 := by
          have := congrArg (· + (P i + Q)) h
          simpa [neg_add_cancel] using this
        have h'' : 2 • P j + 2 • (P i + Q) = 0 := by rw [← nsmul_add, h', nsmul_zero]
        rw [nsmul_add, h2P i, h2P j, zero_add, zero_add] at h''
        exact h''
    exact two_nsmul_ne_zero_of_mem_S hS hodd hQ h2Q

include ha1 ha2 ha3 hS hG hodd in
/-- **Main `hr'_fac` & smoothness theorem for ANY odd-order subgroup `G` on `y² = x³ + ax + b`**:
`veluXMap` sends the three distinct `2`-torsion roots `r 0, r 1, r 2` injectively to the three
roots of `cubicPoly (veluCurve S).a₄ (veluCurve S).a₆`, yielding `hr'_fac` and `Δ(E') ≠ 0`. -/
theorem velu_short_hr'_fac_and_smooth (r : Fin 3 → M)
    (hr_fac : cubicPoly W.a₄ W.a₆ = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    let Sx := S.image Map.xc
    let a' := (Map.veluCurve S).a₄
    let b' := (Map.veluCurve S).a₆
    Function.Injective (fun i : Fin 3 => veluXMap W.a₄ W.a₆ Sx (r i)) ∧
    cubicPoly a' b' =
      (X - C (veluXMap W.a₄ W.a₆ Sx (r 0))) *
      (X - C (veluXMap W.a₄ W.a₆ Sx (r 1))) *
      (X - C (veluXMap W.a₄ W.a₆ Sx (r 2))) ∧
    shortDelta a' b' ≠ 0 := by
  intro Sx a' b'
  have hDeltaW : shortDelta W.a₄ W.a₆ ≠ 0 := by
    have hΔ := W.isUnit_Δ.ne_zero
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha2, ha3] at hΔ
    unfold shortDelta
    intro h0; apply hΔ; linear_combination h0
  have hv := depressed_cubic_vieta W.a₄ W.a₆ r hr_fac
  have hD := shortDelta_eq_sixteen_mul_vand_sq W.a₄ W.a₆ r hv.1 hv.2.1 hv.2.2
  have h16_ne : (16 : M) ≠ 0 := fun h => hDeltaW (by rw [hD, h, zero_mul])
  have hinj_r : Function.Injective r := by
    intro i j hij; by_contra hne; apply hDeltaW; rw [hD]; unfold cubicVand
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change r 0 = r 1 at hij; rw [hij]; ring
    · change r 0 = r 2 at hij; rw [hij]; ring
    · change r 1 = r 0 at hij; rw [hij]; ring
    · exact (hne rfl).elim
    · change r 1 = r 2 at hij; rw [hij]; ring
    · change r 2 = r 0 at hij; rw [hij]; ring
    · change r 2 = r 1 at hij; rw [hij]; ring
    · exact (hne rfl).elim
  have hroot_r : ∀ i : Fin 3, (cubicPoly W.a₄ W.a₆).eval (r i) = 0 := by
    intro i; rw [hr_fac]; fin_cases i <;> simp
  obtain ⟨hinj_velu, hP_not_S⟩ := velu_short_xMap_inj_aux ha1 ha2 ha3 hS hG hodd r hinj_r hroot_r
  have hroots' : ∀ i : Fin 3, (cubicPoly a' b').eval (veluXMap W.a₄ W.a₆ Sx (r i)) = 0 :=
    fun i => velu_short_two_torsion_root ha1 ha2 ha3 hS hG hodd (hroot_r i) (hP_not_S i)
  have hmain_gen : ∀ (a'' b'' : M) (s : Fin 3 → M),
      Function.Injective s →
      (∀ i : Fin 3, (cubicPoly a'' b'').eval (s i) = 0) →
      cubicPoly a'' b'' = (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2)) ∧
      shortDelta a'' b'' ≠ 0 := by
    intro a'' b'' s hs_inj hs_roots
    have hf := cubicPoly_eq_prod_of_three_distinct_roots a'' b'' s hs_roots hs_inj
    have hv'' := depressed_cubic_vieta a'' b'' s hf
    have hD'' := shortDelta_eq_sixteen_mul_vand_sq a'' b'' s hv''.1 hv''.2.1 hv''.2.2
    have hne01 : s 0 - s 1 ≠ 0 := sub_ne_zero.mpr (hs_inj.ne (by decide))
    have hne12 : s 1 - s 2 ≠ 0 := sub_ne_zero.mpr (hs_inj.ne (by decide))
    have hne20 : s 2 - s 0 ≠ 0 := sub_ne_zero.mpr (hs_inj.ne (by decide))
    exact ⟨hf, by rw [hD'']; unfold cubicVand; exact mul_ne_zero h16_ne (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hne01 hne12) hne20))⟩
  have hres := hmain_gen a' b' (fun i => veluXMap W.a₄ W.a₆ Sx (r i)) hinj_velu hroots'
  exact ⟨hinj_velu, hres.1, hres.2⟩

end ShortVelu

/-! ## Section 5: Galois Descent & `FourFactorVeluLink` Over Any Field `K` and `ZMod p` -/

/-- **General odd-order Vélu Galois descent with `hr'_fac` discharged internally**:
for any smooth short Weierstrass curve `E : y² = x³ + a x + b` over `K` (`char K ≠ 2`),
any Galois extension `M / K` splitting `cubicPoly a b`, and any finite odd-order subgroup
`G ≤ E(M)` whose `x`-coordinate representative set `S_x = S.image xc` is `Gal(M/K)`-stable:
1. the Vélu target coefficients descend to `a', b' ∈ K`;
2. `hr'_fac` holds in `M[X]` and `E' : y² = x³ + a' x + b'` is smooth (`Δ(E') ≠ 0`);
3. `∃ c : K, Δ(E') = c² Δ(E)`, `IsSquare (Δ(E') / Δ(E))`, and `∀ ℓ : K, IsSquare (ℓ⁻⁸ Δ(E') / Δ(E))`;
4. for every `ℓ ≠ 0` in `K`, a literal `FourFactorVeluLink K` exists with `h.ell = ℓ`. -/
theorem odd_velu_disc_ratio_isSquare_of_subgroup {K M : Type*} [Field K] [Field M]
    [Algebra K M] [IsGalois K M]
    (h2 : (2 : K) ≠ 0) (a b : K) (hsmooth : shortDelta a b ≠ 0)
    (G : AddSubgroup ((⟨0, 0, 0, algebraMap K M a, algebraMap K M b⟩ : WeierstrassCurve M).toAffine.Point))
    (S : Finset ((⟨0, 0, 0, algebraMap K M a, algebraMap K M b⟩ : WeierstrassCurve M).toAffine.Point))
    (hS : ∀ Q ∈ S, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S ∨ -Q ∈ S)
    (hodd : ∀ Q ∈ G, 2 • Q = 0 → Q = 0)
    (hS_stable : ∀ σ : M ≃ₐ[K] M, (S.image Map.xc).image σ = S.image Map.xc)
    (r : Fin 3 → M)
    (hr_fac : (cubicPoly a b).map (algebraMap K M) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    let W : WeierstrassCurve M := ⟨0, 0, 0, algebraMap K M a, algebraMap K M b⟩
    let Sx := S.image Map.xc
    ∃ a' b' : K,
      algebraMap K M a' = (Map.veluCurve S).a₄ ∧
      algebraMap K M b' = (Map.veluCurve S).a₆ ∧
      (cubicPoly a' b').map (algebraMap K M) =
        (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 0))) *
        (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 1))) *
        (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 2))) ∧
      shortDelta a' b' ≠ 0 ∧
      (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
      IsSquare (shortDelta a' b' / shortDelta a b) ∧
      (∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b))) ∧
      (∀ ell : K, ell ≠ 0 → ∃ h : FourFactorVeluLink K,
        h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = ell) := by
  intro W Sx
  have hΔM : W.Δ ≠ 0 := by
    have hΔ_eq : W.Δ = algebraMap K M (shortDelta a b) := by
      rw [shortDelta_map]
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortDelta]
      ring
    rw [hΔ_eq]
    intro h0; exact hsmooth ((algebraMap K M).injective (by rwa [map_zero]))
  letI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔM⟩
  have hcs := veluCurve_short (W := W) rfl rfl rfl hS hodd
  have ha'_fixed : ∀ σ : M ≃ₐ[K] M, σ (Map.veluCurve S).a₄ = (Map.veluCurve S).a₄ := by
    intro σ
    rw [hcs]
    dsimp only [W]
    rw [map_sub, map_mul, map_ofNat, map_sum, AlgEquiv.commutes]
    congr 2
    conv_rhs => rw [← hS_stable σ]
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    refine Finset.sum_congr rfl fun xQ _ => ?_
    simp [map_mul, map_add, map_pow, map_ofNat, AlgEquiv.commutes]
  have hb'_fixed : ∀ σ : M ≃ₐ[K] M, σ (Map.veluCurve S).a₆ = (Map.veluCurve S).a₆ := by
    intro σ
    rw [hcs]
    dsimp only [W]
    rw [map_sub, map_mul, map_ofNat, map_sum, AlgEquiv.commutes]
    congr 2
    conv_rhs => rw [← hS_stable σ]
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    refine Finset.sum_congr rfl fun xQ _ => ?_
    simp [map_mul, map_add, map_pow, map_ofNat, AlgEquiv.commutes]
  obtain ⟨a', ha'⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (Map.veluCurve S).a₄).mpr ha'_fixed)
  obtain ⟨b', hb'⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (Map.veluCurve S).a₆).mpr hb'_fixed)
  have hr_facM : cubicPoly W.a₄ W.a₆ = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) := by
    change cubicPoly (algebraMap K M a) (algebraMap K M b) = _
    rw [← cubicPoly_map (algebraMap K M) a b]
    exact hr_fac
  have hmain := velu_short_hr'_fac_and_smooth (W := W) rfl rfl rfl hS hG hodd r hr_facM
  have hr'_fac : (cubicPoly a' b').map (algebraMap K M) =
      (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 0))) *
      (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 1))) *
      (X - C (veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r 2))) := by
    rw [cubicPoly_map, ha', hb']
    exact hmain.2.1
  have hsmooth' : shortDelta a' b' ≠ 0 := by
    intro h0
    apply hmain.2.2
    rw [← ha', ← hb', ← shortDelta_map, h0, map_zero]
  have hvE := depressed_cubic_vieta _ _ r hr_facM
  have hvEp := depressed_cubic_vieta _ _
    (fun i => veluXMap (algebraMap K M a) (algebraMap K M b) Sx (r i))
    (by rw [← cubicPoly_map (algebraMap K M) a' b']; exact hr'_fac)
  have hDE : algebraMap K M (shortDelta a b) = 16 * (cubicVand r) ^ 2 := by
    rw [shortDelta_map]; exact shortDelta_eq_sixteen_mul_vand_sq _ _ r hvE.1 hvE.2.1 hvE.2.2
  have hDEp : algebraMap K M (shortDelta a' b') =
      16 * (cubicVand (veluXMap (algebraMap K M a) (algebraMap K M b) Sx ∘ r)) ^ 2 := by
    rw [shortDelta_map]; exact shortDelta_eq_sixteen_mul_vand_sq (algebraMap K M a') (algebraMap K M b') _ hvEp.1 hvEp.2.1 hvEp.2.2
  have hDE_ne : algebraMap K M (shortDelta a b) ≠ 0 := fun h0 =>
    hsmooth ((algebraMap K M).injective (by rwa [map_zero]))
  have hvand_ne : cubicVand r ≠ 0 := fun h0 => hDE_ne (by rw [hDE, h0]; ring)
  have hinj_r : Function.Injective r := by
    intro i j hij; by_contra hne; apply hvand_ne; unfold cubicVand
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change r 0 = r 1 at hij; rw [hij]; ring
    · change r 0 = r 2 at hij; rw [hij]; ring
    · change r 1 = r 0 at hij; rw [hij]; ring
    · exact (hne rfl).elim
    · change r 1 = r 2 at hij; rw [hij]; ring
    · change r 2 = r 0 at hij; rw [hij]; ring
    · change r 2 = r 1 at hij; rw [hij]; ring
    · exact (hne rfl).elim
  have hc_fixed : ∀ σ : M ≃ₐ[K] M,
      σ (cubicVand (veluXMap (algebraMap K M a) (algebraMap K M b) Sx ∘ r) / cubicVand r) =
        cubicVand (veluXMap (algebraMap K M a) (algebraMap K M b) Sx ∘ r) / cubicVand r := by
    intro σ
    have hroot : ∀ i : Fin 3, ∃ j : Fin 3, σ (r i) = r j := by
      intro i
      have hev0 : ((cubicPoly a b).map (algebraMap K M)).eval (r i) = 0 := by
        rw [hr_fac]; fin_cases i <;> simp
      have hevσ : ((cubicPoly a b).map (algebraMap K M)).eval (σ (r i)) = 0 := by
        have := Polynomial.aeval_algHom_apply σ.toAlgHom (r i) (cubicPoly a b)
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        change Polynomial.aeval (σ.toAlgHom (r i)) (cubicPoly a b) = 0
        rw [this, Polynomial.aeval_def, ← Polynomial.eval_map, hev0, map_zero]
      rw [hr_fac] at hevσ
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hevσ
      rcases hevσ with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    choose f hf using hroot
    have hfinj : Function.Injective f := fun i j hij =>
      hinj_r (σ.injective (by rw [hf i, hf j, hij]))
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    exact equivariant_vandermonde_ratio_fixed σ.toRingHom
      (veluXMap (algebraMap K M a) (algebraMap K M b) Sx) r π hf
      (fun i => veluXMap_equivariant σ a b Sx (hS_stable σ) (r i))
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed _).mpr hc_fixed)
  have hDEp_eq : shortDelta a' b' = c ^ 2 * shortDelta a b := by
    apply (algebraMap K M).injective
    rw [map_mul, map_pow, hc, hDE, hDEp]
    field_simp [hvand_ne]
  have hsq : IsSquare (shortDelta a' b' / shortDelta a b) :=
    ⟨c, by rw [hDEp_eq, mul_div_cancel_right₀ _ hsmooth]; ring⟩
  have hsq_ell : ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) :=
    fun ell => ⟨ell⁻¹ ^ 4 * c, by rw [hDEp_eq, mul_div_cancel_right₀ _ hsmooth]; ring⟩
  refine ⟨a', b', ha', hb', hr'_fac, hsmooth', ⟨c, hDEp_eq⟩, hsq, hsq_ell, ?_⟩
  intro ell hell
  obtain ⟨c4, hc4⟩ := hsq_ell ell
  exact ⟨⟨a, b, a', b', ell, c4, hsmooth, hsmooth', hell, by rw [sq]; exact hc4.symm⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **Prime-field `ZMod p` (`p ≥ 5`) odd-prime `ℓ ≥ 5` corollary with `hr'_fac` discharged**:
for any prime `p ≥ 5`, any odd prime `ell ≠ p`, any smooth `E : y² = x³ + a x + b` over `ZMod p`,
any `𝔽_p`-rational kernel polynomial `hker : (ZMod p)[X]`, and any odd-order subgroup
`G ≤ E((cubicPoly a b * hker).SplittingField)` whose `x`-coordinate representatives are the roots
of `hker`, proves `hr'_fac`, smoothness of `E'`, `IsSquare (Δ(E') / Δ(E))`, and constructs an
explicit `FourFactorVeluLink (ZMod p)` with `h.ell = (ell : ZMod p)`. -/
theorem odd_prime_velu_fourFactorLink_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (ell : ℕ) (_hell : ell.Prime) (_hellodd : ell ≠ 2) (hellp : ell ≠ p)
    (a b : ZMod p) (hsmooth : shortDelta a b ≠ 0)
    (hker : (ZMod p)[X]) (hker_ne : hker ≠ 0)
    (G : AddSubgroup ((⟨0, 0, 0,
        algebraMap (ZMod p) (cubicPoly a b * hker).SplittingField a,
        algebraMap (ZMod p) (cubicPoly a b * hker).SplittingField b⟩ :
      WeierstrassCurve (cubicPoly a b * hker).SplittingField).toAffine.Point))
    (S : Finset ((⟨0, 0, 0,
        algebraMap (ZMod p) (cubicPoly a b * hker).SplittingField a,
        algebraMap (ZMod p) (cubicPoly a b * hker).SplittingField b⟩ :
      WeierstrassCurve (cubicPoly a b * hker).SplittingField).toAffine.Point))
    (hS : ∀ Q ∈ S, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S ∨ -Q ∈ S)
    (hodd : ∀ Q ∈ G, 2 • Q = 0 → Q = 0)
    (hker_roots : ∀ x : (cubicPoly a b * hker).SplittingField,
      x ∈ S.image Map.xc ↔
        (hker.map (algebraMap (ZMod p) (cubicPoly a b * hker).SplittingField)).eval x = 0) :
    let M := (cubicPoly a b * hker).SplittingField
    ∃ (a' b' : ZMod p),
      algebraMap (ZMod p) M a' = (Map.veluCurve S).a₄ ∧
      algebraMap (ZMod p) M b' = (Map.veluCurve S).a₆ ∧
      shortDelta a' b' ≠ 0 ∧
      IsSquare (shortDelta a' b' / shortDelta a b) ∧
      ∃ h : FourFactorVeluLink (ZMod p),
        h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = (ell : ZMod p) := by
  intro M
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hell0 : (ell : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ell := (ZMod.natCast_eq_zero_iff ell p).mp h0
    exact hellp ((Nat.prime_dvd_prime_iff_eq hp _hell).mp hdvd).symm
  have hcub_ne : cubicPoly a b ≠ 0 := by
    intro h0
    have := congrArg (fun q : (ZMod p)[X] => q.coeff 3) h0
    simp [cubicPoly] at this
  have hsplit_prod : ((cubicPoly a b * hker).map (algebraMap (ZMod p) M)).Splits :=
    Polynomial.SplittingField.splits _
  have hsplit_cub : ((cubicPoly a b).map (algebraMap (ZMod p) M)).Splits := by
    rw [Polynomial.map_mul] at hsplit_prod
    exact hsplit_prod.of_dvd
      (mul_ne_zero (Polynomial.map_ne_zero hcub_ne) (Polynomial.map_ne_zero hker_ne))
      (dvd_mul_right _ _)
  have hcub_mon : ((cubicPoly a b).map (algebraMap (ZMod p) M)).Monic := by
    rw [cubicPoly_map]; exact cubicPoly_monic _ _
  have hcub_deg : ((cubicPoly a b).map (algebraMap (ZMod p) M)).natDegree = 3 := by
    rw [cubicPoly_map]; exact cubicPoly_natDegree _ _
  have hroots_card : ((cubicPoly a b).map (algebraMap (ZMod p) M)).roots.card = 3 := by
    rw [← hsplit_cub.natDegree_eq_card_roots, hcub_deg]
  have hprod_eq := hsplit_cub.eq_prod_roots_of_monic hcub_mon
  obtain ⟨r0, r1, r2, hrm⟩ := Multiset.card_eq_three.mp hroots_card
  let r : Fin 3 → M := ![r0, r1, r2]
  have hr_fac : (cubicPoly a b).map (algebraMap (ZMod p) M) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) := by
    rw [hprod_eq, hrm]
    simp [r, mul_assoc]
  have : IsGalois (ZMod p) M := ⟨⟩
  have hS_stable : ∀ σ : M ≃ₐ[ZMod p] M, (S.image Map.xc).image σ = S.image Map.xc :=
    fun σ => kernel_roots_stable_under_galois σ hker _ hker_roots
  obtain ⟨a', b', ha', hb', _, hsmooth', _, hsq, _, hlink⟩ :=
    odd_velu_disc_ratio_isSquare_of_subgroup h2 a b hsmooth G S hS hG hodd hS_stable r hr_fac
  exact ⟨a', b', ha', hb', hsmooth', hsq, hlink (ell : ZMod p) hell0⟩

end ConstantTermVeluPort
