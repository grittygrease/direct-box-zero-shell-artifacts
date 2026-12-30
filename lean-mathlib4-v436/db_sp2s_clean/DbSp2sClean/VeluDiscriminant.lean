import Mathlib

/-!
# DB-Sp2s Core II: Vélu (1971) ℓ-Isogeny Discriminant Ratio & Unconditional `h = 1` Collapse

Formalizes the exact finite-algebraic and finite-field Vélu discriminant theorems:
1. **Unconditional prime-field derivative vanishing lemma**: for every prime `p` and
   every `g : (ZMod p)[X]` with `deg(g) < 2p - 1`, `∑ x : ZMod p, g'(x) = 0`.
2. **Unconditional full-group Vélu sums vanish for all `p ≥ 11` (and `v_all = 0` for all `p ≥ 7`)**:
   On ANY short Weierstrass curve `E : y² = x³ + a x + b` over `ZMod p`, the full-group
   Vélu sums satisfy `v_all(a, b) = 0` (`p ≥ 7`) and `w_all(a, b) = 0` (`p ≥ 11`).
   **Corollary (`h = 1`):** on every smooth prime-order curve (`|E(𝔽_p)| = ℓ`), the Vélu
   quotient satisfies `a' = a`, `b' = b`, `Δ(E'_Velu) = Δ(E) ≠ 0`, and
   `ℓ⁻⁸ · Δ(E'_Velu) / Δ(E) = (ℓ⁻⁴)²` identically in `ZMod p`.
   Sharp boundary witnesses: `(p = 5, E = (0, 1)) ↦ v = 2 ≠ 0` and `(p = 7, E = (0, 1)) ↦ w = 4 ≠ 0`.
3. **Exact symbolic `ℓ = 3` Vélu discriminant ratio over ANY field (`char ≠ 2, 3`)**:
   `Δ(E) = -(a + 3 x₀²)³ (3 a + x₀²) / x₀²`,
   `Δ(E') = -81 (a + 3 x₀²) (3 a + x₀²)³ / x₀²`,
   `Δ(E') / Δ(E) = (9 (3 a + x₀²) / (a + 3 x₀²))²` (manifestly a nonzero square!).
4. **Exact symbolic `ℓ = 2` Vélu discriminant ratio over ANY field (`char ≠ 2`)**:
   `Δ(E') / Δ(E) = -16 (4 a + 3 x₀²) / (a + 3 x₀²)` (contrast showing why odd `ℓ` matters!).
4b. **Exact symbolic `ℓ = 5` Vélu discriminant ratios over ANY field (`char ≠ 2`)**:
    - Universal `X₀(5)` kernel-polynomial theorem (`h(x) = x² - s x + q`):
      `Δ(E) = (4 a - 7 s² + 40 q)(s² - 4 q)²`,
      `Δ(E') = (4 a - 7 s² + 40 q)⁵ / (s² - 4 q)²`,
      `Δ(E') / Δ(E) = ((4 a - 7 s² + 40 q) / (s² - 4 q))⁴ = (((4 a - 7 s² + 40 q) / (s² - 4 q))²)²`
      (a fourth power — hence unconditionally a nonzero square, including `s = 0` / `j = 1728`!).
    - Direct 5-torsion point-pair theorem (`2P₁ = ±P₂`, `2P₂ = ±P₁`).
    - `X₁(5)` Tate normal form corollary: `Δ(E) = c⁵(c² - 11 c - 1)`, `Δ(E') = c(c² - 11 c - 1)⁵`,
      `Δ(E') / Δ(E) = ((c² - 11 c - 1)² / c²)²`.
4c. **General odd-`ℓ` Galois 2-torsion quadratic-residuosity theorem**:
    - `cubicPoly_separable_of_smooth` via the characteristic-free Bézout identity
      `(-18 a X + 27 b) f + (6 a X² - 9 b X + 4 a²) f' = 4 a³ + 27 b²`.
    - `shortDelta_eq_sixteen_mul_vand_sq`: `Δ(a, b) = 16 · δ(r₁, r₂, r₃)²`.
    - `equivariant_vandermonde_ratio_fixed`: any ring hom `σ` permuting `r` and commuting with `ψ`
      cancels `sgn(π)` and fixes `δ(ψ ∘ r) / δ(r)` (covers both `Gal(L/K)` and Frobenius!).
    - `veluXMap_equivariant` & `veluXMap_stable_of_kernel_poly`: literal Vélu (1971) `x`-map
      over any `Gal(L/K)`-stable kernel `x`-coordinate set avoiding 2-torsion.
    - `odd_velu_disc_ratio_isSquare_galois`, `odd_velu_disc_ratio_isSquare_of_veluXMap`,
      and `odd_velu_disc_ratio_isSquare_zmod` (unconditional `IsSquare (Δ(E')/Δ(E))` and
      `IsSquare (ℓ⁻⁸ Δ(E')/Δ(E))` in `K` / `ZMod p`).
5. **Exact conditional non-vanishing bridge (`FourFactorVeluLink`)**:
   Given the external manuscript's degree-4 leading-term identity `c₄² = ℓ⁻⁸ Δ(E') / Δ(E)`
   as an explicit hypothesis (NOT an axiom or `sorry`), proves `c₄ ≠ 0` unconditionally
   from smoothness (`Δ(E) ≠ 0, Δ(E') ≠ 0`) and `ℓ ≠ 0`, plus `c₄ = ±ℓ⁻⁴` for `h = 1`.
-/

namespace DbSp2sClean.VeluDiscriminant

open Polynomial Finset

/-- Short Weierstrass discriminant `Δ(a, b) = -16 (4 a³ + 27 b²)`. -/
def shortDelta {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Short Weierstrass cubic RHS `f(X) = X³ + a X + b`. -/
noncomputable def cubicPoly {R : Type*} [CommRing R] (a b : R) : R[X] :=
  X ^ 3 + C a * X + C b

/-- The derivative `f'(X) = 3 X² + a`. -/
theorem cubicPoly_derivative {R : Type*} [CommRing R] (a b : R) :
    (cubicPoly a b).derivative = 3 * X ^ 2 + C a := by
  unfold cubicPoly
  simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat]
  rw [map_ofNat]

/-- Degree bound for `cubicPoly a b`. -/
theorem cubicPoly_natDegree_le {R : Type*} [CommRing R] (a b : R) :
    (cubicPoly a b).natDegree ≤ 3 := by
  unfold cubicPoly
  compute_degree!

/-- Degree bound for `(cubicPoly a b).derivative`. -/
theorem cubicPoly_deriv_natDegree_le {R : Type*} [CommRing R] (a b : R) :
    (cubicPoly a b).derivative.natDegree ≤ 2 := by
  rw [cubicPoly_derivative]
  compute_degree!

/-! ## Section 1: Exact Power-Sum & Derivative Vanishing Over `ZMod p` -/

/-- For any prime `p` and exponent `0 < m < 2 * (p - 1)` with `m ≠ p - 1`,
`∑ x : ZMod p, x ^ m = 0`. -/
theorem sum_pow_zmod_eq_zero_of_not_dvd {p m : ℕ} [Fact p.Prime]
    (_hm_pos : 0 < m) (hndvd : ¬ (p - 1) ∣ m) :
    ∑ x : ZMod p, x ^ m = 0 := by
  have hp : p.Prime := Fact.out
  have hcyc : ∃ g : (ZMod p)ˣ, ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g :=
    IsCyclic.exists_generator
  obtain ⟨g, hg⟩ := hcyc
  have hg_ord : orderOf g = p - 1 := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun u _ => hg u
    calc orderOf g = Nat.card (Subgroup.zpowers g) := (Nat.card_zpowers g).symm
      _ = Nat.card (⊤ : Subgroup (ZMod p)ˣ) := by rw [htop]
      _ = Nat.card (ZMod p)ˣ := Subgroup.card_top
      _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
      _ = p - 1 := ZMod.card_units p
  have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
    intro h1
    have hu1 : g ^ m = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hu1
    rw [hg_ord] at hdvd
    exact hndvd hdvd
  set S : ZMod p := ∑ x : ZMod p, x ^ m
  have hmul : (g : ZMod p) ^ m * S = S := by
    rw [Finset.mul_sum]
    have h1 : ∀ x : ZMod p, (g : ZMod p) ^ m * x ^ m = ((g : ZMod p) * x) ^ m := fun x =>
      (mul_pow _ _ _).symm
    simp_rw [h1]
    have hbij : Function.Bijective (fun x : ZMod p => (g : ZMod p) * x) :=
      (Units.mulLeft_bijective g)
    exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have hzero : ((g : ZMod p) ^ m - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgm_ne)

/-- For any prime `p`, the sum of `1 = x^0` over `ZMod p` is `0`. -/
theorem sum_const_one_zmod (p : ℕ) [Fact p.Prime] :
    ∑ _x : ZMod p, (1 : ZMod p) = 0 := by
  simp [ZMod.card]

/-- Key polynomial sum lemma: for any prime `p` and any `P : (ZMod p)[X]` with
`P.natDegree < p - 1`, `∑ x : ZMod p, P.eval x = 0`. -/
theorem sum_eval_eq_zero_of_deg_lt {p : ℕ} [Fact p.Prime]
    (P : (ZMod p)[X]) (hdeg : P.natDegree < p - 1) :
    ∑ x : ZMod p, P.eval x = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  calc ∑ x : ZMod p, P.eval x
      = ∑ x : ZMod p, ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact Polynomial.eval_eq_sum_range x
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∑ x : ZMod p, x ^ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hk_lt : k < p - 1 := by
            have := Finset.mem_range.mp hk
            omega
          by_cases hk0 : k = 0
          · subst hk0
            simp [ZMod.card]
          · have hndvd : ¬ (p - 1) ∣ k := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk_lt
            rw [sum_pow_zmod_eq_zero_of_not_dvd (Nat.pos_of_ne_zero hk0) hndvd, mul_zero]

/-- **Master derivative-sum vanishing theorem over `𝔽_p`**:
For every prime `p` and every polynomial `g : (ZMod p)[X]` with `g.natDegree < 2 * p - 1`,
`∑ x : ZMod p, (g.derivative).eval x = 0`!
The unique possible surviving power `x^{p-1}` has coefficient `p · g.coeff p = 0` in `𝔽_p`. -/
theorem sum_eval_derivative_eq_zero {p : ℕ} [Fact p.Prime]
    (g : (ZMod p)[X]) (hdeg : g.natDegree < 2 * p - 1) :
    ∑ x : ZMod p, (g.derivative).eval x = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set P := g.derivative
  calc ∑ x : ZMod p, P.eval x
      = ∑ x : ZMod p, ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact Polynomial.eval_eq_sum_range x
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∑ x : ZMod p, x ^ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hcoeff : P.coeff k = 0
          · rw [hcoeff, zero_mul]
          · have hk_lt_g : k < g.natDegree := by
              have h1 : k + 1 ≤ g.natDegree := by
                by_contra hlt
                push Not at hlt
                have : g.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
                have : P.coeff k = 0 := by
                  simp [P, Polynomial.coeff_derivative, this]
                exact hcoeff this
              omega
            have hk_lt_2 : k < 2 * (p - 1) := by omega
            by_cases hk0 : k = 0
            · subst hk0
              simp [ZMod.card]
            · by_cases hkp : k = p - 1
              · subst hkp
                have hzero_coeff : P.coeff (p - 1) = 0 := by
                  rw [show P = g.derivative from rfl, Polynomial.coeff_derivative]
                  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
                  rw [hsub]
                  have hcast : ((p - 1 : ℕ) : ZMod p) + 1 = (p : ZMod p) := by
                    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add]
                    rw [hsub]
                  rw [hcast, ZMod.natCast_self, mul_zero]
                rw [hzero_coeff, zero_mul]
              · have hndvd : ¬ (p - 1) ∣ k := by
                  intro ⟨t, ht⟩
                  have ht_pos : 0 < t := by
                    rcases Nat.eq_zero_or_pos t with rfl | ht'
                    · simp at ht; exact absurd ht hk0
                    · exact ht'
                  have ht_lt : t < 2 := by nlinarith
                  have : t = 1 := by omega
                  subst this
                  simp at ht
                  exact hkp ht
                rw [sum_pow_zmod_eq_zero_of_not_dvd (Nat.pos_of_ne_zero hk0) hndvd, mul_zero]

/-! ## Section 2: Unconditional Vanishing of Full-Group Vélu Sums (`p ≥ 7` / `p ≥ 11`) -/

/-- Full-group Vélu `v`-sum over `ZMod p` (written via Euler's criterion `1 + f(x)^{(p-1)/2}`,
which equals `2` on QR, `1` at 2-torsion `f(x)=0`, and `0` on QNR!). -/
def veluSumVAll (p : ℕ) [NeZero p] (a b : ZMod p) : ZMod p :=
  ∑ x : ZMod p,
    let fx := x ^ 3 + a * x + b
    let gx := 3 * x ^ 2 + a
    (1 + fx ^ ((p - 1) / 2)) * gx

/-- Full-group Vélu `w`-sum over `ZMod p` (written via Euler's criterion `1 + f(x)^{(p-1)/2}`). -/
def veluSumWAll (p : ℕ) [NeZero p] (a b : ZMod p) : ZMod p :=
  ∑ x : ZMod p,
    let fx := x ^ 3 + a * x + b
    let gx := 3 * x ^ 2 + a
    (1 + fx ^ ((p - 1) / 2)) * (4 * fx + 2 * x * gx)

/-- **Theorem (`velu_sum_v_zero_all_Fp`)**:
For EVERY prime `p ≥ 7` and EVERY `a, b ∈ ZMod p` (smooth or singular!),
`veluSumVAll p a b = 0`. -/
theorem velu_sum_v_zero_all_Fp {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ZMod p) :
    veluSumVAll p a b = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set f : (ZMod p)[X] := cubicPoly a b
  set m : ℕ := (p - 1) / 2
  have hm1 : (p + 1) / 2 = m + 1 := by omega
  have h2m1 : 2 * (m + 1) = p + 1 := by omega
  have hcast : (2 : ZMod p) * ((m + 1 : ℕ) : ZMod p) = 1 := by
    have : ((2 * (m + 1) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [h2m1]
    push_cast at this
    simpa [ZMod.natCast_self] using this
  -- Rewrite sum as ∑ (f') + ∑ (2 * f^{m+1})'
  have hderiv : (2 * f ^ (m + 1)).derivative = f ^ m * f.derivative := by
    have hm_sub : m + 1 - 1 = m := by omega
    rw [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_pow]
    rw [hm_sub, show (2 : (ZMod p)[X]) = C (2 : ZMod p) from (map_ofNat C 2).symm]
    calc C (2 : ZMod p) * (C ((m + 1 : ℕ) : ZMod p) * f ^ m * f.derivative)
        = C ((2 : ZMod p) * ((m + 1 : ℕ) : ZMod p)) * (f ^ m * f.derivative) := by
            rw [C_mul]; ring
      _ = C 1 * (f ^ m * f.derivative) := by rw [hcast]
      _ = f ^ m * f.derivative := by simp
  have hsplit : veluSumVAll p a b
      = (∑ x : ZMod p, (f.derivative).eval x) +
        (∑ x : ZMod p, ((2 * f ^ (m + 1)).derivative).eval x) := by
    unfold veluSumVAll
    rw [hderiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [show f.derivative = 3 * X ^ 2 + C a from cubicPoly_derivative a b]
    simp only [f, cubicPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    ring
  rw [hsplit]
  have hdeg1 : (f.derivative).natDegree < p - 1 := by
    have : (f.derivative).natDegree ≤ 2 := cubicPoly_deriv_natDegree_le (R := ZMod p) a b
    omega
  have hdeg2 : (2 * f ^ (m + 1)).natDegree < 2 * p - 1 := by
    have hfdeg : f.natDegree ≤ 3 := cubicPoly_natDegree_le (R := ZMod p) a b
    have hpow : (f ^ (m + 1)).natDegree ≤ (m + 1) * f.natDegree := natDegree_pow_le
    have h2 : (2 * f ^ (m + 1)).natDegree ≤ (f ^ (m + 1)).natDegree := by
      calc (2 * f ^ (m + 1)).natDegree
          ≤ (2 : (ZMod p)[X]).natDegree + (f ^ (m + 1)).natDegree := natDegree_mul_le
        _ = (f ^ (m + 1)).natDegree := by simp
    have hmul3 : (m + 1) * f.natDegree ≤ (m + 1) * 3 := Nat.mul_le_mul_left _ hfdeg
    omega
  rw [sum_eval_eq_zero_of_deg_lt _ hdeg1, sum_eval_derivative_eq_zero _ hdeg2, add_zero]

/-- **Theorem (`velu_sum_w_zero_all_Fp`)**:
For EVERY prime `p ≥ 11` and EVERY `a, b ∈ ZMod p` (smooth or singular!),
`veluSumWAll p a b = 0`. -/
theorem velu_sum_w_zero_all_Fp {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) (a b : ZMod p) :
    veluSumWAll p a b = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set f : (ZMod p)[X] := cubicPoly a b
  set m : ℕ := (p - 1) / 2
  have h2m1 : 2 * (m + 1) = p + 1 := by omega
  have hcast : (4 : ZMod p) * ((m + 1 : ℕ) : ZMod p) = 2 := by
    have : ((4 * (m + 1) : ℕ) : ZMod p) = ((2 * (p + 1) : ℕ) : ZMod p) := by
      congr 1; omega
    push_cast at this
    simpa [ZMod.natCast_self] using this
  have hderiv : (4 * X * f ^ (m + 1)).derivative
      = 4 * f ^ (m + 1) + 2 * X * f ^ m * f.derivative := by
    have hm_sub : m + 1 - 1 = m := by omega
    rw [show (4 * X * f ^ (m + 1) : (ZMod p)[X]) = (4 * X) * f ^ (m + 1) by ring]
    rw [derivative_mul, derivative_mul, derivative_ofNat, derivative_X, derivative_pow]
    rw [hm_sub, show (4 : (ZMod p)[X]) = C (4 : ZMod p) from (map_ofNat C 4).symm]
    rw [show (2 : (ZMod p)[X]) = C (2 : ZMod p) from (map_ofNat C 2).symm]
    calc (0 * X + C 4 * 1) * f ^ (m + 1) +
           C 4 * X * (C ((m + 1 : ℕ) : ZMod p) * f ^ m * f.derivative)
        = C 4 * f ^ (m + 1) +
          C ((4 : ZMod p) * ((m + 1 : ℕ) : ZMod p)) * X * f ^ m * f.derivative := by
            rw [C_mul]; ring
      _ = C 4 * f ^ (m + 1) + C 2 * X * f ^ m * f.derivative := by rw [hcast]
  have hsplit : veluSumWAll p a b
      = (∑ x : ZMod p, (4 * f + 2 * X * f.derivative).eval x) +
        (∑ x : ZMod p, ((4 * X * f ^ (m + 1)).derivative).eval x) := by
    unfold veluSumWAll
    rw [hderiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [show f.derivative = 3 * X ^ 2 + C a from cubicPoly_derivative a b]
    simp only [f, cubicPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat]
    have hpow : (x ^ 3 + a * x + b) ^ (m + 1) = (x ^ 3 + a * x + b) ^ m * (x ^ 3 + a * x + b) :=
      pow_succ _ _
    rw [hpow]
    ring
  rw [hsplit]
  have hdeg1 : (4 * f + 2 * X * f.derivative).natDegree < p - 1 := by
    have h1 : (4 * f).natDegree ≤ 3 := by
      calc (4 * f).natDegree ≤ (4 : (ZMod p)[X]).natDegree + f.natDegree := natDegree_mul_le
        _ ≤ 0 + 3 := add_le_add (by simp) (cubicPoly_natDegree_le a b)
        _ = 3 := by omega
    have h2 : (2 * X * f.derivative).natDegree ≤ 3 := by
      calc (2 * X * f.derivative).natDegree
          ≤ (2 * X : (ZMod p)[X]).natDegree + f.derivative.natDegree := natDegree_mul_le
        _ ≤ ((2 : (ZMod p)[X]).natDegree + (X : (ZMod p)[X]).natDegree) + 2 :=
            add_le_add natDegree_mul_le (cubicPoly_deriv_natDegree_le a b)
        _ ≤ (0 + 1) + 2 := by
            have hX : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_le
            simp only [natDegree_ofNat]; omega
        _ = 3 := by omega
    have hadd : (4 * f + 2 * X * f.derivative).natDegree ≤ 3 :=
      le_trans (natDegree_add_le _ _) (max_le h1 h2)
    omega
  have hdeg2 : (4 * X * f ^ (m + 1)).natDegree < 2 * p - 1 := by
    have hfdeg : f.natDegree ≤ 3 := cubicPoly_natDegree_le (R := ZMod p) a b
    have hpow : (f ^ (m + 1)).natDegree ≤ (m + 1) * f.natDegree := natDegree_pow_le
    have h4X : (4 * X : (ZMod p)[X]).natDegree ≤ 1 := by
      calc (4 * X : (ZMod p)[X]).natDegree
          ≤ (4 : (ZMod p)[X]).natDegree + (X : (ZMod p)[X]).natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by omega
    have htot : (4 * X * f ^ (m + 1)).natDegree ≤ 1 + (m + 1) * 3 := by
      calc (4 * X * f ^ (m + 1)).natDegree
          ≤ (4 * X : (ZMod p)[X]).natDegree + (f ^ (m + 1)).natDegree := natDegree_mul_le
        _ ≤ 1 + (m + 1) * f.natDegree := add_le_add h4X hpow
        _ ≤ 1 + (m + 1) * 3 := by nlinarith
    omega
  rw [sum_eval_eq_zero_of_deg_lt _ hdeg1, sum_eval_derivative_eq_zero _ hdeg2, add_zero]

/-- **Corollary (`velu_h1_preserves_curve_and_disc`)**:
For every prime `p ≥ 11` and every smooth short Weierstrass curve `E : y² = x³ + a x + b`
over `ZMod p`, taking the full-group Vélu quotient (`h = 1`, `K = E(𝔽_p)`) leaves
`a' = a`, `b' = b`, and `Δ(E'_Velu) = Δ(E) ≠ 0`, so `ℓ⁻⁸ Δ(E') / Δ(E) = (ℓ⁻⁴)²`. -/
theorem velu_h1_preserves_curve_and_disc {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (a b : ZMod p) (hsmooth : shortDelta a b ≠ 0) (ell : ZMod p) :
    let a' := a - 5 * veluSumVAll p a b
    let b' := b - 7 * veluSumWAll p a b
    a' = a ∧ b' = b ∧ shortDelta a' b' = shortDelta a b ∧
    ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b) = (ell⁻¹ ^ 4) ^ 2 := by
  have hv := velu_sum_v_zero_all_Fp (p := p) (by omega) a b
  have hw := velu_sum_w_zero_all_Fp (p := p) hp11 a b
  simp only [hv, hw, mul_zero, sub_zero, true_and]
  rw [div_self hsmooth, mul_one]
  ring

/-- Sharpness witness: `p = 7` is the exact threshold for `v_all = 0` (`p = 5, E=(0,1)` gives `v = 2`). -/
theorem velu_v_sharp_at_p5 : veluSumVAll 5 0 1 = 2 ∧ (2 : ZMod 5) ≠ 0 := by
  constructor
  · unfold veluSumVAll
    rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide]
    decide
  · decide

/-- Sharpness witness: `p = 11` is the exact threshold for `w_all = 0` (`p = 7, E=(0,1)` gives `w = 4`). -/
theorem velu_w_sharp_at_p7 : veluSumWAll 7 0 1 = 4 ∧ (4 : ZMod 7) ≠ 0 := by
  constructor
  · unfold veluSumWAll
    rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
    decide
  · decide

/-! ## Section 3: Exact Symbolic `ℓ = 3` and `ℓ = 2` Vélu Discriminant Ratios -/

/-- **Exact `ℓ = 3` Vélu discriminant identity over ANY field (`char ≠ 2, 3`)**:
For a 3-torsion point `(x₀, y₀)` on `y² = x³ + a x + b` with `x₀ ≠ 0` and
`3 x₀⁴ + 6 a x₀² + 12 b x₀ - a² = 0`, the Vélu 3-isogeny codomain
`a' = a - 10 (3 x₀² + a)`, `b' = b - 7 (4 y₀² + 2 x₀ (3 x₀² + a))` satisfies:
1. `Δ(E) = -(a + 3 x₀²)³ (3 a + x₀²) / x₀²`,
2. `Δ(E') = -81 (a + 3 x₀²) (3 a + x₀²)³ / x₀²`,
3. `Δ(E') / Δ(E) = (9 (3 a + x₀²) / (a + 3 x₀²))²` (manifestly a nonzero square!),
4. `3⁻⁸ Δ(E') / Δ(E) = ((3 a + x₀²) / (9 (a + 3 x₀²)))²` (manifestly a nonzero square!). -/
theorem velu_ell3_exact_discriminant_ratio {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b x₀ y₀ : K) (hx₀ : x₀ ≠ 0)
    (hpsi3 : 3 * x₀ ^ 4 + 6 * a * x₀ ^ 2 + 12 * b * x₀ - a ^ 2 = 0)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b)
    (hsmooth : shortDelta a b ≠ 0) :
    let gx := 3 * x₀ ^ 2 + a
    let a' := a - 5 * (2 * gx)
    let b' := b - 7 * (4 * y₀ ^ 2 + x₀ * (2 * gx))
    shortDelta a b = -(a + 3 * x₀ ^ 2) ^ 3 * (3 * a + x₀ ^ 2) / x₀ ^ 2 ∧
    shortDelta a' b' = -81 * (a + 3 * x₀ ^ 2) * (3 * a + x₀ ^ 2) ^ 3 / x₀ ^ 2 ∧
    shortDelta a' b' / shortDelta a b = (9 * (3 * a + x₀ ^ 2) / (a + 3 * x₀ ^ 2)) ^ 2 ∧
    ((3 : K)⁻¹) ^ 8 * (shortDelta a' b' / shortDelta a b)
      = ((3 * a + x₀ ^ 2) / (9 * (a + 3 * x₀ ^ 2))) ^ 2 := by
  have h12x : 12 * x₀ ≠ 0 := by
    have : (12 : K) ≠ 0 := by
      have : (12 : K) = 2 * 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
    exact mul_ne_zero this hx₀
  have hb : b = (a ^ 2 - 3 * x₀ ^ 4 - 6 * a * x₀ ^ 2) / (12 * x₀) := by
    refine (eq_div_iff h12x).mpr ?_
    linear_combination hpsi3
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have hD : shortDelta a b = -(a + 3 * x₀ ^ 2) ^ 3 * (3 * a + x₀ ^ 2) / x₀ ^ 2 := by
    rw [hb]; unfold shortDelta
    rw [eq_div_iff (pow_ne_zero 2 hx₀)]
    field_simp [h12, hx₀]
    ring
  have hDp : shortDelta (a - 5 * (2 * (3 * x₀ ^ 2 + a)))
      (b - 7 * (4 * y₀ ^ 2 + x₀ * (2 * (3 * x₀ ^ 2 + a))))
      = -81 * (a + 3 * x₀ ^ 2) * (3 * a + x₀ ^ 2) ^ 3 / x₀ ^ 2 := by
    rw [hcurve, hb]; unfold shortDelta
    rw [eq_div_iff (pow_ne_zero 2 hx₀)]
    field_simp [h12, hx₀]
    ring
  have hfac1 : a + 3 * x₀ ^ 2 ≠ 0 := by
    intro h0
    apply hsmooth
    rw [hD, h0]; ring
  have hfac2 : 3 * a + x₀ ^ 2 ≠ 0 := by
    intro h0
    apply hsmooth
    rw [hD, h0]; ring
  have hratio : shortDelta (a - 5 * (2 * (3 * x₀ ^ 2 + a)))
      (b - 7 * (4 * y₀ ^ 2 + x₀ * (2 * (3 * x₀ ^ 2 + a)))) / shortDelta a b
      = (9 * (3 * a + x₀ ^ 2) / (a + 3 * x₀ ^ 2)) ^ 2 := by
    rw [hDp, hD]
    field_simp [hx₀, hfac1, hfac2]
    ring
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9 : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  have hscaled : ((3 : K)⁻¹) ^ 8 *
      (shortDelta (a - 5 * (2 * (3 * x₀ ^ 2 + a)))
        (b - 7 * (4 * y₀ ^ 2 + x₀ * (2 * (3 * x₀ ^ 2 + a)))) / shortDelta a b)
      = ((3 * a + x₀ ^ 2) / (9 * (a + 3 * x₀ ^ 2))) ^ 2 := by
    rw [hratio]
    field_simp [h3, h9, hfac1]
    ring
  exact ⟨hD, hDp, hratio, hscaled⟩

/-- **Exact `ℓ = 2` Vélu discriminant ratio over ANY field (`char ≠ 2`)**:
Contrast with odd `ℓ`: for a 2-torsion point `(x₀, 0)` with `x₀³ + a x₀ + b = 0`,
`Δ(E') / Δ(E) = -16 (4 a + 3 x₀²) / (a + 3 x₀²)` — NOT unconditionally a square! -/
theorem velu_ell2_exact_discriminant_ratio {K : Type*} [Field K]
    (a b x₀ : K) (h2t : x₀ ^ 3 + a * x₀ + b = 0) (hsmooth : shortDelta a b ≠ 0) :
    let gx := 3 * x₀ ^ 2 + a
    let a' := a - 5 * gx
    let b' := b - 7 * x₀ * gx
    shortDelta a b = -16 * (a + 3 * x₀ ^ 2) ^ 2 * (4 * a + 3 * x₀ ^ 2) ∧
    shortDelta a' b' = 256 * (a + 3 * x₀ ^ 2) * (4 * a + 3 * x₀ ^ 2) ^ 2 ∧
    shortDelta a' b' / shortDelta a b = -16 * (4 * a + 3 * x₀ ^ 2) / (a + 3 * x₀ ^ 2) := by
  have hb : b = -x₀ ^ 3 - a * x₀ := by linear_combination h2t
  have hD : shortDelta a b = -16 * (a + 3 * x₀ ^ 2) ^ 2 * (4 * a + 3 * x₀ ^ 2) := by
    rw [hb]; unfold shortDelta; ring
  have hDp : shortDelta (a - 5 * (3 * x₀ ^ 2 + a)) (b - 7 * x₀ * (3 * x₀ ^ 2 + a))
      = 256 * (a + 3 * x₀ ^ 2) * (4 * a + 3 * x₀ ^ 2) ^ 2 := by
    rw [hb]; unfold shortDelta; ring
  have h16 : (-16 : K) ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have hf1 : a + 3 * x₀ ^ 2 ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have hf2 : 4 * a + 3 * x₀ ^ 2 ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have hratio : shortDelta (a - 5 * (3 * x₀ ^ 2 + a)) (b - 7 * x₀ * (3 * x₀ ^ 2 + a)) / shortDelta a b
      = -16 * (4 * a + 3 * x₀ ^ 2) / (a + 3 * x₀ ^ 2) := by
    rw [hDp, hD]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hf1)) hf2) hf1]
    ring
  exact ⟨hD, hDp, hratio⟩

/-! ## Section 3b: Exact Symbolic `ℓ = 5` Vélu Discriminant Ratios (`X₀(5)` and `X₁(5)`) -/

/-- **Exact `ℓ = 5` Vélu discriminant ratio for any `X₀(5)` kernel polynomial `x² - s x + q`
over ANY field (`char ≠ 2`)**:
For a smooth curve `E : y² = x³ + a x + b` with 5-isogeny kernel polynomial `x² - s x + q`
(`s² - 4 q ≠ 0`) satisfying the exact `X₀(5)` short-Weierstrass relations
`2 a s + 4 b + 6 q s - s³ = 0` and `a² - 2 a q + 2 a s² + 5 q² + 5 q s² - s⁴ = 0`,
the Vélu 5-isogeny codomain satisfies (even when `s = 0`, e.g. `j = 1728`!):
1. `Δ(E) = (4 a - 7 s² + 40 q) (s² - 4 q)²`,
2. `Δ(E') = (4 a - 7 s² + 40 q)⁵ / (s² - 4 q)²`,
3. `Δ(E') / Δ(E) = ((4 a - 7 s² + 40 q) / (s² - 4 q))⁴ = (((4 a - 7 s² + 40 q) / (s² - 4 q))²)²`,
4. For `char ≠ 5`, `5⁻⁸ Δ(E') / Δ(E) = ((4 a - 7 s² + 40 q)² / (625 (s² - 4 q)²))²`. -/
theorem velu_ell5_kernel_poly_discriminant_ratio {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a b s q : K) (hdh : s ^ 2 - 4 * q ≠ 0)
    (heq_b : 2 * a * s + 4 * b + 6 * q * s - s ^ 3 = 0)
    (heq_a : a ^ 2 - 2 * a * q + 2 * a * s ^ 2 + 5 * q ^ 2 + 5 * q * s ^ 2 - s ^ 4 = 0)
    (hsmooth : shortDelta a b ≠ 0) :
    let v5 := 2 * (3 * (s ^ 2 - 2 * q) + 2 * a)
    let w5 := 10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b
    let a' := a - 5 * v5
    let b' := b - 7 * w5
    let num := 4 * a - 7 * s ^ 2 + 40 * q
    let den := s ^ 2 - 4 * q
    shortDelta a b = num * den ^ 2 ∧
    shortDelta a' b' = num ^ 5 / den ^ 2 ∧
    shortDelta a' b' / shortDelta a b = (num / den) ^ 4 ∧
    shortDelta a' b' / shortDelta a b = ((num / den) ^ 2) ^ 2 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hb : b = -s * (2 * a + 6 * q - s ^ 2) / 4 := by
    refine (eq_div_iff h4).mpr ?_
    linear_combination heq_b
  have hD : shortDelta a b = (4 * a - 7 * s ^ 2 + 40 * q) * (s ^ 2 - 4 * q) ^ 2 := by
    rw [hb]; unfold shortDelta
    field_simp [h4]
    linear_combination 16 * (-64 * a - 128 * q + 20 * s ^ 2) * heq_a
  have hDp_mul : shortDelta
      (a - 5 * (2 * (3 * (s ^ 2 - 2 * q) + 2 * a)))
      (b - 7 * (10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b)) * (s ^ 2 - 4 * q) ^ 2
      = (4 * a - 7 * s ^ 2 + 40 * q) ^ 5 := by
    rw [hb]; unfold shortDelta
    field_simp [h4]
    linear_combination 16 * (-1024 * a ^ 3 - 53248 * a ^ 2 * q + 11008 * a ^ 2 * s ^ 2
      + 5898240 * a * q ^ 2 - 3019776 * a * q * s ^ 2 + 384576 * a * s ^ 4
      - 64716800 * q ^ 3 + 52837440 * q ^ 2 * s ^ 2 - 14307360 * q * s ^ 4
      + 1285268 * s ^ 6) * heq_a
  have hDp : shortDelta
      (a - 5 * (2 * (3 * (s ^ 2 - 2 * q) + 2 * a)))
      (b - 7 * (10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b))
      = (4 * a - 7 * s ^ 2 + 40 * q) ^ 5 / (s ^ 2 - 4 * q) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hdh)).mpr hDp_mul
  have hnum_ne : 4 * a - 7 * s ^ 2 + 40 * q ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have hratio4 : shortDelta
      (a - 5 * (2 * (3 * (s ^ 2 - 2 * q) + 2 * a)))
      (b - 7 * (10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b)) / shortDelta a b
      = ((4 * a - 7 * s ^ 2 + 40 * q) / (s ^ 2 - 4 * q)) ^ 4 := by
    rw [hDp, hD]
    field_simp [hdh, hnum_ne]
  have hratio2 : shortDelta
      (a - 5 * (2 * (3 * (s ^ 2 - 2 * q) + 2 * a)))
      (b - 7 * (10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b)) / shortDelta a b
      = (((4 * a - 7 * s ^ 2 + 40 * q) / (s ^ 2 - 4 * q)) ^ 2) ^ 2 := by
    rw [hratio4]; ring
  exact ⟨hD, hDp, hratio4, hratio2⟩

/-- Scaled `5⁻⁸ Δ(E') / Δ(E)` square identity for any `X₀(5)` kernel polynomial (`char ≠ 2, 5`). -/
theorem velu_ell5_kernel_poly_scaled_ratio {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (a b s q : K) (hdh : s ^ 2 - 4 * q ≠ 0)
    (heq_b : 2 * a * s + 4 * b + 6 * q * s - s ^ 3 = 0)
    (heq_a : a ^ 2 - 2 * a * q + 2 * a * s ^ 2 + 5 * q ^ 2 + 5 * q * s ^ 2 - s ^ 4 = 0)
    (hsmooth : shortDelta a b ≠ 0) :
    let v5 := 2 * (3 * (s ^ 2 - 2 * q) + 2 * a)
    let w5 := 10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b
    let a' := a - 5 * v5
    let b' := b - 7 * w5
    ((5 : K)⁻¹) ^ 8 * (shortDelta a' b' / shortDelta a b)
      = ((4 * a - 7 * s ^ 2 + 40 * q) ^ 2 / (625 * (s ^ 2 - 4 * q) ^ 2)) ^ 2 := by
  have hres := velu_ell5_kernel_poly_discriminant_ratio h2 a b s q hdh heq_b heq_a hsmooth
  dsimp only at hres ⊢
  rw [hres.2.2.2]
  have h625 : (625 : K) = 5 ^ 4 := by norm_num
  rw [h625]
  field_simp [h5, hdh]

/-- **Exact `ℓ = 5` Vélu discriminant identity from two distinct 5-torsion points `P₁ = (x₁, y₁)`,
`P₂ = (x₂, y₂)` over ANY field (`char ≠ 2`)**:
Derives the exact `X₀(5)` short-Weierstrass equations automatically from the doubling closure
`2 P₁ = ±P₂` and `2 P₂ = ±P₁`, then computes the exact Vélu 5-isogeny discriminant ratio
as a manifest fourth power (hence a nonzero square!). -/
theorem velu_ell5_exact_discriminant_ratio {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a b x₁ y₁ x₂ y₂ : K) (hne : x₁ ≠ x₂)
    (hc₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (hc₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hdbl₁ : 4 * (x₂ + 2 * x₁) * (x₁ ^ 3 + a * x₁ + b) = (3 * x₁ ^ 2 + a) ^ 2)
    (hdbl₂ : 4 * (x₁ + 2 * x₂) * (x₂ ^ 3 + a * x₂ + b) = (3 * x₂ ^ 2 + a) ^ 2)
    (hsmooth : shortDelta a b ≠ 0) :
    let g₁ := 3 * x₁ ^ 2 + a
    let g₂ := 3 * x₂ ^ 2 + a
    let a' := a - 5 * (2 * g₁ + 2 * g₂)
    let b' := b - 7 * ((4 * y₁ ^ 2 + x₁ * (2 * g₁)) + (4 * y₂ ^ 2 + x₂ * (2 * g₂)))
    let s := x₁ + x₂
    let q := x₁ * x₂
    let num := 4 * a - 7 * s ^ 2 + 40 * q
    let den := (x₁ - x₂) ^ 2
    shortDelta a b = num * den ^ 2 ∧
    shortDelta a' b' = num ^ 5 / den ^ 2 ∧
    shortDelta a' b' / shortDelta a b = (num / den) ^ 4 ∧
    shortDelta a' b' / shortDelta a b = ((num / den) ^ 2) ^ 2 := by
  set s := x₁ + x₂
  set q := x₁ * x₂
  have hdh_eq : s ^ 2 - 4 * q = (x₁ - x₂) ^ 2 := by ring
  have hdh : s ^ 2 - 4 * q ≠ 0 := by rw [hdh_eq]; exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have hdiff : (x₁ - x₂) * (2 * a * s + 4 * b + 6 * q * s - s ^ 3) = 0 := by
    linear_combination hdbl₁ - hdbl₂
  have heq_b : 2 * a * s + 4 * b + 6 * q * s - s ^ 3 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hsum : -2 * (a ^ 2 - 2 * a * q + 2 * a * s ^ 2 + 5 * q ^ 2 + 5 * q * s ^ 2 - s ^ 4) = 0 := by
    linear_combination (hdbl₁ + hdbl₂) - 3 * s * heq_b
  have heq_a : a ^ 2 - 2 * a * q + 2 * a * s ^ 2 + 5 * q ^ 2 + 5 * q * s ^ 2 - s ^ 4 = 0 := by
    have hm2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
    exact (mul_eq_zero.mp hsum).resolve_left hm2
  have hv_eq : 2 * (3 * x₁ ^ 2 + a) + 2 * (3 * x₂ ^ 2 + a)
      = 2 * (3 * (s ^ 2 - 2 * q) + 2 * a) := by ring
  have hw_eq : (4 * y₁ ^ 2 + x₁ * (2 * (3 * x₁ ^ 2 + a)))
      + (4 * y₂ ^ 2 + x₂ * (2 * (3 * x₂ ^ 2 + a)))
      = 10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b := by
    rw [hc₁, hc₂]; ring
  have hres := velu_ell5_kernel_poly_discriminant_ratio h2 a b s q hdh heq_b heq_a hsmooth
  simpa only [hv_eq, hw_eq, hdh_eq] using hres

/-- **Exact `ℓ = 5` Tate normal form (`X₁(5)`) discriminant ratio over ANY field (`char ≠ 2, 3`)**:
For `E : y² + (1 - c) x y - c y = x³ - c x²` (with 5-torsion subgroup `{O, (0,0), (c,c²), (c,0), (0,c)}`),
converted to short Weierstrass `(a, b)`:
1. `Δ(E) = c⁵ (c² - 11 c - 1)`,
2. `Δ(E'_Vélu) = c (c² - 11 c - 1)⁵`,
3. `Δ(E'_Vélu) / Δ(E) = ((c² - 11 c - 1) / c)⁴ = (((c² - 11 c - 1) / c)²)²`. -/
theorem velu_ell5_tate_normal_form_ratio {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (c : K) (hc : c ≠ 0) (hsmooth : c ^ 2 - 11 * c - 1 ≠ 0) :
    let a := -(c ^ 4 - 12 * c ^ 3 + 14 * c ^ 2 + 12 * c + 1) / 48
    let b := (c ^ 2 + 1) * (c ^ 4 - 18 * c ^ 3 + 74 * c ^ 2 + 18 * c + 1) / 864
    let x₁ := (c ^ 2 - 6 * c + 1) / 12
    let x₂ := (c ^ 2 + 6 * c + 1) / 12
    let g₁ := 3 * x₁ ^ 2 + a
    let g₂ := 3 * x₂ ^ 2 + a
    let f₁ := x₁ ^ 3 + a * x₁ + b
    let f₂ := x₂ ^ 3 + a * x₂ + b
    let a' := a - 5 * (2 * g₁ + 2 * g₂)
    let b' := b - 7 * ((4 * f₁ + x₁ * (2 * g₁)) + (4 * f₂ + x₂ * (2 * g₂)))
    shortDelta a b = c ^ 5 * (c ^ 2 - 11 * c - 1) ∧
    shortDelta a' b' = c * (c ^ 2 - 11 * c - 1) ^ 5 ∧
    shortDelta a' b' / shortDelta a b = ((c ^ 2 - 11 * c - 1) / c) ^ 4 ∧
    shortDelta a' b' / shortDelta a b = (((c ^ 2 - 11 * c - 1) ^ 2) / c ^ 2) ^ 2 ∧
    shortDelta a b ≠ 0 := by
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h48 : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 * 2 * 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h3
  have h864 : (864 : K) ≠ 0 := by
    rw [show (864 : K) = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h2) h3) h3) h3
  dsimp only
  set a : K := -(c ^ 4 - 12 * c ^ 3 + 14 * c ^ 2 + 12 * c + 1) / 48
  set b : K := (c ^ 2 + 1) * (c ^ 4 - 18 * c ^ 3 + 74 * c ^ 2 + 18 * c + 1) / 864
  set x₁ : K := (c ^ 2 - 6 * c + 1) / 12
  set x₂ : K := (c ^ 2 + 6 * c + 1) / 12
  set a' : K := a - 5 * (2 * (3 * x₁ ^ 2 + a) + 2 * (3 * x₂ ^ 2 + a))
  set b' : K := b - 7 * ((4 * (x₁ ^ 3 + a * x₁ + b) + x₁ * (2 * (3 * x₁ ^ 2 + a))) +
    (4 * (x₂ ^ 3 + a * x₂ + b) + x₂ * (2 * (3 * x₂ ^ 2 + a))))
  have hD : shortDelta a b = c ^ 5 * (c ^ 2 - 11 * c - 1) := by
    simp only [a, b]
    unfold shortDelta
    field_simp [h48, h864]
    ring
  have hDp : shortDelta a' b' = c * (c ^ 2 - 11 * c - 1) ^ 5 := by
    simp only [a', b', a, b, x₁, x₂]
    unfold shortDelta
    field_simp [h12, h48, h864]
    ring
  have hratio4 : shortDelta a' b' / shortDelta a b = ((c ^ 2 - 11 * c - 1) / c) ^ 4 := by
    rw [hDp, hD]
    field_simp [hc, hsmooth]
  have hratio2 : shortDelta a' b' / shortDelta a b = (((c ^ 2 - 11 * c - 1) ^ 2) / c ^ 2) ^ 2 := by
    rw [hratio4]; ring
  have hD_ne : shortDelta a b ≠ 0 := by
    rw [hD]; exact mul_ne_zero (pow_ne_zero 5 hc) hsmooth
  exact ⟨hD, hDp, hratio4, hratio2, hD_ne⟩

/-! ## Section 3c: General Odd-`ℓ` Galois 2-Torsion Quadratic-Residuosity Theorem -/

/-- Characteristic-free Bézout identity showing every smooth short Weierstrass cubic
`f(X) = X³ + a X + b` (`shortDelta a b ≠ 0`) is separable over ANY field `K`. -/
theorem cubicPoly_separable_of_smooth {K : Type*} [Field K] (a b : K)
    (hsmooth : shortDelta a b ≠ 0) :
    (cubicPoly a b).Separable := by
  have hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro h0; apply hsmooth; unfold shortDelta; rw [h0]; ring
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C (-18 * a) * X + C (27 * b)),
          C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)), ?_⟩
  rw [cubicPoly_derivative]
  unfold cubicPoly
  have hbez : (C (-18 * a) * X + C (27 * b)) * (X ^ 3 + C a * X + C b) +
      (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * (3 * X ^ 2 + C a)
      = C (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
    ring
  calc C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C (-18 * a) * X + C (27 * b)) * (X ^ 3 + C a * X + C b) +
        C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) *
          (3 * X ^ 2 + C a)
      = C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
          ((C (-18 * a) * X + C (27 * b)) * (X ^ 3 + C a * X + C b) +
           (C (6 * a) * X ^ 2 - C (9 * b) * X + C (4 * a ^ 2)) * (3 * X ^ 2 + C a)) := by ring
    _ = C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) := by rw [hbez]
    _ = C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (4 * a ^ 3 + 27 * b ^ 2)) := C_mul.symm
    _ = 1 := by rw [inv_mul_cancel₀ hd, map_one]

/-- Signed Vandermonde factor of three cubic roots `δ(r) = (r₀ - r₁)(r₁ - r₂)(r₂ - r₀)`. -/
def cubicVand {R : Type*} [CommRing R] (r : Fin 3 → R) : R :=
  (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)

/-- Exact discriminant-Vandermonde identity for a depressed cubic:
if `r₀ + r₁ + r₂ = 0`, `a = r₀ r₁ + r₁ r₂ + r₂ r₀`, `b = -r₀ r₁ r₂`,
then `Δ(a, b) = 16 · δ(r)²`. -/
theorem shortDelta_eq_sixteen_mul_vand_sq {R : Type*} [CommRing R]
    (a b : R) (r : Fin 3 → R)
    (h1 : r 0 + r 1 + r 2 = 0)
    (h2 : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = a)
    (h3 : -(r 0 * r 1 * r 2) = b) :
    shortDelta a b = 16 * (cubicVand r) ^ 2 := by
  have hr2 : r 2 = -(r 0 + r 1) := by linear_combination h1
  rw [← h2, ← h3, hr2]
  unfold shortDelta cubicVand
  rw [hr2]
  ring

/-- Coefficient extraction from a split depressed cubic `X³ + a X + b = (X - r₀)(X - r₁)(X - r₂)`. -/
theorem depressed_cubic_vieta {R : Type*} [CommRing R]
    (a b : R) (r : Fin 3 → R)
    (hfac : cubicPoly a b = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    r 0 + r 1 + r 2 = 0 ∧
    r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = a ∧
    -(r 0 * r 1 * r 2) = b := by
  have hc2 := congr_arg (fun p : R[X] => p.coeff 2) hfac
  have hc1 := congr_arg (fun p : R[X] => p.coeff 1) hfac
  have hc0 := congr_arg (fun p : R[X] => p.coeff 0) hfac
  have hexp : (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))
      = X ^ 3 + C (-(r 0 + r 1 + r 2)) * X ^ 2 +
        C (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * X + C (-(r 0 * r 1 * r 2)) := by
    simp only [map_add, map_mul, map_neg]; ring
  rw [hexp] at hc2 hc1 hc0
  have h2' : (0 : R) = -(r 0 + r 1 + r 2) := by
    simpa only [cubicPoly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      OfNat.ofNat_ne_zero, ↓reduceIte, zero_add, add_zero, mul_zero, mul_one,
      (by norm_num : (2 : ℕ) ≠ 3), (by norm_num : (2 : ℕ) ≠ 1), (by norm_num : (1 : ℕ) ≠ 2),
      (by norm_num : (2 : ℕ) ≠ 0)] using hc2
  have h1' : a = r 0 * r 1 + r 1 * r 2 + r 2 * r 0 := by
    simpa only [cubicPoly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      ↓reduceIte, zero_add, add_zero, mul_zero, mul_one,
      (by norm_num : (1 : ℕ) ≠ 3), (by norm_num : (1 : ℕ) ≠ 2), (by norm_num : (1 : ℕ) ≠ 0)] using hc1
  have h0' : b = -(r 0 * r 1 * r 2) := by
    simpa [cubicPoly, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] using hc0
  exact ⟨by linear_combination h2', h1'.symm, h0'.symm⟩

/-- Action of any permutation `π ∈ S₃` on the Vandermonde factor `cubicVand`. -/
theorem cubicVand_comp_perm {R : Type*} [CommRing R] (r : Fin 3 → R) (π : Equiv.Perm (Fin 3)) :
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
  · have hπ : π = 1 := heq_perm 1 ha hb hc
    subst hπ; simp [cubicVand]
  · have hπ : π = Equiv.swap 1 2 := heq_perm (Equiv.swap 1 2) ha hb hc
    subst hπ; simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]; ring
  · have hπ : π = Equiv.swap 0 1 := heq_perm (Equiv.swap 0 1) ha hb hc
    subst hπ; simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]; ring
  · have hπ : π = Equiv.swap 0 1 * Equiv.swap 1 2 :=
      heq_perm (Equiv.swap 0 1 * Equiv.swap 1 2) ha hb hc
    subst hπ
    simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), mul_neg, mul_one, neg_neg,
      Units.val_one, Int.cast_one, one_mul, cubicVand, Function.comp_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · have hπ : π = Equiv.swap 0 2 * Equiv.swap 1 2 :=
      heq_perm (Equiv.swap 0 2 * Equiv.swap 1 2) ha hb hc
    subst hπ
    simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), mul_neg, mul_one, neg_neg,
      Units.val_one, Int.cast_one, one_mul, cubicVand, Function.comp_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    ring
  · have hπ : π = Equiv.swap 0 2 := heq_perm (Equiv.swap 0 2) ha hb hc
    subst hπ; simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, cubicVand, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]; ring

/-- **Sign-cancellation master lemma (works for BOTH `Gal(L/K)` AND finite-field Frobenius!)**:
If a ring homomorphism `σ : L →+* L` permutes the three roots `r : Fin 3 → L` by `π ∈ S₃`
and commutes with `ψ : L → L` on those roots (`σ (ψ (r i)) = ψ (σ (r i))`), then
`σ` fixes `δ(ψ ∘ r) / δ(r)` strictly! -/
theorem equivariant_vandermonde_ratio_fixed {L : Type*} [Field L]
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
    have heq : σ ∘ (ψ ∘ r) = (ψ ∘ r) ∘ π := by
      ext i; simp [hcomm i, hperm i]
    rw [heq, cubicVand_comp_perm]
  have hden : σ (cubicVand r) = ((Equiv.Perm.sign π : ℤ) : L) * cubicVand r := by
    rw [hmap_vand]
    have heq : σ ∘ r = r ∘ π := by
      ext i; exact hperm i
    rw [heq, cubicVand_comp_perm]
  rw [map_div₀, hnum, hden, mul_div_mul_left _ _ hsign_ne]

/-- The literal Vélu (1971) `x`-coordinate map for a finite set `S` of distinct nonzero
kernel `x`-coordinates (each pair `{Q, -Q}` represented once by `x_Q`) on `y² = x³ + a x + b`. -/
def veluXMap {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) : L :=
  x + ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) + 4 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 2)

/-- Any `K`-algebra automorphism `σ` stabilizing the kernel `x`-coordinate set `S`
commutes identically with `veluXMap`. -/
theorem veluXMap_equivariant {K L : Type*} [Field K] [Field L] [DecidableEq L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a b : K) (S : Finset L) (hS : S.image σ = S) (x : L) :
    σ (veluXMap (algebraMap K L a) (algebraMap K L b) S x)
      = veluXMap (algebraMap K L a) (algebraMap K L b) S (σ x) := by
  unfold veluXMap
  rw [map_add, map_sum]
  congr 1
  conv_rhs => rw [← hS]
  rw [Finset.sum_image (fun u _ v _ h => σ.injective h)]
  refine Finset.sum_congr rfl ?_
  intro xQ _
  simp only [map_add, map_mul, map_div₀, map_pow, map_sub, map_ofNat, AlgEquiv.commutes]

/-- If `S` is the finite root set of a `K`-rational kernel polynomial `h ∈ K[X]` inside `L`,
then `S` is automatically `Gal(L/K)`-stable. -/
theorem kernel_roots_stable_under_galois {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L]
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

/-- Any `K`-rational function `ψ(x) = N(x) / D(x)` (`N, D ∈ K[X]`) commutes with every
`σ ∈ Gal(L/K)`. -/
theorem rational_map_equivariant {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (N D : K[X]) (x : L) :
    σ ((N.map (algebraMap K L)).eval x / (D.map (algebraMap K L)).eval x)
      = (N.map (algebraMap K L)).eval (σ x) / (D.map (algebraMap K L)).eval (σ x) := by
  have hN := Polynomial.aeval_algHom_apply σ.toAlgHom x N
  have hD := Polynomial.aeval_algHom_apply σ.toAlgHom x D
  simp only [map_div₀, Polynomial.eval_map, ← Polynomial.aeval_def]
  change σ.toAlgHom (Polynomial.aeval x N) / σ.toAlgHom (Polynomial.aeval x D) =
    Polynomial.aeval (σ.toAlgHom x) N / Polynomial.aeval (σ.toAlgHom x) D
  rw [hN, hD]

/-- **General Odd-`ℓ` Galois 2-Torsion Quadratic-Residuosity Theorem**:
Let `E : y² = x³ + a x + b` and `E' : y² = x³ + a' x + b'` be smooth short Weierstrass curves
over ANY field `K` (`char ≠ 2`). Let `L / K` be a Galois extension splitting `f_E` into
`r : Fin 3 → L`, and let `ψ : L → L` be ANY `Gal(L/K)`-equivariant map (such as the `x`-map
of ANY odd-degree `K`-rational Vélu isogeny, which avoids `E[2]` and therefore maps the 3
nonzero 2-torsion points `r i` bijectively to the 3 roots `ψ (r i)` of `f_{E'}`).
Then `δ(ψ ∘ r) / δ(r)` is fixed by all of `Gal(L/K)`, descends to `c ∈ K`, and proves:
1. `∃ c : K, Δ(E') = c² · Δ(E)`,
2. `IsSquare (Δ(E') / Δ(E))` in `K`,
3. `∀ ell : K, IsSquare (ell⁻¹⁸ · Δ(E') / Δ(E))` in `K`. -/
theorem odd_velu_disc_ratio_isSquare_galois {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L]
    (a b a' b' : K)
    (hsmooth : shortDelta a b ≠ 0)
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (ψ : L → L)
    (hr'_fac : (cubicPoly a' b').map (algebraMap K L)
      = (X - C (ψ (r 0))) * (X - C (ψ (r 1))) * (X - C (ψ (r 2))))
    (hψ_equiv : ∀ (σ : L ≃ₐ[K] L) (i : Fin 3), σ (ψ (r i)) = ψ (σ (r i))) :
    (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  have hmap_poly : ∀ (u v : K),
      (cubicPoly u v).map (algebraMap K L) = cubicPoly (algebraMap K L u) (algebraMap K L v) := by
    intro u v; unfold cubicPoly; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hmap_delta : ∀ (u v : K),
      algebraMap K L (shortDelta u v) = shortDelta (algebraMap K L u) (algebraMap K L v) := by
    intro u v; unfold shortDelta; simp [map_mul, map_add, map_neg, map_pow, map_ofNat]
  have hvE := depressed_cubic_vieta (algebraMap K L a) (algebraMap K L b) r
    (by rwa [← hmap_poly])
  have hvEp := depressed_cubic_vieta (algebraMap K L a') (algebraMap K L b') (ψ ∘ r)
    (by rw [← hmap_poly]; exact hr'_fac)
  have hDE : algebraMap K L (shortDelta a b) = 16 * (cubicVand r) ^ 2 := by
    rw [hmap_delta]; exact shortDelta_eq_sixteen_mul_vand_sq _ _ r hvE.1 hvE.2.1 hvE.2.2
  have hDEp : algebraMap K L (shortDelta a' b') = 16 * (cubicVand (ψ ∘ r)) ^ 2 := by
    rw [hmap_delta]; exact shortDelta_eq_sixteen_mul_vand_sq _ _ (ψ ∘ r) hvEp.1 hvEp.2.1 hvEp.2.2
  -- Distinctness of roots from smoothness
  have hDE_ne : algebraMap K L (shortDelta a b) ≠ 0 := by
    intro h0; exact hsmooth ((algebraMap K L).injective (by rwa [map_zero]))
  have h16_ne : (16 : L) ≠ 0 := by
    intro h0; apply hDE_ne; rw [hDE, h0, zero_mul]
  have hvand_ne : cubicVand r ≠ 0 := by
    intro h0; apply hDE_ne; rw [hDE, h0]; ring
  have hinj_r : Function.Injective r := by
    intro i j hij
    by_contra hne
    apply hvand_ne
    unfold cubicVand
    fin_cases i <;> fin_cases j <;> simp_all
  -- Every σ ∈ Gal(L/K) permutes the 3 roots r
  have hfixed : ∀ σ : L ≃ₐ[K] L,
      σ (cubicVand (ψ ∘ r) / cubicVand r) = cubicVand (ψ ∘ r) / cubicVand r := by
    intro σ
    have hroot : ∀ i : Fin 3, ∃ j : Fin 3, σ (r i) = r j := by
      intro i
      have hev0 : ((cubicPoly a b).map (algebraMap K L)).eval (r i) = 0 := by
        rw [hr_fac]; fin_cases i <;> simp
      have hevσ : ((cubicPoly a b).map (algebraMap K L)).eval (σ (r i)) = 0 := by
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
    have hfinj : Function.Injective f := by
      intro i j hij
      have : σ (r i) = σ (r j) := by rw [hf i, hf j, hij]
      exact hinj_r (σ.injective this)
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    exact equivariant_vandermonde_ratio_fixed σ.toRingHom ψ r π
      (fun i => hf i) (fun i => hψ_equiv σ i)
  -- Galois descent: δ(ψ ∘ r) / δ(r) ∈ K
  have hmem_bot : cubicVand (ψ ∘ r) / cubicVand r ∈ (⊥ : IntermediateField K L) :=
    (InfiniteGalois.mem_bot_iff_fixed _).mpr hfixed
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
  have hDEp_eq : shortDelta a' b' = c ^ 2 * shortDelta a b := by
    apply (algebraMap K L).injective
    rw [map_mul, map_pow, hc, hDE, hDEp]
    field_simp [hvand_ne]
  have hsq : IsSquare (shortDelta a' b' / shortDelta a b) := by
    refine ⟨c, ?_⟩
    rw [hDEp_eq, mul_div_cancel_right₀ _ hsmooth]
    ring
  refine ⟨⟨c, hDEp_eq⟩, hsq, fun ell => ?_⟩
  refine ⟨ell⁻¹ ^ 4 * c, ?_⟩
  rw [hDEp_eq, mul_div_cancel_right₀ _ hsmooth]
  ring

/-- **Literal Vélu (1971) `x`-map corollary**:
For ANY smooth curves `E, E'` over ANY field `K`, ANY Galois extension `L / K` splitting `f_E`,
and ANY `Gal(L/K)`-stable finite set `S` of kernel `x`-coordinates (e.g. roots of a `K`-rational
odd-`ℓ` division/kernel factor avoiding `E[2]`) whose Vélu `x`-map carries the 3 roots of `f_E`
to the 3 roots of `f_{E'}`: `Δ(E') / Δ(E)` and `ℓ⁻⁸ Δ(E') / Δ(E)` are squares in `K`! -/
theorem odd_velu_disc_ratio_isSquare_of_veluXMap {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L] [IsGalois K L]
    (a b a' b' : K)
    (hsmooth : shortDelta a b ≠ 0)
    (S : Finset L) (hS_stable : ∀ σ : L ≃ₐ[K] L, S.image σ = S)
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hr'_fac : (cubicPoly a' b').map (algebraMap K L)
      = (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 0))) *
        (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 1))) *
        (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 2)))) :
    (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) :=
  odd_velu_disc_ratio_isSquare_galois a b a' b' hsmooth r hr_fac
    (veluXMap (algebraMap K L a) (algebraMap K L b) S) hr'_fac
    (fun σ i => veluXMap_equivariant σ a b S (hS_stable σ) (r i))

/-- **Kernel-polynomial instantiation inside the automatic Galois splitting field
`L = SplittingField (cubicPoly a b)` (zero external `[IsGalois]` hypothesis!)**:
Because `shortDelta a b ≠ 0` implies `(cubicPoly a b).Separable`, its splitting field is
automatically Galois over ANY field `K` (including every finite field `𝔽_p`, `p ≥ 5`!). -/
theorem odd_velu_disc_ratio_isSquare_of_kernel_poly {K : Type*} [Field K]
    (a b a' b' : K) [DecidableEq (cubicPoly a b).SplittingField] (hsmooth : shortDelta a b ≠ 0)
    (hker : K[X])
    (S : Finset (cubicPoly a b).SplittingField)
    (hS : ∀ x, x ∈ S ↔ (hker.map (algebraMap K (cubicPoly a b).SplittingField)).eval x = 0)
    (r : Fin 3 → (cubicPoly a b).SplittingField)
    (hr_fac : (cubicPoly a b).map (algebraMap K (cubicPoly a b).SplittingField)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hr'_fac : (cubicPoly a' b').map (algebraMap K (cubicPoly a b).SplittingField)
      = (X - C (veluXMap (algebraMap K _ a) (algebraMap K _ b) S (r 0))) *
        (X - C (veluXMap (algebraMap K _ a) (algebraMap K _ b) S (r 1))) *
        (X - C (veluXMap (algebraMap K _ a) (algebraMap K _ b) S (r 2)))) :
    (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  have : IsGalois K (cubicPoly a b).SplittingField :=
    IsGalois.of_separable_splitting_field (cubicPoly_separable_of_smooth a b hsmooth)
  exact odd_velu_disc_ratio_isSquare_of_veluXMap a b a' b' hsmooth S
    (fun σ => kernel_roots_stable_under_galois σ hker S hS) r hr_fac hr'_fac

/-- **Prime-field `ZMod p` corollary**: for any prime `p`, smooth `E, E' / 𝔽_p`, and any
`𝔽_p`-rational odd-degree Vélu kernel polynomial `hker ∈ 𝔽_p[X]` whose `x`-map transports the
splitting-field 2-torsion roots of `E` to those of `E'`, `Δ(E') / Δ(E)` and `ℓ⁻⁸ Δ(E') / Δ(E)`
are unconditionally quadratic residues (squares) in `ZMod p`! -/
theorem odd_velu_disc_ratio_isSquare_zmod {p : ℕ} [Fact p.Prime]
    (a b a' b' : ZMod p) [DecidableEq (cubicPoly a b).SplittingField] (hsmooth : shortDelta a b ≠ 0)
    (hker : (ZMod p)[X])
    (S : Finset (cubicPoly a b).SplittingField)
    (hS : ∀ x, x ∈ S ↔ (hker.map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)).eval x = 0)
    (r : Fin 3 → (cubicPoly a b).SplittingField)
    (hr_fac : (cubicPoly a b).map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hr'_fac : (cubicPoly a' b').map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)
      = (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 0))) *
        (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 1))) *
        (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 2)))) :
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : ZMod p, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  have h := odd_velu_disc_ratio_isSquare_of_kernel_poly a b a' b' hsmooth hker S hS r hr_fac hr'_fac
  exact ⟨h.2.1, h.2.2⟩

/-! ## Section 4: Explicit Bridge for the Manuscript's Four-Factor Degree-4 Leading Term `c₄` -/

/-- Explicit interface bundling the external manuscript's Vélu discriminant link
for the four-factor degree-4 leading term `c₄` (never posited as an axiom). -/
structure FourFactorVeluLink (K : Type*) [Field K] where
  a : K
  b : K
  a' : K
  b' : K
  ell : K
  c4 : K
  smooth_E : shortDelta a b ≠ 0
  smooth_E' : shortDelta a' b' ≠ 0
  ell_ne_zero : ell ≠ 0
  c4_sq_eq : c4 ^ 2 = ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)

/-- **Unconditional non-vanishing from the Vélu discriminant ratio**:
Whenever `E` and `E'_Velu` are smooth (`Δ ≠ 0`) and `ℓ ≠ 0` in `K`, the identity
`c₄² = ℓ⁻⁸ Δ(E'_Velu) / Δ(E)` forces `c₄ ≠ 0` unconditionally. -/
theorem four_factor_c4_ne_zero {K : Type*} [Field K] (h : FourFactorVeluLink K) :
    h.c4 ≠ 0 := by
  intro hc0
  have hsq0 : h.c4 ^ 2 = 0 := by rw [hc0]; ring
  rw [h.c4_sq_eq] at hsq0
  have hne : h.ell⁻¹ ^ 8 * (shortDelta h.a' h.b' / shortDelta h.a h.b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 (inv_ne_zero h.ell_ne_zero))
      (div_ne_zero h.smooth_E' h.smooth_E)
  exact hne hsq0

/-- **Exact `h = 1` corollary**: when `Δ(E'_Velu) = Δ(E)` (proved unconditionally above for
every smooth prime-order curve over `𝔽_p`, `p ≥ 11`), `c₄ = ±ℓ⁻⁴`! -/
theorem four_factor_c4_h1_eq_pm_ell_inv4 {K : Type*} [Field K]
    (h : FourFactorVeluLink K) (hdisc : shortDelta h.a' h.b' = shortDelta h.a h.b) :
    h.c4 = h.ell⁻¹ ^ 4 ∨ h.c4 = -(h.ell⁻¹ ^ 4) := by
  have hsq : h.c4 ^ 2 = (h.ell⁻¹ ^ 4) ^ 2 := by
    rw [h.c4_sq_eq, hdisc, div_self h.smooth_E, mul_one]; ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- End-to-end unconditional `h = 1` instantiation on ANY smooth short Weierstrass curve over
`ZMod p` (`p ≥ 11`), requiring only the manuscript's `c₄² = ℓ⁻⁸ Δ(E') / Δ(E)` link. -/
theorem velu_h1_c4_pm_ell_inv4 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (a b ell c4 : ZMod p) (hsmooth : shortDelta a b ≠ 0) (hell : ell ≠ 0)
    (hc4 : c4 ^ 2 = ell⁻¹ ^ 8 *
      (shortDelta (a - 5 * veluSumVAll p a b) (b - 7 * veluSumWAll p a b) / shortDelta a b)) :
    c4 ≠ 0 ∧ (c4 = ell⁻¹ ^ 4 ∨ c4 = -(ell⁻¹ ^ 4)) := by
  have hres := velu_h1_preserves_curve_and_disc hp11 a b hsmooth ell
  have hdisc : shortDelta (a - 5 * veluSumVAll p a b) (b - 7 * veluSumWAll p a b)
      = shortDelta a b := hres.2.2.1
  have hsq : c4 ^ 2 = (ell⁻¹ ^ 4) ^ 2 := by
    rw [hc4, hres.2.2.2]
  have hpm : c4 = ell⁻¹ ^ 4 ∨ c4 = -(ell⁻¹ ^ 4) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hne : c4 ≠ 0 := by
    rcases hpm with rfl | rfl
    · exact pow_ne_zero 4 (inv_ne_zero hell)
    · exact neg_ne_zero.mpr (pow_ne_zero 4 (inv_ne_zero hell))
  exact ⟨hne, hpm⟩

/-! ## Section 5: Closing `hr'_fac` — Vélu `y`-Map, Group-Sum Identities & Unconditional `ℓ = 3` -/

/-- The literal Vélu (1971) `y`-coordinate map for a finite set `S` of distinct nonzero
kernel `x`-coordinates on `y² = x³ + a x + b`. -/
def veluYMap {L : Type*} [Field L] (a b : L) (S : Finset L) (x y : L) : L :=
  y * (1 - ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) ^ 2 + 8 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 3))

/-- Every 2-torsion point `(x, 0)` automatically maps to `Y = 0` under `veluYMap`. -/
@[simp]
theorem veluYMap_two_torsion_eq_zero {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) :
    veluYMap a b S x 0 = 0 := by
  simp [veluYMap]

/-- Exact Vélu (1971) group-law origin of the `x`-map:
for any `P = (x, y)` and `Q = (xQ, yQ)` on `E : y² = x³ + a x + b` with `x ≠ xQ`,
`x(P + Q) + x(P - Q) - 2 xQ = v_Q / (x - xQ) + u_Q / (x - xQ)²`. -/
theorem velu_x_sum_eq_group_sum {L : Type*} [Field L]
    (a b x y xQ yQ : L)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hne : x - xQ ≠ 0) :
    (((y - yQ) / (x - xQ)) ^ 2 - x - xQ) +
    (((y + yQ) / (x - xQ)) ^ 2 - x - xQ) - 2 * xQ =
      2 * (3 * xQ ^ 2 + a) / (x - xQ) + 4 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 2 := by
  field_simp [hne]
  linear_combination 2 * hP + 2 * hQ

/-- Exact Vélu (1971) group-law origin of the `y`-map:
for any `P = (x, y)` and `Q = (xQ, yQ)` on `E : y² = x³ + a x + b` with `x ≠ xQ`,
`y(P + Q) + y(P - Q) = -y * (v_Q / (x - xQ)² + 2 u_Q / (x - xQ)³)`. -/
theorem velu_y_sum_eq_group_sum {L : Type*} [Field L]
    (a b x y xQ yQ : L)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hne : x - xQ ≠ 0) :
    let m1 := (y - yQ) / (x - xQ)
    let m2 := (y + yQ) / (x - xQ)
    let x1 := m1 ^ 2 - x - xQ
    let x2 := m2 ^ 2 - x - xQ
    (-m1 * (x1 - x) - y) + (-m2 * (x2 - x) - y) =
      -y * (2 * (3 * xQ ^ 2 + a) / (x - xQ) ^ 2 + 8 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 3) := by
  dsimp only
  field_simp [hne]
  linear_combination -2 * y * hP - 6 * y * hQ

/-- Any monic depressed cubic `X³ + a' X + b'` over a field `L` with three distinct roots
`s 0, s 1, s 2` factors identically as `(X - C (s 0)) * (X - C (s 1)) * (X - C (s 2))`. -/
theorem cubicPoly_eq_prod_of_three_distinct_roots {L : Type*} [Field L] [DecidableEq L]
    (a' b' : L) (s : Fin 3 → L)
    (hroots : ∀ i : Fin 3, (cubicPoly a' b').eval (s i) = 0)
    (hinj : Function.Injective s) :
    cubicPoly a' b' = (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2)) := by
  set Q : L[X] := (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2))
  have h01 : s 0 ≠ s 1 := fun h => by have := hinj h; omega
  have h02 : s 0 ≠ s 2 := fun h => by have := hinj h; omega
  have h12 : s 1 ≠ s 2 := fun h => by have := hinj h; omega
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

/-- Derives the factorization `hr'_fac` unconditionally whenever `veluXMap` sends the
3 distinct 2-torsion points `(r i, 0)` onto `E' : y² = x³ + a'x + b'` injectively
(which follows from `ker φ = G` having odd order, so `E[2] ∩ G = {O}`). -/
theorem veluXMap_hr'_fac_of_isogeny {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L]
    (a b a' b' : K) (S : Finset L) (r : Fin 3 → L)
    (hcurve : ∀ i : Fin 3,
      veluYMap (algebraMap K L a) (algebraMap K L b) S (r i) 0 ^ 2 =
        ((cubicPoly a' b').map (algebraMap K L)).eval
          (veluXMap (algebraMap K L a) (algebraMap K L b) S (r i)))
    (hinj : Function.Injective
      (fun i : Fin 3 => veluXMap (algebraMap K L a) (algebraMap K L b) S (r i))) :
    (cubicPoly a' b').map (algebraMap K L) =
      (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 0))) *
      (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 1))) *
      (X - C (veluXMap (algebraMap K L a) (algebraMap K L b) S (r 2))) := by
  have hmap : (cubicPoly a' b').map (algebraMap K L) =
      cubicPoly (algebraMap K L a') (algebraMap K L b') := by
    unfold cubicPoly
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  rw [hmap]
  refine cubicPoly_eq_prod_of_three_distinct_roots
    (algebraMap K L a') (algebraMap K L b')
    (fun i => veluXMap (algebraMap K L a) (algebraMap K L b) S (r i)) (fun i => ?_) hinj
  have hc := hcurve i
  rw [veluYMap_two_torsion_eq_zero, hmap, zero_pow (by norm_num)] at hc
  exact hc.symm

/-- **General odd-`ℓ` QR theorem without `hr'_fac` as hypothesis**:
only the Vélu curve equation at `E[2]` and injectivity on `E[2]` (from `E[2] ∩ G = {O}`)
are needed; `hr'_fac` is proved internally via `veluXMap_hr'_fac_of_isogeny`. -/
theorem odd_velu_disc_ratio_isSquare_of_isogeny {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] [IsGalois K L]
    (a b a' b' : K) (hsmooth : shortDelta a b ≠ 0)
    (S : Finset L) (hS_stable : ∀ σ : L ≃ₐ[K] L, S.image σ = S)
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hcurve : ∀ i : Fin 3,
      veluYMap (algebraMap K L a) (algebraMap K L b) S (r i) 0 ^ 2 =
        ((cubicPoly a' b').map (algebraMap K L)).eval
          (veluXMap (algebraMap K L a) (algebraMap K L b) S (r i)))
    (hinj : Function.Injective
      (fun i : Fin 3 => veluXMap (algebraMap K L a) (algebraMap K L b) S (r i))) :
    (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) :=
  odd_velu_disc_ratio_isSquare_of_veluXMap a b a' b' hsmooth S hS_stable r hr_fac
    (veluXMap_hr'_fac_of_isogeny a b a' b' S r hcurve hinj)

/-- The 3-division polynomial `ψ₃(x₀) = 3 x₀⁴ + 6 a x₀² + 12 b x₀ - a²` for `y² = x³ + ax + b`. -/
def divPoly3 {R : Type*} [CommRing R] (a b x0 : R) : R :=
  3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2

/-- **Unconditional `ℓ = 3` Vélu isogeny curve equation**:
whenever `ψ₃(x₀) = 0` and `x ≠ x₀`, `(veluXMap a b {x₀} x, veluYMap a b {x₀} x y)` lies
identically on `y² = x³ + a' x + b'` in every field! -/
theorem velu_ell3_curve_eq {L : Type*} [Field L]
    (a b x y x0 : L)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hpsi3 : divPoly3 a b x0 = 0)
    (hne : x - x0 ≠ 0) :
    let v := 2 * (3 * x0 ^ 2 + a)
    let u := 4 * (x0 ^ 3 + a * x0 + b)
    let a' := a - 5 * v
    let b' := b - 7 * (u + x0 * v)
    veluYMap a b {x0} x y ^ 2 =
      veluXMap a b {x0} x ^ 3 + a' * veluXMap a b {x0} x + b' := by
  dsimp only [veluYMap, veluXMap]
  simp only [Finset.sum_singleton]
  field_simp [hne]
  unfold divPoly3 at hpsi3
  linear_combination
    ((x - x0) ^ 3 - 2 * (3 * x0 ^ 2 + a) * (x - x0) - 8 * (x0 ^ 3 + a * x0 + b)) ^ 2 * hP +
    2 * (x - x0) ^ 2 *
      (2 * a * x + 4 * a * x0 + 6 * b - 3 * x ^ 3 + 9 * x ^ 2 * x0 - 3 * x * x0 ^ 2 +
        3 * x0 ^ 3) * hpsi3

/-- **Unconditional `ℓ = 3` avoidance of 2-torsion**: if `ψ₃(x₀) = 0` and `E` is smooth,
then `x₀` cannot equal any root `r i` of `x³ + a x + b`. -/
theorem velu_ell3_x0_ne_root {L : Type*} [Field L]
    (a b x0 : L) (hsmooth : shortDelta a b ≠ 0)
    (r : Fin 3 → L)
    (hr_fac : cubicPoly a b = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hpsi3 : divPoly3 a b x0 = 0) (i : Fin 3) :
    r i - x0 ≠ 0 := by
  intro h0
  have heq : x0 = r i := (sub_eq_zero.mp h0).symm
  subst heq
  have hv := depressed_cubic_vieta a b r hr_fac
  have hD : shortDelta a b = 16 * (cubicVand r) ^ 2 :=
    shortDelta_eq_sixteen_mul_vand_sq a b r hv.1 hv.2.1 hv.2.2
  have h01 : r 0 - r 1 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have h12 : r 1 - r 2 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have h20 : r 2 - r 0 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have h02 : r 0 - r 2 ≠ 0 := fun h => h20 (by linear_combination -h)
  have h2_eq : r 2 = -(r 0 + r 1) := by linear_combination hv.1
  have ha_eq : a = -(r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2) := by
    rw [← hv.2.1, h2_eq]; ring
  have hb_eq : b = r 0 * r 1 * (r 0 + r 1) := by
    rw [← hv.2.2, h2_eq]; ring
  unfold divPoly3 at hpsi3
  fin_cases i
  · change 3 * r 0 ^ 4 + 6 * a * r 0 ^ 2 + 12 * b * r 0 - a ^ 2 = 0 at hpsi3
    have hfac : -((r 0 - r 1) ^ 2 * (r 0 - r 2) ^ 2) = 0 := by
      rw [ha_eq, hb_eq] at hpsi3; rw [h2_eq]; linear_combination hpsi3
    have : (r 0 - r 1) * (r 0 - r 2) = 0 := by
      apply sq_eq_zero_iff.mp; linear_combination -hfac
    exact (mul_eq_zero.mp this).elim h01 h02
  · change 3 * r 1 ^ 4 + 6 * a * r 1 ^ 2 + 12 * b * r 1 - a ^ 2 = 0 at hpsi3
    have hfac : -((r 0 - r 1) ^ 2 * (r 1 - r 2) ^ 2) = 0 := by
      rw [ha_eq, hb_eq] at hpsi3; rw [h2_eq]; linear_combination hpsi3
    have : (r 0 - r 1) * (r 1 - r 2) = 0 := by
      apply sq_eq_zero_iff.mp; linear_combination -hfac
    exact (mul_eq_zero.mp this).elim h01 h12
  · change 3 * r 2 ^ 4 + 6 * a * r 2 ^ 2 + 12 * b * r 2 - a ^ 2 = 0 at hpsi3
    have hfac : -((r 1 - r 2) ^ 2 * (r 2 - r 0) ^ 2) = 0 := by
      rw [ha_eq, hb_eq] at hpsi3; rw [h2_eq] at hpsi3 ⊢; linear_combination hpsi3
    have : (r 1 - r 2) * (r 2 - r 0) = 0 := by
      apply sq_eq_zero_iff.mp; linear_combination -hfac
    exact (mul_eq_zero.mp this).elim h12 h20

/-- **Unconditional `ℓ = 3` injectivity of `veluXMap` on `E[2]`** in every field of
characteristic `≠ 2`, directly from `ψ₃(x₀) = 0` and smoothness `Δ(E) ≠ 0`! -/
theorem velu_ell3_xMap_injective {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0)
    (a b x0 : L) (hsmooth : shortDelta a b ≠ 0)
    (r : Fin 3 → L)
    (hr_fac : cubicPoly a b = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hpsi3 : divPoly3 a b x0 = 0) :
    Function.Injective (fun i : Fin 3 => veluXMap a b {x0} (r i)) := by
  have hv := depressed_cubic_vieta a b r hr_fac
  have hD : shortDelta a b = 16 * (cubicVand r) ^ 2 :=
    shortDelta_eq_sixteen_mul_vand_sq a b r hv.1 hv.2.1 hv.2.2
  have h01 : r 0 - r 1 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have h12 : r 1 - r 2 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have h20 : r 2 - r 0 ≠ 0 := fun h => hsmooth (by rw [hD]; unfold cubicVand; rw [h]; ring)
  have hdistinct : ∀ p q : Fin 3, p ≠ q → r p - r q ≠ 0 := by
    intro p q hpq h0
    fin_cases p <;> fin_cases q
    · exact (hpq rfl).elim
    · exact h01 h0
    · exact h20 (by change r 0 - r 2 = 0 at h0; linear_combination -h0)
    · exact h01 (by change r 1 - r 0 = 0 at h0; linear_combination -h0)
    · exact (hpq rfl).elim
    · exact h12 h0
    · exact h20 h0
    · exact h12 (by change r 2 - r 1 = 0 at h0; linear_combination -h0)
    · exact (hpq rfl).elim
  have hpair_core : ∀ (e1 e2 e3 : L),
      e1 + e2 + e3 = 0 →
      a = e1 * e2 + e1 * e3 + e2 * e3 →
      b = -(e1 * e2 * e3) →
      e1 - e2 ≠ 0 → e1 - e3 ≠ 0 → e2 - e3 ≠ 0 →
      e1 - x0 ≠ 0 → e2 - x0 ≠ 0 →
      veluXMap a b {x0} e1 ≠ veluXMap a b {x0} e2 := by
    intro e1 e2 e3 hsum ha_eq hb_eq hne12 hne13 hne23 h1x h2x hX
    have ha' : a = -(e1 ^ 2 + e1 * e2 + e2 ^ 2) := by
      rw [ha_eq]; linear_combination (e1 + e2) * hsum
    have hb' : b = e1 * e2 * (e1 + e2) := by
      rw [hb_eq]; linear_combination -(e1 * e2) * hsum
    have hcl : veluXMap a b {x0} e1 - veluXMap a b {x0} e2 = 0 := sub_eq_zero.mpr hX
    simp only [veluXMap, Finset.sum_singleton] at hcl
    field_simp [h1x, h2x] at hcl
    rw [ha', hb'] at hcl
    have hsub : (e1 - e2) * (e1 - x0) * (e2 - x0) *
        (-2 * e1 ^ 2 - 5 * e1 * e2 + 3 * e1 * x0 - 2 * e2 ^ 2 + 3 * e2 * x0 + 3 * x0 ^ 2) = 0 := by
      linear_combination hcl
    have hnx : -2 * e1 ^ 2 - 5 * e1 * e2 + 3 * e1 * x0 - 2 * e2 ^ 2 + 3 * e2 * x0 + 3 * x0 ^ 2 = 0 := by
      have hne_pre : (e1 - e2) * (e1 - x0) * (e2 - x0) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hne12 h1x) h2x
      exact (mul_eq_zero.mp hsub).resolve_left hne_pre
    set t : L := e1 - e2
    set u : L := -(e1 + e2)
    set z : L := 2 * x0 - u
    have hnxz : t ^ 2 - 12 * u ^ 2 + 3 * z ^ 2 = 0 := by
      dsimp only [t, u, z]; linear_combination 4 * hnx
    have hp3z : -t ^ 4 + 12 * t ^ 2 * u ^ 2 + 12 * t ^ 2 * u * z - 6 * t ^ 2 * z ^ 2 -
        48 * u ^ 4 - 48 * u ^ 3 * z + 12 * u * z ^ 3 + 3 * z ^ 4 = 0 := by
      unfold divPoly3 at hpsi3
      rw [ha', hb'] at hpsi3
      dsimp only [t, u, z]; linear_combination 16 * hpsi3
    have hrz : 4 * t ^ 2 * (t ^ 2 - 15 * u ^ 2 + 6 * u * z) = 0 := by
      linear_combination 3 * hp3z - (-7 * t ^ 2 + 12 * u ^ 2 + 12 * u * z + 3 * z ^ 2) * hnxz
    have h4 : (4 : L) ≠ 0 := by
      rw [show (4 : L) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hlin : t ^ 2 - 15 * u ^ 2 + 6 * u * z = 0 :=
      (mul_eq_zero.mp hrz).resolve_left (mul_ne_zero h4 (pow_ne_zero 2 hne12))
    have hsq0 : ((t - 3 * u) * (t + 3 * u)) ^ 2 = 0 := by
      linear_combination
        (t ^ 2 - 15 * u ^ 2 - 6 * u * z) * hlin + 12 * u ^ 2 * hnxz
    have hfac : (t - 3 * u) * (t + 3 * u) = 0 := sq_eq_zero_iff.mp hsq0
    rcases mul_eq_zero.mp hfac with hm | hp
    · apply hne13
      have h2eq : 2 * (e1 - e3) = 0 := by dsimp only [t, u] at hm; linear_combination hm - 2 * hsum
      exact (mul_eq_zero.mp h2eq).resolve_left h2
    · apply hne23
      have h2eq : -2 * (e2 - e3) = 0 := by dsimp only [t, u] at hp; linear_combination hp + 2 * hsum
      exact (mul_eq_zero.mp h2eq).resolve_left (neg_ne_zero.mpr h2)
  have h0x := velu_ell3_x0_ne_root a b x0 hsmooth r hr_fac hpsi3 0
  have h1x := velu_ell3_x0_ne_root a b x0 hsmooth r hr_fac hpsi3 1
  have h2x := velu_ell3_x0_ne_root a b x0 hsmooth r hr_fac hpsi3 2
  have h02 : r 0 - r 2 ≠ 0 := hdistinct 0 2 (by decide)
  have h10 : r 1 - r 0 ≠ 0 := hdistinct 1 0 (by decide)
  have h21 : r 2 - r 1 ≠ 0 := hdistinct 2 1 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hpair_core (r 0) (r 1) (r 2) hv.1
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h01 h02 h12 h0x h1x hij).elim
  · exact (hpair_core (r 0) (r 2) (r 1) (by linear_combination hv.1)
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h02 h01 h21 h0x h2x hij).elim
  · exact (hpair_core (r 1) (r 0) (r 2) (by linear_combination hv.1)
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h10 h12 h02 h1x h0x hij).elim
  · rfl
  · exact (hpair_core (r 1) (r 2) (r 0) (by linear_combination hv.1)
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h12 h10 h20 h1x h2x hij).elim
  · exact (hpair_core (r 2) (r 0) (r 1) (by linear_combination hv.1)
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h20 h21 h01 h2x h0x hij).elim
  · exact (hpair_core (r 2) (r 1) (r 0) (by linear_combination hv.1)
      (by linear_combination -hv.2.1) (by linear_combination -hv.2.2) h21 h20 h10 h2x h1x hij).elim
  · rfl

/-- **COMPLETELY UNCONDITIONAL `ℓ = 3` Galois 2-torsion QR theorem (ZERO `hr'_fac`!)**:
for ANY smooth `E : y² = x³ + a x + b` over ANY field `K` (`char ≠ 2, 3`), and ANY
3-torsion `x`-coordinate `x₀ ∈ K` with `ψ₃(x₀) = 0`, `Δ(E') / Δ(E)` and `3⁻⁸ Δ(E') / Δ(E)`
are unconditionally squares in `K`! -/
theorem odd_velu_disc_ratio_isSquare_ell3_uncond {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] [IsGalois K L]
    (h2 : (2 : L) ≠ 0)
    (a b x0 : K) (hsmooth : shortDelta a b ≠ 0)
    (hpsi3 : divPoly3 a b x0 = 0)
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    let v := 2 * (3 * x0 ^ 2 + a)
    let u := 4 * (x0 ^ 3 + a * x0 + b)
    let a' := a - 5 * v
    let b' := b - 7 * (u + x0 * v)
    (∃ c : K, shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    IsSquare ((3 : K)⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  dsimp only
  set v : K := 2 * (3 * x0 ^ 2 + a)
  set u : K := 4 * (x0 ^ 3 + a * x0 + b)
  set a' : K := a - 5 * v
  set b' : K := b - 7 * (u + x0 * v)
  have hmap_poly : ∀ (s t : K),
      (cubicPoly s t).map (algebraMap K L) = cubicPoly (algebraMap K L s) (algebraMap K L t) := by
    intro s t; unfold cubicPoly; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hsmoothL : shortDelta (algebraMap K L a) (algebraMap K L b) ≠ 0 := by
    have hm : algebraMap K L (shortDelta a b) = shortDelta (algebraMap K L a) (algebraMap K L b) := by
      unfold shortDelta; simp [map_mul, map_add, map_neg, map_pow, map_ofNat]
    rw [← hm]; intro h0; exact hsmooth ((algebraMap K L).injective (by rwa [map_zero]))
  have hpsi3L : divPoly3 (algebraMap K L a) (algebraMap K L b) (algebraMap K L x0) = 0 := by
    have hm : algebraMap K L (divPoly3 a b x0) =
        divPoly3 (algebraMap K L a) (algebraMap K L b) (algebraMap K L x0) := by
      unfold divPoly3; simp [map_mul, map_add, map_sub, map_pow, map_ofNat]
    rw [← hm, hpsi3, map_zero]
  have hr_facL : cubicPoly (algebraMap K L a) (algebraMap K L b) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) := by
    rwa [← hmap_poly]
  have hcurve : ∀ i : Fin 3,
      veluYMap (algebraMap K L a) (algebraMap K L b) {algebraMap K L x0} (r i) 0 ^ 2 =
        ((cubicPoly a' b').map (algebraMap K L)).eval
          (veluXMap (algebraMap K L a) (algebraMap K L b) {algebraMap K L x0} (r i)) := by
    intro i
    have hri_ne := velu_ell3_x0_ne_root _ _ _ hsmoothL r hr_facL hpsi3L i
    have hP : (0 : L) ^ 2 = r i ^ 3 + algebraMap K L a * r i + algebraMap K L b := by
      have hev : (cubicPoly (algebraMap K L a) (algebraMap K L b)).eval (r i) = 0 := by
        rw [hr_facL]; fin_cases i <;> simp
      unfold cubicPoly at hev
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
      simpa using hev.symm
    have hceq := velu_ell3_curve_eq _ _ (r i) 0 _ hP hpsi3L hri_ne
    have ha'_map : algebraMap K L a' =
        algebraMap K L a - 5 * (2 * (3 * algebraMap K L x0 ^ 2 + algebraMap K L a)) := by
      simp [a', v, map_sub, map_mul, map_add, map_pow, map_ofNat]
    have hb'_map : algebraMap K L b' =
        algebraMap K L b - 7 * (4 * (algebraMap K L x0 ^ 3 + algebraMap K L a * algebraMap K L x0 +
          algebraMap K L b) + algebraMap K L x0 * (2 * (3 * algebraMap K L x0 ^ 2 + algebraMap K L a))) := by
      simp [b', u, v, map_sub, map_mul, map_add, map_pow, map_ofNat]
    rw [hmap_poly]
    unfold cubicPoly
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, ha'_map, hb'_map]
    exact hceq
  have hinj := velu_ell3_xMap_injective h2 _ _ _ hsmoothL r hr_facL hpsi3L
  have hS_stable : ∀ σ : L ≃ₐ[K] L, ({algebraMap K L x0} : Finset L).image σ = {algebraMap K L x0} := by
    intro σ; simp [AlgEquiv.commutes]
  have hres := odd_velu_disc_ratio_isSquare_of_isogeny a b a' b' hsmooth
    {algebraMap K L x0} hS_stable r hr_fac hcurve hinj
  exact ⟨hres.1, hres.2.1, hres.2.2 3⟩

end DbSp2sClean.VeluDiscriminant
