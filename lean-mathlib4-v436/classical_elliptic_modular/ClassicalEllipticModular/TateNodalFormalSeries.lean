import ClassicalEllipticModular.TateNodalQuotient
import ClassicalEllipticModular.ModularCurveY1General

/-!
# Formal Power-Series Nodal Degeneration and Vélu Discriminant-Ratio Specialization

This module formalizes two layers of the Priority 13 bridge between the Tate nodal
quotient (`TateNodalQuotient`) and the arithmetic `Y₁(ℓ)` moduli rings
(`ClassicalEllipticModular.ModularCurveY1General`).

## 1. Formal `S`-series nodal degeneration over any commutative ring `k`

* `geomSeries k = ∑_{n ≥ 0} S^n` is an explicit inverse of `1 - S` in `k[[S]]`;
  `isUnit_one_sub_X` records that `1 - S` is a unit.
* `nodalX_series k = S / (1-S)^2` and `nodalY_series k = -S / (1-S)^3` satisfy the
  coefficient formulas `coeff n nodalX_series = (n : k)` and
  `coeff n nodalY_series = -((n*(n+1)/2 : ℕ) : k)` and the exact formal Weierstrass
  nodal identity `y^2 + x*y = x^3` in `k[[S]]`.
* `constantCoeff` gives the `S = 0` degeneration, and for any field `K`, `s₀ ≠ 1`,
  the finite-`S` specialization agrees with `TateNodalQuotient.nodal_param_on_curve`.
* The rank-3 net factors `W - W⁻¹` are expanded exactly in the Laurent variable
  `W = T`, with `S = T^2`, both in `LaurentPolynomial k` and `LaurentSeries k`;
  `nodalRank3NetS` and `sigma3Net_zero_eq_nodal_S` connect this expansion directly
  to `TateNodalQuotient.sigma3Net_zero_eq_nodal`.
* An explicit `S`-degeneration of the Tate curve in `PowerSeries ℤ` is given by
  `tateCurveA4 = 0`, `tateCurveA6 = -S`, with formal discriminant
  `tateCurveDisc = S * (1 - 432 S) = S * u(S)` (`u(0) = 1`).

## 2. Discriminant-ratio specialization to `ZMod p`

* `shortDelta`, `veluA`, `veluB` formalize the universal short-Weierstrass
  discriminant and the universal odd-degree Vélu coefficients from kernel
  `x`-coordinate sums.
* `specialize_disc_ratio_complex_to_base` specializes an arbitrary complex-point
  identity `ℓ^8 · c₄² · Δ(E) = Δ(E')` to an exact identity in any flat, finite-type
  reduced `R_ℓ`-algebra `S`, and identifies `c₄²` with `discRatioReg`.
* `specialize_disc_ratio_to_Fp` and `specialize_disc_ratio_c4_ne_zero` transfer this
  to every ring homomorphism `S →+* ZMod p` compatible with `reductionModP`.
* In `Ell5`, the Tate normal form `E_t : y² + (1-t)xy - t y = x³ - t x²` over
  `Y1_5_Ring` gives explicit regular functions `A5, B5, A5', B5', discE5, discE5'`
  and the explicit square-root `c4_5 = 5^{-4} ((t² - 11t - 1)/t)²`, with the
  unconditional identity `(5 : Y1_5_Ring)^8 * c4_5^2 * discE5 = discE5'` and its
  specialization to every `ψ : Y1_5_Ring →+* ZMod p`.
-/

open scoped TensorProduct
open PowerSeries
open ClassicalEllipticModular.ModularCurveY1General
open ClassicalEllipticModular.Rank3EllipticNet

noncomputable section

namespace ClassicalEllipticModular.TateNodalFormalSeries

/-! ## 1. Formal power-series nodal degeneration in `k[[S]]` -/

/-- The geometric series `1 + S + S² + ⋯` in `k[[S]]`. -/
def geomSeries (k : Type*) [CommRing k] : PowerSeries k :=
  PowerSeries.mk (fun _ => (1 : k))

lemma geomSeries_mul_one_sub (k : Type*) [CommRing k] :
    geomSeries k * (1 - PowerSeries.X) = 1 :=
  PowerSeries.mk_one_mul_one_sub_eq_one k

lemma one_sub_mul_geomSeries (k : Type*) [CommRing k] :
    (1 - PowerSeries.X) * geomSeries k = 1 := by
  rw [mul_comm, geomSeries_mul_one_sub k]

/-- `1 - S` is a unit in `k[[S]]`. -/
theorem isUnit_one_sub_X (k : Type*) [CommRing k] :
    IsUnit (1 - PowerSeries.X : PowerSeries k) :=
  ⟨⟨1 - PowerSeries.X, geomSeries k, one_sub_mul_geomSeries k, geomSeries_mul_one_sub k⟩, rfl⟩

/-- The explicit inverse of `1 - S` in `k[[S]]`, i.e. `∑_{n ≥ 0} S^n`. -/
def invOneSubX (k : Type*) [CommRing k] : PowerSeries k := geomSeries k

lemma coeff_invOneSubX (k : Type*) [CommRing k] (n : ℕ) :
    PowerSeries.coeff n (invOneSubX k) = 1 := by
  simp [invOneSubX, geomSeries]

/-- First formal nodal coordinate `S / (1 - S)^2`. -/
def nodalX_series (k : Type*) [CommRing k] : PowerSeries k :=
  PowerSeries.X * (invOneSubX k) ^ 2

/-- Second formal nodal coordinate `-S / (1 - S)^3 = S / (S - 1)^3`. -/
def nodalY_series (k : Type*) [CommRing k] : PowerSeries k :=
  -(PowerSeries.X * (invOneSubX k) ^ 3)

lemma geomSeries_pow_two_eq_mk (k : Type*) [CommRing k] :
    (geomSeries k) ^ 2 = PowerSeries.mk (fun n => (Nat.choose (1 + n) 1 : k)) := by
  have h : (PowerSeries.mk (1 : ℕ → k) : PowerSeries k) ^ (1 + 1) =
      PowerSeries.mk (fun n => (Nat.choose (1 + n) 1 : k)) := by
    simpa using PowerSeries.mk_one_pow_eq_mk_choose_add k 1
  change (PowerSeries.mk (1 : ℕ → k) : PowerSeries k) ^ 2 = _
  simpa using h

lemma geomSeries_pow_three_eq_mk (k : Type*) [CommRing k] :
    (geomSeries k) ^ 3 = PowerSeries.mk (fun n => (Nat.choose (2 + n) 2 : k)) := by
  have h : (PowerSeries.mk (1 : ℕ → k) : PowerSeries k) ^ (2 + 1) =
      PowerSeries.mk (fun n => (Nat.choose (2 + n) 2 : k)) := by
    simpa using PowerSeries.mk_one_pow_eq_mk_choose_add k 2
  change (PowerSeries.mk (1 : ℕ → k) : PowerSeries k) ^ 3 = _
  simpa using h

/-- Coefficient formula `[S^n] (S/(1-S)^2) = n`. -/
theorem coeff_nodalX_series (k : Type*) [CommRing k] (n : ℕ) :
    PowerSeries.coeff n (nodalX_series k) = (n : k) := by
  cases n with
  | zero =>
      rw [nodalX_series, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]
      norm_num
  | succ n =>
      rw [nodalX_series, PowerSeries.coeff_succ_X_mul]
      change PowerSeries.coeff n (geomSeries k ^ 2) = ((n + 1 : ℕ) : k)
      rw [geomSeries_pow_two_eq_mk, PowerSeries.coeff_mk, Nat.choose_one_right]
      push_cast
      ring

/-- Coefficient formula `[S^n] (-S/(1-S)^3) = - n(n+1)/2`. -/
theorem coeff_nodalY_series (k : Type*) [CommRing k] (n : ℕ) :
    PowerSeries.coeff n (nodalY_series k) = -((n * (n + 1) / 2 : ℕ) : k) := by
  cases n with
  | zero =>
      rw [nodalY_series, map_neg, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul, neg_zero]
      norm_num
  | succ n =>
      rw [nodalY_series, map_neg, PowerSeries.coeff_succ_X_mul]
      change -PowerSeries.coeff n (geomSeries k ^ 3) =
        -(((n + 1) * (n + 1 + 1) / 2 : ℕ) : k)
      rw [geomSeries_pow_three_eq_mk, PowerSeries.coeff_mk]
      congr 1
      have hnat : Nat.choose (2 + n) 2 = (n + 1) * (n + 1 + 1) / 2 := by
        rw [show 2 + n = n + 2 by omega, Nat.choose_two_right]
        have hsub : n + 2 - 1 = n + 1 := by omega
        rw [hsub]
        ring
      exact congrArg (fun m : ℕ => (m : k)) hnat

/-- **Exact formal Weierstrass nodal identity** in `k[[S]]`:
`y² + x y = x³` with `x = S/(1-S)²`, `y = -S/(1-S)³`. -/
theorem nodal_series_weierstrass_identity (k : Type*) [CommRing k] :
    nodalY_series k ^ 2 + nodalX_series k * nodalY_series k = nodalX_series k ^ 3 := by
  unfold nodalX_series nodalY_series
  set g : PowerSeries k := invOneSubX k
  have hg : (1 - PowerSeries.X) * g = 1 := one_sub_mul_geomSeries k
  have hXg : PowerSeries.X * g = g - 1 := by
    calc PowerSeries.X * g = g - (1 - PowerSeries.X) * g := by ring
      _ = g - 1 := by rw [hg]
  calc (-(PowerSeries.X * g ^ 3)) ^ 2 + (PowerSeries.X * g ^ 2) * (-(PowerSeries.X * g ^ 3))
      = PowerSeries.X ^ 2 * g ^ 5 * (g - 1) := by ring
    _ = PowerSeries.X ^ 2 * g ^ 5 * (PowerSeries.X * g) := by rw [hXg]
    _ = (PowerSeries.X * g ^ 2) ^ 3 := by ring

theorem constantCoeff_nodalX_series (k : Type*) [CommRing k] :
    PowerSeries.constantCoeff (nodalX_series k) = 0 := by
  unfold nodalX_series
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

theorem constantCoeff_nodalY_series (k : Type*) [CommRing k] :
    PowerSeries.constantCoeff (nodalY_series k) = 0 := by
  unfold nodalY_series
  rw [map_neg, map_mul, PowerSeries.constantCoeff_X, zero_mul, neg_zero]

/-- Geometric series `∑_{j ≥ 0} S^{jN}` as a power series in `S`. -/
def geomPowSeries (k : Type*) [CommRing k] (N : ℕ) : PowerSeries k :=
  PowerSeries.mk (fun d => if N ∣ d then (1 : k) else 0)

/-- Explicit inverse of `1 - S^N` in `k[[S]]` for `N > 0`. -/
theorem geomPowSeries_inverse (k : Type*) [CommRing k] (N : ℕ) (hN : 0 < N) :
    (1 - PowerSeries.X ^ N) * geomPowSeries k N = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hd : d < N
  · by_cases hzero : d = 0
    · subst d
      have hnot : ¬ (N ≤ 0) := by omega
      simp [geomPowSeries, hnot]
    · have hpos : 0 < d := Nat.pos_of_ne_zero hzero
      have hnotdvd : ¬ N ∣ d := by
        intro hdiv; have := Nat.le_of_dvd hpos hdiv; omega
      have hnotle : ¬ (N ≤ d) := by omega
      simp [geomPowSeries, hnotdvd, hnotle, hzero]
  · have hle : N ≤ d := Nat.le_of_not_gt hd
    have hpos : 0 < d := lt_of_lt_of_le hN hle
    have hd0 : d ≠ 0 := Nat.ne_of_gt hpos
    have hdvd : N ∣ d ↔ N ∣ d - N := by
      constructor
      · intro hdiv; exact Nat.dvd_sub hdiv (dvd_refl N)
      · intro hdiv
        have h := dvd_add hdiv (dvd_refl N)
        rwa [Nat.sub_add_cancel hle] at h
    by_cases hdiv : N ∣ d
    · have hdiv' : N ∣ d - N := hdvd.mp hdiv
      simp [geomPowSeries, hdiv, hdiv', hle, hd0]
    · have hdiv' : ¬ N ∣ d - N := fun h => hdiv (hdvd.mpr h)
      simp [geomPowSeries, hdiv, hdiv', hle, hd0]

theorem isUnit_one_sub_X_pow (k : Type*) [CommRing k] (N : ℕ) (hN : 0 < N) :
    IsUnit (1 - PowerSeries.X ^ N : PowerSeries k) :=
  IsUnit.of_mul_eq_one (geomPowSeries k N) (geomPowSeries_inverse k N hN)

/-- Finite-`S` specialization of the formal nodal coordinates. -/
def specializeNodalX {K : Type*} [Field K] (s₀ : K) : K := s₀ / (s₀ - 1) ^ 2

def specializeNodalY {K : Type*} [Field K] (s₀ : K) : K := s₀ / (s₀ - 1) ^ 3

theorem specialize_nodalX_eq {K : Type*} [Field K] (s₀ : K) (hs₀ : s₀ ≠ 1) :
    (1 - s₀) ^ 2 * specializeNodalX s₀ = s₀ := by
  unfold specializeNodalX
  have h : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀
  field_simp [h]
  ring

theorem specialize_nodalY_eq {K : Type*} [Field K] (s₀ : K) (hs₀ : s₀ ≠ 1) :
    (1 - s₀) ^ 3 * specializeNodalY s₀ = -s₀ := by
  unfold specializeNodalY
  have h : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀
  field_simp [h]
  ring

/-- The rational specialization of `nodalX_series`, `nodalY_series` at `s₀ ≠ 1`
agrees with `TateNodalQuotient.nodal_param_on_curve` (`x = s₀/(s₀-1)²`,
`y = s₀/(s₀-1)³`). -/
theorem specialize_nodal_param {K : Type*} [Field K] (s₀ : K) (hs₀ : s₀ ≠ 1) :
    let x := specializeNodalX s₀
    let y := specializeNodalY s₀
    (1 - s₀) ^ 2 * x = s₀ ∧ (1 - s₀) ^ 3 * y = -s₀ ∧ y ^ 2 + x * y = x ^ 3 := by
  refine ⟨specialize_nodalX_eq s₀ hs₀, specialize_nodalY_eq s₀ hs₀, ?_⟩
  unfold specializeNodalX specializeNodalY
  exact TateNodalQuotient.nodal_param_on_curve s₀ hs₀

/-! ### Laurent expansion of the rank-3 net factors `W - W⁻¹` -/

/-- Exact Laurent-polynomial expansion `T^m - T^{-m} = -T^{-m}(1 - T^{2m})`. -/
theorem laurentPolynomial_T_sub_inv_expansion (k : Type*) [CommRing k] (m : ℤ) :
    (LaurentPolynomial.T m - LaurentPolynomial.T (-m) : LaurentPolynomial k) =
      - LaurentPolynomial.T (-m) *
        ((1 : LaurentPolynomial k) - LaurentPolynomial.T (2 * m)) := by
  open scoped LaurentPolynomial in
  have hmul : (LaurentPolynomial.T (-m) : LaurentPolynomial k) *
      LaurentPolynomial.T (2 * m) = LaurentPolynomial.T m := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    ring
  calc LaurentPolynomial.T m - LaurentPolynomial.T (-m)
      = (LaurentPolynomial.T (-m) * LaurentPolynomial.T (2 * m)) -
          LaurentPolynomial.T (-m) := by rw [hmul]
    _ = - LaurentPolynomial.T (-m) *
          ((1 : LaurentPolynomial k) - LaurentPolynomial.T (2 * m)) := by ring

/-- Exact Laurent-series expansion `T^m - T^{-m} = -T^{-m}(1 - T^{2m})`
in `LaurentSeries k = k⸨T⸩`. -/
theorem laurentSeries_single_sub_inv_expansion (k : Type*) [CommRing k] (m : ℤ) :
    ((HahnSeries.single m (1 : k) : LaurentSeries k) - HahnSeries.single (-m) (1 : k)) =
      - HahnSeries.single (-m) (1 : k) *
        ((1 : LaurentSeries k) - HahnSeries.single (2 * m) (1 : k)) := by
  have hmul : (HahnSeries.single (-m) (1 : k) : LaurentSeries k) *
      HahnSeries.single (2 * m) (1 : k) = HahnSeries.single m (1 : k) := by
    rw [HahnSeries.single_mul_single]
    have harg : -m + 2 * m = m := by ring
    rw [harg, mul_one]
  calc ((HahnSeries.single m (1 : k) : LaurentSeries k) - HahnSeries.single (-m) (1 : k))
      = (HahnSeries.single (-m) (1 : k) * HahnSeries.single (2 * m) (1 : k)) -
          HahnSeries.single (-m) (1 : k) := by rw [hmul]
    _ = - HahnSeries.single (-m) (1 : k) *
          ((1 : LaurentSeries k) - HahnSeries.single (2 * m) (1 : k)) := by ring

/-- In `LaurentSeries k`, `∑_{j ≥ 0} T^{2j} = 1/(1 - T²)`: the formal `S`-series
inverse of `1 - S` with `S = T²`. -/
theorem laurentSeries_one_sub_T_sq_inverse (k : Type*) [CommRing k] :
    ((1 : LaurentSeries k) - HahnSeries.single (2 : ℤ) (1 : k)) *
      (HahnSeries.ofPowerSeries ℤ k (geomPowSeries k 2)) = 1 := by
  have h := geomPowSeries_inverse k 2 (by norm_num)
  have hmap := congrArg (HahnSeries.ofPowerSeries ℤ k) h
  have hX : (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.X : PowerSeries k) =
      HahnSeries.single (1 : ℤ) (1 : k) := HahnSeries.ofPowerSeries_X
  have hX2 : (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.X ^ 2 : PowerSeries k) =
      HahnSeries.single (2 : ℤ) (1 : k) := by
    rw [map_pow, hX, sq, HahnSeries.single_mul_single]
    norm_num
  have hsub : (HahnSeries.ofPowerSeries ℤ k) ((1 : PowerSeries k) - PowerSeries.X ^ 2) =
      (1 : LaurentSeries k) - HahnSeries.single (2 : ℤ) (1 : k) := by
    rw [map_sub]
    change (HahnSeries.ofPowerSeries ℤ k) (1 : PowerSeries k) -
      (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.X ^ 2 : PowerSeries k) = _
    rw [map_one, hX2]
  have hsub2 := congrArg (HahnSeries.ofPowerSeries ℤ k) h
  rw [map_mul, hsub] at hsub2
  have hone : (HahnSeries.ofPowerSeries ℤ k) (1 : PowerSeries k) = (1 : LaurentSeries k) :=
    map_one (HahnSeries.ofPowerSeries ℤ k)
  rw [hone] at hsub2
  exact hsub2

/-- Analytic factor identity over `ℂ`: for `W ≠ 0`, `W - W⁻¹ = -W⁻¹(1 - W²)`. -/
theorem nodal_W_sub_inv_eq_S (W : ℂ) (hW : W ≠ 0) :
    W - W⁻¹ = - W⁻¹ * (1 - W ^ 2) := by
  field_simp [hW]
  ring

theorem exp_pi_I_sq (z : ℂ) :
    (Complex.exp ((Real.pi : ℂ) * Complex.I * z)) ^ 2 =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

/-- The `S`-expanded nodal rank-3 net, with `S = W²` and `W = W_P^u W_Q^w W_Z^t`. -/
def nodalRank3NetS (WP WQ WZ : ℂ) (v : Vec3) : ℂ :=
  let u := v 0; let w := v 1; let t := v 2
  let W := WP ^ u * WQ ^ w * WZ ^ t
  (-W⁻¹ * (1 - W ^ 2)) /
    (((-WP⁻¹ * (1 - WP ^ 2)) ^ (u ^ 2 - u * w - u * t)) *
     ((-WQ⁻¹ * (1 - WQ ^ 2)) ^ (w ^ 2 - u * w - w * t)) *
     ((-WZ⁻¹ * (1 - WZ ^ 2)) ^ (t ^ 2 - u * t - w * t)) *
     ((-(WP * WQ)⁻¹ * (1 - (WP * WQ) ^ 2)) ^ (u * w)) *
     ((-(WP * WZ)⁻¹ * (1 - (WP * WZ) ^ 2)) ^ (u * t)) *
     ((-(WQ * WZ)⁻¹ * (1 - (WQ * WZ) ^ 2)) ^ (w * t)))

/-- Factorwise `S`-expansion of `TateNodalQuotient.nodalRank3Net`. -/
theorem nodalRank3Net_eq_S (WP WQ WZ : ℂ) (hWP : WP ≠ 0) (hWQ : WQ ≠ 0) (hWZ : WZ ≠ 0)
    (v : Vec3) :
    TateNodalQuotient.nodalRank3Net WP WQ WZ v = nodalRank3NetS WP WQ WZ v := by
  unfold TateNodalQuotient.nodalRank3Net nodalRank3NetS
  dsimp only
  have hW : WP ^ v 0 * WQ ^ v 1 * WZ ^ v 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hWP) (zpow_ne_zero _ hWQ)) (zpow_ne_zero _ hWZ)
  rw [nodal_W_sub_inv_eq_S WP hWP, nodal_W_sub_inv_eq_S WQ hWQ, nodal_W_sub_inv_eq_S WZ hWZ,
      nodal_W_sub_inv_eq_S (WP * WQ) (mul_ne_zero hWP hWQ),
      nodal_W_sub_inv_eq_S (WP * WZ) (mul_ne_zero hWP hWZ),
      nodal_W_sub_inv_eq_S (WQ * WZ) (mul_ne_zero hWQ hWZ),
      nodal_W_sub_inv_eq_S (WP ^ v 0 * WQ ^ v 1 * WZ ^ v 2) hW]

/-- Direct connection to `TateNodalQuotient.sigma3Net_zero_eq_nodal`: the analytic
rank-3 net at `q = 0` is expressed through the `S = W²` factors of `nodalRank3NetS`. -/
theorem sigma3Net_zero_eq_nodal_S (zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Net 0 zP zQ zZ v =
      (2 * Complex.I * (Real.pi : ℂ)) ^
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 - v 0 * v 2 - v 1 * v 2 - 1) *
      nodalRank3NetS
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zP))
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zQ))
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zZ)) v := by
  set WP := Complex.exp ((Real.pi : ℂ) * Complex.I * zP)
  set WQ := Complex.exp ((Real.pi : ℂ) * Complex.I * zQ)
  set WZ := Complex.exp ((Real.pi : ℂ) * Complex.I * zZ)
  have hnet : TateNodalQuotient.nodalRank3Net WP WQ WZ v = nodalRank3NetS WP WQ WZ v :=
    nodalRank3Net_eq_S WP WQ WZ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _) v
  calc sigma3Net 0 zP zQ zZ v
      = (2 * Complex.I * (Real.pi : ℂ)) ^
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 - v 0 * v 2 - v 1 * v 2 - 1) *
        TateNodalQuotient.nodalRank3Net WP WQ WZ v := by
          simpa [WP, WQ, WZ] using TateNodalQuotient.sigma3Net_zero_eq_nodal zP zQ zZ v
    _ = (2 * Complex.I * (Real.pi : ℂ)) ^
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 - v 0 * v 2 - v 1 * v 2 - 1) *
        nodalRank3NetS WP WQ WZ v := by rw [hnet]

/-! ### Explicit `S`-degeneration of the Tate curve in `PowerSeries ℤ` -/

/-- Formal `a₄(S) = 0` term of the nodal `S`-degeneration. -/
def tateCurveA4 : PowerSeries ℤ := 0

/-- Formal `a₆(S) = -S` term of the nodal `S`-degeneration. -/
def tateCurveA6 : PowerSeries ℤ := -PowerSeries.X

/-- Formal discriminant of `y² + x y = x³ - S`: `Δ(S) = S (1 - 432 S)`. -/
def tateCurveDisc : PowerSeries ℤ := PowerSeries.X * (1 - 432 * PowerSeries.X)

lemma constantCoeff_tateCurveA4 : PowerSeries.constantCoeff tateCurveA4 = 0 := by
  simp [tateCurveA4]

lemma constantCoeff_tateCurveA6 : PowerSeries.constantCoeff tateCurveA6 = 0 := by
  simp [tateCurveA6]

lemma constantCoeff_tateCurveDisc : PowerSeries.constantCoeff tateCurveDisc = 0 := by
  simp [tateCurveDisc]

lemma isUnit_tateCurveDiscUnit : IsUnit (1 - 432 * PowerSeries.X : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- `Δ(S) = S · u(S)` with `u(0) = 1`, so the discriminant vanishes to order exactly `1`. -/
theorem tateCurveDisc_eq_X_mul_unit :
    ∃ u : (PowerSeries ℤ)ˣ, tateCurveDisc = PowerSeries.X * (u : PowerSeries ℤ) := by
  refine ⟨(isUnit_tateCurveDiscUnit).unit, ?_⟩
  rw [tateCurveDisc]
  have hu : ((isUnit_tateCurveDiscUnit).unit : PowerSeries ℤ) = 1 - 432 * PowerSeries.X :=
    IsUnit.unit_spec isUnit_tateCurveDiscUnit
  rw [hu]

theorem tateCurveDisc_ne_zero : tateCurveDisc ≠ 0 := by
  obtain ⟨u, hu⟩ := tateCurveDisc_eq_X_mul_unit
  rw [hu]
  refine mul_ne_zero ?_ u.ne_zero
  intro hX
  have := congrArg (PowerSeries.coeff 1) hX
  simp at this

theorem tateCurve_constantCoeff_degeneration :
    PowerSeries.constantCoeff tateCurveA4 = 0 ∧
    PowerSeries.constantCoeff tateCurveA6 = 0 ∧
    PowerSeries.constantCoeff tateCurveDisc = 0 :=
  ⟨constantCoeff_tateCurveA4, constantCoeff_tateCurveA6, constantCoeff_tateCurveDisc⟩

/-! ## 2. Universal short-Weierstrass discriminant and Vélu coefficients -/

/-- Universal short-Weierstrass discriminant `Δ(A, B) = -16 (4 A³ + 27 B²)`,
matching `ModularCurveY1General.discPoly` and `DbSp2s.VeluDiscriminant.shortDelta`. -/
def shortDelta {R : Type*} [CommRing R] (A B : R) : R :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Universal odd-degree Vélu `A`-coefficient `A' = A - 5 vSum`. -/
def veluA {R : Type*} [CommRing R] (A vSum : R) : R := A - 5 * vSum

/-- Universal odd-degree Vélu `B`-coefficient `B' = B - 7 wSum`. -/
def veluB {R : Type*} [CommRing R] (B wSum : R) : R := B - 7 * wSum

/-- Contribution of one kernel `x`-coordinate `{Q, -Q}` to the Vélu `v`-sum. -/
def veluVOfX {R : Type*} [CommRing R] (A x : R) : R := 2 * (3 * x ^ 2 + A)

/-- Contribution of one kernel `x`-coordinate `{Q, -Q}` to the Vélu `w`-sum. -/
def veluWOfX {R : Type*} [CommRing R] (A B x : R) : R :=
  4 * (x ^ 3 + A * x + B) + 2 * x * (3 * x ^ 2 + A)

/-- Vélu `v`-sum over a finite kernel `x`-coordinate set. -/
def veluVSum {R : Type*} [CommRing R] (A : R) (s : Finset R) : R :=
  ∑ x ∈ s, veluVOfX A x

/-- Vélu `w`-sum over a finite kernel `x`-coordinate set. -/
def veluWSum {R : Type*} [CommRing R] (A B : R) (s : Finset R) : R :=
  ∑ x ∈ s, veluWOfX A B x

lemma discPoly_aeval_eq_shortDelta (ℓ : ℕ) (A B : baseRingZ16L ℓ) :
    MvPolynomial.aeval (fun i : Fin 4 => ![A, B, 0, 0] i) (discPoly ℓ) = shortDelta A B := by
  simp [discPoly, shortDelta]

/-! ### General complex-to-base and `ZMod p` discriminant-ratio specialization -/

lemma ring_inverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  calc Ring.inverse a = Ring.inverse a * (a * b) := by rw [h, mul_one]
    _ = (Ring.inverse a * a) * b := by ring
    _ = 1 * b := by rw [Ring.inverse_mul_cancel a ha]
    _ = b := one_mul b

lemma baseRingZ16L_to_complex_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) :
    algebraMap (baseRingZ16L ℓ) ℂ (algebraMap ℤ (baseRingZ16L ℓ) n) = (n : ℂ) := by
  change baseRingZ16LToComplex ℓ NeZero.out (algebraMap ℤ (baseRingZ16L ℓ) n) = (n : ℂ)
  exact IsLocalization.Away.lift_eq (x := ((6 * ℓ : ℕ) : ℤ))
    (g := Int.castRingHom ℂ) (isUnit_six_mul_intCast_complex ℓ NeZero.out) n

lemma baseRingZ16L_to_complex_natCast (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    algebraMap (baseRingZ16L ℓ) ℂ (n : baseRingZ16L ℓ) = (n : ℂ) := by
  rw [show (n : baseRingZ16L ℓ) = algebraMap ℤ (baseRingZ16L ℓ) (n : ℤ) by norm_num]
  rw [baseRingZ16L_to_complex_intCast]
  norm_num

lemma algHom_tmul_algebraMap_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R ℂ] (φ : (ℂ ⊗[R] S) →ₐ[ℂ] ℂ) (r : R) :
    φ ((1 : ℂ) ⊗ₜ[R] algebraMap R S r) = algebraMap R ℂ r := by
  have h : (1 : ℂ) ⊗ₜ[R] algebraMap R S r
      = algebraMap ℂ (ℂ ⊗[R] S) (algebraMap R ℂ r) := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  rw [h]
  simpa using AlgHom.commutes φ (algebraMap R ℂ r)

lemma tmul_natCast_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R ℂ] (φ : (ℂ ⊗[R] S) →ₐ[ℂ] ℂ)
    (hcomplex : ∀ n : ℕ, algebraMap R ℂ (n : R) = (n : ℂ)) (n : ℕ) :
    φ ((1 : ℂ) ⊗ₜ[R] (n : S)) = (n : ℂ) := by
  have hn : (n : S) = algebraMap R S (n : R) := (map_natCast (algebraMap R S) n).symm
  rw [hn, algHom_tmul_algebraMap_eq, hcomplex n]

theorem specialize_eq_complex_to_base
    (ℓ : ℕ) [NeZero ℓ]
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (F : S)
    (hF : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) = 0) : F = 0 := by
  let K := ℂ ⊗[baseRingZ16L ℓ] S
  have hzero : ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) = 0 :=
    complex_nullstellensatz_eq_zero K ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] F) hF
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := baseRingZ16L ℓ) (A := ℂ) (B := S)) :=
    flat_baseChange_complex_injective ℓ S
  apply hinj
  rw [map_zero]
  simpa [Algebra.TensorProduct.includeRight_apply] using hzero

/-- The base-ring factor `ℓ^{-8}` (written with `Ring.inverse` since `R_ℓ` has no `Inv`). -/
def ellInv8 (ℓ : ℕ) : baseRingZ16L ℓ :=
  Ring.inverse (ℓ : baseRingZ16L ℓ) ^ 8

/-- Explicit regular discriminant-ratio function `ℓ^{-8} Δ(E') / Δ(E)` in `S`. -/
def discRatioReg
    (ℓ : ℕ) (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    (discE_reg discE'_reg : S) (hdiscE : IsUnit discE_reg) : S :=
  algebraMap (baseRingZ16L ℓ) S (ellInv8 ℓ) * (discE'_reg * ↑(hdiscE.unit⁻¹))

/-- Complex Nullstellensatz transfer: if the relation `ℓ^8 c₄² Δ(E) = Δ(E')` holds at
every complex point of `Spec S`, then it holds identically in `S`. -/
theorem specialize_disc_ratio_main
    (ℓ : ℕ) [NeZero ℓ]
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (c4_reg discE_reg discE'_reg : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE'_reg)) :
    (ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg = discE'_reg := by
  let R := baseRingZ16L ℓ
  let K := ℂ ⊗[R] S
  have hR : ∀ n : ℕ, algebraMap R ℂ (n : R) = (n : ℂ) := baseRingZ16L_to_complex_natCast ℓ
  have hzeroF : ∀ φ : K →ₐ[ℂ] ℂ,
      φ ((1 : ℂ) ⊗ₜ[R] ((ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg - discE'_reg)) = 0 := by
    intro φ
    let inc : S →ₐ[R] K := Algebra.TensorProduct.includeRight (R := R) (A := ℂ) (B := S)
    let ψ : S →+* ℂ := (φ : K →+* ℂ).comp (inc : S →+* K)
    have hψ : ∀ a : S, ψ a = φ ((1 : ℂ) ⊗ₜ[R] a) := by intro a; rfl
    have hψℓ : ψ (ℓ : S) = (ℓ : ℂ) := by
      change φ ((1 : ℂ) ⊗ₜ[R] (ℓ : S)) = (ℓ : ℂ)
      exact tmul_natCast_eq (R := R) (S := S) φ hR ℓ
    have hmain : ψ ((ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg - discE'_reg) =
        (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[R] c4_reg)) ^ 2 *
          φ ((1 : ℂ) ⊗ₜ[R] discE_reg) - φ ((1 : ℂ) ⊗ₜ[R] discE'_reg) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, hψℓ]
      rw [hψ c4_reg, hψ discE_reg, hψ discE'_reg]
    rw [← hψ, hmain, hC φ, sub_self]
  exact sub_eq_zero.mp (specialize_eq_complex_to_base ℓ S _ hzeroF)

/-- **Discriminant-ratio specialization (exact identity and `c₄² = discRatioReg`)**. -/
theorem specialize_disc_ratio_complex_to_base
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (c4_reg discE_reg discE'_reg : S) (hdiscE : IsUnit discE_reg)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE'_reg)) :
    (ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg = discE'_reg ∧
    c4_reg ^ 2 = discRatioReg ℓ S discE_reg discE'_reg hdiscE := by
  let R := baseRingZ16L ℓ
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hℓR : IsUnit (ℓ : R) := isUnit_ell_baseRingZ16L ℓ hℓ0
  have hMain : (ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg = discE'_reg :=
    specialize_disc_ratio_main ℓ S c4_reg discE_reg discE'_reg hC
  refine ⟨hMain, ?_⟩
  have hℓSm : (ℓ : S) = algebraMap R S (ℓ : R) := (map_natCast (algebraMap R S) ℓ).symm
  have hℓS : IsUnit (ℓ : S) := by
    rw [hℓSm]
    exact hℓR.map (algebraMap R S : R →* S)
  have hinv_ell : Ring.inverse (ℓ : S) = algebraMap R S (Ring.inverse (ℓ : R)) := by
    apply ring_inverse_eq_of_mul_eq_one hℓS
    have h := congrArg (algebraMap R S) (Ring.mul_inverse_cancel (ℓ : R) hℓR)
    rw [map_mul, map_one] at h
    rwa [hℓSm]
  have hcancel_ell : (Ring.inverse (ℓ : S)) ^ 8 * (ℓ : S) ^ 8 = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel (ℓ : S) hℓS, one_pow]
  have hcancel_disc : discE_reg * Ring.inverse discE_reg = 1 :=
    Ring.mul_inverse_cancel discE_reg hdiscE
  have hinv_disc : Ring.inverse discE_reg = ↑(hdiscE.unit⁻¹) := by
    apply ring_inverse_eq_of_mul_eq_one hdiscE
    simp
  calc c4_reg ^ 2
      = (Ring.inverse (ℓ : S)) ^ 8 * (ℓ : S) ^ 8 * c4_reg ^ 2 *
          (discE_reg * Ring.inverse discE_reg) := by
          rw [hcancel_ell, hcancel_disc]; ring
    _ = Ring.inverse (ℓ : S) ^ 8 * ((ℓ : S) ^ 8 * c4_reg ^ 2 * discE_reg) *
          Ring.inverse discE_reg := by ring
    _ = Ring.inverse (ℓ : S) ^ 8 * (discE'_reg * Ring.inverse discE_reg) := by rw [hMain, mul_assoc]
    _ = algebraMap R S (ellInv8 ℓ) * (discE'_reg * ↑(hdiscE.unit⁻¹)) := by
          rw [hinv_disc, hinv_ell, ← map_pow]
          unfold ellInv8
          rfl
    _ = discRatioReg ℓ S discE_reg discE'_reg hdiscE := rfl

lemma ringHom_ring_inverse_eq_inv {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := congrArg f (Ring.mul_inverse_cancel x hx)
  simpa [map_mul] using h

lemma reductionModP_natCast (ℓ p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (hℓ : ℓ.Prime) (n : ℕ) :
    reductionModP ℓ p hp5 hpℓ hℓ (n : baseRingZ16L ℓ) = (n : ZMod p) := by
  rw [show (n : baseRingZ16L ℓ) = algebraMap ℤ (baseRingZ16L ℓ) (n : ℤ) by norm_num]
  rw [reductionModP_algebraMap]
  norm_num

/-- Specialization of the discriminant-ratio identity to `ZMod p` for every prime
`p ≥ 5`, `p ≠ ℓ`, and every compatible ring homomorphism `ψ : S →+* ZMod p`. -/
theorem specialize_disc_ratio_main_to_Fp
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (c4_reg discE_reg discE'_reg : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : S →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) S) = reductionModP ℓ p hp5 hpℓ hℓ) :
    (ℓ : ZMod p) ^ 8 * (ψ c4_reg) ^ 2 * ψ discE_reg = ψ discE'_reg := by
  let R := baseRingZ16L ℓ
  have hMain := specialize_disc_ratio_main ℓ S c4_reg discE_reg discE'_reg hC
  have hℓSm : (ℓ : S) = algebraMap R S (ℓ : R) := (map_natCast (algebraMap R S) ℓ).symm
  have hℓψ : ψ (ℓ : S) = (ℓ : ZMod p) := by
    have hmap : ψ (algebraMap R S (ℓ : R)) =
        reductionModP ℓ p hp5 hpℓ hℓ (ℓ : R) := by
      have := congrArg (fun f : R →+* ZMod p => f (ℓ : R)) hψ
      exact this
    rw [hℓSm, hmap, reductionModP_natCast]
  have h := congrArg ψ hMain
  simpa [map_mul, map_pow, hℓψ] using h

/-- Full `ZMod p` specialization: the discriminant-ratio identity and the square
identity `(ψ c₄)² = ψ discRatioReg`. -/
theorem specialize_disc_ratio_to_Fp
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (c4_reg discE_reg discE'_reg : S) (hdiscE : IsUnit discE_reg)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : S →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) S) = reductionModP ℓ p hp5 hpℓ hℓ) :
    (ℓ : ZMod p) ^ 8 * (ψ c4_reg) ^ 2 * ψ discE_reg = ψ discE'_reg ∧
    (ψ c4_reg) ^ 2 = ψ (discRatioReg ℓ S discE_reg discE'_reg hdiscE) := by
  refine ⟨specialize_disc_ratio_main_to_Fp ℓ hℓ S c4_reg discE_reg discE'_reg hC
    p hp5 hpℓ ψ hψ, ?_⟩
  have hratio := (specialize_disc_ratio_complex_to_base ℓ hℓ S c4_reg discE_reg discE'_reg
    hdiscE hC).2
  have h := congrArg ψ hratio
  rwa [map_pow] at h

lemma zmod_natCast_ne_zero {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) :
    (ℓ : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hp : p.Prime := Fact.out
  have hpeq : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp h0
  exact hpℓ hpeq

/-- Unconditional non-vanishing over `ZMod p`: `IsUnit discE'_reg` forces `ψ c4_reg ≠ 0`. -/
theorem specialize_disc_ratio_c4_ne_zero
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (S : Type*) [CommRing S] [Algebra (baseRingZ16L ℓ) S]
    [Module.Flat (baseRingZ16L ℓ) S] [Algebra.FiniteType (baseRingZ16L ℓ) S]
    [IsReduced (ℂ ⊗[baseRingZ16L ℓ] S)]
    (c4_reg discE_reg discE'_reg : S)
    (hC : ∀ φ : (ℂ ⊗[baseRingZ16L ℓ] S) →ₐ[ℂ] ℂ,
      (ℓ : ℂ) ^ 8 * (φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] c4_reg)) ^ 2 *
        φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE_reg) =
      φ ((1 : ℂ) ⊗ₜ[(baseRingZ16L ℓ)] discE'_reg))
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ ℓ)
    (ψ : S →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L ℓ) S) = reductionModP ℓ p hp5 hpℓ hℓ)
    (hdiscE' : IsUnit discE'_reg) : ψ c4_reg ≠ 0 := by
  have hmain := specialize_disc_ratio_main_to_Fp ℓ hℓ S c4_reg discE_reg discE'_reg hC
    p hp5 hpℓ ψ hψ
  intro hc4
  have hzero : ψ discE'_reg = 0 := by
    rw [← hmain, hc4]
    ring
  have hunit : IsUnit (ψ discE'_reg) := hdiscE'.map ψ
  rw [hzero] at hunit
  exact not_isUnit_zero hunit

/-! ## 3. Concrete `ℓ = 5` Tate normal form over `Y₁(5)` -/

namespace Ell5

local notation "R5" => Polynomial (baseRingZ16L 5)
local notation "S5" => Submonoid.powers delta5Poly
local notation "F5" => FractionRing Y1_5_Ring

theorem isDomain_Y1_5 : IsDomain Y1_5_Ring := by
  have hflat : Module.Flat (baseRingZ16L 5) Y1_5_Ring := y1_5_flat
  have hdom : IsDomain (ℂ ⊗[baseRingZ16L 5] Y1_5_Ring) := y1_5_geom_domain ℂ
  let f : Y1_5_Ring →+* (ℂ ⊗[baseRingZ16L 5] Y1_5_Ring) :=
    (Algebra.TensorProduct.includeRight (R := baseRingZ16L 5) (A := ℂ) (B := Y1_5_Ring)).toRingHom
  have hinj : Function.Injective f := flat_baseChange_complex_injective 5 Y1_5_Ring
  exact @Function.Injective.isDomain (ℂ ⊗[baseRingZ16L 5] Y1_5_Ring) Y1_5_Ring _ hdom _
    (Y1_5_Ring →+* (ℂ ⊗[baseRingZ16L 5] Y1_5_Ring)) _ _ f hinj

attribute [instance] isDomain_Y1_5

/-- The localization coordinate `t = X` in `Y₁(5) = R₅[t, 1/(t⁵(t²-11t-1))]`. -/
def t5 : Y1_5_Ring := Localization.mk (Polynomial.X : R5) (1 : S5)

/-- The Tate-normal-form polynomial `q = t² - 11 t - 1`. -/
def q5 : Y1_5_Ring := t5 ^ 2 - 11 * t5 - 1

lemma natCast_mk (n : ℕ) : (n : Y1_5_Ring) = Localization.mk (n : R5) (1 : S5) := by
  induction n with
  | zero =>
      symm
      simpa using (Localization.mk_zero (M := R5) (S := S5) (1 : S5))
  | succ n ih =>
      rw [Nat.cast_succ, ih, ← Localization.mk_one (M := R5) (S := S5),
        Localization.add_mk (R := R5) (M := S5)]
      congr 1
      · norm_num; ring
      · simp

lemma mk_eq_mk_of_eq {a c : R5} {b d : S5} (h : (b : R5) * c = (d : R5) * a) :
    Localization.mk a b = Localization.mk c d := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simpa using h.symm⟩

lemma q5_eq_mk : q5 = Localization.mk (Polynomial.X ^ 2 - 11 * Polynomial.X - 1 : R5) (1 : S5) := by
  unfold q5 t5
  rw [pow_two, Localization.mk_mul (M := R5) (S := S5)]
  have h11 : (11 : Y1_5_Ring) = Localization.mk (11 : R5) (1 : S5) := by
    simpa using natCast_mk 11
  rw [h11, Localization.mk_mul (M := R5) (S := S5)]
  rw [← Localization.mk_one (M := R5) (S := S5)]
  rw [Localization.sub_mk (R := R5) (M := S5)]
  rw [Localization.sub_mk (R := R5) (M := S5)]
  apply mk_eq_mk_of_eq
  simp only [Submonoid.coe_one, one_mul, mul_one]
  ring

lemma t5_pow_q_eq_delta : t5 ^ 5 * q5 = Localization.mk delta5Poly (1 : S5) := by
  rw [q5_eq_mk]
  have ht5pow : t5 ^ 5 = Localization.mk (Polynomial.X ^ 5 : R5) (1 : S5) := by
    rw [t5, Localization.mk_pow (M := R5) (S := S5)]
    congr 1
    simp
  rw [ht5pow, Localization.mk_mul (M := R5) (S := S5)]
  rw [show ((1 : S5) * 1) = (1 : S5) from one_mul 1]
  congr 1

lemma delta_mk_unit : IsUnit (Localization.mk delta5Poly (1 : S5)) := by
  let s : S5 := ⟨delta5Poly, ⟨1, by simp⟩⟩
  have hmul : Localization.mk delta5Poly (1 : S5) * Localization.mk (1 : R5) s = 1 := by
    rw [Localization.mk_mul (M := R5) (S := S5)]
    have hself := Localization.mk_self (M := R5) (S := S5) s
    simpa using hself
  exact IsUnit.of_mul_eq_one (Localization.mk (1 : R5) s) hmul

lemma t5_unit : IsUnit t5 := by
  have h : IsUnit (t5 ^ 5 * q5) := by rw [t5_pow_q_eq_delta]; exact delta_mk_unit
  rw [show t5 ^ 5 * q5 = t5 * (t5 ^ 4 * q5) by ring] at h
  exact isUnit_of_mul_isUnit_left h

lemma q5_unit : IsUnit q5 := by
  have h : IsUnit (t5 ^ 5 * q5) := by rw [t5_pow_q_eq_delta]; exact delta_mk_unit
  exact (IsUnit.mul_iff.mp h).2

lemma isUnit_natCast_Y1_5_of_isUnit (n : ℕ) (h : IsUnit (n : baseRingZ16L 5)) :
    IsUnit (n : Y1_5_Ring) := by
  let f : baseRingZ16L 5 →* Y1_5_Ring := algebraMap (baseRingZ16L 5) Y1_5_Ring
  have hm := h.map f
  have hfn : f (n : baseRingZ16L 5) = (n : Y1_5_Ring) := by
    change (algebraMap (baseRingZ16L 5) Y1_5_Ring : (baseRingZ16L 5) → Y1_5_Ring)
      ((n : ℕ) : baseRingZ16L 5) = (n : Y1_5_Ring)
    rw [map_natCast]
  rwa [hfn] at hm

lemma isUnit_two_Y1_5 : IsUnit (2 : Y1_5_Ring) :=
  isUnit_natCast_Y1_5_of_isUnit 2 (isUnit_two_baseRingZ16L 5)

lemma isUnit_three_Y1_5 : IsUnit (3 : Y1_5_Ring) :=
  isUnit_natCast_Y1_5_of_isUnit 3 (isUnit_three_baseRingZ16L 5)

lemma isUnit_five_Y1_5 : IsUnit (5 : Y1_5_Ring) := by
  have h : IsUnit ((5 : ℕ) : baseRingZ16L 5) := by
    simpa using isUnit_ell_baseRingZ16L 5 (by norm_num)
  exact isUnit_natCast_Y1_5_of_isUnit 5 h

lemma isUnit_12_Y1_5 : IsUnit (12 : Y1_5_Ring) := by
  have h : (12 : Y1_5_Ring) = 2 ^ 2 * 3 := by norm_num
  rw [h]; exact (isUnit_two_Y1_5.pow 2).mul isUnit_three_Y1_5

lemma isUnit_48_Y1_5 : IsUnit (48 : Y1_5_Ring) := by
  have h : (48 : Y1_5_Ring) = 2 ^ 4 * 3 := by norm_num
  rw [h]; exact (isUnit_two_Y1_5.pow 4).mul isUnit_three_Y1_5

lemma isUnit_864_Y1_5 : IsUnit (864 : Y1_5_Ring) := by
  have h : (864 : Y1_5_Ring) = 2 ^ 5 * 3 ^ 3 := by norm_num
  rw [h]; exact (isUnit_two_Y1_5.pow 5).mul (isUnit_three_Y1_5.pow 3)

lemma eq_of_fractionRing_eq {a b : Y1_5_Ring}
    (h : (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) a =
      (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) b) : a = b :=
  IsFractionRing.injective Y1_5_Ring F5 h

lemma map_ring_inverse_fraction {u : Y1_5_Ring} (hu : IsUnit u) :
    (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (Ring.inverse u) =
      ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := congrArg (fun x : Y1_5_Ring =>
    (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) x) (Ring.mul_inverse_cancel u hu)
  simpa [map_mul, map_one] using h

lemma map_inverse_12_fraction :
    (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (Ring.inverse (12 : Y1_5_Ring)) = (12 : F5)⁻¹ := by
  rw [map_ring_inverse_fraction isUnit_12_Y1_5]
  change ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((12 : ℕ) : Y1_5_Ring))⁻¹ = (12 : F5)⁻¹
  rw [map_natCast]; norm_num

lemma map_inverse_48_fraction :
    (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (Ring.inverse (48 : Y1_5_Ring)) = (48 : F5)⁻¹ := by
  rw [map_ring_inverse_fraction isUnit_48_Y1_5]
  change ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((48 : ℕ) : Y1_5_Ring))⁻¹ = (48 : F5)⁻¹
  rw [map_natCast]; norm_num

lemma map_inverse_864_fraction :
    (algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (Ring.inverse (864 : Y1_5_Ring)) = (864 : F5)⁻¹ := by
  rw [map_ring_inverse_fraction isUnit_864_Y1_5]
  change ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((864 : ℕ) : Y1_5_Ring))⁻¹ = (864 : F5)⁻¹
  rw [map_natCast]; norm_num

lemma fraction_12_ne_zero : (12 : F5) ≠ 0 := by
  have hu := isUnit_12_Y1_5.map (algebraMap Y1_5_Ring F5 : Y1_5_Ring →* F5)
  have h' : IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (12 : Y1_5_Ring)) := hu
  change IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((12 : ℕ) : Y1_5_Ring)) at h'
  rw [map_natCast] at h'
  have h2 : ((12 : ℕ) : F5) ≠ 0 := isUnit_iff_ne_zero.mp h'
  simpa using h2

lemma fraction_48_ne_zero : (48 : F5) ≠ 0 := by
  have hu := isUnit_48_Y1_5.map (algebraMap Y1_5_Ring F5 : Y1_5_Ring →* F5)
  have h' : IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (48 : Y1_5_Ring)) := hu
  change IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((48 : ℕ) : Y1_5_Ring)) at h'
  rw [map_natCast] at h'
  have h2 : ((48 : ℕ) : F5) ≠ 0 := isUnit_iff_ne_zero.mp h'
  simpa using h2

lemma fraction_864_ne_zero : (864 : F5) ≠ 0 := by
  have hu := isUnit_864_Y1_5.map (algebraMap Y1_5_Ring F5 : Y1_5_Ring →* F5)
  have h' : IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) (864 : Y1_5_Ring)) := hu
  change IsUnit ((algebraMap Y1_5_Ring F5 : Y1_5_Ring → F5) ((864 : ℕ) : Y1_5_Ring)) at h'
  rw [map_natCast] at h'
  have h2 : ((864 : ℕ) : F5) ≠ 0 := isUnit_iff_ne_zero.mp h'
  simpa using h2

/-- Short-Weierstrass `A`-coefficient of the Tate normal form `E_t`. -/
def A5 : Y1_5_Ring :=
  -(t5 ^ 4 - 12 * t5 ^ 3 + 14 * t5 ^ 2 + 12 * t5 + 1) * Ring.inverse (48 : Y1_5_Ring)

/-- Short-Weierstrass `B`-coefficient of the Tate normal form `E_t`. -/
def B5 : Y1_5_Ring :=
  (t5 ^ 2 + 1) * (t5 ^ 4 - 18 * t5 ^ 3 + 74 * t5 ^ 2 + 18 * t5 + 1) *
    Ring.inverse (864 : Y1_5_Ring)

/-- Discriminant polynomial `Δ(E_t) = t⁵ (t² - 11 t - 1)`. -/
def discE5 : Y1_5_Ring := t5 ^ 5 * q5

lemma shortDelta_A5_B5 : shortDelta A5 B5 = discE5 := by
  unfold shortDelta A5 B5 discE5 q5
  apply eq_of_fractionRing_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_48_fraction, map_inverse_864_fraction]
  field_simp [fraction_48_ne_zero, fraction_864_ne_zero]
  ring

/-- The two explicit kernel `x`-coordinates of the `5`-torsion subgroup. -/
def x1 : Y1_5_Ring := (t5 ^ 2 - 6 * t5 + 1) * Ring.inverse (12 : Y1_5_Ring)
def x2 : Y1_5_Ring := (t5 ^ 2 + 6 * t5 + 1) * Ring.inverse (12 : Y1_5_Ring)

def g1 : Y1_5_Ring := 3 * x1 ^ 2 + A5
def g2 : Y1_5_Ring := 3 * x2 ^ 2 + A5
def f1 : Y1_5_Ring := x1 ^ 3 + A5 * x1 + B5
def f2 : Y1_5_Ring := x2 ^ 3 + A5 * x2 + B5

/-- Vélu `v`-sum for the `ℓ = 5` kernel `{x1, x2}`. -/
def vSum5 : Y1_5_Ring := veluVOfX A5 x1 + veluVOfX A5 x2

/-- Vélu `w`-sum for the `ℓ = 5` kernel `{x1, x2}`. -/
def wSum5 : Y1_5_Ring := veluWOfX A5 B5 x1 + veluWOfX A5 B5 x2

lemma two_g1 : 2 * g1 = t5 * (t5 - 1) := by
  apply eq_of_fractionRing_eq
  unfold g1 x1 A5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero]
  ring

lemma two_g2 : 2 * g2 = t5 ^ 2 * (t5 + 1) := by
  apply eq_of_fractionRing_eq
  unfold g2 x2 A5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero]
  ring

lemma four_f1 : 4 * f1 = t5 ^ 2 := by
  apply eq_of_fractionRing_eq
  unfold f1 x1 A5 B5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction, map_inverse_864_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero, fraction_864_ne_zero]
  ring

lemma four_f2 : 4 * f2 = t5 ^ 4 := by
  apply eq_of_fractionRing_eq
  unfold f2 x2 A5 B5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction, map_inverse_864_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero, fraction_864_ne_zero]
  ring

lemma vSum5_eq : vSum5 = t5 ^ 3 + 2 * t5 ^ 2 - t5 := by
  apply eq_of_fractionRing_eq
  unfold vSum5 veluVOfX x1 x2 A5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero]
  ring

lemma twelve_wSum5 : 12 * wSum5 = t5 * (t5 ^ 2 + 1) * (t5 ^ 2 + 20 * t5 - 1) := by
  apply eq_of_fractionRing_eq
  unfold wSum5 veluWOfX x1 x2 A5 B5
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction, map_inverse_864_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero, fraction_864_ne_zero]
  ring

/-- Explicit numerator polynomial of the `5`-isogenous `A'`-coefficient. -/
def Ppoly5 : Y1_5_Ring := t5 ^ 4 + 228 * t5 ^ 3 + 494 * t5 ^ 2 - 228 * t5 + 1

/-- Explicit numerator polynomial of the `5`-isogenous `B'`-coefficient. -/
def Qpoly5 : Y1_5_Ring :=
  (t5 ^ 2 + 1) * (t5 ^ 4 - 522 * t5 ^ 3 - 10006 * t5 ^ 2 + 522 * t5 + 1)

/-- Explicit short-Weierstrass `A'`-coefficient of the `5`-isogenous curve. -/
def A5' : Y1_5_Ring := -Ppoly5 * Ring.inverse (48 : Y1_5_Ring)

/-- Explicit short-Weierstrass `B'`-coefficient of the `5`-isogenous curve. -/
def B5' : Y1_5_Ring := Qpoly5 * Ring.inverse (864 : Y1_5_Ring)

lemma A5'_velu_eq : veluA A5 vSum5 = A5' := by
  apply eq_of_fractionRing_eq
  simp only [veluA, A5, A5', Ppoly5, vSum5, veluVOfX, x1, x2, map_add, map_sub, map_mul,
    map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero]
  ring

lemma B5'_velu_eq : veluB B5 wSum5 = B5' := by
  apply eq_of_fractionRing_eq
  simp only [veluB, B5, B5', Qpoly5, wSum5, veluWOfX, x1, x2, A5, map_add, map_sub, map_mul,
    map_pow, map_neg, map_one, map_ofNat]
  rw [map_inverse_12_fraction, map_inverse_48_fraction, map_inverse_864_fraction]
  field_simp [fraction_12_ne_zero, fraction_48_ne_zero, fraction_864_ne_zero]
  ring

lemma poly_Q2_sub_P3 : Qpoly5 ^ 2 - Ppoly5 ^ 3 = -1728 * t5 * q5 ^ 5 := by
  unfold Qpoly5 Ppoly5 q5
  ring

/-- Discriminant polynomial `Δ(E'_5) = t (t² - 11 t - 1)⁵`. -/
def discE5' : Y1_5_Ring := t5 * q5 ^ 5

lemma shortDelta_of_PQ_relation {R : Type*} [CommRing R]
    (P Q t q A' B' : R) (h48u : IsUnit (48 : R)) (h864u : IsUnit (864 : R))
    (hPQ : Q ^ 2 - P ^ 3 = -1728 * t * q ^ 5)
    (hA : A' = -P * Ring.inverse (48 : R))
    (hB : B' = Q * Ring.inverse (864 : R)) :
    shortDelta A' B' = t * q ^ 5 := by
  have hi48 : Ring.inverse (48 : R) = 18 * Ring.inverse (864 : R) := by
    apply ring_inverse_eq_of_mul_eq_one h48u
    rw [show (48 : R) * (18 * Ring.inverse (864 : R)) =
      864 * Ring.inverse (864 : R) by ring]
    exact Ring.mul_inverse_cancel (864 : R) h864u
  have h864 : (864 : R) * Ring.inverse (864 : R) = 1 :=
    Ring.mul_inverse_cancel (864 : R) h864u
  have h27 : 27 * (Ring.inverse (864 : R)) ^ 2 =
      4 * (Ring.inverse (48 : R)) ^ 3 := by
    rw [hi48]
    have h3 : (864 : R) * Ring.inverse (864 : R) ^ 3 =
        Ring.inverse (864 : R) ^ 2 := by
      calc (864 : R) * Ring.inverse (864 : R) ^ 3
          = ((864 : R) * Ring.inverse (864 : R)) *
              Ring.inverse (864 : R) ^ 2 := by ring
        _ = 1 * Ring.inverse (864 : R) ^ 2 := by rw [h864]
        _ = Ring.inverse (864 : R) ^ 2 := one_mul _
    calc 27 * Ring.inverse (864 : R) ^ 2
        = 27 * ((864 : R) * Ring.inverse (864 : R) ^ 3) := by rw [← h3]
      _ = 27 * (864 : R) * Ring.inverse (864 : R) ^ 3 := by ring
      _ = 4 * (18 * Ring.inverse (864 : R)) ^ 3 := by
            have hcoef : (27 : R) * 864 = 4 * 18 ^ 3 := by norm_num
            calc 27 * (864 : R) * Ring.inverse (864 : R) ^ 3
                = ((27 : R) * 864) * Ring.inverse (864 : R) ^ 3 := by ring
              _ = (4 * (18 : R) ^ 3) * Ring.inverse (864 : R) ^ 3 := by rw [hcoef]
              _ = 4 * (18 * Ring.inverse (864 : R)) ^ 3 := by ring
  have h4A : 4 * A' ^ 3 = -(27 * (Ring.inverse (864 : R)) ^ 2) * P ^ 3 := by
    rw [hA]
    calc 4 * (-P * Ring.inverse (48 : R)) ^ 3
        = -(4 * (Ring.inverse (48 : R)) ^ 3) * P ^ 3 := by ring
      _ = -(27 * (Ring.inverse (864 : R)) ^ 2) * P ^ 3 := by rw [← h27]
  have h27B : 27 * B' ^ 2 = 27 * (Ring.inverse (864 : R)) ^ 2 * Q ^ 2 := by
    rw [hB]
    ring
  have hsqrt : ((432 * 1728 : ℕ) : R) *
      (Ring.inverse (864 : R)) ^ 2 = 1 := by
    have hcoef : ((432 * 1728 : ℕ) : R) = (864 : R) ^ 2 := by norm_num
    rw [hcoef, ← mul_pow, h864, one_pow]
  calc shortDelta A' B'
      = -16 * (4 * A' ^ 3 + 27 * B' ^ 2) := rfl
    _ = -16 * (-(27 * (Ring.inverse (864 : R)) ^ 2) * P ^ 3 +
          27 * (Ring.inverse (864 : R)) ^ 2 * Q ^ 2) := by rw [h4A, h27B]
    _ = -432 * (Ring.inverse (864 : R)) ^ 2 * (Q ^ 2 - P ^ 3) := by ring
    _ = -432 * (Ring.inverse (864 : R)) ^ 2 * (-1728 * t * q ^ 5) := by rw [hPQ]
    _ = ((432 * 1728 : ℕ) : R) * (Ring.inverse (864 : R)) ^ 2 * t * q ^ 5 := by
          push_cast; ring
    _ = 1 * t * q ^ 5 := by rw [hsqrt]
    _ = t * q ^ 5 := by ring

lemma shortDelta_A5'_B5' : shortDelta A5' B5' = discE5' :=
  shortDelta_of_PQ_relation Ppoly5 Qpoly5 t5 q5 A5' B5' isUnit_48_Y1_5 isUnit_864_Y1_5
    poly_Q2_sub_P3 rfl rfl

/-- The explicit regular square-root `c₄ = 5⁻⁴ ((t² - 11 t - 1)/t)²` in `Y₁(5)`. -/
def c4_5 : Y1_5_Ring :=
  Ring.inverse (5 : Y1_5_Ring) ^ 4 * (q5 * Ring.inverse t5) ^ 2

/-- **Unconditional `ℓ = 5` Vélu discriminant-ratio identity over `Y₁(5)`**:
`5⁸ c₄² Δ(E) = Δ(E')`. -/
theorem ell5_disc_ratio_identity :
    (5 : Y1_5_Ring) ^ 8 * c4_5 ^ 2 * discE5 = discE5' := by
  have h5cancel : (5 : Y1_5_Ring) ^ 8 * (Ring.inverse (5 : Y1_5_Ring)) ^ 8 = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel (5 : Y1_5_Ring) isUnit_five_Y1_5, one_pow]
  have htcancel : t5 ^ 4 * (Ring.inverse t5) ^ 4 = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel t5 t5_unit, one_pow]
  have hqit : (q5 * Ring.inverse t5) ^ 4 * t5 ^ 4 = q5 ^ 4 := by
    calc (q5 * Ring.inverse t5) ^ 4 * t5 ^ 4
        = q5 ^ 4 * (t5 ^ 4 * (Ring.inverse t5) ^ 4) := by ring
      _ = q5 ^ 4 * 1 := by rw [htcancel]
      _ = q5 ^ 4 := mul_one _
  calc (5 : Y1_5_Ring) ^ 8 * c4_5 ^ 2 * discE5
      = ((5 : Y1_5_Ring) ^ 8 * (Ring.inverse (5 : Y1_5_Ring)) ^ 8) *
          ((q5 * Ring.inverse t5) ^ 4 * t5 ^ 4) * (t5 * q5) := by
          unfold c4_5 discE5; ring
    _ = 1 * q5 ^ 4 * (t5 * q5) := by rw [h5cancel, hqit]
    _ = t5 * q5 ^ 5 := by ring
    _ = discE5' := rfl

lemma isUnit_c4_5 : IsUnit c4_5 := by
  have hi5 : IsUnit (Ring.inverse (5 : Y1_5_Ring)) :=
    IsUnit.of_mul_eq_one (5 : Y1_5_Ring)
      (Ring.inverse_mul_cancel (5 : Y1_5_Ring) isUnit_five_Y1_5)
  have hit : IsUnit (Ring.inverse t5) :=
    IsUnit.of_mul_eq_one t5 (Ring.inverse_mul_cancel t5 t5_unit)
  unfold c4_5
  exact (hi5.pow 4).mul ((q5_unit.mul hit).pow 2)

lemma isUnit_discE5 : IsUnit discE5 := by
  unfold discE5
  exact (t5_unit.pow 5).mul q5_unit

lemma isUnit_discE5' : IsUnit discE5' := by
  unfold discE5'
  exact t5_unit.mul (q5_unit.pow 5)

/-- **Specialization of the `ℓ = 5` identity to `ZMod p`** for every prime `p ≥ 5`,
`p ≠ 5`, and every `ψ : Y1_5_Ring →+* ZMod p` compatible with `reductionModP 5 p`. -/
theorem ell5_disc_ratio_specialize
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ 5)
    (ψ : Y1_5_Ring →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L 5) Y1_5_Ring) =
      reductionModP 5 p hp5 hpℓ (by norm_num : Nat.Prime 5)) :
    (5 : ZMod p) ^ 8 * (ψ c4_5) ^ 2 * ψ discE5 = ψ discE5' := by
  have hmain := ell5_disc_ratio_identity
  have h5Sm : (5 : Y1_5_Ring) =
      algebraMap (baseRingZ16L 5) Y1_5_Ring (5 : baseRingZ16L 5) :=
    (map_natCast (algebraMap (baseRingZ16L 5) Y1_5_Ring) 5).symm
  have h5ψ : ψ (5 : Y1_5_Ring) = (5 : ZMod p) := by
    have hmap : ψ (algebraMap (baseRingZ16L 5) Y1_5_Ring (5 : baseRingZ16L 5)) =
        reductionModP 5 p hp5 hpℓ (by norm_num : Nat.Prime 5) (5 : baseRingZ16L 5) := by
      have := congrArg (fun f : baseRingZ16L 5 →+* ZMod p => f (5 : baseRingZ16L 5)) hψ
      simpa using this
    rw [h5Sm, hmap]
    simpa using reductionModP_natCast 5 p hp5 hpℓ (by norm_num : Nat.Prime 5) 5
  have h := congrArg ψ hmain
  simpa [map_mul, map_pow, h5ψ] using h

/-- Non-vanishing of `ψ c₄` over `ZMod p` for the explicit `ℓ = 5` construction. -/
theorem ell5_c4_specialize_ne_zero
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpℓ : p ≠ 5)
    (ψ : Y1_5_Ring →+* ZMod p)
    (hψ : ψ.comp (algebraMap (baseRingZ16L 5) Y1_5_Ring) =
      reductionModP 5 p hp5 hpℓ (by norm_num : Nat.Prime 5)) :
    ψ c4_5 ≠ 0 := by
  have hmain := ell5_disc_ratio_specialize p hp5 hpℓ ψ hψ
  intro hc4
  have hzero : ψ discE5' = 0 := by
    rw [← hmain, hc4]
    ring
  have hunit : IsUnit (ψ discE5') := isUnit_discE5'.map ψ
  rw [hzero] at hunit
  exact not_isUnit_zero hunit

end Ell5

end ClassicalEllipticModular.TateNodalFormalSeries
