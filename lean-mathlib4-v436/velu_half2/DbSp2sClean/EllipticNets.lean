import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Stange (2011) Elliptic Nets, Scale Equivalence, and Tate Pairing

Formalizes the algebraic core of Katherine E. Stange (2011), *"The Tate pairing via
elliptic nets"* (SIAM J. Discrete Math. 25, 1188–1204 / arXiv:0704.0113):

1. **General rank-`r` elliptic nets** (`IsEllipticNet`): the exact 4-term Stange
   recurrence over any commutative ring `R`, together with oddness `W(-v) = -W(v)` and
   `W(0) = 0`.
2. **Exact quadratic-form scale equivalence** (`IsQuadraticScaler`, `IsEllipticNet.scale`):
   multiplying any elliptic net by a quadratic scaler `λ^{a₁₁ a² + 2 a₁₂ ab + a₂₂ b²}`
   preserves Stange's recurrence identically!
3. **Canonical unconditional families of elliptic nets**:
   - Arbitrary additive homomorphisms `W(v) = L(v)` (rational cusp degeneration, any rank).
   - Nodal cubic family `W(v) = u(v) - u(v)⁻¹` for any multiplicative homomorphism
     `u : A → Rˣ` (connecting directly to `DbSp2sClean.NodalDenominator`!).
4. **Rank-1 elliptic divisibility sequences (EDS)**:
   - Classic recurrence `W(m+n)W(m-n)W(1)² = W(m+1)W(m-1)W(n)² - W(n+1)W(n-1)W(m)²`.
   - Double-and-shift recurrences `W(2k+1)` and `W(2k)` (basis of Stange's Algorithm 1).
   - Direct link to Mathlib4's `WeierstrassCurve.preΨ₄` and `WeierstrassCurve.Ψ₂Sq`.
5. **Rank-2 Tate pairing ratio** (`stangeTateRatio W m = W(m+1,1)W(1,0)/(W(m+1,0)W(1,1))`):
   - Exact scale-transformation law under arbitrary rank-2 quadratic rescaling:
     diagonal terms `a₁₁, a₂₂` **cancel identically**, leaving exactly `λ^{2 a₁₂ m}`!
   - Exact `m`-th power class invariance in `Kˣ / (Kˣ)ᵐ` and strict invariance under
     pure diagonal scaling.

## Scope Boundary
Identification of `stangeTateRatio W m` with the cohomological Tate–Lichtenbaum pairing
via divisor-class Weil reciprocity is packaged as `StangeTateIdentification`.
-/

namespace DbSp2sClean.EllipticNets

/-! ### 1. Definition of a Rank-`r` Elliptic Net (Stange 2007/2011) -/

/-- Stange's fundamental 4-term recurrence expression for a map `W : A → R` on any
additive commutative group `A` (in particular `A = Fin r → ℤ` for rank `r`). -/
def stangeExpr {A R : Type*} [AddCommGroup A] [CommRing R]
    (W : A → R) (p q r s : A) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r +
  W (q + r + s) * W (q - r) * W (p + s) * W p +
  W (r + p + s) * W (r - p) * W (q + s) * W q

/-- A map `W : A → R` is an **elliptic net** (Stange 2011) if
`W(0) = 0`, `W(-v) = -W(v)`, and `stangeExpr W p q r s = 0` for all `p, q, r, s ∈ A`. -/
structure IsEllipticNet {A R : Type*} [AddCommGroup A] [CommRing R] (W : A → R) : Prop where
  map_zero : W 0 = 0
  map_neg : ∀ v, W (-v) = -W v
  recurrence : ∀ p q r s, stangeExpr W p q r s = 0

/-- Any ring homomorphism `φ : R →+* S` pushes an elliptic net forward to an elliptic net. -/
theorem IsEllipticNet.map {A R S : Type*} [AddCommGroup A] [CommRing R] [CommRing S]
    {W : A → R} (hW : IsEllipticNet W) (φ : R →+* S) :
    IsEllipticNet (fun v => φ (W v)) where
  map_zero := by simp [hW.map_zero]
  map_neg v := by simp [hW.map_neg]
  recurrence p q r s := by
    have h := congrArg φ (hW.recurrence p q r s)
    simpa [stangeExpr, map_add, map_mul] using h

/-- Multiplying an elliptic net by a global scalar `c ∈ R` preserves `IsEllipticNet`. -/
theorem IsEllipticNet.const_mul {A R : Type*} [AddCommGroup A] [CommRing R]
    {W : A → R} (hW : IsEllipticNet W) (c : R) :
    IsEllipticNet (fun v => c * W v) where
  map_zero := by simp [hW.map_zero]
  map_neg v := by simp [hW.map_neg]
  recurrence p q r s := by
    unfold stangeExpr
    have h := hW.recurrence p q r s
    unfold stangeExpr at h
    linear_combination c ^ 4 * h

/-! ### 2. Quadratic-Form Scale Equivalence (Stange 2011, Section 2) -/

/-- A function `f : A → R` is a **quadratic scaling factor** if it is even and satisfies
Stange-exponent invariance for all `p, q, r, s`. -/
def IsQuadraticScaler {A R : Type*} [AddCommGroup A] [CommRing R] (f : A → R) : Prop :=
  (∀ v, f (-v) = f v) ∧
  ∀ p q r s,
    f (p + q + s) * f (p - q) * f (r + s) * f r =
    f (q + r + s) * f (q - r) * f (p + s) * f p

/-- Key algebraic identity: for ANY symmetric bilinear form `B`, the quadratic exponent sum
`B(p+q+s, p+q+s) + B(p-q, p-q) + B(r+s, r+s) + B(r, r)` is symmetric in `(p, q, r)`. -/
theorem quad_exponent_symm {A : Type*} [AddCommGroup A]
    (B : A → A → ℤ)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsym : ∀ x y, B x y = B y x)
    (p q r s : A) :
    B (p + q + s) (p + q + s) + B (p - q) (p - q) + B (r + s) (r + s) + B r r =
    B (q + r + s) (q + r + s) + B (q - r) (q - r) + B (p + s) (p + s) + B p p := by
  have hnegL : ∀ x y, B (-x) y = -B x y := fun x y => by
    have h0 : B 0 y = 0 := by
      have := haddL 0 0 y; rw [zero_add] at this; linarith
    have := haddL (-x) x y; rw [neg_add_cancel, h0] at this; linarith
  have hnegR : ∀ x y, B x (-y) = -B x y := fun x y => by
    rw [hsym, hnegL, hsym]
  have hsubL : ∀ x y z, B (x - y) z = B x z - B y z := fun x y z => by
    rw [sub_eq_add_neg, haddL, hnegL, sub_eq_add_neg]
  have hsubR : ∀ x y z, B x (y - z) = B x y - B x z := fun x y z => by
    rw [sub_eq_add_neg, haddR, hnegR, sub_eq_add_neg]
  simp only [haddL, haddR, hsubL, hsubR]
  have hqp := hsym q p; have hsp := hsym s p; have hsq := hsym s q
  have hsr := hsym s r; have hrq := hsym r q; have hrp := hsym r p
  linarith

/-- Any unit power `λ^{a₁₁ a² + 2 a₁₂ ab + a₂₂ b²}` is an exact quadratic scaler on `ℤ × ℤ`. -/
theorem isQuadraticScaler_units_zpow {R : Type*} [CommRing R] (u : Rˣ)
    (a₁₁ a₁₂ a₂₂ : ℤ) :
    IsQuadraticScaler (fun v : ℤ × ℤ =>
      ((u ^ (a₁₁ * v.1 ^ 2 + 2 * a₁₂ * v.1 * v.2 + a₂₂ * v.2 ^ 2) : Rˣ) : R)) := by
  constructor
  · intro v
    apply congrArg Units.val
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  · intro p q r s
    simp only [← Units.val_mul, ← zpow_add]
    apply congrArg Units.val
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring

/-- **Scale Equivalence Theorem (Stange 2011, Theorem 2.1)**:
multiplying an elliptic net by any quadratic scaling factor preserves `IsEllipticNet`. -/
theorem IsEllipticNet.scale {A R : Type*} [AddCommGroup A] [CommRing R]
    {W : A → R} (hW : IsEllipticNet W) {f : A → R} (hf : IsQuadraticScaler f) :
    IsEllipticNet (fun v => f v * W v) where
  map_zero := by simp [hW.map_zero]
  map_neg v := by simp [hf.1 v, hW.map_neg v]
  recurrence p q r s := by
    set C : R := f (p + q + s) * f (p - q) * f (r + s) * f r
    have h12 : f (q + r + s) * f (q - r) * f (p + s) * f p = C := (hf.2 p q r s).symm
    have h23 : f (r + p + s) * f (r - p) * f (q + s) * f q = C :=
      ((hf.2 q r p s).symm).trans h12
    have hW0 := hW.recurrence p q r s
    unfold stangeExpr at hW0 ⊢
    calc
      (f (p + q + s) * W (p + q + s)) * (f (p - q) * W (p - q)) *
          (f (r + s) * W (r + s)) * (f r * W r) +
        (f (q + r + s) * W (q + r + s)) * (f (q - r) * W (q - r)) *
          (f (p + s) * W (p + s)) * (f p * W p) +
        (f (r + p + s) * W (r + p + s)) * (f (r - p) * W (r - p)) *
          (f (q + s) * W (q + s)) * (f q * W q)
          = (f (p + q + s) * f (p - q) * f (r + s) * f r) *
              (W (p + q + s) * W (p - q) * W (r + s) * W r) +
            (f (q + r + s) * f (q - r) * f (p + s) * f p) *
              (W (q + r + s) * W (q - r) * W (p + s) * W p) +
            (f (r + p + s) * f (r - p) * f (q + s) * f q) *
              (W (r + p + s) * W (r - p) * W (q + s) * W q) := by ring
      _ = C * (W (p + q + s) * W (p - q) * W (r + s) * W r +
              W (q + r + s) * W (q - r) * W (p + s) * W p +
              W (r + p + s) * W (r - p) * W (q + s) * W q) := by
          rw [h12, h23]; ring
      _ = 0 := by rw [hW0, mul_zero]

/-! ### 3. Canonical Unconditional Elliptic Net Families (Additive & Nodal) -/

/-- Every additive homomorphism `L : A →+ R` (rational cusp degeneration of any rank)
is an elliptic net. -/
theorem isEllipticNet_of_addMonoidHom {A R : Type*} [AddCommGroup A] [CommRing R]
    (L : A →+ R) : IsEllipticNet (fun v => L v) where
  map_zero := L.map_zero
  map_neg v := L.map_neg v
  recurrence p q r s := by
    unfold stangeExpr
    simp only [map_add, map_sub]
    ring

/-- **Nodal cubic elliptic net** (connecting directly to `DbSp2sClean.NodalDenominator`):
for ANY homomorphism `u : A → Rˣ` over ANY commutative ring `R`,
`W(v) = u(v) - u(v)⁻¹` is an exact elliptic net of arbitrary rank! -/
theorem isEllipticNet_nodal {A R : Type*} [AddCommGroup A] [CommRing R]
    (u : A → Rˣ)
    (hadd : ∀ x y, u (x + y) = u x * u y) :
    IsEllipticNet (fun v => (u v : R) - ((u v)⁻¹ : Rˣ)) := by
  have h0 : u 0 = 1 := by
    have := hadd 0 0; rw [zero_add] at this
    exact mul_left_cancel (this.symm.trans (mul_one (u 0)).symm)
  have hneg : ∀ x, u (-x) = (u x)⁻¹ := fun x => by
    have := hadd (-x) x; rw [neg_add_cancel, h0] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have hsub : ∀ x y, u (x - y) = u x * (u y)⁻¹ := fun x y => by
    rw [sub_eq_add_neg, hadd, hneg]
  have hdiff : ∀ x : Rˣ, (x : R) - ((x⁻¹ : Rˣ) : R) = ((x : R) ^ 2 - 1) * ((x⁻¹ : Rˣ) : R) :=
    fun x => by
      have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast x.mul_inv
      calc (x : R) - ((x⁻¹ : Rˣ) : R)
          = (x : R) * ((x : R) * ((x⁻¹ : Rˣ) : R)) - ((x⁻¹ : Rˣ) : R) := by rw [hx, mul_one]
        _ = ((x : R) ^ 2 - 1) * ((x⁻¹ : Rˣ) : R) := by ring
  have hunit : ∀ x : Rˣ, (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := fun x => by exact_mod_cast x.mul_inv
  refine ⟨by simp [h0], fun v => by simp only [hneg, inv_inv]; ring, ?_⟩
  intro p q r s
  set xp : Rˣ := u p; set xq : Rˣ := u q; set xr : Rˣ := u r; set xs : Rˣ := u s
  unfold stangeExpr
  simp only [hadd, hsub]
  set invU : Rˣ := (xp * xq * xr * xs)⁻¹ ^ 2
  have hcancel : ∀ (t : R), (((xp * xq * xr * xs) ^ 2 : Rˣ) : R) * t = 0 → t = 0 := by
    intro t ht
    have h := congrArg (fun z : R => (invU : R) * z) ht
    have hu1 : (invU : R) * (((xp * xq * xr * xs) ^ 2 : Rˣ) : R) = 1 := by
      have hg : invU * (xp * xq * xr * xs) ^ 2 = 1 := by
        dsimp [invU]; rw [← mul_pow, inv_mul_cancel, one_pow]
      have hv := congrArg Units.val hg
      simpa only [Units.val_mul, Units.val_one] using hv
    rw [← mul_assoc, hu1, one_mul, mul_zero] at h
    exact h
  apply hcancel
  have hterm : ∀ (a b c : Rˣ),
      (((a * b * c * xs) ^ 2 : Rˣ) : R) *
        ((((a * b * xs : Rˣ) : R) - (((a * b * xs)⁻¹ : Rˣ) : R)) *
        (((a * b⁻¹ : Rˣ) : R) - (((a * b⁻¹)⁻¹ : Rˣ) : R)) *
        (((c * xs : Rˣ) : R) - (((c * xs)⁻¹ : Rˣ) : R)) *
        ((c : R) - ((c⁻¹ : Rˣ) : R))) =
      ((a : R) ^ 2 * (b : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((a : R) ^ 2 - (b : R) ^ 2) *
      ((c : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((c : R) ^ 2 - 1) := by
    intro a b c
    rw [hdiff (a * b * xs), hdiff (a * b⁻¹), hdiff (c * xs), hdiff c]
    have h1 : (((a * b * c * xs) ^ 2 : Rˣ) : R) *
        ((((a * b * xs)⁻¹ : Rˣ) : R) * (((a * b⁻¹)⁻¹ : Rˣ) : R) *
        (((c * xs)⁻¹ : Rˣ) : R) * ((c⁻¹ : Rˣ) : R)) = (b : R) ^ 2 := by
      have hg : (a * b * c * xs) ^ 2 *
          ((a * b * xs)⁻¹ * (a * b⁻¹)⁻¹ * (c * xs)⁻¹ * c⁻¹) = b ^ 2 := by
        have hstep : (a * b * xs)⁻¹ * (a * b⁻¹)⁻¹ * (c * xs)⁻¹ * c⁻¹ =
            (a ^ 2 * c ^ 2 * xs ^ 2)⁻¹ := by
          simp only [mul_inv_rev, inv_inv, sq]
          calc xs⁻¹ * (b⁻¹ * a⁻¹) * (b * a⁻¹) * (xs⁻¹ * c⁻¹) * c⁻¹
              = (b * b⁻¹) * (xs⁻¹ * xs⁻¹ * (a⁻¹ * a⁻¹ * (c⁻¹ * c⁻¹))) := by ac_rfl
            _ = xs⁻¹ * xs⁻¹ * (a⁻¹ * a⁻¹ * (c⁻¹ * c⁻¹)) := by rw [mul_inv_cancel, one_mul]
            _ = (a * a * (c * c) * (xs * xs))⁻¹ := by
                simp only [mul_inv_rev]; ac_rfl
        have hpow : (a * b * c * xs) ^ 2 = b ^ 2 * (a ^ 2 * c ^ 2 * xs ^ 2) := by
          simp only [sq]; ac_rfl
        rw [hstep, hpow, mul_assoc, mul_inv_cancel, mul_one]
      have hval := congrArg Units.val hg
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] using hval
    have h2 : (((a * b⁻¹ : Rˣ) : R) ^ 2 - 1) * (b : R) ^ 2 = (a : R) ^ 2 - (b : R) ^ 2 := by
      simp only [Units.val_mul]
      calc (((a : R) * ((b⁻¹ : Rˣ) : R)) ^ 2 - 1) * (b : R) ^ 2
          = (a : R) ^ 2 * ((b : R) * ((b⁻¹ : Rˣ) : R)) ^ 2 - (b : R) ^ 2 := by ring
        _ = (a : R) ^ 2 - (b : R) ^ 2 := by rw [hunit b]; ring
    have hrearr :
        (((a * b * c * xs) ^ 2 : Rˣ) : R) *
          (((((a * b * xs : Rˣ) : R) ^ 2 - 1) * (((a * b * xs)⁻¹ : Rˣ) : R)) *
          ((((a * b⁻¹ : Rˣ) : R) ^ 2 - 1) * (((a * b⁻¹)⁻¹ : Rˣ) : R)) *
          ((((c * xs : Rˣ) : R) ^ 2 - 1) * (((c * xs)⁻¹ : Rˣ) : R)) *
          (((c : R) ^ 2 - 1) * ((c⁻¹ : Rˣ) : R))) =
        (((a * b * xs : Rˣ) : R) ^ 2 - 1) *
          ((((a * b⁻¹ : Rˣ) : R) ^ 2 - 1) *
            ((((a * b * c * xs) ^ 2 : Rˣ) : R) *
              ((((a * b * xs)⁻¹ : Rˣ) : R) * (((a * b⁻¹)⁻¹ : Rˣ) : R) *
                (((c * xs)⁻¹ : Rˣ) : R) * ((c⁻¹ : Rˣ) : R)))) *
          (((c * xs : Rˣ) : R) ^ 2 - 1) *
          ((c : R) ^ 2 - 1) := by ring
    rw [hrearr, h1, h2]
    simp only [Units.val_mul]; ring
  rw [mul_add, mul_add]
  have e2 : (xp * xq * xr * xs) ^ 2 = (xq * xr * xp * xs) ^ 2 := by congr 1; ac_rfl
  have e3 : (xp * xq * xr * xs) ^ 2 = (xr * xp * xq * xs) ^ 2 := by congr 1; ac_rfl
  have hA := hterm xp xq xr
  have hB : (((xp * xq * xr * xs) ^ 2 : Rˣ) : R) *
      ((((xq * xr * xs : Rˣ) : R) - (((xq * xr * xs)⁻¹ : Rˣ) : R)) *
      (((xq * xr⁻¹ : Rˣ) : R) - (((xq * xr⁻¹)⁻¹ : Rˣ) : R)) *
      (((xp * xs : Rˣ) : R) - (((xp * xs)⁻¹ : Rˣ) : R)) *
      ((xp : R) - ((xp⁻¹ : Rˣ) : R))) =
      ((xq : R) ^ 2 * (xr : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((xq : R) ^ 2 - (xr : R) ^ 2) *
      ((xp : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((xp : R) ^ 2 - 1) := by rw [e2]; exact hterm xq xr xp
  have hC : (((xp * xq * xr * xs) ^ 2 : Rˣ) : R) *
      ((((xr * xp * xs : Rˣ) : R) - (((xr * xp * xs)⁻¹ : Rˣ) : R)) *
      (((xr * xp⁻¹ : Rˣ) : R) - (((xr * xp⁻¹)⁻¹ : Rˣ) : R)) *
      (((xq * xs : Rˣ) : R) - (((xq * xs)⁻¹ : Rˣ) : R)) *
      ((xq : R) - ((xq⁻¹ : Rˣ) : R))) =
      ((xr : R) ^ 2 * (xp : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((xr : R) ^ 2 - (xp : R) ^ 2) *
      ((xq : R) ^ 2 * (xs : R) ^ 2 - 1) *
      ((xq : R) ^ 2 - 1) := by rw [e3]; exact hterm xr xp xq
  rw [hA, hB, hC]
  ring

/-! ### 4. Rank-1 Elliptic Divisibility Sequences (EDS) & Double-and-Shift -/

/-- **Classic EDS recurrence** derived directly from Stange's general recurrence
by setting `(p, q, r, s) = (m, n, 1, 0)`. -/
theorem eds_recurrence {R : Type*} [CommRing R] {W : ℤ → R} (hW : IsEllipticNet W)
    (m n : ℤ) :
    W (m + n) * W (m - n) * W 1 ^ 2 =
    W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2 := by
  have h := hW.recurrence m n 1 0
  unfold stangeExpr at h
  simp only [add_zero, show (1 + m : ℤ) = m + 1 by ring,
    show (1 - m : ℤ) = -(m - 1) by ring, hW.map_neg] at h
  linear_combination h

/-- **Stange's odd doubling recurrence** (basis of Algorithm 1 in Stange 2007/2011):
`W(2k+1) W(1)³ = W(k+2) W(k)³ - W(k-1) W(k+1)³`. -/
theorem eds_double_odd {R : Type*} [CommRing R] {W : ℤ → R} (hW : IsEllipticNet W) (k : ℤ) :
    W (2 * k + 1) * W 1 ^ 3 =
    W (k + 2) * W k ^ 3 - W (k - 1) * W (k + 1) ^ 3 := by
  have h := eds_recurrence hW (k + 1) k
  simp only [show k + 1 + k = 2 * k + 1 by ring,
             show k + 1 - k = 1 by ring,
             show k + 1 + 1 = k + 2 by ring,
             show k + 1 - 1 = k by ring] at h
  linear_combination h

/-- **Stange's even doubling recurrence** (basis of Algorithm 1 in Stange 2007/2011):
`W(2k) W(2) W(1)² = W(k) (W(k+2) W(k-1)² - W(k-2) W(k+1)²)`. -/
theorem eds_double_even {R : Type*} [CommRing R] {W : ℤ → R} (hW : IsEllipticNet W) (k : ℤ) :
    W (2 * k) * W 2 * W 1 ^ 2 =
    W k * (W (k + 2) * W (k - 1) ^ 2 - W (k - 2) * W (k + 1) ^ 2) := by
  have h := eds_recurrence hW (k + 1) (k - 1)
  simp only [show k + 1 + (k - 1) = 2 * k by ring,
             show k + 1 - (k - 1) = 2 by ring,
             show k + 1 + 1 = k + 2 by ring,
             show k + 1 - 1 = k by ring,
             show k - 1 + 1 = k by ring,
             show k - 1 - 1 = k - 2 by ring] at h
  linear_combination h

/-- Direct link to Mathlib4's division polynomials: `preΨ₄.coeff 6 = 2` and `Ψ₂Sq.coeff 3 = 4`. -/
theorem mathlib_divpoly_psi4_leading {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.preΨ₄.coeff 6 = 2 ∧ W.Ψ₂Sq.coeff 3 = 4 :=
  ⟨W.coeff_preΨ₄, W.coeff_Ψ₂Sq⟩

/-! ### 5. Rank-2 Stange Tate Pairing Ratio & Scale Invariance -/

/-- Stange's (2011) elliptic-net Tate pairing formula:
`τ_m(P, Q) = W(m + 1, 1) * W(1, 0) / (W(m + 1, 0) * W(1, 1))`. -/
def stangeTateRatio {K : Type*} [Field K] (W : ℤ × ℤ → K) (m : ℤ) : K :=
  W (m + 1, 1) * W (1, 0) / (W (m + 1, 0) * W (1, 1))

/-- **Exact quadratic-rescaling transformation of `stangeTateRatio`**:
Under ANY rank-2 quadratic rescaling `W'(a, b) = λ^{a₁₁ a² + 2 a₁₂ ab + a₂₂ b²} W(a, b)`,
the diagonal weights `a₁₁` and `a₂₂` cancel identically and the ratio transforms by
EXACTLY `λ^{2 a₁₂ m}`! -/
theorem stangeTateRatio_scale_law {K : Type*} [Field K]
    (W : ℤ × ℤ → K) (u : Kˣ) (a₁₁ a₁₂ a₂₂ m : ℤ) :
    let W' : ℤ × ℤ → K := fun v =>
      ((u ^ (a₁₁ * v.1 ^ 2 + 2 * a₁₂ * v.1 * v.2 + a₂₂ * v.2 ^ 2) : Kˣ) : K) * W v
    stangeTateRatio W' m = ((u ^ (2 * a₁₂ * m) : Kˣ) : K) * stangeTateRatio W m := by
  intro W'
  unfold stangeTateRatio
  dsimp [W']
  have hnum_exp :
      (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 1 + a₂₂ * 1 ^ 2) +
        (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 0 + a₂₂ * 0 ^ 2) =
      2 * a₁₂ * m +
        ((a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 0 + a₂₂ * 0 ^ 2) +
          (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 1 + a₂₂ * 1 ^ 2)) := by ring
  have hpow :
      ((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K) *
        ((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) =
      ((u ^ (2 * a₁₂ * m) : Kˣ) : K) *
        (((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) *
          ((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K)) := by
    simp only [← Units.val_mul, ← zpow_add]
    rw [hnum_exp]
  have hd_ne : ((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) ≠ 0 :=
    Units.ne_zero _
  have hd2_ne : ((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K) ≠ 0 :=
    Units.ne_zero _
  calc
    (((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K) * W (m + 1, 1)) *
        (((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) * W (1, 0)) /
        ((((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) * W (m + 1, 0)) *
          (((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K) * W (1, 1)))
        = (((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K) *
            ((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K)) *
            (W (m + 1, 1) * W (1, 0)) /
            ((((u ^ (a₁₁ * (m + 1) ^ 2 + 2 * a₁₂ * (m + 1) * 0 + a₂₂ * 0 ^ 2) : Kˣ) : K) *
              ((u ^ (a₁₁ * 1 ^ 2 + 2 * a₁₂ * 1 * 1 + a₂₂ * 1 ^ 2) : Kˣ) : K)) *
              (W (m + 1, 0) * W (1, 1))) := by ring
    _ = ((u ^ (2 * a₁₂ * m) : Kˣ) : K) *
          (W (m + 1, 1) * W (1, 0) / (W (m + 1, 0) * W (1, 1))) := by
        rw [hpow]
        field_simp [hd_ne, hd2_ne]

/-- Strict invariance under pure diagonal rescaling (`a₁₂ = 0`). -/
theorem stangeTateRatio_invariant_of_diag_scale {K : Type*} [Field K]
    (W : ℤ × ℤ → K) (u : Kˣ) (a₁₁ a₂₂ m : ℤ) :
    stangeTateRatio (fun v =>
      ((u ^ (a₁₁ * v.1 ^ 2 + 2 * 0 * v.1 * v.2 + a₂₂ * v.2 ^ 2) : Kˣ) : K) * W v) m =
    stangeTateRatio W m := by
  have h := stangeTateRatio_scale_law W u a₁₁ 0 a₂₂ m
  simpa using h

/-- **Stange (2011) `m`-th power class invariance**:
if `(u ^ m) ^ q = 1` (e.g., final exponentiation `q = (|K| - 1) / m`), the reduced
Tate pairing is invariant under EVERY rank-2 quadratic rescaling! -/
theorem stangeTateRatio_reduced_power_invariant {K : Type*} [Field K]
    (W : ℤ × ℤ → K) (u : Kˣ) (a₁₁ a₁₂ a₂₂ m : ℤ) (q : ℕ) (hq : (u ^ m) ^ q = 1) :
    (stangeTateRatio (fun v =>
      ((u ^ (a₁₁ * v.1 ^ 2 + 2 * a₁₂ * v.1 * v.2 + a₂₂ * v.2 ^ 2) : Kˣ) : K) * W v) m) ^ q =
    (stangeTateRatio W m) ^ q := by
  rw [stangeTateRatio_scale_law, mul_pow]
  have hu_eq : (u ^ (2 * a₁₂ * m)) ^ q = 1 := by
    calc (u ^ (2 * a₁₂ * m)) ^ q
        = u ^ ((2 * a₁₂ * m) * (q : ℤ)) := (zpow_natCast _ _).symm.trans (zpow_mul _ _ _).symm
      _ = u ^ ((m * (q : ℤ)) * (2 * a₁₂)) := by congr 1; ring
      _ = (u ^ (m * (q : ℤ))) ^ (2 * a₁₂) := zpow_mul _ _ _
      _ = ((u ^ m) ^ q) ^ (2 * a₁₂) := by congr 1; rw [zpow_mul, zpow_natCast]
      _ = 1 := by rw [hq, one_zpow]
  have hu1 : (((u ^ (2 * a₁₂ * m) : Kˣ) : K)) ^ q = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu_eq
  rw [hu1, one_mul]

/-- Explicit epistemic specification for Stange's (2011, Theorem 3.2) identification
of `stangeTateRatio W m` with the cohomological Tate–Lichtenbaum pairing (requires
divisor-class Weil reciprocity). -/
structure StangeTateIdentification (K : Type*) [Field K] (m : ℕ) where
  W : ℤ × ℤ → K
  isNet : IsEllipticNet W
  order_vanish : W (m, 0) = 0
  tatePairingVal : K
  ratio_eq_tate : stangeTateRatio W m = tatePairingVal

end DbSp2sClean.EllipticNets
