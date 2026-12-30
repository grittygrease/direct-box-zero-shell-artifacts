import Mathlib

/-!
# Rank-3 Elliptic Nets: Uniqueness, Analytic Sigma Model and Stange Theorem 3.7

This file formalizes, unconditionally over `ℂ` and over arbitrary integral domains:

1. Stange's general rank-`r` elliptic nets `IsEllipticNet` and quadratic scalers
   `IsQuadraticScaler`, including the scaling theorem `IsEllipticNet.scale` and
   quadratic-form power scalers `isQuadraticScaler_zpow_quadForm`.
2. Rank-1, rank-2 and rank-3 slice-one uniqueness (`rank1_eds_unique`,
   `rank2_slice_unique`, `rank3_elliptic_net_unique_slice_one`).
3. The normalized Weierstrass sigma product `sigmaNormProd`, its exact
   `τ`-quasi-periodicity and unconditional Weierstrass three-term identity
   `weierstrassThreeTermIdentity_proved`, and the normalized rank-3 analytic
   sigma net `sigma3Net` (`isEllipticNet_sigma3Net`, `sigma3Net_basis_values`).
4. The short-Weierstrass point model, the division polynomials `psi2`, `psi3`,
   `psi4` (verified against Mathlib's `WeierstrassCurve`), the chord formula
   `chordX`, and the Frobenius–Stickelberger determinant `fsDet`.
5. The algebraic rank-3 net characterization `IsAlgebraicRank3Net`, the
   analytic-to-algebraic uniformization predicate `UniformizesTriple`, and
   Stange (2011) Theorem 3.7 `stange_2011_thm_3_7`: every algebraic rank-3
   division-polynomial net agrees with `sigma3Net` on the slices `w = 0` and `w = 1`.
6. The cusp degeneration witness `isEllipticNet_sigma3Net_cusp` at `q = 0`
   (`sigmaNormProd_cusp_zero`: `σ₀(z) = sin(πz)/π`).

No `sorry`, no custom axioms, no `native_decide`, no `unsafe`.
-/

namespace ClassicalEllipticModular.Rank3EllipticNet

open Complex Metric Filter Topology

/-! ## 1. General rank-`r` elliptic nets and quadratic scalers -/

section GeneralNet

variable {A R : Type*} [AddCommGroup A] [CommRing R]

/-- Stange's fundamental four-term recurrence expression for a map `W : A → R`. -/
def stangeExpr (W : A → R) (p q r s : A) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r +
  W (q + r + s) * W (q - r) * W (p + s) * W p +
  W (r + p + s) * W (r - p) * W (q + s) * W q

/-- A map `W : A → R` is a Stange elliptic net if it vanishes at `0`, is odd, and
satisfies Stange's four-term relation for all `p, q, r, s`. -/
def IsEllipticNet (W : A → R) : Prop :=
  W 0 = 0 ∧ (∀ v, W (-v) = -W v) ∧ ∀ p q r s, stangeExpr W p q r s = 0

/-- A map `f : A → R` is a quadratic scaling factor if it is even and has equal
four-fold products in the Stange relation. -/
def IsQuadraticScaler (f : A → R) : Prop :=
  (∀ v, f (-v) = f v) ∧
  ∀ p q r s,
    f (p + q + s) * f (p - q) * f (r + s) * f r =
    f (q + r + s) * f (q - r) * f (p + s) * f p

theorem IsEllipticNet.map_zero {W : A → R} (hW : IsEllipticNet W) : W 0 = 0 := hW.1

theorem IsEllipticNet.map_neg {W : A → R} (hW : IsEllipticNet W) (v : A) : W (-v) = -W v :=
  hW.2.1 v

theorem IsEllipticNet.recurrence {W : A → R} (hW : IsEllipticNet W) (p q r s : A) :
    stangeExpr W p q r s = 0 := hW.2.2 p q r s

theorem IsQuadraticScaler.map_neg {f : A → R} (hf : IsQuadraticScaler f) (v : A) :
    f (-v) = f v := hf.1 v

/-- Ring homomorphisms push elliptic nets forward. -/
theorem IsEllipticNet.map {A R S : Type*} [AddCommGroup A] [CommRing R] [CommRing S]
    {W : A → R} (hW : IsEllipticNet W) (φ : R →+* S) :
    IsEllipticNet (fun v => φ (W v)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hW.1]
  · intro v
    simp [hW.2.1]
  · intro p q r s
    have h := congrArg φ (hW.2.2 p q r s)
    simpa [stangeExpr, map_add, map_mul] using h

/-- Multiplying an elliptic net by a constant preserves the net property. -/
theorem IsEllipticNet.const_mul {A R : Type*} [AddCommGroup A] [CommRing R]
    {W : A → R} (hW : IsEllipticNet W) (c : R) :
    IsEllipticNet (fun v => c * W v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hW.1]
  · intro v
    simp [hW.2.1]
  · intro p q r s
    have h := hW.2.2 p q r s
    unfold stangeExpr at h ⊢
    linear_combination c ^ 4 * h

/-- For any symmetric bilinear integer form `B`, the four-point quadratic exponent sum
is invariant under the Stange symmetry `(p,q,r,s) ↦ (q,r,p,s)`. -/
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
      have := haddL 0 0 y
      rw [zero_add] at this
      linarith
    have := haddL (-x) x y
    rw [neg_add_cancel, h0] at this
    linarith
  have hnegR : ∀ x y, B x (-y) = -B x y := fun x y => by
    rw [hsym, hnegL, hsym]
  have hsubL : ∀ x y z, B (x - y) z = B x z - B y z := fun x y z => by
    rw [sub_eq_add_neg, haddL, hnegL, sub_eq_add_neg]
  have hsubR : ∀ x y z, B x (y - z) = B x y - B x z := fun x y z => by
    rw [sub_eq_add_neg, haddR, hnegR, sub_eq_add_neg]
  simp only [haddL, haddR, hsubL, hsubR]
  have hqp := hsym q p
  have hsp := hsym s p
  have hsq := hsym s q
  have hsr := hsym s r
  have hrq := hsym r q
  have hrp := hsym r p
  linarith

/-- **Scale Equivalence Theorem (Stange 2011, Theorem 2.1)**: multiplying an elliptic
net by a quadratic scaling factor preserves `IsEllipticNet`. -/
theorem IsEllipticNet.scale {A R : Type*} [AddCommGroup A] [CommRing R]
    {W : A → R} (hW : IsEllipticNet W) {f : A → R} (hf : IsQuadraticScaler f) :
    IsEllipticNet (fun v => f v * W v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hW.1]
  · intro v
    simp [hf.1 v, hW.2.1 v]
  · intro p q r s
    set C : R := f (p + q + s) * f (p - q) * f (r + s) * f r
    have h12 : f (q + r + s) * f (q - r) * f (p + s) * f p = C := (hf.2 p q r s).symm
    have h23 : f (r + p + s) * f (r - p) * f (q + s) * f q = C :=
      ((hf.2 q r p s).symm).trans h12
    have hW0 := hW.2.2 p q r s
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

/-- Product of two quadratic scalers is a quadratic scaler. -/
theorem IsQuadraticScaler.mul {A R : Type*} [AddCommGroup A] [CommRing R]
    {f g : A → R} (hf : IsQuadraticScaler f) (hg : IsQuadraticScaler g) :
    IsQuadraticScaler (fun v => f v * g v) := by
  refine ⟨fun v => by simp [hf.1 v, hg.1 v], fun p q r s => ?_⟩
  set Lf := f (p + q + s) * f (p - q) * f (r + s) * f r
  set Rf := f (q + r + s) * f (q - r) * f (p + s) * f p
  set Lg := g (p + q + s) * g (p - q) * g (r + s) * g r
  set Rg := g (q + r + s) * g (q - r) * g (p + s) * g p
  have hf' : Lf = Rf := hf.2 p q r s
  have hg' : Lg = Rg := hg.2 p q r s
  calc
    (f (p + q + s) * g (p + q + s)) * (f (p - q) * g (p - q)) *
        (f (r + s) * g (r + s)) * (f r * g r)
        = Lf * Lg := by simp only [Lf, Lg]; ring
    _ = Rf * Rg := by rw [hf', hg']
    _ = (f (q + r + s) * g (q + r + s)) * (f (q - r) * g (q - r)) *
        (f (p + s) * g (p + s)) * (f p * g p) := by simp only [Rf, Rg]; ring

/-- **Quadratic-form power scaler**: for any symmetric bilinear integer form `b` and
any nonzero `c : K`, `v ↦ c ^ b(v, v)` is a quadratic scaling factor. -/
theorem isQuadraticScaler_zpow_quadForm {A K : Type*} [AddCommGroup A] [Field K]
    (b : A → A → ℤ)
    (haddL : ∀ x y z, b (x + y) z = b x z + b y z)
    (haddR : ∀ x y z, b x (y + z) = b x y + b x z)
    (hsym : ∀ x y, b x y = b y x)
    (u : Kˣ) :
    IsQuadraticScaler (fun v : A => (u : K) ^ (b v v)) := by
  have hu : (u : K) ≠ 0 := Units.ne_zero u
  have hnegL : ∀ x y, b (-x) y = -b x y := fun x y => by
    have h0 : b 0 y = 0 := by
      have := haddL 0 0 y
      rw [zero_add] at this
      linarith
    have := haddL (-x) x y
    rw [neg_add_cancel, h0] at this
    linarith
  have hnegR : ∀ x y, b x (-y) = -b x y := fun x y => by
    rw [hsym, hnegL, hsym]
  have hfour : ∀ e1 e2 e3 e4 : ℤ,
      (u : K) ^ e1 * (u : K) ^ e2 * (u : K) ^ e3 * (u : K) ^ e4 =
        (u : K) ^ (e1 + e2 + e3 + e4) := by
    intro e1 e2 e3 e4
    rw [← zpow_add₀ hu, ← zpow_add₀ hu, ← zpow_add₀ hu]
  constructor
  · intro v
    change (u : K) ^ (b (-v) (-v)) = (u : K) ^ (b v v)
    rw [hnegL, hnegR, neg_neg]
  · intro p q r s
    have hkey := quad_exponent_symm b haddL haddR hsym p q r s
    rw [hfour, hfour, hkey]

/-- General exponent form of a quadratic scaler: any `Q : A → ℤ` satisfying the
Stange exponent invariance yields a quadratic scaler `v ↦ c ^ Q(v)` for `c ≠ 0`. -/
theorem isQuadraticScaler_zpow_of_exponent {A K : Type*} [AddCommGroup A] [Field K]
    (Q : A → ℤ)
    (hQneg : ∀ v, Q (-v) = Q v)
    (hQ : ∀ p q r s,
      Q (p + q + s) + Q (p - q) + Q (r + s) + Q r =
      Q (q + r + s) + Q (q - r) + Q (p + s) + Q p)
    (c : K) (hc : c ≠ 0) :
    IsQuadraticScaler (fun v : A => c ^ Q v) := by
  have hfour : ∀ e1 e2 e3 e4 : ℤ,
      c ^ e1 * c ^ e2 * c ^ e3 * c ^ e4 = c ^ (e1 + e2 + e3 + e4) := by
    intro e1 e2 e3 e4
    rw [← zpow_add₀ hc, ← zpow_add₀ hc, ← zpow_add₀ hc]
  refine ⟨fun v => ?_, fun p q r s => ?_⟩
  · change c ^ Q (-v) = c ^ Q v
    rw [hQneg v]
  · rw [hfour, hfour, hQ p q r s]

/-- Product of two additive homomorphisms gives an exact quadratic scaler exponent. -/
theorem isQuadraticScaler_zpow_linear_mul {A K : Type*} [AddCommGroup A] [Field K]
    (L M : A →+ ℤ) (c : K) (hc : c ≠ 0) :
    IsQuadraticScaler (fun v : A => c ^ (L v * M v)) := by
  refine isQuadraticScaler_zpow_of_exponent (fun v => L v * M v) ?_ ?_ c hc
  · intro v
    simp only [map_neg]
    ring
  · intro p q r s
    simp only [map_add, map_sub]
    ring

/-- Square of an additive homomorphism gives an exact quadratic scaler exponent. -/
theorem isQuadraticScaler_zpow_linear_sq {A K : Type*} [AddCommGroup A] [Field K]
    (L : A →+ ℤ) (c : K) (hc : c ≠ 0) :
    IsQuadraticScaler (fun v : A => c ^ (L v ^ 2)) := by
  simpa [sq] using isQuadraticScaler_zpow_linear_mul L L c hc

end GeneralNet

/-! ### 1.5 Coordinate helpers on `Fin 3 → ℤ` -/

section Vec3Helpers

/-- Integer lattice of rank 3. -/
abbrev Vec3 := Fin 3 → ℤ

/-- Standard coordinate triple `(u, v, w)`. -/
def vec3 (u v w : ℤ) : Vec3 := ![u, v, w]

@[simp] theorem vec3_apply_zero (u v w : ℤ) : vec3 u v w 0 = u := rfl
@[simp] theorem vec3_apply_one (u v w : ℤ) : vec3 u v w 1 = v := rfl
@[simp] theorem vec3_apply_two (u v w : ℤ) : vec3 u v w 2 = w := rfl

theorem vec3_ext {x y : Vec3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem vec3_add (a b c d e f : ℤ) :
    vec3 a b c + vec3 d e f = vec3 (a + d) (b + e) (c + f) := by
  apply vec3_ext <;> simp [vec3]

@[simp] theorem vec3_sub (a b c d e f : ℤ) :
    vec3 a b c - vec3 d e f = vec3 (a - d) (b - e) (c - f) := by
  apply vec3_ext <;> simp [vec3]

@[simp] theorem vec3_neg (a b c : ℤ) : -(vec3 a b c) = vec3 (-a) (-b) (-c) := by
  apply vec3_ext <;> simp [vec3]

@[simp] theorem vec3_zero : vec3 0 0 0 = (0 : Vec3) := by
  apply vec3_ext <;> simp [vec3]

def e1 : Vec3 := vec3 1 0 0
def e2 : Vec3 := vec3 0 1 0
def e3 : Vec3 := vec3 0 0 1
@[simp] theorem e1_eq : e1 = vec3 1 0 0 := rfl
@[simp] theorem e2_eq : e2 = vec3 0 1 0 := rfl
@[simp] theorem e3_eq : e3 = vec3 0 0 1 := rfl

/-- Agreement of two nets on the canonical rank-2 initial values. -/
structure Rank2BasisAgreement {K : Type*} (W₁ W₂ : Vec3 → K) : Prop where
  one_e1 : W₁ (vec3 1 0 0) = W₂ (vec3 1 0 0)
  two_e1 : W₁ (vec3 2 0 0) = W₂ (vec3 2 0 0)
  three_e1 : W₁ (vec3 3 0 0) = W₂ (vec3 3 0 0)
  four_e1 : W₁ (vec3 4 0 0) = W₂ (vec3 4 0 0)
  one_e2 : W₁ (vec3 0 1 0) = W₂ (vec3 0 1 0)
  two_e2 : W₁ (vec3 0 2 0) = W₂ (vec3 0 2 0)
  three_e2 : W₁ (vec3 0 3 0) = W₂ (vec3 0 3 0)
  four_e2 : W₁ (vec3 0 4 0) = W₂ (vec3 0 4 0)
  e1_add_e2 : W₁ (vec3 1 1 0) = W₂ (vec3 1 1 0)
  e1_sub_e2 : W₁ (vec3 1 (-1) 0) = W₂ (vec3 1 (-1) 0)
  two_e1_add_e2 : W₁ (vec3 2 1 0) = W₂ (vec3 2 1 0)
  e1_add_two_e2 : W₁ (vec3 1 2 0) = W₂ (vec3 1 2 0)

/-- Agreement of two nets on the six canonical initial values of the slice `w = 1`. -/
structure Slice1InitialAgreement {K : Type*} (W₁ W₂ : Vec3 → K) : Prop where
  h00 : W₁ (vec3 0 0 1) = W₂ (vec3 0 0 1)
  h10 : W₁ (vec3 1 0 1) = W₂ (vec3 1 0 1)
  hm10 : W₁ (vec3 (-1) 0 1) = W₂ (vec3 (-1) 0 1)
  h01 : W₁ (vec3 0 1 1) = W₂ (vec3 0 1 1)
  h0m1 : W₁ (vec3 0 (-1) 1) = W₂ (vec3 0 (-1) 1)
  h11 : W₁ (vec3 1 1 1) = W₂ (vec3 1 1 1)

/-- Nonvanishing conditions for the slice `w = 1` uniqueness theorem. -/
structure Slice1Nonvanishing {K : Type*} [CommRing K] (W : Vec3 → K) : Prop where
  slice0 : ∀ u v : ℤ, (u, v) ≠ (0, 0) → W (vec3 u v 0) ≠ 0
  h00 : W (vec3 0 0 1) ≠ 0
  h10 : W (vec3 1 0 1) ≠ 0
  hm10 : W (vec3 (-1) 0 1) ≠ 0
  h01 : W (vec3 0 1 1) ≠ 0
  h0m1 : W (vec3 0 (-1) 1) ≠ 0

/-- Congruence for `W` evaluated on coordinate triples with equal entries. -/
theorem W_vec3_congr {K : Type*} (W : Vec3 → K) {a b c a' b' c' : ℤ}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    W (vec3 a b c) = W (vec3 a' b' c') := by
  rw [ha, hb, hc]

theorem isEllipticNet_axis1 {K : Type*} [CommRing K] {W : Vec3 → K}
    (hW : IsEllipticNet W) :
    IsEllipticNet (fun n : ℤ => W (vec3 n 0 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hW.1
  · intro n
    have h := hW.2.1 (vec3 n 0 0)
    simpa using h
  · intro p q r s
    have h := hW.2.2 (vec3 p 0 0) (vec3 q 0 0) (vec3 r 0 0) (vec3 s 0 0)
    simpa [stangeExpr] using h

theorem isEllipticNet_axis2 {K : Type*} [CommRing K] {W : Vec3 → K}
    (hW : IsEllipticNet W) :
    IsEllipticNet (fun n : ℤ => W (vec3 0 n 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hW.1
  · intro n
    have h := hW.2.1 (vec3 0 n 0)
    simpa using h
  · intro p q r s
    have h := hW.2.2 (vec3 0 p 0) (vec3 0 q 0) (vec3 0 r 0) (vec3 0 s 0)
    simpa [stangeExpr] using h

theorem isEllipticNet_axis3 {K : Type*} [CommRing K] {W : Vec3 → K}
    (hW : IsEllipticNet W) :
    IsEllipticNet (fun n : ℤ => W (vec3 0 0 n)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hW.1
  · intro n
    have h := hW.2.1 (vec3 0 0 n)
    simpa using h
  · intro p q r s
    have h := hW.2.2 (vec3 0 0 p) (vec3 0 0 q) (vec3 0 0 r) (vec3 0 0 s)
    simpa [stangeExpr] using h

end Vec3Helpers

/-! ### 1.6 Rank-2 slice recurrences -/

section RankTwoLemmas

variable {K : Type*} [CommRing K]

/-- Raw Hirota bilinear relation on the rank-2 slice `w = 0` (Stange's `s = 0` relation). -/
theorem rank2_hirota_raw {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 (u + 1) v 0) * W (vec3 (u - 1) v 0) * W (vec3 0 1 0) * W (vec3 0 1 0)
    + W (vec3 1 1 0) * W (vec3 1 (-1) 0) * W (vec3 u v 0) * W (vec3 u v 0)
    + W (vec3 u (1 + v) 0) * W (vec3 (-u) (1 - v) 0) * W (vec3 1 0 0) * W (vec3 1 0 0) = 0 := by
  have h := hW.2.2 (vec3 u v 0) (vec3 1 0 0) (vec3 0 1 0) 0
  unfold stangeExpr at h
  simp at h ⊢
  exact h

/-- Hirota bilinear relation on the rank-2 slice `w = 0`:
`W(u+1,v) W(u-1,v) W(0,1)^2 + W(1,1) W(1,-1) W(u,v)^2
  = W(u,v+1) W(u,v-1) W(1,0)^2`. -/
theorem rank2_hirota {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 (u + 1) v 0) * W (vec3 (u - 1) v 0) * W (vec3 0 1 0) ^ 2
      + W (vec3 1 1 0) * W (vec3 1 (-1) 0) * W (vec3 u v 0) ^ 2
      = W (vec3 u (v + 1) 0) * W (vec3 u (v - 1) 0) * W (vec3 1 0 0) ^ 2 := by
  have raw := rank2_hirota_raw hW u v
  have e1 : W (vec3 u (v + 1) 0) = W (vec3 u (1 + v) 0) :=
    W_vec3_congr W rfl (by omega) rfl
  have e2 : W (vec3 (-u) (1 - v) 0) = -W (vec3 u (v - 1) 0) := by
    have h := hW.2.1 (vec3 u (v - 1) 0)
    have heq : -(vec3 u (v - 1) 0) = vec3 (-u) (1 - v) 0 := by
      apply vec3_ext <;> simp [vec3]
    rwa [heq] at h
  rw [← e1, e2] at raw
  linear_combination raw

/-- Raw vertical step recurrence for the column `u = 1`. -/
theorem w_step_v_at_one_raw {W : Vec3 → K} (hW : IsEllipticNet W) (v : ℤ) :
    W (vec3 1 (v + 1) 0) * W (vec3 0 (v - 1) 0) * W (vec3 1 (-1) 0) * W (vec3 0 (-1) 0)
    + W (vec3 1 0 0) * W (vec3 0 2 0) * W (vec3 1 v 0) * W (vec3 0 v 0)
    + W (vec3 1 (-1 + v) 0) * W (vec3 0 (-1 - v) 0) * W (vec3 1 1 0) * W (vec3 0 1 0) = 0 := by
  have h := hW.2.2 (vec3 0 v 0) (vec3 0 1 0) (vec3 0 (-1) 0) (vec3 1 0 0)
  unfold stangeExpr at h
  simp at h ⊢
  exact h

/-- Vertical step recurrence at `u = 1` (with oddness applied):
`W(1,v+1) W(0,v-1) W(1,-1) W(0,-1) + W(1,0) W(0,2) W(1,v) W(0,v)
  - W(1,v-1) W(0,v+1) W(1,1) W(0,1) = 0`. -/
theorem w_step_v_at_one {W : Vec3 → K} (hW : IsEllipticNet W) (v : ℤ) :
    W (vec3 1 (v + 1) 0) * W (vec3 0 (v - 1) 0) * W (vec3 1 (-1) 0) * W (vec3 0 (-1) 0)
    + W (vec3 1 0 0) * W (vec3 0 2 0) * W (vec3 1 v 0) * W (vec3 0 v 0)
    - W (vec3 1 (v - 1) 0) * W (vec3 0 (v + 1) 0) * W (vec3 1 1 0) * W (vec3 0 1 0) = 0 := by
  have raw := w_step_v_at_one_raw hW v
  have e1 : W (vec3 1 (v - 1) 0) = W (vec3 1 (-1 + v) 0) :=
    W_vec3_congr W rfl (by omega) rfl
  have e2 : W (vec3 0 (-1 - v) 0) = -W (vec3 0 (v + 1) 0) := by
    have h := hW.2.1 (vec3 0 (v + 1) 0)
    have heq : -(vec3 0 (v + 1) 0) = vec3 0 (-1 - v) 0 := by
      apply vec3_ext <;> simp [vec3]
      omega
    rwa [heq] at h
  rw [← e1, e2] at raw
  linear_combination raw

/-- Negative column step at `u = 1` from Hirota evaluated at `(0, -m)`. -/
theorem w_col_one_neg_step {W : Vec3 → K} (hW : IsEllipticNet W) (m : ℤ) :
    W (vec3 1 (-m) 0) * (W (vec3 1 m 0) * W (vec3 0 1 0) ^ 2)
      = W (vec3 1 1 0) * W (vec3 1 (-1) 0) * W (vec3 0 m 0) ^ 2
        - W (vec3 0 (1 - m) 0) * W (vec3 0 (-1 - m) 0) * W (vec3 1 0 0) ^ 2 := by
  have h := rank2_hirota hW 0 (-m)
  simp at h
  have hneg1 : W (vec3 (-1) (-m) 0) = -W (vec3 1 m 0) := by
    have h' := hW.2.1 (vec3 1 m 0)
    have heq : -(vec3 1 m 0) = vec3 (-1) (-m) 0 := by
      apply vec3_ext <;> simp [vec3]
    rwa [heq] at h'
  have hneg2 : W (vec3 0 (-m) 0) ^ 2 = W (vec3 0 m 0) ^ 2 := by
    have h' := hW.2.1 (vec3 0 m 0)
    have heq : -(vec3 0 m 0) = vec3 0 (-m) 0 := by
      apply vec3_ext <;> simp [vec3]
    rw [heq] at h'
    rw [h', neg_sq]
  have r1 : W (vec3 0 (-m + 1) 0) = W (vec3 0 (1 - m) 0) :=
    W_vec3_congr W rfl (by omega) rfl
  have r2 : W (vec3 0 (-m - 1) 0) = W (vec3 0 (-1 - m) 0) :=
    W_vec3_congr W rfl (by omega) rfl
  rw [hneg1, hneg2, r1, r2] at h
  linear_combination -h

/-- Row `u = 2` step from Hirota evaluated at `(1, v)`. -/
theorem w_row_two_step {W : Vec3 → K} (hW : IsEllipticNet W) (v : ℤ) :
    W (vec3 2 v 0) * (W (vec3 0 v 0) * W (vec3 0 1 0) ^ 2)
      = W (vec3 1 (v + 1) 0) * W (vec3 1 (v - 1) 0) * W (vec3 1 0 0) ^ 2
        - W (vec3 1 1 0) * W (vec3 1 (-1) 0) * W (vec3 1 v 0) ^ 2 := by
  have h := rank2_hirota hW 1 v
  have heq : (1 : ℤ) + 1 = 2 := by norm_num
  have heq2 : (1 : ℤ) - 1 = 0 := by norm_num
  rw [heq, heq2] at h
  linear_combination h

/-- General row step from Hirota evaluated at `(u, v)`. -/
theorem w_row_step {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 (u + 1) v 0) * (W (vec3 (u - 1) v 0) * W (vec3 0 1 0) ^ 2)
      = W (vec3 u (v + 1) 0) * W (vec3 u (v - 1) 0) * W (vec3 1 0 0) ^ 2
        - W (vec3 1 1 0) * W (vec3 1 (-1) 0) * W (vec3 u v 0) ^ 2 := by
  have h := rank2_hirota hW u v
  linear_combination h

end RankTwoLemmas

/-! ### 1.7 Slice `w = 1` recurrences -/

section SliceOneLemmas

variable {K : Type*} [CommRing K]

/-- General slice-Hirota relation relating slices `w = 1` and `w = 0`. -/
theorem slice1_hirota {W : Vec3 → K} (hW : IsEllipticNet W)
    (px py qx qy rx ry : ℤ) :
    W (vec3 (px + qx) (py + qy) 1) * W (vec3 (px - qx) (py - qy) 0) *
        W (vec3 rx ry 1) * W (vec3 rx ry 0) +
      W (vec3 (qx + rx) (qy + ry) 1) * W (vec3 (qx - rx) (qy - ry) 0) *
        W (vec3 px py 1) * W (vec3 px py 0) +
      W (vec3 (rx + px) (ry + py) 1) * W (vec3 (rx - px) (ry - py) 0) *
        W (vec3 qx qy 1) * W (vec3 qx qy 0) = 0 := by
  have h := hW.2.2 (vec3 px py 0) (vec3 qx qy 0) (vec3 rx ry 0) e3
  unfold stangeExpr at h
  simp only [e3, vec3_add, vec3_sub, add_zero] at h
  exact h

/-- Special slice-Hirota relation for `W(-1,1,1)`. -/
theorem slice1_rel_m11 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 (-1) 1 1) * W (vec3 (-1) (-1) 0) * W (vec3 1 0 1) * W (vec3 1 0 0)
    + W (vec3 1 1 1) * W (vec3 (-1) 1 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 0 0 1) * W (vec3 2 0 0) * W (vec3 0 1 1) * W (vec3 0 1 0) = 0 := by
  simpa using slice1_hirota hW (-1) 0 0 1 1 0

/-- Special slice-Hirota relation for `W(1,-1,1)`. -/
theorem slice1_rel_1m1 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 1 (-1) 1) * W (vec3 (-1) (-1) 0) * W (vec3 0 1 1) * W (vec3 0 1 0)
    + W (vec3 1 1 1) * W (vec3 1 (-1) 0) * W (vec3 0 (-1) 1) * W (vec3 0 (-1) 0)
    + W (vec3 0 0 1) * W (vec3 0 2 0) * W (vec3 1 0 1) * W (vec3 1 0 0) = 0 := by
  simpa using slice1_hirota hW 0 (-1) 1 0 0 1

/-- Special slice-Hirota relation for `W(2,0,1)`. -/
theorem slice1_rel_20 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 2 0 1) * W (vec3 0 2 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 0 (-1) 1) * W (vec3 2 (-1) 0) * W (vec3 1 1 1) * W (vec3 1 1 0)
    + W (vec3 0 1 1) * W (vec3 (-2) (-1) 0) * W (vec3 1 (-1) 1) * W (vec3 1 (-1) 0) = 0 := by
  simpa using slice1_hirota hW 1 1 1 (-1) (-1) 0

/-- Special slice-Hirota relation for `W(-2,0,1)`. -/
theorem slice1_rel_m20 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 (-2) 0 1) * W (vec3 0 (-2) 0) * W (vec3 1 0 1) * W (vec3 1 0 0)
    + W (vec3 0 1 1) * W (vec3 (-2) 1 0) * W (vec3 (-1) (-1) 1) * W (vec3 (-1) (-1) 0)
    + W (vec3 0 (-1) 1) * W (vec3 2 1 0) * W (vec3 (-1) 1 1) * W (vec3 (-1) 1 0) = 0 := by
  simpa using slice1_hirota hW (-1) (-1) (-1) 1 1 0

/-- Special slice-Hirota relation for `W(0,2,1)`. -/
theorem slice1_rel_02 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 0 0 1) * W (vec3 (-2) 0 0) * W (vec3 0 2 1) * W (vec3 0 2 0)
    + W (vec3 1 2 1) * W (vec3 1 (-2) 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 (-1) 2 1) * W (vec3 1 2 0) * W (vec3 1 0 1) * W (vec3 1 0 0) = 0 := by
  simpa using slice1_hirota hW (-1) 0 1 0 0 2

/-- Special slice-Hirota relation for `W(0,-2,1)`. -/
theorem slice1_rel_0m2 {W : Vec3 → K} (hW : IsEllipticNet W) :
    W (vec3 0 0 1) * W (vec3 (-2) 0 0) * W (vec3 0 (-2) 1) * W (vec3 0 (-2) 0)
    + W (vec3 1 (-2) 1) * W (vec3 1 2 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 (-1) (-2) 1) * W (vec3 1 (-2) 0) * W (vec3 1 0 1) * W (vec3 1 0 0) = 0 := by
  simpa using slice1_hirota hW (-1) 0 1 0 0 (-2)

/-- Raw horizontal step on slice `w = 1`. -/
theorem slice1_step_u_raw {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 (u + 1) v 1) * W (vec3 (u - 1) v 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 0 0 1) * W (vec3 2 0 0) * W (vec3 u v 1) * W (vec3 u v 0)
    + W (vec3 (-1 + u) v 1) * W (vec3 (-1 - u) (-v) 0) * W (vec3 1 0 1) * W (vec3 1 0 0) = 0 := by
  have h := hW.2.2 (vec3 u v 0) (vec3 1 0 0) (vec3 (-1) 0 0) e3
  unfold stangeExpr at h
  simp at h
  exact h

/-- Horizontal step on slice `w = 1` (with oddness applied). -/
theorem slice1_step_u {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 (u + 1) v 1) * W (vec3 (u - 1) v 0) * W (vec3 (-1) 0 1) * W (vec3 (-1) 0 0)
    + W (vec3 0 0 1) * W (vec3 2 0 0) * W (vec3 u v 1) * W (vec3 u v 0)
    - W (vec3 (u - 1) v 1) * W (vec3 (u + 1) v 0) * W (vec3 1 0 1) * W (vec3 1 0 0) = 0 := by
  have raw := slice1_step_u_raw hW u v
  have e0 : W (vec3 (u - 1) v 1) = W (vec3 (-1 + u) v 1) :=
    W_vec3_congr W (by omega) rfl rfl
  have e : W (vec3 (-1 - u) (-v) 0) = -W (vec3 (u + 1) v 0) := by
    have h := hW.2.1 (vec3 (u + 1) v 0)
    have heq : -(vec3 (u + 1) v 0) = vec3 (-1 - u) (-v) 0 := by
      apply vec3_ext <;> simp [vec3]
      omega
    rwa [heq] at h
  rw [← e0, e] at raw
  linear_combination raw

/-- Raw vertical step on slice `w = 1`. -/
theorem slice1_step_v_raw {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 u (v + 1) 1) * W (vec3 u (v - 1) 0) * W (vec3 0 (-1) 1) * W (vec3 0 (-1) 0)
    + W (vec3 0 0 1) * W (vec3 0 2 0) * W (vec3 u v 1) * W (vec3 u v 0)
    + W (vec3 u (-1 + v) 1) * W (vec3 (-u) (-1 - v) 0) * W (vec3 0 1 1) * W (vec3 0 1 0) = 0 := by
  have h := hW.2.2 (vec3 u v 0) (vec3 0 1 0) (vec3 0 (-1) 0) e3
  unfold stangeExpr at h
  simp at h
  exact h

/-- Vertical step on slice `w = 1` (with oddness applied). -/
theorem slice1_step_v {W : Vec3 → K} (hW : IsEllipticNet W) (u v : ℤ) :
    W (vec3 u (v + 1) 1) * W (vec3 u (v - 1) 0) * W (vec3 0 (-1) 1) * W (vec3 0 (-1) 0)
    + W (vec3 0 0 1) * W (vec3 0 2 0) * W (vec3 u v 1) * W (vec3 u v 0)
    - W (vec3 u (v - 1) 1) * W (vec3 u (v + 1) 0) * W (vec3 0 1 1) * W (vec3 0 1 0) = 0 := by
  have raw := slice1_step_v_raw hW u v
  have e0 : W (vec3 u (v - 1) 1) = W (vec3 u (-1 + v) 1) :=
    W_vec3_congr W rfl (by omega) rfl
  have e : W (vec3 (-u) (-1 - v) 0) = -W (vec3 u (v + 1) 0) := by
    have h := hW.2.1 (vec3 u (v + 1) 0)
    have heq : -(vec3 u (v + 1) 0) = vec3 (-u) (-1 - v) 0 := by
      apply vec3_ext <;> simp [vec3]
      omega
    rwa [heq] at h
  rw [← e0, e] at raw
  linear_combination raw

end SliceOneLemmas

/-! ## 2. Uniqueness of rank-3 elliptic nets -/

/-! ### 2.1 Rank-1 elliptic divisibility sequences -/

section RankOneEDSLemmas

variable {K : Type*} [CommRing K]

/-- Classic rank-1 EDS recurrence obtained from Stange's general recurrence at
`(p, q, r, s) = (m, n, 1, 0)`. -/
theorem eds_recurrence {W : ℤ → K} (hW : IsEllipticNet W) (m n : ℤ) :
    W (m + n) * W (m - n) * W 1 ^ 2 =
    W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2 := by
  have h := hW.2.2 m n 1 0
  unfold stangeExpr at h
  have hneg := hW.2.1
  simp only [add_zero, show (1 + m : ℤ) = m + 1 by ring,
    show (1 - m : ℤ) = -(m - 1) by ring, hneg] at h
  linear_combination h

/-- Odd doubling recurrence: `W(2k+1) W(1)^3 = W(k+2) W(k)^3 - W(k-1) W(k+1)^3`. -/
theorem eds_double_odd {W : ℤ → K} (hW : IsEllipticNet W) (k : ℤ) :
    W (2 * k + 1) * W 1 ^ 3 =
    W (k + 2) * W k ^ 3 - W (k - 1) * W (k + 1) ^ 3 := by
  have h := eds_recurrence hW (k + 1) k
  simp only [show k + 1 + k = 2 * k + 1 by ring,
    show k + 1 - k = 1 by ring,
    show k + 1 + 1 = k + 2 by ring,
    show k + 1 - 1 = k by ring] at h
  linear_combination h

/-- Even doubling recurrence:
`W(2k) W(2) W(1)^2 = W(k) (W(k+2) W(k-1)^2 - W(k-2) W(k+1)^2)`. -/
theorem eds_double_even {W : ℤ → K} (hW : IsEllipticNet W) (k : ℤ) :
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

end RankOneEDSLemmas

section Uniqueness

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **Rank-1 EDS uniqueness**: over any integral domain, a rank-1 elliptic net is
determined by its values at `1, 2, 3, 4` (with `W 1 ≠ 0` and `W 2 ≠ 0`). -/
theorem rank1_eds_unique {W₁ W₂ : ℤ → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h1 : W₁ 1 = W₂ 1) (h2 : W₁ 2 = W₂ 2)
    (h3 : W₁ 3 = W₂ 3) (h4 : W₁ 4 = W₂ 4)
    (hW1 : W₁ 1 ≠ 0) (hW2 : W₁ 2 ≠ 0) :
    ∀ n : ℤ, W₁ n = W₂ n := by
  have hpos : ∀ n : ℕ, W₁ (n : ℤ) = W₂ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | _ | _ | m
      · simp [h₁.1, h₂.1]
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · rw [show m + 1 + 1 + 1 + 1 + 1 = m + 5 by omega]
        have hIH : ∀ j : ℤ, 0 ≤ j → j < ((m + 5 : ℕ) : ℤ) → W₁ j = W₂ j := by
          intro j hj0 hjn
          have hjlt : j.toNat < m + 5 := by omega
          have hcast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
          have := ih j.toNat hjlt
          simpa [hcast] using this
        have hn5 : ((m + 5 : ℕ) : ℤ) = (m : ℤ) + 5 := by push_cast; ring
        rw [hn5] at hIH
        cases Nat.mod_two_eq_zero_or_one (m + 5) with
        | inl hpar =>
          have h2k : ((m + 5 : ℕ) : ℤ) = 2 * (((m + 5) / 2 : ℕ) : ℤ) := by
            have : (m + 5) = 2 * ((m + 5) / 2) := by omega
            exact_mod_cast this
          set k : ℤ := (((m + 5) / 2 : ℕ) : ℤ) with hkdef
          have hk3 : 3 ≤ k := by omega
          have e1 := eds_double_even h₁ k
          have e2 := eds_double_even h₂ k
          have hk : W₁ k = W₂ k := hIH k (by omega) (by omega)
          have hk1 : W₁ (k + 1) = W₂ (k + 1) := hIH (k + 1) (by omega) (by omega)
          have hk2 : W₁ (k + 2) = W₂ (k + 2) := hIH (k + 2) (by omega) (by omega)
          have hkm1 : W₁ (k - 1) = W₂ (k - 1) := hIH (k - 1) (by omega) (by omega)
          have hkm2 : W₁ (k - 2) = W₂ (k - 2) := hIH (k - 2) (by omega) (by omega)
          have hrhs :
              W₁ k * (W₁ (k + 2) * W₁ (k - 1) ^ 2 - W₁ (k - 2) * W₁ (k + 1) ^ 2) =
              W₂ k * (W₂ (k + 2) * W₂ (k - 1) ^ 2 - W₂ (k - 2) * W₂ (k + 1) ^ 2) := by
            rw [hk, hk1, hk2, hkm1, hkm2]
          have hprod : W₁ (2 * k) * W₁ 2 * W₁ 1 ^ 2 = W₂ (2 * k) * W₂ 2 * W₂ 1 ^ 2 := by
            rw [e1, e2, hrhs]
          have hcoef : W₁ 2 * W₁ 1 ^ 2 ≠ 0 := mul_ne_zero hW2 (pow_ne_zero 2 hW1)
          have hne : (W₁ (2 * k) - W₂ (2 * k)) * (W₁ 2 * W₁ 1 ^ 2) = 0 := by
            calc (W₁ (2 * k) - W₂ (2 * k)) * (W₁ 2 * W₁ 1 ^ 2)
                = W₁ (2 * k) * W₁ 2 * W₁ 1 ^ 2 - W₂ (2 * k) * W₂ 2 * W₂ 1 ^ 2 := by
                    rw [h2, h1]; ring
              _ = 0 := sub_eq_zero.mpr hprod
          have heq : W₁ (2 * k) = W₂ (2 * k) := by
            exact sub_eq_zero.mp ((mul_eq_zero.mp hne).resolve_right hcoef)
          rw [h2k]
          exact heq
        | inr hpar =>
          have h2k1 : ((m + 5 : ℕ) : ℤ) = 2 * (((m + 5) / 2 : ℕ) : ℤ) + 1 := by
            have : (m + 5) = 2 * ((m + 5) / 2) + 1 := by omega
            exact_mod_cast this
          set k : ℤ := (((m + 5) / 2 : ℕ) : ℤ) with hkdef
          have hk2 : 2 ≤ k := by omega
          have e1 := eds_double_odd h₁ k
          have e2 := eds_double_odd h₂ k
          have hk : W₁ k = W₂ k := hIH k (by omega) (by omega)
          have hk1 : W₁ (k + 1) = W₂ (k + 1) := hIH (k + 1) (by omega) (by omega)
          have hk2' : W₁ (k + 2) = W₂ (k + 2) := hIH (k + 2) (by omega) (by omega)
          have hkm1 : W₁ (k - 1) = W₂ (k - 1) := hIH (k - 1) (by omega) (by omega)
          have hrhs :
              W₁ (k + 2) * W₁ k ^ 3 - W₁ (k - 1) * W₁ (k + 1) ^ 3 =
              W₂ (k + 2) * W₂ k ^ 3 - W₂ (k - 1) * W₂ (k + 1) ^ 3 := by
            rw [hk, hk1, hk2', hkm1]
          have hprod : W₁ (2 * k + 1) * W₁ 1 ^ 3 = W₂ (2 * k + 1) * W₂ 1 ^ 3 := by
            rw [e1, e2, hrhs]
          have hcoef : W₁ 1 ^ 3 ≠ 0 := pow_ne_zero 3 hW1
          have hne : (W₁ (2 * k + 1) - W₂ (2 * k + 1)) * W₁ 1 ^ 3 = 0 := by
            calc (W₁ (2 * k + 1) - W₂ (2 * k + 1)) * W₁ 1 ^ 3
                = W₁ (2 * k + 1) * W₁ 1 ^ 3 - W₂ (2 * k + 1) * W₂ 1 ^ 3 := by
                    rw [h1]; ring
              _ = 0 := sub_eq_zero.mpr hprod
          have heq : W₁ (2 * k + 1) = W₂ (2 * k + 1) := by
            exact sub_eq_zero.mp ((mul_eq_zero.mp hne).resolve_right hcoef)
          rw [h2k1]
          exact heq
  intro n
  by_cases hn : 0 ≤ n
  · have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    simpa [hcast] using hpos n.toNat
  · have hposneg : 0 < -n := by omega
    have hcast : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg hposneg.le
    have heq : W₁ (-n) = W₂ (-n) := by
      simpa [hcast] using hpos (-n).toNat
    have h1' := h₁.2.1 (-n)
    have h2' := h₂.2.1 (-n)
    rw [neg_neg] at h1' h2'
    have : -W₁ (-n) = -W₂ (-n) := congrArg Neg.neg heq
    linear_combination h1' - h2' + this

/-- **Rank-2 slice uniqueness**: two rank-3 elliptic nets over an integral domain which
agree on the canonical rank-2 initial values and are nonvanishing on the nonzero
rank-2 lattice points agree on the entire slice `w = 0`. -/
theorem rank2_slice_unique {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (hbase : Rank2BasisAgreement W₁ W₂)
    (hne : ∀ u v : ℤ, (u, v) ≠ (0, 0) → W₁ (vec3 u v 0) ≠ 0) :
    ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0) := by
  have haxis1 : ∀ n : ℤ, W₁ (vec3 n 0 0) = W₂ (vec3 n 0 0) :=
    rank1_eds_unique (isEllipticNet_axis1 h₁) (isEllipticNet_axis1 h₂)
      hbase.one_e1 hbase.two_e1 hbase.three_e1 hbase.four_e1
      (hne 1 0 (by norm_num)) (hne 2 0 (by norm_num))
  have haxis2 : ∀ n : ℤ, W₁ (vec3 0 n 0) = W₂ (vec3 0 n 0) :=
    rank1_eds_unique (isEllipticNet_axis2 h₁) (isEllipticNet_axis2 h₂)
      hbase.one_e2 hbase.two_e2 hbase.three_e2 hbase.four_e2
      (hne 0 1 (by norm_num)) (hne 0 2 (by norm_num))
  have hcol_pos : ∀ n : ℕ, 1 ≤ n → W₁ (vec3 1 (n : ℤ) 0) = W₂ (vec3 1 (n : ℤ) 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | _ | m
      · omega
      · simpa using hbase.e1_add_e2
      · simpa using hbase.e1_add_two_e2
      · let k : ℤ := ((m + 2 : ℕ) : ℤ)
        have hk2 : 2 ≤ k := by simp [k]
        have h1eq := w_step_v_at_one h₁ k
        have h2eq := w_step_v_at_one h₂ k
        have hk_eq : W₁ (vec3 1 k 0) = W₂ (vec3 1 k 0) := by
          have := ih (m + 2) (by omega) (by omega)
          simpa [k] using this
        have hkm1_eq : W₁ (vec3 1 (k - 1) 0) = W₂ (vec3 1 (k - 1) 0) := by
          have hcast : k - 1 = ((m + 1 : ℕ) : ℤ) := by simp [k]; ring
          rw [hcast]
          have := ih (m + 1) (by omega) (by omega)
          simpa using this
        have h2eq' := h2eq
        rw [← haxis2 (k - 1), ← hbase.e1_sub_e2, ← haxis2 (-1), ← haxis1 1,
          ← haxis2 2, ← hk_eq, ← haxis2 k, ← hkm1_eq, ← haxis2 (k + 1),
          ← hbase.e1_add_e2, ← haxis2 1] at h2eq'
        have hdiff : (W₁ (vec3 1 (k + 1) 0) - W₂ (vec3 1 (k + 1) 0)) *
            (W₁ (vec3 0 (k - 1) 0) * W₁ (vec3 1 (-1) 0) * W₁ (vec3 0 (-1) 0)) = 0 := by
          linear_combination h1eq - h2eq'
        have hden : W₁ (vec3 0 (k - 1) 0) * W₁ (vec3 1 (-1) 0) * W₁ (vec3 0 (-1) 0) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
          · refine hne 0 (k - 1) ?_
            intro hp
            have := congrArg Prod.snd hp
            simp at this
            omega
          · exact hne 1 (-1) (by norm_num)
          · exact hne 0 (-1) (by norm_num)
        have heq_k : W₁ (vec3 1 (k + 1) 0) = W₂ (vec3 1 (k + 1) 0) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
        have hcast : k + 1 = ((m + 3 : ℕ) : ℤ) := by simp [k]; ring
        rw [hcast] at heq_k
        exact heq_k
  have hcol1 : ∀ v : ℤ, W₁ (vec3 1 v 0) = W₂ (vec3 1 v 0) := by
    intro v
    by_cases hv : 1 ≤ v
    · have hcast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (by omega)
      have := hcol_pos v.toNat (by omega)
      simpa [hcast] using this
    · by_cases hv0 : v = 0
      · subst hv0
        simpa using haxis1 1
      · by_cases hvm1 : v = -1
        · subst hvm1
          simpa using hbase.e1_sub_e2
        · have hvle : v ≤ -2 := by omega
          let m : ℤ := -v
          have hm2 : 2 ≤ m := by simp [m]; omega
          have hmcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
          have hm_eq : W₁ (vec3 1 m 0) = W₂ (vec3 1 m 0) := by
            have := hcol_pos m.toNat (by omega)
            simpa [hmcast] using this
          have h1eq := w_col_one_neg_step h₁ m
          have h2eq := w_col_one_neg_step h₂ m
          have h2eq' := h2eq
          rw [← hm_eq, ← haxis2 1, ← hbase.e1_add_e2, ← hbase.e1_sub_e2,
            ← haxis2 m, ← haxis2 (1 - m), ← haxis2 (-1 - m), ← haxis1 1] at h2eq'
          have hdiff : (W₁ (vec3 1 (-m) 0) - W₂ (vec3 1 (-m) 0)) *
              (W₁ (vec3 1 m 0) * W₁ (vec3 0 1 0) ^ 2) = 0 := by
            linear_combination h1eq - h2eq'
          have hden : W₁ (vec3 1 m 0) * W₁ (vec3 0 1 0) ^ 2 ≠ 0 := by
            refine mul_ne_zero ?_ (pow_ne_zero 2 (hne 0 1 (by norm_num)))
            refine hne 1 m ?_
            intro hp
            have := congrArg Prod.snd hp
            simp at this
            omega
          have heq_m : W₁ (vec3 1 (-m) 0) = W₂ (vec3 1 (-m) 0) :=
            sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
          have hnegm : -m = v := by simp [m]
          rwa [hnegm] at heq_m
  have hrow2 : ∀ v : ℤ, W₁ (vec3 2 v 0) = W₂ (vec3 2 v 0) := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      simpa using haxis1 2
    · have h1eq := w_row_two_step h₁ v
      have h2eq := w_row_two_step h₂ v
      have hvne : ((0 : ℤ), v) ≠ (0, 0) := by
        intro hp
        exact hv0 (congrArg Prod.snd hp)
      have h2eq' := h2eq
      rw [← haxis2 v, ← haxis2 1, ← hcol1 (v + 1), ← hcol1 (v - 1), ← haxis1 1,
        ← hbase.e1_add_e2, ← hbase.e1_sub_e2, ← hcol1 v] at h2eq'
      have hdiff : (W₁ (vec3 2 v 0) - W₂ (vec3 2 v 0)) *
          (W₁ (vec3 0 v 0) * W₁ (vec3 0 1 0) ^ 2) = 0 := by
        linear_combination h1eq - h2eq'
      have hden : W₁ (vec3 0 v 0) * W₁ (vec3 0 1 0) ^ 2 ≠ 0 :=
        mul_ne_zero (hne 0 v hvne) (pow_ne_zero 2 (hne 0 1 (by norm_num)))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
  have hrows : ∀ n : ℕ, 2 ≤ n → ∀ v : ℤ,
      W₁ (vec3 (n : ℤ) v 0) = W₂ (vec3 (n : ℤ) v 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hn2 : n = 2
      · subst hn2
        exact hrow2
      · have hn3 : 3 ≤ n := by omega
        have hrow_m : ∀ m : ℕ, 1 ≤ m → m < n → ∀ v' : ℤ,
            W₁ (vec3 (m : ℤ) v' 0) = W₂ (vec3 (m : ℤ) v' 0) := by
          intro m hm1 hmn v'
          by_cases hm_eq1 : m = 1
          · subst hm_eq1
            simpa using hcol1 v'
          · have hm2 : 2 ≤ m := by omega
            exact ih m hmn hm2 v'
        intro v
        let u : ℤ := (n : ℤ) - 1
        have hu1 : u + 1 = (n : ℤ) := by simp [u]
        have hu_cast : u = ((n - 1 : ℕ) : ℤ) := by
          dsimp only [u]
          omega
        have hum1_cast : u - 1 = ((n - 2 : ℕ) : ℤ) := by
          dsimp only [u]
          omega
        have h1eq := w_row_step h₁ u v
        have h2eq := w_row_step h₂ u v
        rw [hu1, hum1_cast, hu_cast] at h1eq h2eq
        have h2eq' := h2eq
        rw [← hrow_m (n - 2) (by omega) (by omega) v, ← haxis2 1,
          ← hrow_m (n - 1) (by omega) (by omega) (v + 1),
          ← hrow_m (n - 1) (by omega) (by omega) (v - 1),
          ← haxis1 1, ← hbase.e1_add_e2, ← hbase.e1_sub_e2,
          ← hrow_m (n - 1) (by omega) (by omega) v] at h2eq'
        have hdiff : (W₁ (vec3 (n : ℤ) v 0) - W₂ (vec3 (n : ℤ) v 0)) *
            (W₁ (vec3 ((n - 2 : ℕ) : ℤ) v 0) * W₁ (vec3 0 1 0) ^ 2) = 0 := by
          linear_combination h1eq - h2eq'
        have hden : W₁ (vec3 ((n - 2 : ℕ) : ℤ) v 0) * W₁ (vec3 0 1 0) ^ 2 ≠ 0 := by
          refine mul_ne_zero ?_ (pow_ne_zero 2 (hne 0 1 (by norm_num)))
          refine hne ((n - 2 : ℕ) : ℤ) v ?_
          intro hp
          have hfst : ((n - 2 : ℕ) : ℤ) = 0 := congrArg Prod.fst hp
          have hnat : ((n - 2 : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast (show n - 2 ≠ 0 by omega)
          exact hnat hfst
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
  intro u v
  by_cases hu2 : 2 ≤ u
  · have hcast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have := hrows u.toNat (by omega) v
    simpa [hcast] using this
  · by_cases hu1 : u = 1
    · subst hu1
      simpa using hcol1 v
    · by_cases hu0 : u = 0
      · subst hu0
        simpa using haxis2 v
      · have hpos_eq : W₁ (vec3 (-u) (-v) 0) = W₂ (vec3 (-u) (-v) 0) := by
          by_cases hum1 : -u = 1
          · have hrew : vec3 (-u) (-v) 0 = vec3 1 (-v) 0 := by rw [hum1]
            rw [hrew]
            exact hcol1 (-v)
          · have hge2 : 2 ≤ -u := by omega
            have hcast : (((-u).toNat : ℕ) : ℤ) = -u := Int.toNat_of_nonneg (by omega)
            have := hrows (-u).toNat (by omega) (-v)
            simpa [hcast] using this
        have hnegvec : -(vec3 u v 0) = vec3 (-u) (-v) 0 := by
          apply vec3_ext <;> simp [vec3]
        have hodd1 := h₁.2.1 (vec3 u v 0)
        have hodd2 := h₂.2.1 (vec3 u v 0)
        rw [hnegvec] at hodd1 hodd2
        linear_combination hodd1 - hodd2 - hpos_eq

/-! ### 2.3 Slice-one uniqueness -/

/-- Horizontal slice-`w = 1` step, solving forward for `W(u+1,v,1)`. -/
private theorem slice1_step_u_forward {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) {u v : ℤ}
    (hu : W₁ (vec3 u v 1) = W₂ (vec3 u v 1))
    (hum : W₁ (vec3 (u - 1) v 1) = W₂ (vec3 (u - 1) v 1))
    (hden : W₁ (vec3 (u - 1) v 0) * W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0) ≠ 0) :
    W₁ (vec3 (u + 1) v 1) = W₂ (vec3 (u + 1) v 1) := by
  have e1 := slice1_step_u h₁ u v
  have e2 := slice1_step_u h₂ u v
  simp only [← h0] at e2
  rw [← hs.hm10, ← hs.h00, ← hs.h10, ← hu, ← hum] at e2
  have hdiff : (W₁ (vec3 (u + 1) v 1) - W₂ (vec3 (u + 1) v 1)) *
      (W₁ (vec3 (u - 1) v 0) * W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0)) = 0 := by
    linear_combination e1 - e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Horizontal slice-`w = 1` step, solving backward for `W(u-1,v,1)`. -/
private theorem slice1_step_u_backward {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) {u v : ℤ}
    (hup : W₁ (vec3 (u + 1) v 1) = W₂ (vec3 (u + 1) v 1))
    (hu : W₁ (vec3 u v 1) = W₂ (vec3 u v 1))
    (hden : W₁ (vec3 (u + 1) v 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0) :
    W₁ (vec3 (u - 1) v 1) = W₂ (vec3 (u - 1) v 1) := by
  have e1 := slice1_step_u h₁ u v
  have e2 := slice1_step_u h₂ u v
  simp only [← h0] at e2
  rw [← hs.hm10, ← hs.h00, ← hs.h10, ← hup, ← hu] at e2
  have hdiff : (W₁ (vec3 (u - 1) v 1) - W₂ (vec3 (u - 1) v 1)) *
      (W₁ (vec3 (u + 1) v 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0)) = 0 := by
    linear_combination -(e1 - e2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Vertical slice-`w = 1` step, solving forward for `W(u,v+1,1)`. -/
private theorem slice1_step_v_forward {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) {u v : ℤ}
    (hv : W₁ (vec3 u v 1) = W₂ (vec3 u v 1))
    (hvm : W₁ (vec3 u (v - 1) 1) = W₂ (vec3 u (v - 1) 1))
    (hden : W₁ (vec3 u (v - 1) 0) * W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0) ≠ 0) :
    W₁ (vec3 u (v + 1) 1) = W₂ (vec3 u (v + 1) 1) := by
  have e1 := slice1_step_v h₁ u v
  have e2 := slice1_step_v h₂ u v
  simp only [← h0] at e2
  rw [← hs.h0m1, ← hs.h00, ← hs.h01, ← hv, ← hvm] at e2
  have hdiff : (W₁ (vec3 u (v + 1) 1) - W₂ (vec3 u (v + 1) 1)) *
      (W₁ (vec3 u (v - 1) 0) * W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0)) = 0 := by
    linear_combination e1 - e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Vertical slice-`w = 1` step, solving backward for `W(u,v-1,1)`. -/
private theorem slice1_step_v_backward {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) {u v : ℤ}
    (hvp : W₁ (vec3 u (v + 1) 1) = W₂ (vec3 u (v + 1) 1))
    (hv : W₁ (vec3 u v 1) = W₂ (vec3 u v 1))
    (hden : W₁ (vec3 u (v + 1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0) :
    W₁ (vec3 u (v - 1) 1) = W₂ (vec3 u (v - 1) 1) := by
  have e1 := slice1_step_v h₁ u v
  have e2 := slice1_step_v h₂ u v
  simp only [← h0] at e2
  rw [← hs.h0m1, ← hs.h00, ← hs.h01, ← hvp, ← hv] at e2
  have hdiff : (W₁ (vec3 u (v - 1) 1) - W₂ (vec3 u (v - 1) 1)) *
      (W₁ (vec3 u (v + 1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0)) = 0 := by
    linear_combination -(e1 - e2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_m11` determines `W(-1,1,1)`. -/
private theorem slice1_rel_m11_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 (-1) 1 1) = W₂ (vec3 (-1) 1 1) := by
  have e1 := slice1_rel_m11 h₁
  have e2 := slice1_rel_m11 h₂
  simp only [← h0] at e2
  rw [← hs.h10, ← hs.hm10, ← hs.h01, ← hs.h00, ← hs.h11] at e2
  have hdiff : (W₁ (vec3 (-1) 1 1) - W₂ (vec3 (-1) 1 1)) *
      (W₁ (vec3 (-1) (-1) 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 (-1) (-1) 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne.slice0 (-1) (-1) (by norm_num)) hne.h10)
      (hne.slice0 1 0 (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_1m1` determines `W(1,-1,1)`. -/
private theorem slice1_rel_1m1_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂) (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 1 (-1) 1) = W₂ (vec3 1 (-1) 1) := by
  have e1 := slice1_rel_1m1 h₁
  have e2 := slice1_rel_1m1 h₂
  simp only [← h0] at e2
  rw [← hs.h01, ← hs.h11, ← hs.h0m1, ← hs.h00, ← hs.h10] at e2
  have hdiff : (W₁ (vec3 1 (-1) 1) - W₂ (vec3 1 (-1) 1)) *
      (W₁ (vec3 (-1) (-1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 (-1) (-1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne.slice0 (-1) (-1) (by norm_num)) hne.h01)
      (hne.slice0 0 1 (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_20` determines `W(2,0,1)`. -/
private theorem slice1_rel_20_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂)
    (h1m1 : W₁ (vec3 1 (-1) 1) = W₂ (vec3 1 (-1) 1))
    (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 2 0 1) = W₂ (vec3 2 0 1) := by
  have e1 := slice1_rel_20 h₁
  have e2 := slice1_rel_20 h₂
  simp only [← h0] at e2
  rw [← hs.hm10, ← hs.h0m1, ← hs.h11, ← hs.h01, ← h1m1] at e2
  have hdiff : (W₁ (vec3 2 0 1) - W₂ (vec3 2 0 1)) *
      (W₁ (vec3 0 2 0) * W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 0 2 0) * W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne.slice0 0 2 (by norm_num)) hne.hm10)
      (hne.slice0 (-1) 0 (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_m20` determines `W(-2,0,1)`. -/
private theorem slice1_rel_m20_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂)
    (hm1m1 : W₁ (vec3 (-1) (-1) 1) = W₂ (vec3 (-1) (-1) 1))
    (hm11 : W₁ (vec3 (-1) 1 1) = W₂ (vec3 (-1) 1 1))
    (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 (-2) 0 1) = W₂ (vec3 (-2) 0 1) := by
  have e1 := slice1_rel_m20 h₁
  have e2 := slice1_rel_m20 h₂
  simp only [← h0] at e2
  rw [← hs.h01, ← hs.h0m1, ← hs.h10, ← hm1m1, ← hm11] at e2
  have hdiff : (W₁ (vec3 (-2) 0 1) - W₂ (vec3 (-2) 0 1)) *
      (W₁ (vec3 0 (-2) 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 0 (-2) 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne.slice0 0 (-2) (by norm_num)) hne.h10)
      (hne.slice0 1 0 (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_02` determines `W(0,2,1)`. -/
private theorem slice1_rel_02_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂)
    (h12 : W₁ (vec3 1 2 1) = W₂ (vec3 1 2 1))
    (hm12 : W₁ (vec3 (-1) 2 1) = W₂ (vec3 (-1) 2 1))
    (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 0 2 1) = W₂ (vec3 0 2 1) := by
  have e1 := slice1_rel_02 h₁
  have e2 := slice1_rel_02 h₂
  simp only [← h0] at e2
  rw [← hs.hm10, ← hs.h10, ← hs.h00, ← h12, ← hm12] at e2
  have hdiff : (W₁ (vec3 0 2 1) - W₂ (vec3 0 2 1)) *
      (W₁ (vec3 0 0 1) * W₁ (vec3 (-2) 0 0) * W₁ (vec3 0 2 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 0 0 1) * W₁ (vec3 (-2) 0 0) * W₁ (vec3 0 2 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne.h00 (hne.slice0 (-2) 0 (by norm_num)))
      (hne.slice0 0 2 (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- Slice-Hirota relation `slice1_rel_0m2` determines `W(0,-2,1)`. -/
private theorem slice1_rel_0m2_eq {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0))
    (hs : Slice1InitialAgreement W₁ W₂)
    (h1m2 : W₁ (vec3 1 (-2) 1) = W₂ (vec3 1 (-2) 1))
    (hm1m2 : W₁ (vec3 (-1) (-2) 1) = W₂ (vec3 (-1) (-2) 1))
    (hne : Slice1Nonvanishing W₁) :
    W₁ (vec3 0 (-2) 1) = W₂ (vec3 0 (-2) 1) := by
  have e1 := slice1_rel_0m2 h₁
  have e2 := slice1_rel_0m2 h₂
  simp only [← h0] at e2
  rw [← hs.hm10, ← hs.h10, ← hs.h00, ← h1m2, ← hm1m2] at e2
  have hdiff : (W₁ (vec3 0 (-2) 1) - W₂ (vec3 0 (-2) 1)) *
      (W₁ (vec3 0 0 1) * W₁ (vec3 (-2) 0 0) * W₁ (vec3 0 (-2) 0)) = 0 := by
    linear_combination e1 - e2
  have hden : W₁ (vec3 0 0 1) * W₁ (vec3 (-2) 0 0) * W₁ (vec3 0 (-2) 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne.h00 (hne.slice0 (-2) 0 (by norm_num)))
      (hne.slice0 0 (-2) (by norm_num))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)

/-- **Slice-one uniqueness for rank-3 elliptic nets**: over an integral domain, two
elliptic nets agreeing on the rank-2 basis and on the six slice-`w = 1` initial values,
with the first net nonvanishing on the required slice values, agree on the entire
slice `w = 1`. -/
theorem rank3_elliptic_net_unique_slice_one {W₁ W₂ : Vec3 → K}
    (h₁ : IsEllipticNet W₁) (h₂ : IsEllipticNet W₂)
    (hbase : Rank2BasisAgreement W₁ W₂)
    (hslice : Slice1InitialAgreement W₁ W₂)
    (hne : Slice1Nonvanishing W₁) :
    ∀ u v : ℤ, W₁ (vec3 u v 1) = W₂ (vec3 u v 1) := by
  have h0 : ∀ u v : ℤ, W₁ (vec3 u v 0) = W₂ (vec3 u v 0) :=
    rank2_slice_unique h₁ h₂ hbase hne.slice0
  have h00 := hslice.h00
  have h10 := hslice.h10
  have hm10 := hslice.hm10
  have h01 := hslice.h01
  have h0m1 := hslice.h0m1
  have h11 := hslice.h11
  -- Single-point equalities needed to launch the inductions.
  have hm11 : W₁ (vec3 (-1) 1 1) = W₂ (vec3 (-1) 1 1) :=
    slice1_rel_m11_eq h₁ h₂ h0 hslice hne
  have h1m1 : W₁ (vec3 1 (-1) 1) = W₂ (vec3 1 (-1) 1) :=
    slice1_rel_1m1_eq h₁ h₂ h0 hslice hne
  have hm1m1 : W₁ (vec3 (-1) (-1) 1) = W₂ (vec3 (-1) (-1) 1) := by
    have hup : W₁ (vec3 ((0 : ℤ) + 1) (-1) 1) = W₂ (vec3 ((0 : ℤ) + 1) (-1) 1) := by
      simpa using h1m1
    have hu : W₁ (vec3 (0 : ℤ) (-1) 1) = W₂ (vec3 (0 : ℤ) (-1) 1) := by
      simpa using h0m1
    have hden : W₁ (vec3 ((0 : ℤ) + 1) (-1) 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hne.slice0 1 (-1) (by norm_num)) hne.h10)
        (hne.slice0 1 0 (by norm_num))
    have hstep := slice1_step_u_backward h₁ h₂ h0 hslice (u := (0 : ℤ)) (v := -1) hup hu hden
    simpa using hstep
  have h12 : W₁ (vec3 1 2 1) = W₂ (vec3 1 2 1) := by
    have hv : W₁ (vec3 1 (1 : ℤ) 1) = W₂ (vec3 1 (1 : ℤ) 1) := by simpa using h11
    have hvm : W₁ (vec3 1 ((1 : ℤ) - 1) 1) = W₂ (vec3 1 ((1 : ℤ) - 1) 1) := by
      simpa using h10
    have hden : W₁ (vec3 1 ((1 : ℤ) - 1) 0) * W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hne.slice0 1 0 (by norm_num)) hne.h0m1)
        (hne.slice0 0 (-1) (by norm_num))
    have hstep := slice1_step_v_forward h₁ h₂ h0 hslice (u := 1) (v := (1 : ℤ)) hv hvm hden
    simpa using hstep
  have h1m2 : W₁ (vec3 1 (-2) 1) = W₂ (vec3 1 (-2) 1) := by
    have hvp : W₁ (vec3 1 ((-1 : ℤ) + 1) 1) = W₂ (vec3 1 ((-1 : ℤ) + 1) 1) := by
      simpa using h10
    have hv : W₁ (vec3 1 (-1 : ℤ) 1) = W₂ (vec3 1 (-1 : ℤ) 1) := by simpa using h1m1
    have hden : W₁ (vec3 1 ((-1 : ℤ) + 1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hne.slice0 1 0 (by norm_num)) hne.h01)
        (hne.slice0 0 1 (by norm_num))
    have hstep := slice1_step_v_backward h₁ h₂ h0 hslice (u := 1) (v := (-1 : ℤ)) hvp hv hden
    simpa using hstep
  have hm12 : W₁ (vec3 (-1) 2 1) = W₂ (vec3 (-1) 2 1) := by
    have hv : W₁ (vec3 (-1) (1 : ℤ) 1) = W₂ (vec3 (-1) (1 : ℤ) 1) := by simpa using hm11
    have hvm : W₁ (vec3 (-1) ((1 : ℤ) - 1) 1) = W₂ (vec3 (-1) ((1 : ℤ) - 1) 1) := by
      simpa using hm10
    have hden : W₁ (vec3 (-1) ((1 : ℤ) - 1) 0) * W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hne.slice0 (-1) 0 (by norm_num)) hne.h0m1)
        (hne.slice0 0 (-1) (by norm_num))
    have hstep := slice1_step_v_forward h₁ h₂ h0 hslice (u := -1) (v := (1 : ℤ)) hv hvm hden
    simpa using hstep
  have hm1m2 : W₁ (vec3 (-1) (-2) 1) = W₂ (vec3 (-1) (-2) 1) := by
    have hvp : W₁ (vec3 (-1) ((-1 : ℤ) + 1) 1) = W₂ (vec3 (-1) ((-1 : ℤ) + 1) 1) := by
      simpa using hm10
    have hv : W₁ (vec3 (-1) (-1 : ℤ) 1) = W₂ (vec3 (-1) (-1 : ℤ) 1) := by simpa using hm1m1
    have hden : W₁ (vec3 (-1) ((-1 : ℤ) + 1) 0) * W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hne.slice0 (-1) 0 (by norm_num)) hne.h01)
        (hne.slice0 0 1 (by norm_num))
    have hstep := slice1_step_v_backward h₁ h₂ h0 hslice (u := -1) (v := (-1 : ℤ)) hvp hv hden
    simpa using hstep
  have h20 : W₁ (vec3 2 0 1) = W₂ (vec3 2 0 1) :=
    slice1_rel_20_eq h₁ h₂ h0 hslice h1m1 hne
  have hm20 : W₁ (vec3 (-2) 0 1) = W₂ (vec3 (-2) 0 1) :=
    slice1_rel_m20_eq h₁ h₂ h0 hslice hm1m1 hm11 hne
  have h02 : W₁ (vec3 0 2 1) = W₂ (vec3 0 2 1) :=
    slice1_rel_02_eq h₁ h₂ h0 hslice h12 hm12 hne
  have h0m2 : W₁ (vec3 0 (-2) 1) = W₂ (vec3 0 (-2) 1) :=
    slice1_rel_0m2_eq h₁ h₂ h0 hslice h1m2 hm1m2 hne
  -- Column `u = 0`: forward and backward inductions.
  have hcol0_pos : ∀ n : ℕ, W₁ (vec3 0 (n : ℤ) 1) = W₂ (vec3 0 (n : ℤ) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | m
      · simpa using h00
      · simpa using h01
      · simpa using h02
      · have h1 : W₁ (vec3 0 ((m + 2 : ℕ) : ℤ) 1) = W₂ (vec3 0 ((m + 2 : ℕ) : ℤ) 1) :=
          ih (m + 2) (by omega)
        have h2 : W₁ (vec3 0 (((m + 2 : ℕ) : ℤ) - 1) 1) =
            W₂ (vec3 0 (((m + 2 : ℕ) : ℤ) - 1) 1) := by
          have hcast : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          exact ih (m + 1) (by omega)
        have hden : W₁ (vec3 0 (((m + 2 : ℕ) : ℤ) - 1) 0) *
            W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0) ≠ 0 := by
          have hcast : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.h0m1) ?_
          · refine hne.slice0 0 ((m + 1 : ℕ) : ℤ) ?_
            intro hp
            have := congrArg Prod.snd hp
            simp at this
            omega
          · exact hne.slice0 0 (-1) (by norm_num)
        have hstep := slice1_step_v_forward h₁ h₂ h0 hslice (u := 0)
          (v := ((m + 2 : ℕ) : ℤ)) h1 h2 hden
        have hcast : (((m + 2 : ℕ) : ℤ) + 1) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hcol0_neg : ∀ n : ℕ, W₁ (vec3 0 (-(n : ℤ)) 1) = W₂ (vec3 0 (-(n : ℤ)) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | m
      · simpa using h00
      · simpa using h0m1
      · simpa using h0m2
      · have h1 : W₁ (vec3 0 (-((m + 1 : ℕ) : ℤ)) 1) =
            W₂ (vec3 0 (-((m + 1 : ℕ) : ℤ)) 1) := ih (m + 1) (by omega)
        have h2 : W₁ (vec3 0 (-((m + 2 : ℕ) : ℤ)) 1) =
            W₂ (vec3 0 (-((m + 2 : ℕ) : ℤ)) 1) := ih (m + 2) (by omega)
        have hvp : W₁ (vec3 0 ((-((m + 2 : ℕ) : ℤ)) + 1) 1) =
            W₂ (vec3 0 ((-((m + 2 : ℕ) : ℤ)) + 1) 1) := by
          have hcast : (-((m + 2 : ℕ) : ℤ)) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          exact h1
        have hv : W₁ (vec3 0 (-((m + 2 : ℕ) : ℤ)) 1) =
            W₂ (vec3 0 (-((m + 2 : ℕ) : ℤ)) 1) := h2
        have hden : W₁ (vec3 0 ((-((m + 2 : ℕ) : ℤ)) + 1) 0) *
            W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0 := by
          have hcast : (-((m + 2 : ℕ) : ℤ)) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.h01) ?_
          · refine hne.slice0 0 (-((m + 1 : ℕ) : ℤ)) ?_
            intro hp
            have := congrArg Prod.snd hp
            simp at this
            omega
          · exact hne.slice0 0 1 (by norm_num)
        have hstep := slice1_step_v_backward h₁ h₂ h0 hslice (u := 0)
          (v := -((m + 2 : ℕ) : ℤ)) hvp hv hden
        have hcast : (-((m + 2 : ℕ) : ℤ)) - 1 = -((m + 3 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hcol0 : ∀ v : ℤ, W₁ (vec3 0 v 1) = W₂ (vec3 0 v 1) := by
    intro v
    by_cases hv : 0 ≤ v
    · have hcast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv
      simpa [hcast] using hcol0_pos v.toNat
    · have hneg : 0 ≤ -v := by omega
      have hcast : (((-v).toNat : ℕ) : ℤ) = -v := Int.toNat_of_nonneg hneg
      have := hcol0_neg (-v).toNat
      simpa [hcast] using this
  -- Column `u = 1`.
  have hcol1_pos : ∀ n : ℕ, W₁ (vec3 1 (n : ℤ) 1) = W₂ (vec3 1 (n : ℤ) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | m
      · simpa using h10
      · simpa using h11
      · have h1 : W₁ (vec3 1 ((m + 1 : ℕ) : ℤ) 1) = W₂ (vec3 1 ((m + 1 : ℕ) : ℤ) 1) :=
          ih (m + 1) (by omega)
        have h2 : W₁ (vec3 1 (((m + 1 : ℕ) : ℤ) - 1) 1) =
            W₂ (vec3 1 (((m + 1 : ℕ) : ℤ) - 1) 1) := by
          have hcast : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
          rw [hcast]
          exact ih m (by omega)
        have hden : W₁ (vec3 1 (((m + 1 : ℕ) : ℤ) - 1) 0) *
            W₁ (vec3 0 (-1) 1) * W₁ (vec3 0 (-1) 0) ≠ 0 := by
          have hcast : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.h0m1) ?_
          · refine hne.slice0 1 (m : ℤ) ?_
            intro hp
            have := congrArg Prod.fst hp
            simp at this
          · exact hne.slice0 0 (-1) (by norm_num)
        have hstep := slice1_step_v_forward h₁ h₂ h0 hslice (u := 1)
          (v := ((m + 1 : ℕ) : ℤ)) h1 h2 hden
        have hcast : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hcol1_neg : ∀ n : ℕ, W₁ (vec3 1 (-(n : ℤ)) 1) = W₂ (vec3 1 (-(n : ℤ)) 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | m
      · simpa using h10
      · simpa using h1m1
      · have hvp : W₁ (vec3 1 ((-((m + 1 : ℕ) : ℤ)) + 1) 1) =
            W₂ (vec3 1 ((-((m + 1 : ℕ) : ℤ)) + 1) 1) := by
          have hcast : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by push_cast; ring
          rw [hcast]
          exact ih m (by omega)
        have hv : W₁ (vec3 1 (-((m + 1 : ℕ) : ℤ)) 1) =
            W₂ (vec3 1 (-((m + 1 : ℕ) : ℤ)) 1) := ih (m + 1) (by omega)
        have hden : W₁ (vec3 1 ((-((m + 1 : ℕ) : ℤ)) + 1) 0) *
            W₁ (vec3 0 1 1) * W₁ (vec3 0 1 0) ≠ 0 := by
          have hcast : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.h01) ?_
          · refine hne.slice0 1 (-(m : ℤ)) ?_
            intro hp
            have := congrArg Prod.fst hp
            simp at this
          · exact hne.slice0 0 1 (by norm_num)
        have hstep := slice1_step_v_backward h₁ h₂ h0 hslice (u := 1)
          (v := -((m + 1 : ℕ) : ℤ)) hvp hv hden
        have hcast : (-((m + 1 : ℕ) : ℤ)) - 1 = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hcol1 : ∀ v : ℤ, W₁ (vec3 1 v 1) = W₂ (vec3 1 v 1) := by
    intro v
    by_cases hv : 0 ≤ v
    · have hcast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv
      simpa [hcast] using hcol1_pos v.toNat
    · have hneg : 0 ≤ -v := by omega
      have hcast : (((-v).toNat : ℕ) : ℤ) = -v := Int.toNat_of_nonneg hneg
      have := hcol1_neg (-v).toNat
      simpa [hcast] using this
  -- Column `u = -1` follows directly from columns `0` and `1`.
  have hcolm1 : ∀ v : ℤ, W₁ (vec3 (-1) v 1) = W₂ (vec3 (-1) v 1) := by
    intro v
    have hup : W₁ (vec3 ((0 : ℤ) + 1) v 1) = W₂ (vec3 ((0 : ℤ) + 1) v 1) := by
      simpa using hcol1 v
    have hu : W₁ (vec3 (0 : ℤ) v 1) = W₂ (vec3 (0 : ℤ) v 1) := by
      simpa using hcol0 v
    have hden : W₁ (vec3 ((0 : ℤ) + 1) v 0) * W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 := by
      have h1 : W₁ (vec3 1 v 0) ≠ 0 := by
        refine hne.slice0 1 v ?_
        intro hp
        have := congrArg Prod.fst hp
        simp at this
      simpa using mul_ne_zero (mul_ne_zero h1 hne.h10) (hne.slice0 1 0 (by norm_num))
    have hstep := slice1_step_u_backward h₁ h₂ h0 hslice (u := (0 : ℤ)) (v := v) hup hu hden
    simpa using hstep
  -- Row `v = 0`.
  have hrow0_pos : ∀ n : ℕ, W₁ (vec3 (n : ℤ) 0 1) = W₂ (vec3 (n : ℤ) 0 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | m
      · simpa using h00
      · simpa using h10
      · simpa using h20
      · have h1 : W₁ (vec3 ((m + 2 : ℕ) : ℤ) 0 1) = W₂ (vec3 ((m + 2 : ℕ) : ℤ) 0 1) :=
          ih (m + 2) (by omega)
        have h2 : W₁ (vec3 (((m + 2 : ℕ) : ℤ) - 1) 0 1) =
            W₂ (vec3 (((m + 2 : ℕ) : ℤ) - 1) 0 1) := by
          have hcast : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          exact ih (m + 1) (by omega)
        have hden : W₁ (vec3 (((m + 2 : ℕ) : ℤ) - 1) 0 0) *
            W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0) ≠ 0 := by
          have hcast : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.hm10) ?_
          · refine hne.slice0 ((m + 1 : ℕ) : ℤ) 0 ?_
            intro hp
            have := congrArg Prod.fst hp
            simp at this
            omega
          · exact hne.slice0 (-1) 0 (by norm_num)
        have hstep := slice1_step_u_forward h₁ h₂ h0 hslice (u := ((m + 2 : ℕ) : ℤ))
          (v := 0) h1 h2 hden
        have hcast : (((m + 2 : ℕ) : ℤ) + 1) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hrow0_neg : ∀ n : ℕ, W₁ (vec3 (-(n : ℤ)) 0 1) = W₂ (vec3 (-(n : ℤ)) 0 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | m
      · simpa using h00
      · simpa using hm10
      · simpa using hm20
      · have hup : W₁ (vec3 ((-((m + 2 : ℕ) : ℤ)) + 1) 0 1) =
            W₂ (vec3 ((-((m + 2 : ℕ) : ℤ)) + 1) 0 1) := by
          have hcast : (-((m + 2 : ℕ) : ℤ)) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          exact ih (m + 1) (by omega)
        have hu : W₁ (vec3 (-((m + 2 : ℕ) : ℤ)) 0 1) =
            W₂ (vec3 (-((m + 2 : ℕ) : ℤ)) 0 1) := ih (m + 2) (by omega)
        have hden : W₁ (vec3 ((-((m + 2 : ℕ) : ℤ)) + 1) 0 0) *
            W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 := by
          have hcast : (-((m + 2 : ℕ) : ℤ)) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          refine mul_ne_zero (mul_ne_zero ?_ hne.h10) ?_
          · refine hne.slice0 (-((m + 1 : ℕ) : ℤ)) 0 ?_
            intro hp
            have := congrArg Prod.fst hp
            simp at this
            omega
          · exact hne.slice0 1 0 (by norm_num)
        have hstep := slice1_step_u_backward h₁ h₂ h0 hslice (u := -((m + 2 : ℕ) : ℤ))
          (v := 0) hup hu hden
        have hcast : (-((m + 2 : ℕ) : ℤ)) - 1 = -((m + 3 : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast] at hstep
  have hrow0 : ∀ u : ℤ, W₁ (vec3 u 0 1) = W₂ (vec3 u 0 1) := by
    intro u
    by_cases hu : 0 ≤ u
    · have hcast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu
      simpa [hcast] using hrow0_pos u.toNat
    · have hneg : 0 ≤ -u := by omega
      have hcast : (((-u).toNat : ℕ) : ℤ) = -u := Int.toNat_of_nonneg hneg
      have := hrow0_neg (-u).toNat
      simpa [hcast] using this
  -- Final step: every slice `v ≠ 0`.
  intro u v
  by_cases hv : v = 0
  · subst hv
    exact hrow0 u
  · have hv' : v ≠ 0 := hv
    have hpos : ∀ n : ℕ, W₁ (vec3 (n : ℤ) v 1) = W₂ (vec3 (n : ℤ) v 1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | m
        · simpa using hcol0 v
        · simpa using hcol1 v
        · have h1 : W₁ (vec3 ((m + 1 : ℕ) : ℤ) v 1) = W₂ (vec3 ((m + 1 : ℕ) : ℤ) v 1) :=
            ih (m + 1) (by omega)
          have h2 : W₁ (vec3 (((m + 1 : ℕ) : ℤ) - 1) v 1) =
              W₂ (vec3 (((m + 1 : ℕ) : ℤ) - 1) v 1) := by
            have hcast : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
            rw [hcast]
            exact ih m (by omega)
          have hden : W₁ (vec3 (((m + 1 : ℕ) : ℤ) - 1) v 0) *
              W₁ (vec3 (-1) 0 1) * W₁ (vec3 (-1) 0 0) ≠ 0 := by
            have hcast : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
            rw [hcast]
            refine mul_ne_zero (mul_ne_zero ?_ hne.hm10) ?_
            · refine hne.slice0 (m : ℤ) v ?_
              intro hp
              exact hv' (congrArg Prod.snd hp)
            · exact hne.slice0 (-1) 0 (by norm_num)
          have hstep := slice1_step_u_forward h₁ h₂ h0 hslice (u := ((m + 1 : ℕ) : ℤ))
            (v := v) h1 h2 hden
          have hcast : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rwa [hcast] at hstep
    have hneg : ∀ n : ℕ, W₁ (vec3 (-(n : ℤ)) v 1) = W₂ (vec3 (-(n : ℤ)) v 1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | m
        · simpa using hcol0 v
        · simpa using hcolm1 v
        · have hup : W₁ (vec3 ((-((m + 1 : ℕ) : ℤ)) + 1) v 1) =
              W₂ (vec3 ((-((m + 1 : ℕ) : ℤ)) + 1) v 1) := by
            have hcast : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by push_cast; ring
            rw [hcast]
            exact ih m (by omega)
          have hu : W₁ (vec3 (-((m + 1 : ℕ) : ℤ)) v 1) =
              W₂ (vec3 (-((m + 1 : ℕ) : ℤ)) v 1) := ih (m + 1) (by omega)
          have hden : W₁ (vec3 ((-((m + 1 : ℕ) : ℤ)) + 1) v 0) *
              W₁ (vec3 1 0 1) * W₁ (vec3 1 0 0) ≠ 0 := by
            have hcast : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by push_cast; ring
            rw [hcast]
            refine mul_ne_zero (mul_ne_zero ?_ hne.h10) ?_
            · refine hne.slice0 (-(m : ℤ)) v ?_
              intro hp
              exact hv' (congrArg Prod.snd hp)
            · exact hne.slice0 1 0 (by norm_num)
          have hstep := slice1_step_u_backward h₁ h₂ h0 hslice (u := -((m + 1 : ℕ) : ℤ))
            (v := v) hup hu hden
          have hcast : (-((m + 1 : ℕ) : ℤ)) - 1 = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rwa [hcast] at hstep
    by_cases hu : 0 ≤ u
    · have hcast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu
      simpa [hcast] using hpos u.toNat
    · have hneg' : 0 ≤ -u := by omega
      have hcast : (((-u).toNat : ℕ) : ℤ) = -u := Int.toNat_of_nonneg hneg'
      have := hneg (-u).toNat
      simpa [hcast] using this

end Uniqueness


/-! ## 3. Normalized Weierstrass sigma product and the Weierstrass three-term identity

Self-contained port of the normalized sigma product `sigmaNormProd`, its exact
`τ`-quasi-periodicity, its unconditional three-term identity
`weierstrassThreeTermIdentity_proved` on `‖q‖ < 1`, and the resulting elliptic nets.
-/

/-- The `n`-th infinite-product factor of `sigmaNormProd`, parametrized by the
multiplicative variable `u = exp(2πiz)`. -/
noncomputable def sigmaNormFactorU (q u : ℂ) (n : ℕ) : ℂ :=
  ((1 - u * q ^ (n + 1)) * (1 - u⁻¹ * q ^ (n + 1))) / (1 - q ^ (n + 1)) ^ 2

/-- The `n`-th factor of `sigmaNormProd` as a function of `(q, z)`. -/
noncomputable def sigmaNormFactor (q z : ℂ) (n : ℕ) : ℂ :=
  sigmaNormFactorU q (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) n

/-- Normalized Jacobi theta-1 / Weierstrass sigma-ratio product:
`σ(z) = (sin πz / π) ∏' n, (1 - u q^{n+1})(1 - u⁻¹ q^{n+1}) / (1 - q^{n+1})²`,
with `u = exp(2πiz)`. -/
noncomputable def sigmaNormProd (q z : ℂ) : ℂ :=
  let u := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
    ∏' n : ℕ, ((1 - u * q ^ (n + 1)) * (1 - u⁻¹ * q ^ (n + 1))) / (1 - q ^ (n + 1)) ^ 2

/-- The summable coefficient sequence `q^{n+1} / (1 - q^{n+1})²` in the
`1 + A · cₙ` decomposition of `sigmaNormFactorU`. -/
noncomputable def sigmaC (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2

private lemma sigmaNormProd_eq_tprod (q z : ℂ) :
    sigmaNormProd q z = (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
      ∏' n : ℕ, sigmaNormFactor q z n := by
  simp only [sigmaNormProd, sigmaNormFactor, sigmaNormFactorU]

/-! ## 2. Unconditional infinite-product convergence and nonzero factors -/

/-- For `‖q‖ < 1`, every denominator `1 - q^{n+1}` is nonzero. -/
theorem one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma summable_norm_sigmaC {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖sigmaC q n‖) := by
  have hden_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hbound : ∀ n : ℕ, ‖sigmaC q n‖ ≤ ‖q‖ ^ (n + 1) / (1 - ‖q‖) ^ 2 := by
    intro n
    unfold sigmaC
    rw [norm_div, norm_pow, norm_pow]
    have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
      rw [norm_one, norm_pow] at htri
      have hp : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
        calc ‖q‖ ^ (n + 1) = ‖q‖ * ‖q‖ ^ n := pow_succ' ‖q‖ n
          _ ≤ ‖q‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg q)
              exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = ‖q‖ := mul_one _
      linarith
    have hsq : (1 - ‖q‖) ^ 2 ≤ ‖1 - q ^ (n + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hden_pos) h1 2
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _)
      (pow_pos hden_pos 2) hsq
  have hsum : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) / (1 - ‖q‖) ^ 2) := by
    have hg : Summable (fun n : ℕ => (‖q‖ / (1 - ‖q‖) ^ 2) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖q‖ / (1 - ‖q‖) ^ 2)
    refine hg.congr fun n => ?_
    rw [pow_succ']
    ring
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hsum

/-- The `1 + (1 - u)(1 - u⁻¹) cₙ` decomposition of `sigmaNormFactorU`
(for `u ≠ 0`). -/
private lemma sigmaNormFactorU_eq_one_add {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) (n : ℕ) :
    sigmaNormFactorU q u n = 1 + (1 - u) * (1 - u⁻¹) * sigmaC q n := by
  simp only [sigmaNormFactorU, sigmaC]
  have hne : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq n
  have hne2 : (1 - q ^ (n + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  field_simp [hne, hne2, hu]
  ring

private lemma multipliable_sigmaNormFactorU {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) :
    Multipliable (fun n : ℕ => sigmaNormFactorU q u n) := by
  have hsum := summable_norm_sigmaC hq
  have hc : Summable (fun n : ℕ => ‖(1 - u) * (1 - u⁻¹) * sigmaC q n‖) := by
    have h := hsum.mul_left ‖(1 - u) * (1 - u⁻¹)‖
    refine h.congr fun n => ?_
    rw [← norm_mul]
  refine (multipliable_one_add_of_summable hc).congr fun n => ?_
  exact (sigmaNormFactorU_eq_one_add hq hu n).symm

private lemma multipliable_sigmaNormFactorU_succ {q : ℂ} (hq : ‖q‖ < 1) {u : ℂ}
    (hu : u ≠ 0) :
    Multipliable (fun n : ℕ => sigmaNormFactorU q u (n + 1)) := by
  have hsum : Summable (fun n : ℕ => ‖sigmaC q (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr (summable_norm_sigmaC hq)
  have hc : Summable (fun n : ℕ => ‖(1 - u) * (1 - u⁻¹) * sigmaC q (n + 1)‖) := by
    have h := hsum.mul_left ‖(1 - u) * (1 - u⁻¹)‖
    refine h.congr fun n => ?_
    rw [← norm_mul]
  refine (multipliable_one_add_of_summable hc).congr fun n => ?_
  exact (sigmaNormFactorU_eq_one_add hq hu (n + 1)).symm

/-- **Infinite-product convergence of the normalized sigma factor** for every `z : ℂ`
and every `q` in the open unit disc `‖q‖ < 1`. -/
theorem multipliable_sigmaNormFactor {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Multipliable (fun n : ℕ => sigmaNormFactor q z n) := by
  have hm := multipliable_sigmaNormFactorU hq (u := Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * z)) (Complex.exp_ne_zero _)
  simpa [sigmaNormFactor] using hm

/-! ## 3. Elementary symmetries and cusp degeneration -/

/-- `σ(0) = 0`. -/
theorem sigmaNormProd_zero (q : ℂ) : sigmaNormProd q 0 = 0 := by
  rw [sigmaNormProd_eq_tprod]
  simp

/-- Oddness `σ(-z) = -σ(z)`. -/
theorem sigmaNormProd_neg (q z : ℂ) : sigmaNormProd q (-z) = -sigmaNormProd q z := by
  rw [sigmaNormProd_eq_tprod, sigmaNormProd_eq_tprod]
  have hsin : Complex.sin ((Real.pi : ℂ) * -z) = -Complex.sin ((Real.pi : ℂ) * z) := by
    rw [mul_neg, Complex.sin_neg]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * -z) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hfac : ∀ n : ℕ, sigmaNormFactor q (-z) n = sigmaNormFactor q z n := by
    intro n
    simp only [sigmaNormFactor, sigmaNormFactorU, hexp, inv_inv]
    ring
  have ht : (∏' n : ℕ, sigmaNormFactor q (-z) n) =
      ∏' n : ℕ, sigmaNormFactor q z n := tprod_congr hfac
  rw [hsin, ht]
  ring

/-- Period-`1` anti-periodicity `σ(z + 1) = -σ(z)`. -/
theorem sigmaNormProd_add_one (q z : ℂ) : sigmaNormProd q (z + 1) = -sigmaNormProd q z := by
  rw [sigmaNormProd_eq_tprod, sigmaNormProd_eq_tprod]
  have hsin : Complex.sin ((Real.pi : ℂ) * (z + 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
    have h : (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + (Real.pi : ℂ) := by ring
    rw [h, Complex.sin_add, Complex.cos_pi, Complex.sin_pi]
    ring
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + 1)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
        2 * (Real.pi : ℂ) * Complex.I * z + 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfac : ∀ n : ℕ, sigmaNormFactor q (z + 1) n = sigmaNormFactor q z n := by
    intro n
    simp only [sigmaNormFactor, sigmaNormFactorU, hexp]
  have ht : (∏' n : ℕ, sigmaNormFactor q (z + 1) n) =
      ∏' n : ℕ, sigmaNormFactor q z n := tprod_congr hfac
  rw [hsin, ht]
  ring

/-- Exact cusp degeneration (`q = 0`): `σ(z) = sin(πz) / π`. -/
theorem sigmaNormProd_cusp_zero (z : ℂ) :
    sigmaNormProd 0 z = Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  rw [sigmaNormProd_eq_tprod]
  have h : ∀ n : ℕ, sigmaNormFactor (0 : ℂ) z n = 1 := by
    intro n
    have h0 : (0 : ℂ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    simp [sigmaNormFactor, sigmaNormFactorU, h0]
  simp_rw [h]
  rw [tprod_one, mul_one]

/-- `4 sin²(πz) = 2 - e^{2πiz} - e^{-2πiz}` (the exact Weierstrass/sigma
`(1 - u)(1 - u⁻¹)` factor). -/
private lemma four_mul_sin_sq_eq (z : ℂ) :
    4 * Complex.sin ((Real.pi : ℂ) * z) ^ 2 =
      2 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) -
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
  have h1 := Complex.cos_two_mul_eq_one_sub ((Real.pi : ℂ) * z)
  have h2 := Complex.two_cos (2 * ((Real.pi : ℂ) * z))
  have he : Complex.exp ((2 * ((Real.pi : ℂ) * z)) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    congr 1
    ring
  have he' : Complex.exp ((-(2 * ((Real.pi : ℂ) * z))) * Complex.I) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    rw [show (-(2 * ((Real.pi : ℂ) * z))) * Complex.I =
        -(2 * (Real.pi : ℂ) * Complex.I * z) by ring, Complex.exp_neg]
  rw [he, he'] at h2
  linear_combination 2 * h1 - h2

/-- Pointwise `1 + 4 sin²(πz) cₙ` form of `sigmaNormFactor`. -/
private lemma sigmaNormFactor_eq_one_add {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (n : ℕ) :
    sigmaNormFactor q z n = 1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n) := by
  unfold sigmaNormFactor
  rw [sigmaNormFactorU_eq_one_add hq (Complex.exp_ne_zero _)]
  have hu : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hA : (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
      (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹) =
      2 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) -
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ := by
    linear_combination mul_inv_cancel₀ hu
  rw [hA, ← four_mul_sin_sq_eq z]
  ring


/-! ## 4. The exact `τ`-quasi-periodicity of `sigmaNormProd` -/

private noncomputable def numProd (q w : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - w * q ^ (n + 1)) * (1 - w⁻¹ * q ^ (n + 1))

private noncomputable def denProd (q : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - q ^ (n + 1)) ^ 2

private lemma denProd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : denProd q N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr
    (fun n _ => pow_ne_zero 2 (one_sub_pow_succ_ne_zero hq n))

private lemma sigmaNormFactorU_prod_eq (q w : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, sigmaNormFactorU q w n) = numProd q w N / denProd q N := by
  simp only [sigmaNormFactorU, numProd, denProd]
  rw [Finset.prod_div_distrib]

private lemma numProd_mul_shift {q : ℂ} (hq0 : q ≠ 0) (u : ℂ) (N : ℕ) :
    numProd q (u * q) N * (1 - u * q) * (1 - u⁻¹ * q ^ N) =
      numProd q u N * (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by
  have ht1 : ∀ N : ℕ,
      (1 - u * q) * (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) =
        (∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) * (1 - u * q ^ (N + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ (fun n => 1 - u * q * q ^ (n + 1)) N,
          Finset.prod_range_succ (fun n => 1 - u * q ^ (n + 1)) N]
      rw [← mul_assoc, ih]
      rw [show (1 - u * q * q ^ (N + 1)) = (1 - u * q ^ (N + 1 + 1)) by
        rw [pow_succ]
        ring]
  have ht2 : ∀ N : ℕ,
      (1 - u⁻¹ * q ^ N) * (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1))) =
        (1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) := by
    have hterm : ∀ n : ℕ, (u * q)⁻¹ * q ^ (n + 1) = u⁻¹ * q ^ n := by
      intro n
      calc (u * q)⁻¹ * q ^ (n + 1)
          = (q⁻¹ * u⁻¹) * (q * q ^ n) := by rw [mul_inv_rev, pow_succ']
        _ = u⁻¹ * (q⁻¹ * q) * q ^ n := by ring
        _ = u⁻¹ * q ^ n := by rw [inv_mul_cancel₀ hq0, mul_one]
    simp_rw [hterm]
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ (fun n => 1 - u⁻¹ * q ^ n) N,
          Finset.prod_range_succ (fun n => 1 - u⁻¹ * q ^ (n + 1)) N]
      calc (1 - u⁻¹ * q ^ (N + 1)) *
            ((∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ n)) * (1 - u⁻¹ * q ^ N))
          = (1 - u⁻¹ * q ^ (N + 1)) *
              ((1 - u⁻¹ * q ^ N) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ n))) := by ring
        _ = (1 - u⁻¹ * q ^ (N + 1)) *
              ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) := by rw [ih]
        _ = (1 - u⁻¹) *
              ((∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) *
                (1 - u⁻¹ * q ^ (N + 1))) := by ring
  have hQv : numProd q (u * q) N =
      (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1))) := by
    unfold numProd
    rw [Finset.prod_mul_distrib]
  have hQu : numProd q u N =
      (∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1))) := by
    unfold numProd
    rw [Finset.prod_mul_distrib]
  rw [hQv, hQu]
  calc ((∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1))) *
        (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1)))) *
        (1 - u * q) * (1 - u⁻¹ * q ^ N)
      = ((1 - u * q) * (∏ n ∈ Finset.range N, (1 - u * q * q ^ (n + 1)))) *
        ((1 - u⁻¹ * q ^ N) *
          (∏ n ∈ Finset.range N, (1 - (u * q)⁻¹ * q ^ (n + 1)))) := by ring
    _ = ((∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) * (1 - u * q ^ (N + 1))) *
        ((1 - u⁻¹) * (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) := by
          rw [ht1 N, ht2 N]
    _ = ((∏ n ∈ Finset.range N, (1 - u * q ^ (n + 1))) *
          (∏ n ∈ Finset.range N, (1 - u⁻¹ * q ^ (n + 1)))) *
        (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by ring

/-- Infinite-product telescoping shift:
`P(u q) · (1 - u q) = P(u) · (1 - u⁻¹)` for `q ≠ 0`, `u ≠ 0`, `‖q‖ < 1`. -/
private lemma sigmaNormProd_tprod_shift {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {u : ℂ} (hu : u ≠ 0) :
    (∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q) =
      (∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹) := by
  have huq : u * q ≠ 0 := mul_ne_zero hu hq0
  have hstep : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
          (1 - u⁻¹ * q ^ N) =
        (∏ n ∈ Finset.range N, sigmaNormFactorU q u n) * (1 - u * q ^ (N + 1)) *
          (1 - u⁻¹) := by
    intro N
    rw [sigmaNormFactorU_prod_eq q (u * q) N, sigmaNormFactorU_prod_eq q u N]
    have hnum := numProd_mul_shift hq0 u N
    have hden := denProd_ne_zero hq N
    calc (numProd q (u * q) N / denProd q N) * (1 - u * q) * (1 - u⁻¹ * q ^ N)
        = (numProd q (u * q) N * (1 - u * q) * (1 - u⁻¹ * q ^ N)) / denProd q N := by ring
      _ = (numProd q u N * (1 - u * q ^ (N + 1)) * (1 - u⁻¹)) / denProd q N := by rw [hnum]
      _ = (numProd q u N / denProd q N) * (1 - u * q ^ (N + 1)) * (1 - u⁻¹) := by ring
  have hPv : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n)
      atTop (𝓝 (∏' n : ℕ, sigmaNormFactorU q (u * q) n)) :=
    (multipliable_sigmaNormFactorU hq huq).hasProd.tendsto_prod_nat
  have hPu : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, sigmaNormFactorU q u n)
      atTop (𝓝 (∏' n : ℕ, sigmaNormFactorU q u n)) :=
    (multipliable_sigmaNormFactorU hq hu).hasProd.tendsto_prod_nat
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hL : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
        (1 - u⁻¹ * q ^ N)) atTop
      (𝓝 ((∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q) *
        (1 - u⁻¹ * 0))) := by
    have h1 : Tendsto (fun N : ℕ => 1 - u⁻¹ * q ^ N) atTop (𝓝 (1 - u⁻¹ * 0)) :=
      tendsto_const_nhds.sub (hqpow.const_mul u⁻¹)
    have h2 : Tendsto (fun N : ℕ =>
        (∏ n ∈ Finset.range N, sigmaNormFactorU q (u * q) n) * (1 - u * q)) atTop
        (𝓝 ((∏' n : ℕ, sigmaNormFactorU q (u * q) n) * (1 - u * q))) :=
      hPv.mul_const (1 - u * q)
    exact h2.mul h1
  have hR : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, sigmaNormFactorU q u n) * (1 - u * q ^ (N + 1)) *
        (1 - u⁻¹)) atTop
      (𝓝 ((∏' n : ℕ, sigmaNormFactorU q u n) * (1 - 0) * (1 - u⁻¹))) := by
    have hq1 : Tendsto (fun N : ℕ => u * q ^ (N + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ => q ^ N * q) atTop (𝓝 (0 * q)) := hqpow.mul_const q
      have h2 := h.const_mul u
      simpa [pow_succ] using h2
    have h1 : Tendsto (fun N : ℕ => 1 - u * q ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hq1
    exact (hPu.mul h1).mul_const (1 - u⁻¹)
  have hlim := tendsto_nhds_unique
    (hL.congr' (Eventually.of_forall hstep)) hR
  simpa using hlim

/-- Exact complex sine algebra for the `τ`-shift
`sin(π(z+τ))(1 - u⁻¹) = -e^{-2πiz-πiτ} sin(πz)(1 - uq)` where `u = e^{2πiz}`,
`q = e^{2πiτ}`. -/
private lemma sin_pi_shift (z τ : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (z + τ)) *
      (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.sin ((Real.pi : ℂ) * z) *
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) := by
  set X : ℂ := Complex.exp ((Real.pi : ℂ) * z * Complex.I) with hX
  set Y : ℂ := Complex.exp ((Real.pi : ℂ) * τ * Complex.I) with hY
  have hXne : X ≠ 0 := by rw [hX]; exact Complex.exp_ne_zero _
  have hYne : Y ≠ 0 := by rw [hY]; exact Complex.exp_ne_zero _
  have hX2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = X ^ 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * z =
        (Real.pi : ℂ) * z * Complex.I + (Real.pi : ℂ) * z * Complex.I by ring,
      Complex.exp_add, ← hX, pow_two]
  have hY2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ) = Y ^ 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * τ =
        (Real.pi : ℂ) * τ * Complex.I + (Real.pi : ℂ) * τ * Complex.I by ring,
      Complex.exp_add, ← hY, pow_two]
  have hsin_sum : Complex.sin ((Real.pi : ℂ) * (z + τ)) =
      (X⁻¹ * Y⁻¹ - X * Y) * Complex.I / 2 := by
    unfold Complex.sin
    have h1 : Complex.exp (-((Real.pi : ℂ) * (z + τ)) * Complex.I) = X⁻¹ * Y⁻¹ := by
      rw [show -((Real.pi : ℂ) * (z + τ)) * Complex.I =
          -(((Real.pi : ℂ) * z * Complex.I) + ((Real.pi : ℂ) * τ * Complex.I)) by ring,
        Complex.exp_neg, Complex.exp_add, mul_inv_rev]
      rw [← hX, ← hY]
      ring
    have h2 : Complex.exp (((Real.pi : ℂ) * (z + τ)) * Complex.I) = X * Y := by
      rw [show ((Real.pi : ℂ) * (z + τ)) * Complex.I =
          (Real.pi : ℂ) * z * Complex.I + (Real.pi : ℂ) * τ * Complex.I by ring,
        Complex.exp_add, ← hX, ← hY]
    rw [h1, h2]
  have hsin_z : Complex.sin ((Real.pi : ℂ) * z) = (X⁻¹ - X) * Complex.I / 2 := by
    unfold Complex.sin
    have h1 : Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) = X⁻¹ := by
      rw [show -((Real.pi : ℂ) * z) * Complex.I =
          -(((Real.pi : ℂ) * z) * Complex.I) by ring, Complex.exp_neg, ← hX]
    have h2 : Complex.exp (((Real.pi : ℂ) * z) * Complex.I) = X := by rw [← hX]
    rw [h1, h2]
  have hexp_shift : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
      (Real.pi : ℂ) * Complex.I * τ) = (X ^ 2)⁻¹ * Y⁻¹ := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ =
        -(((Real.pi : ℂ) * z * Complex.I) + ((Real.pi : ℂ) * z * Complex.I)) +
          -((Real.pi : ℂ) * τ * Complex.I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_add,
      ← hX, ← hY, ← pow_two]
  have halg : ((X⁻¹ * Y⁻¹ - X * Y) * Complex.I / 2) * (1 - (X ^ 2)⁻¹) =
      -((X ^ 2)⁻¹ * Y⁻¹) * ((X⁻¹ - X) * Complex.I / 2) * (1 - X ^ 2 * Y ^ 2) := by
    have hX2ne : X ^ 2 ≠ 0 := pow_ne_zero 2 hXne
    have hY2ne : Y ^ 2 ≠ 0 := pow_ne_zero 2 hYne
    field_simp [hXne, hYne, hX2ne, hY2ne]
    ring
  rw [hsin_sum, hX2, hY2, hsin_z, hexp_shift]
  exact halg

/-- **Exact `τ`-quasi-periodicity of the normalized sigma product**:
for `0 < Im τ` and `q = e^{2πiτ}`,
`σ(z + τ) = -e^{-2πiz - πiτ} σ(z)`. -/
theorem sigmaNormProd_add_tau {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q (z + τ) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q z := by
  have hqnorm : ‖q‖ < 1 := by
    rw [hq_eq]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * τ =
        ((2 : ℂ) * (Real.pi : ℂ) * τ) * Complex.I := by ring
    rw [harg, Complex.norm_exp_mul_I]
    have him : ((2 : ℂ) * (Real.pi : ℂ) * τ).im = 2 * Real.pi * τ.im := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [him, Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * τ.im :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
    linarith
  have hq_ne : q ≠ 0 := by
    rw [hq_eq]
    exact Complex.exp_ne_zero _
  let u : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  let v : ℂ := u * q
  have hv_eq : v = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + τ)) := by
    simp only [v, u, hq_eq]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hσ_st : sigmaNormProd q (z + τ) =
      (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q v n) := by
    rw [sigmaNormProd_eq_tprod]
    have ht : (∏' n : ℕ, sigmaNormFactor q (z + τ) n) =
        ∏' n : ℕ, sigmaNormFactorU q v n := by
      refine tprod_congr fun n => ?_
      unfold sigmaNormFactor
      rw [← hv_eq]
    rw [ht]
  have hσ_z : sigmaNormProd q z =
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q u n) := by
    rw [sigmaNormProd_eq_tprod]
    have ht : (∏' n : ℕ, sigmaNormFactor q z n) =
        ∏' n : ℕ, sigmaNormFactorU q u n := by
      refine tprod_congr fun n => ?_
      unfold sigmaNormFactor
      rfl
    rw [ht]
  have hP : (∏' n : ℕ, sigmaNormFactorU q v n) * (1 - v) =
      (∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹) := by
    simpa [v] using sigmaNormProd_tprod_shift hqnorm hq_ne hu
  have hs : Complex.sin ((Real.pi : ℂ) * (z + τ)) * (1 - u⁻¹) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        Complex.sin ((Real.pi : ℂ) * z) * (1 - v) := by
    have h0 := sin_pi_shift z τ
    rw [← hq_eq] at h0
    simpa [u, v] using h0
  have hmain : (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
        (∏' n : ℕ, sigmaNormFactorU q v n) =
      -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) *
        ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
          (∏' n : ℕ, sigmaNormFactorU q u n)) := by
    by_cases hv1 : 1 - v = 0
    · have hv_eq_one : v = 1 := by linear_combination -hv1
      have hsin0 : Complex.sin ((Real.pi : ℂ) * (z + τ)) = 0 := by
        rw [Complex.sin_eq_zero_iff]
        have hve : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + τ)) = 1 := by
          rw [← hv_eq, hv_eq_one]
        rw [Complex.exp_eq_one_iff] at hve
        obtain ⟨n, hn⟩ := hve
        refine ⟨n, ?_⟩
        have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have h1 : (2 : ℂ) ≠ 0 := by norm_num
          have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
        have hzτ : z + τ = (n : ℂ) :=
          mul_left_cancel₀ hc (by
            rw [show (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) =
                (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
            exact hn)
        rw [hzτ]
        ring
      have huq : u * q = 1 := by simpa [v] using hv_eq_one
      have hu_ne : u ≠ 0 := hu
      have huinv : u⁻¹ = q := by
        calc u⁻¹ = u⁻¹ * (u * q) := by rw [huq, mul_one]
          _ = (u⁻¹ * u) * q := by ring
          _ = q := by rw [inv_mul_cancel₀ hu_ne, one_mul]
      have hPu0 : (∏' n : ℕ, sigmaNormFactorU q u n) = 0 := by
        have hsplit := tprod_eq_zero_mul' (f := fun n : ℕ => sigmaNormFactorU q u n)
          (multipliable_sigmaNormFactorU_succ hqnorm hu)
        rw [hsplit]
        have h0 : sigmaNormFactorU q u 0 = 0 := by
          rw [sigmaNormFactorU_eq_one_add hqnorm hu 0]
          have h1q : (1 - q) ≠ 0 := by
            simpa using one_sub_pow_succ_ne_zero hqnorm 0
          have hu_eq : u = q⁻¹ := by
            calc u = u * (q * q⁻¹) := by rw [mul_inv_cancel₀ hq_ne, mul_one]
              _ = (u * q) * q⁻¹ := by ring
              _ = q⁻¹ := by rw [huq, one_mul]
          have hval : (1 - u) * (1 - u⁻¹) * sigmaC q 0 = -1 := by
            rw [hu_eq, inv_inv]
            unfold sigmaC
            simp only [zero_add, pow_one]
            have h1q2 : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 h1q
            field_simp [hq_ne, h1q, h1q2]
            ring
          rw [hval]
          ring
        rw [h0, zero_mul]
      rw [hsin0, hPu0]
      simp
    · have hcancel : Complex.sin ((Real.pi : ℂ) * (z + τ)) *
            (∏' n : ℕ, sigmaNormFactorU q v n) =
          -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
              (Real.pi : ℂ) * Complex.I * τ) *
            (Complex.sin ((Real.pi : ℂ) * z) *
              (∏' n : ℕ, sigmaNormFactorU q u n)) := by
        have hmul : (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
              (∏' n : ℕ, sigmaNormFactorU q v n)) * (1 - v) =
            (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              (Complex.sin ((Real.pi : ℂ) * z) *
                (∏' n : ℕ, sigmaNormFactorU q u n))) * (1 - v) := by
          calc (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                (∏' n : ℕ, sigmaNormFactorU q v n)) * (1 - v)
              = Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                  ((∏' n : ℕ, sigmaNormFactorU q v n) * (1 - v)) := by ring
            _ = Complex.sin ((Real.pi : ℂ) * (z + τ)) *
                  ((∏' n : ℕ, sigmaNormFactorU q u n) * (1 - u⁻¹)) := by rw [hP]
            _ = (Complex.sin ((Real.pi : ℂ) * (z + τ)) * (1 - u⁻¹)) *
                  (∏' n : ℕ, sigmaNormFactorU q u n) := by ring
            _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                    (Real.pi : ℂ) * Complex.I * τ) *
                  Complex.sin ((Real.pi : ℂ) * z) * (1 - v)) *
                  (∏' n : ℕ, sigmaNormFactorU q u n) := by rw [hs]
            _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                    (Real.pi : ℂ) * Complex.I * τ) *
                  (Complex.sin ((Real.pi : ℂ) * z) *
                    (∏' n : ℕ, sigmaNormFactorU q u n))) * (1 - v) := by ring
        exact mul_right_cancel₀ hv1 hmul
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      calc (Complex.sin ((Real.pi : ℂ) * (z + τ)) / (Real.pi : ℂ)) *
            (∏' n : ℕ, sigmaNormFactorU q v n)
          = (Complex.sin ((Real.pi : ℂ) * (z + τ)) *
              (∏' n : ℕ, sigmaNormFactorU q v n)) / (Real.pi : ℂ) := by
                rw [div_mul_eq_mul_div]
        _ = (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              (Complex.sin ((Real.pi : ℂ) * z) *
                (∏' n : ℕ, sigmaNormFactorU q u n))) / (Real.pi : ℂ) := by rw [hcancel]
        _ = -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z -
                (Real.pi : ℂ) * Complex.I * τ) *
              ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
                (∏' n : ℕ, sigmaNormFactorU q u n)) := by
                rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rw [hσ_st, hσ_z]
  exact hmain

/-- **Weierstrass three-term sigma identity** for `sigmaNormProd q`
(equivalent to divisor-class Weil reciprocity): for all `a b c d : ℂ`,
`σ(a+b)σ(a-b)σ(c+d)σ(c-d) + σ(b+c)σ(b-c)σ(a+d)σ(a-d) + σ(c+a)σ(c-a)σ(b+d)σ(b-d) = 0`. -/
def WeierstrassThreeTermIdentity (q : ℂ) : Prop :=
  ∀ a b c d : ℂ,
    sigmaNormProd q (a + b) * sigmaNormProd q (a - b) *
        sigmaNormProd q (c + d) * sigmaNormProd q (c - d) +
      sigmaNormProd q (b + c) * sigmaNormProd q (b - c) *
        sigmaNormProd q (a + d) * sigmaNormProd q (a - d) +
      sigmaNormProd q (c + a) * sigmaNormProd q (c - a) *
        sigmaNormProd q (b + d) * sigmaNormProd q (b - d) = 0

/-- Exact trigonometric product identity
`sin(π(x+y)) sin(π(x-y)) = sin²(πx) - sin²(πy)`. -/
private lemma sinPi_add_mul_sinPi_sub (x y : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y)) =
      Complex.sin ((Real.pi : ℂ) * x) ^ 2 - Complex.sin ((Real.pi : ℂ) * y) ^ 2 := by
  have h1 : (Real.pi : ℂ) * (x + y) = (Real.pi : ℂ) * x + (Real.pi : ℂ) * y := by ring
  have h2 : (Real.pi : ℂ) * (x - y) = (Real.pi : ℂ) * x - (Real.pi : ℂ) * y := by ring
  rw [h1, h2, Complex.sin_add, Complex.sin_sub]
  have hcx := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * x)
  have hcy := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * y)
  linear_combination Complex.sin ((Real.pi : ℂ) * x) ^ 2 * hcy -
    Complex.sin ((Real.pi : ℂ) * y) ^ 2 * hcx

private lemma sigmaNorm_cusp_four (x y u v : ℂ) :
    sigmaNormProd 0 (x + y) * sigmaNormProd 0 (x - y) *
        sigmaNormProd 0 (u + v) * sigmaNormProd 0 (u - v) =
      ((Complex.sin ((Real.pi : ℂ) * x) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * y) ^ 2) *
        (Complex.sin ((Real.pi : ℂ) * u) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * v) ^ 2)) /
        (Real.pi : ℂ) ^ 4 := by
  rw [sigmaNormProd_cusp_zero, sigmaNormProd_cusp_zero,
    sigmaNormProd_cusp_zero, sigmaNormProd_cusp_zero]
  have hxy := sinPi_add_mul_sinPi_sub x y
  have huv := sinPi_add_mul_sinPi_sub u v
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
  field_simp [hpi, hpi4]
  calc Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y)) *
        Complex.sin ((Real.pi : ℂ) * (u + v)) * Complex.sin ((Real.pi : ℂ) * (u - v))
      = (Complex.sin ((Real.pi : ℂ) * (x + y)) * Complex.sin ((Real.pi : ℂ) * (x - y))) *
        (Complex.sin ((Real.pi : ℂ) * (u + v)) * Complex.sin ((Real.pi : ℂ) * (u - v))) := by
          ring
    _ = (Complex.sin ((Real.pi : ℂ) * x) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * y) ^ 2) *
        (Complex.sin ((Real.pi : ℂ) * u) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * v) ^ 2) := by rw [hxy, huv]

/-- **Unconditional cusp three-term identity** (`q = 0`): exact trigonometry,
zero assumptions. -/
theorem weierstrassThreeTermIdentity_cusp_zero : WeierstrassThreeTermIdentity 0 := by
  intro a b c d
  rw [sigmaNorm_cusp_four (x := a) (y := b) (u := c) (v := d),
    sigmaNorm_cusp_four (x := b) (y := c) (u := a) (v := d),
    sigmaNorm_cusp_four (x := c) (y := a) (u := b) (v := d)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
  field_simp [hpi, hpi4]
  ring

/-- **Weierstrass three-term identity ⇒ Stange elliptic net** (arbitrary rank and
arbitrary additive homomorphism `L : A →+ ℂ`). -/
theorem isEllipticNet_of_weierstrassThreeTerm {q : ℂ}
    (hW : WeierstrassThreeTermIdentity q) :
    ∀ (A : Type*) [AddCommGroup A], ∀ (L : A →+ ℂ),
      IsEllipticNet (fun v => sigmaNormProd q (L v)) := by
  intro A _ L
  refine ⟨?_, ?_, ?_⟩
  · change sigmaNormProd q (L 0) = 0
    rw [L.map_zero]
    exact sigmaNormProd_zero q
  · intro v
    change sigmaNormProd q (L (-v)) = -sigmaNormProd q (L v)
    rw [L.map_neg]
    exact sigmaNormProd_neg q (L v)
  · intro p q₁ r s
    have h := hW (L p + L s / 2) (L q₁ + L s / 2) (L r + L s / 2) (L s / 2)
    rw [show (L p + L s / 2) + (L q₁ + L s / 2) = L p + L q₁ + L s by ring,
        show (L p + L s / 2) - (L q₁ + L s / 2) = L p - L q₁ by ring,
        show (L q₁ + L s / 2) + (L r + L s / 2) = L q₁ + L r + L s by ring,
        show (L q₁ + L s / 2) - (L r + L s / 2) = L q₁ - L r by ring,
        show (L r + L s / 2) + (L p + L s / 2) = L r + L p + L s by ring,
        show (L r + L s / 2) - (L p + L s / 2) = L r - L p by ring,
        show (L r + L s / 2) + (L s / 2) = L r + L s by ring,
        show (L r + L s / 2) - (L s / 2) = L r by ring,
        show (L p + L s / 2) + (L s / 2) = L p + L s by ring,
        show (L p + L s / 2) - (L s / 2) = L p by ring,
        show (L q₁ + L s / 2) + (L s / 2) = L q₁ + L s by ring,
        show (L q₁ + L s / 2) - (L s / 2) = L q₁ by ring] at h
    simpa [stangeExpr] using h

/-- **Exponential quadratic factor is an exact Stange quadratic scaler**:
for any `c : ℂ` and additive `L : A →+ ℂ`,
`v ↦ exp(c · (L v)²)` is a quadratic scaling factor (Stange 2011, Section 2). -/
theorem isQuadraticScaler_exp_quad {A : Type*} [AddCommGroup A]
    (c : ℂ) (L : A →+ ℂ) :
    IsQuadraticScaler (fun v : A => Complex.exp (c * (L v) ^ 2)) := by
  constructor
  · intro v
    dsimp only; rw [L.map_neg, neg_sq]
  · intro p q r s
    simp only [map_add, map_sub]
    have hl : Complex.exp (c * (L p + L q + L s) ^ 2) *
        Complex.exp (c * (L p - L q) ^ 2) *
        Complex.exp (c * (L r + L s) ^ 2) *
        Complex.exp (c * (L r) ^ 2) =
        Complex.exp (c * ((L p + L q + L s) ^ 2 + (L p - L q) ^ 2 +
          (L r + L s) ^ 2 + (L r) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have hr : Complex.exp (c * (L q + L r + L s) ^ 2) *
        Complex.exp (c * (L q - L r) ^ 2) *
        Complex.exp (c * (L p + L s) ^ 2) *
        Complex.exp (c * (L p) ^ 2) =
        Complex.exp (c * ((L q + L r + L s) ^ 2 + (L q - L r) ^ 2 +
          (L p + L s) ^ 2 + (L p) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [hl, hr]
    congr 1
    ring

/-- **Weierstrass sigma with exponential factor is an elliptic net**:
if `WeierstrassThreeTermIdentity q` holds, then for any `c : ℂ` and additive `L`,
`v ↦ exp(c · (L v)²) · σ_q(L v)` is a Stange elliptic net (`IsEllipticNet.scale`). -/
theorem isEllipticNet_weierstrassSigma_of_threeTerm {q : ℂ}
    (hW : WeierstrassThreeTermIdentity q) {A : Type*} [AddCommGroup A]
    (L : A →+ ℂ) (c : ℂ) :
    IsEllipticNet (fun v => Complex.exp (c * (L v) ^ 2) * sigmaNormProd q (L v)) :=
  (isEllipticNet_of_weierstrassThreeTerm hW A L).scale (isQuadraticScaler_exp_quad c L)

/-! ## 6. Exact Weierstrass normalization `σ'(0) = 1` -/

/-- General differentiation lemma for products `w ↦ ∏' n, (1 + w aₙ)` with
`∑ ‖aₙ‖ < ∞`: derivative at `0` equals `∑' aₙ`. -/
private lemma hasDerivAt_tprod_one_add {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖)) :
    HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * a n)) (∑' n : ℕ, a n) 0 := by
  let P : ℂ → ℂ := fun w => ∏' n : ℕ, (1 + w * a n)
  have hmul : ∀ w : ℂ, Multipliable (fun n : ℕ => 1 + w * a n) := by
    intro w
    refine multipliable_one_add_of_summable ?_
    have h := ha.mul_left ‖w‖
    refine h.congr fun n => ?_
    rw [norm_mul]
  have hP0 : P 0 = 1 := by
    simp only [P, zero_mul, add_zero]
    exact tprod_one
  have htele : ∀ (N : ℕ) (w : ℂ),
      (∏ n ∈ Finset.range N, (1 + w * a n)) - 1 =
        w * ∑ n ∈ Finset.range N, a n *
          (∏ k ∈ Finset.range n, (1 + w * a k)) := by
    intro N w
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hPN : (∏ n ∈ Finset.range N, (1 + w * a n)) =
          1 + w * ∑ n ∈ Finset.range N, a n *
            (∏ k ∈ Finset.range n, (1 + w * a k)) := by
        rw [← ih]
        ring
      rw [hPN]
      ring
  let f : ℕ → ℂ → ℂ := fun n w => a n *
    ∏ k ∈ Finset.range n, (1 + w * a k)
  have hprod_lim : ∀ n : ℕ,
      Tendsto (fun w : ℂ => ∏ k ∈ Finset.range n, (1 + w * a k)) (𝓝[≠] 0) (𝓝 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlin : Tendsto (fun w : ℂ => 1 + w * a n) (𝓝[≠] 0) (𝓝 (1 + 0 * a n)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      have hm := ih.mul hlin
      simpa [Finset.prod_range_succ] using hm
  have hpoint : ∀ n : ℕ, Tendsto (fun w : ℂ => f n w) (𝓝[≠] 0) (𝓝 (a n)) := by
    intro n
    have h := (hprod_lim n).const_mul (a n)
    simpa [f] using h
  let S : ℝ := ∑' n : ℕ, ‖a n‖
  let B : ℕ → ℝ := fun n => ‖a n‖ * Real.exp S
  have hB_sum : Summable B := by
    have h := ha.mul_left (Real.exp S)
    refine h.congr fun n => ?_
    exact mul_comm (Real.exp S) ‖a n‖
  have hbound_all : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ n : ℕ, ‖f n w‖ ≤ B n := by
    intro w hw n
    have hprod_bound : ‖∏ k ∈ Finset.range n, (1 + w * a k)‖ ≤ Real.exp S := by
      calc ‖∏ k ∈ Finset.range n, (1 + w * a k)‖
          ≤ ∏ k ∈ Finset.range n, ‖1 + w * a k‖ := le_of_eq (norm_prod _ _)
        _ ≤ ∏ k ∈ Finset.range n, (1 + ‖w‖ * ‖a k‖) := by
            refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
            calc ‖1 + w * a k‖ ≤ ‖(1 : ℂ)‖ + ‖w * a k‖ := norm_add_le _ _
              _ = 1 + ‖w‖ * ‖a k‖ := by rw [norm_one, norm_mul]
        _ ≤ ∏ k ∈ Finset.range n, Real.exp (‖w‖ * ‖a k‖) := by
            refine Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => ?_)
            have h := Real.add_one_le_exp (‖w‖ * ‖a k‖)
            linarith
        _ = Real.exp (∑ k ∈ Finset.range n, ‖w‖ * ‖a k‖) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp S := by
            apply Real.exp_le_exp.mpr
            calc ∑ k ∈ Finset.range n, ‖w‖ * ‖a k‖
                = ‖w‖ * ∑ k ∈ Finset.range n, ‖a k‖ := by rw [Finset.mul_sum]
              _ ≤ 1 * ∑ k ∈ Finset.range n, ‖a k‖ := by
                  have hs : 0 ≤ ∑ k ∈ Finset.range n, ‖a k‖ :=
                    Finset.sum_nonneg fun k _ => norm_nonneg _
                  exact mul_le_mul_of_nonneg_right hw hs
              _ = ∑ k ∈ Finset.range n, ‖a k‖ := one_mul _
              _ ≤ ∑' k : ℕ, ‖a k‖ :=
                  Summable.sum_le_tsum (Finset.range n)
                    (fun k _ => norm_nonneg _) ha
              _ = S := rfl
    calc ‖f n w‖ = ‖a n‖ * ‖∏ k ∈ Finset.range n, (1 + w * a k)‖ := by
          simp [f]
      _ ≤ ‖a n‖ * Real.exp S :=
          mul_le_mul_of_nonneg_left hprod_bound (norm_nonneg _)
      _ = B n := rfl
  have hlim_sum : Tendsto (fun w : ℂ => ∑' n : ℕ, f n w) (𝓝[≠] 0)
      (𝓝 (∑' n : ℕ, a n)) := by
    refine tendsto_tsum_of_dominated_convergence hB_sum hpoint ?_
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)
    filter_upwards [hball] with w hw
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    exact hbound_all w hw'
  have hquot : ∀ᶠ w : ℂ in 𝓝[≠] 0, (P w - 1) / w = ∑' n : ℕ, f n w := by
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwne
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    have hsum_f : Summable (fun n : ℕ => f n w) :=
      Summable.of_norm_bounded hB_sum (hbound_all w hw')
    have hPw : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 + w * a n)) atTop
        (𝓝 (P w)) := (hmul w).hasProd.tendsto_prod_nat
    have hL : Tendsto (fun N : ℕ =>
        ((∏ n ∈ Finset.range N, (1 + w * a n)) - 1) / w) atTop
        (𝓝 ((P w - 1) / w)) :=
      (hPw.sub tendsto_const_nhds).div_const w
    have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n w) atTop
        (𝓝 (∑' n : ℕ, f n w)) := hsum_f.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ,
        ((∏ n ∈ Finset.range N, (1 + w * a n)) - 1) / w =
          ∑ n ∈ Finset.range N, f n w := by
      intro N
      rw [htele N w, mul_div_cancel_left₀ _ hwne]
    have hlim := tendsto_nhds_unique (hL.congr' (Eventually.of_forall heq)) hR
    exact hlim
  have hfinal : Tendsto (fun w : ℂ => (P w - 1) / w) (𝓝[≠] 0)
      (𝓝 (∑' n : ℕ, a n)) := hlim_sum.congr' (hquot.mono fun _ h => h.symm)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hfinal.congr' ?_
  filter_upwards with t
  change (P t - 1) / t = t⁻¹ • (P (0 + t) - P 0)
  rw [zero_add, hP0, div_eq_mul_inv, smul_eq_mul]
  ring

/-- **Exact Weierstrass normalization `σ'(0) = 1`** for every `‖q‖ < 1`. -/
theorem hasDerivAt_sigmaNormProd_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (sigmaNormProd q) 1 0 := by
  let c : ℕ → ℂ := fun n => 4 * sigmaC q n
  have hc_sum : Summable (fun n : ℕ => ‖c n‖) := by
    have h := (summable_norm_sigmaC hq).mul_left (4 : ℝ)
    refine h.congr fun n => ?_
    simp [c]
  have hG : HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) (∑' n : ℕ, c n) 0 :=
    hasDerivAt_tprod_one_add hc_sum
  have hsin1 : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) (Real.pi : ℂ) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
      have h := HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id (0 : ℂ))
      simpa using h
    have h := HasDerivAt.comp (0 : ℂ) (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)) hlin
    convert h using 1
    · rfl
    · simp
  have hsin2 : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) ^ 2) 0 0 := by
    have h := HasDerivAt.mul hsin1 hsin1
    convert h using 1; ext z; exact sq _ ; simp [Complex.sin_zero]
  have hsin_div : HasDerivAt
      (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) 1 0 := by
    have h := HasDerivAt.div_const hsin1 (Real.pi : ℂ)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    simpa [div_self hpi] using h
  have hG' : HasDerivAt (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) (∑' n : ℕ, c n)
      (Complex.sin ((Real.pi : ℂ) * 0) ^ 2) := by
    simpa using hG
  have hcomp : HasDerivAt
      (fun z : ℂ => ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n)) 0 0 := by
    have h := HasDerivAt.comp (0 : ℂ) hG' hsin2
    convert h using 1
    · rfl
    · simp
  have hP : ∀ z : ℂ, (∏' n : ℕ, sigmaNormFactor q z n) =
      ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    intro z
    refine tprod_congr fun n => ?_
    change sigmaNormFactor q z n =
      1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)
    exact sigmaNormFactor_eq_one_add hq z n
  have hσ : ∀ z : ℂ, sigmaNormProd q z =
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    intro z
    rw [sigmaNormProd_eq_tprod, hP z]
  have hG0 : (∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * 0) ^ 2 * c n)) = 1 := by
    have hone : ∀ n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * 0) ^ 2 * c n) = 1 := by
      intro n
      simp [Complex.sin_zero]
    simp_rw [hone]
    exact tprod_one
  have hprod := HasDerivAt.mul hsin_div hcomp
  have hfeq : (fun z : ℂ => sigmaNormProd q z) = fun z : ℂ =>
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    funext z
    exact hσ z
  change HasDerivAt (fun z : ℂ => sigmaNormProd q z) 1 0; rw [hfeq]
  convert hprod using 1
  simp [Complex.sin_zero]

/-! ## 9. Unconditional Weierstrass three-term identity for all `‖q‖ < 1`
(via the doubly-periodic Liouville theorem on the fundamental parallelogram) -/

/-- Period lattice `Λ_τ = ℤ + ℤτ`. -/
private def InLattice (τ z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ

private lemma InLattice.zero (τ : ℂ) : InLattice τ 0 :=
  ⟨0, 0, by simp⟩

private lemma InLattice.add {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z + w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩

private lemma InLattice.sub {τ z w : ℂ} (hz : InLattice τ z) (hw : InLattice τ w) :
    InLattice τ (z - w) := by
  rcases hz with ⟨m₁, n₁, rfl⟩
  rcases hw with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ - m₂, n₁ - n₂, by push_cast; ring⟩

private lemma InLattice.neg {τ z : ℂ} (hz : InLattice τ z) : InLattice τ (-z) := by
  rcases hz with ⟨m, n, rfl⟩
  exact ⟨-m, -n, by push_cast; ring⟩

/-- For `0 < Im τ`, `q = e^{2πiτ}` satisfies `‖q‖ < 1`. -/
private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)‖ < 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * τ =
      ((2 : ℂ) * (Real.pi : ℂ) * τ) * Complex.I := by ring
  rw [harg, Complex.norm_exp_mul_I]
  have him : ((2 : ℂ) * (Real.pi : ℂ) * τ).im = 2 * Real.pi * τ.im := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [him, Real.exp_lt_one_iff]
  have hpos : 0 < 2 * Real.pi * τ.im :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  linarith

/-- Every nonzero `q` in the open unit disc has a period `τ` with `0 < Im τ`
and `q = e^{2πiτ}`. -/
private lemma exists_tau_of_mem_ball_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have h1 : (2 : ℂ) ≠ 0 := by norm_num
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
  let τ : ℂ := Complex.log q / (2 * (Real.pi : ℂ) * Complex.I)
  refine ⟨τ, ?_, ?_⟩
  · have hτeq : τ = -(Complex.I * Complex.log q) / (2 * (Real.pi : ℂ)) := by
      dsimp only [τ]
      field_simp [hc, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hτeq]
    have hre : (Complex.log q).re = Real.log ‖q‖ := Complex.log_re q
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    have him : (-(Complex.I * Complex.log q) / (2 * (Real.pi : ℂ))).im =
        -Real.log ‖q‖ / (2 * Real.pi) := by
      have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_im, Complex.neg_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hre]
    rw [him]
    exact div_pos (neg_pos.mpr hlog_neg) (mul_pos (by norm_num) Real.pi_pos)
  · have hmul : 2 * (Real.pi : ℂ) * Complex.I * τ = Complex.log q := by
      dsimp only [τ]
      exact mul_div_cancel₀ _ hc
    rw [hmul, Complex.exp_log hq0]

/-- Entireness of `w ↦ ∏' n, (1 + w * a n)` when `∑ ‖a n‖ < ∞`. -/
private lemma differentiable_tprod_one_add {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖)) :
    Differentiable ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * a n)) := by
  intro w₀
  let R : ℝ := ‖w₀‖ + 1
  have hR : 0 < R := by positivity
  have hu : Summable (fun n : ℕ => R * ‖a n‖) := ha.mul_left R
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖w * a n‖ ≤ R * ‖a n‖ := by
    refine Eventually.of_forall fun n w hw => ?_
    rw [norm_mul]
    have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
    exact mul_le_mul_of_nonneg_right hwR (norm_nonneg _)
  have hcts : ∀ n : ℕ, ContinuousOn (fun w : ℂ => w * a n) (Metric.ball (0 : ℂ) R) :=
    fun n => (continuous_id.mul continuous_const).continuousOn
  have hloc := hu.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball hbound hcts
  have htend := hloc.tendstoLocallyUniformlyOn_finsetRange
  have hF : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ => ∏ n ∈ Finset.range N, (1 + w * a n))
        (Metric.ball (0 : ℂ) R) :=
    Eventually.of_forall fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.prod_range_succ]
        exact ih.mul (((differentiable_const (1 : ℂ)).add (differentiable_id.mul_const (a N))).differentiableOn)
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * a n))
      (Metric.ball (0 : ℂ) R) :=
    htend.differentiableOn hF Metric.isOpen_ball
  have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) R := by
    simp [mem_ball, dist_zero_right, R]
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀)

/-- **Entireness of `sigmaNormProd q`** for every `‖q‖ < 1`. -/
theorem differentiable_sigmaNormProd {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (sigmaNormProd q) := by
  let c : ℕ → ℂ := fun n => 4 * sigmaC q n
  have hc_sum : Summable (fun n : ℕ => ‖c n‖) := by
    have h := (summable_norm_sigmaC hq).mul_left (4 : ℝ)
    refine h.congr fun n => ?_
    simp [c]
  have hG : Differentiable ℂ (fun w : ℂ => ∏' n : ℕ, (1 + w * c n)) :=
    differentiable_tprod_one_add hc_sum
  have hsin : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  have hsin_div : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) :=
    hsin.div_const (Real.pi : ℂ)
  have hsin_sq : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) ^ 2) :=
    hsin.pow 2
  have hfeq : sigmaNormProd q = fun z : ℂ =>
      (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) *
        ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * c n) := by
    funext z
    rw [sigmaNormProd_eq_tprod]
    congr 1
    refine tprod_congr fun n => ?_
    exact sigmaNormFactor_eq_one_add hq z n
  rw [hfeq]
  exact hsin_div.mul (hG.comp hsin_sq)

private lemma sigmaNormProd_sub_one (q z : ℂ) :
    sigmaNormProd q (z - 1) = -sigmaNormProd q z := by
  have h := sigmaNormProd_add_one q (z - 1)
  rw [sub_add_cancel] at h
  linear_combination h

private lemma sigmaNormProd_sub_tau {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q (z - τ) =
      -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q z := by
  have h := sigmaNormProd_add_tau (τ := τ) (z := z - τ) hτ hq_eq
  rw [sub_add_cancel] at h
  have hmul : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 1 := by
    rw [← Complex.exp_add]
    have : (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) +
        (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc sigmaNormProd q (z - τ)
      = 1 * sigmaNormProd q (z - τ) := (one_mul _).symm
    _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ)) *
          sigmaNormProd q (z - τ) := by rw [hmul]
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z - τ) - (Real.pi : ℂ) * Complex.I * τ) *
            sigmaNormProd q (z - τ)) := by ring
    _ = -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z - (Real.pi : ℂ) * Complex.I * τ) *
          sigmaNormProd q z := by rw [← h]

/-- Full lattice quasi-periodicity of `sigmaNormProd q`: for every `ω = m + nτ ∈ Λ_τ`,
`σ(z + ω) = c * exp(k * z) * σ(z)` with `c ≠ 0`. -/
private lemma sigmaNormProd_add_lattice {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (m n : ℤ) :
    ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)) =
        c * Complex.exp (k * z) * sigmaNormProd q z := by
  have hm : ∀ (m : ℤ), ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, sigmaNormProd q (z + (m : ℂ)) = c * sigmaNormProd q z := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨1, one_ne_zero, fun z => by simp⟩
    | succ m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + (((m : ℤ) + 1 : ℤ) : ℂ) = (z + ((m : ℤ) : ℂ)) + 1 by push_cast; ring,
        sigmaNormProd_add_one, hfac z]
      ring
    | pred m ih =>
      rcases ih with ⟨c, hc, hfac⟩
      refine ⟨-c, neg_ne_zero.mpr hc, fun z => ?_⟩
      rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (z + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring,
        sigmaNormProd_sub_one, hfac z]
      ring
  have hn : ∀ (n : ℤ), ∃ c k : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, sigmaNormProd q (z + (n : ℂ) * τ) = c * Complex.exp (k * z) * sigmaNormProd q z := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, fun z => by simp⟩
    | succ n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k - 2 * (Real.pi : ℂ) * Complex.I, ?_, fun z => ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _)
      · rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (z + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring,
          sigmaNormProd_add_tau hτ hq_eq]
        rw [hfac z]
        have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        calc -Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
            = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + ((n : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
          _ = -c * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) *
              Complex.exp ((k - 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
          _ = _ := by ring
    | pred n ih =>
      rcases ih with ⟨c, k, hc, hfac⟩
      refine ⟨-c * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
          (Real.pi : ℂ) * Complex.I * τ), k + 2 * (Real.pi : ℂ) * Complex.I, ?_, fun z => ?_⟩
      · exact mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _)
      · rw [show z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring,
          sigmaNormProd_sub_tau hτ hq_eq]
        rw [hfac z]
        have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
            (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) *
            Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        calc -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
              (Real.pi : ℂ) * Complex.I * τ) * (c * Complex.exp (k * z) * sigmaNormProd q z)
            = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + ((-(n : ℤ) : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) * Complex.exp (k * z)) * sigmaNormProd q z := by ring
          _ = -c * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((-(n : ℤ) : ℤ) : ℂ) * τ) -
                (Real.pi : ℂ) * Complex.I * τ) *
              Complex.exp ((k + 2 * (Real.pi : ℂ) * Complex.I) * z)) * sigmaNormProd q z := by rw [hexp]
          _ = _ := by ring
  rcases hm m with ⟨cm, hcm, hfm⟩
  rcases hn n with ⟨cn, kn, hcn, hfn⟩
  refine ⟨cn * cm * Complex.exp (kn * (m : ℂ)), kn,
    mul_ne_zero (mul_ne_zero hcn hcm) (Complex.exp_ne_zero _), fun z => ?_⟩
  rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring,
    hfn (z + (m : ℂ)), hfm z, show kn * (z + (m : ℂ)) = kn * (m : ℂ) + kn * z by ring,
    Complex.exp_add]
  ring

/-- **Exact zero set of `sigmaNormProd q`**: `σ(z) = 0 ↔ z ∈ ℤ + ℤτ`. -/
lemma sigmaNormProd_eq_zero_iff {τ z : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) :
    sigmaNormProd q z = 0 ↔ InLattice τ z := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  constructor
  · intro hz
    rw [sigmaNormProd_eq_tprod] at hz
    rcases mul_eq_zero.mp hz with hsin | htprod
    · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hs0 : Complex.sin ((Real.pi : ℂ) * z) = 0 := (div_eq_zero_iff.mp hsin).resolve_right hpi
      rw [Complex.sin_eq_zero_iff] at hs0
      rcases hs0 with ⟨m, hm⟩
      exact ⟨m, 0, mul_left_cancel₀ hpi (by simpa [mul_comm] using hm)⟩
    · by_contra hnot
      have hfac_ne : ∀ n : ℕ, 1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n) ≠ 0 := by
        intro n h0
        rw [← sigmaNormFactor_eq_one_add hqnorm z n] at h0
        simp only [sigmaNormFactor, sigmaNormFactorU] at h0
        have hden : (1 - q ^ (n + 1)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (one_sub_pow_succ_ne_zero hqnorm n)
        have hnum : (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1)) *
            (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ * q ^ (n + 1)) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right hden
        have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have h1 : (2 : ℂ) ≠ 0 := by norm_num
          have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
        have hqn : q ^ (n + 1) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℂ) * τ)) := by
          rw [hq_eq, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rcases mul_eq_zero.mp hnum with h1 | h2
        · have he1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + (n + 1 : ℂ) * τ)) = 1 := by
            have heq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * q ^ (n + 1) = 1 :=
              (sub_eq_zero.mp h1).symm
            rw [hqn, ← Complex.exp_add] at heq
            simpa [mul_add] using heq
          rcases Complex.exp_eq_one_iff.mp he1 with ⟨m, hm⟩
          have hlin : z + (n + 1 : ℂ) * τ = (m : ℂ) :=
            mul_left_cancel₀ hc (by simpa [mul_comm] using hm)
          exact hnot ⟨m, -(n + 1 : ℤ), by push_cast; linear_combination hlin⟩
        · have he2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-z + (n + 1 : ℂ) * τ)) = 1 := by
            have heq : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))⁻¹ * q ^ (n + 1) = 1 :=
              (sub_eq_zero.mp h2).symm
            rw [hqn, ← Complex.exp_neg, ← Complex.exp_add] at heq
            have : -(2 * (Real.pi : ℂ) * Complex.I * z) +
                2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℂ) * τ) =
                2 * (Real.pi : ℂ) * Complex.I * (-z + (n + 1 : ℂ) * τ) := by ring
            rwa [this] at heq
          rcases Complex.exp_eq_one_iff.mp he2 with ⟨m, hm⟩
          have hlin : -z + (n + 1 : ℂ) * τ = (m : ℂ) :=
            mul_left_cancel₀ hc (by simpa [mul_comm] using hm)
          exact hnot ⟨-m, (n + 1 : ℤ), by push_cast; linear_combination -hlin⟩
      have hsum : Summable (fun n : ℕ =>
          ‖Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)‖) := by
        have h := (summable_norm_sigmaC hqnorm).mul_left
          (‖Complex.sin ((Real.pi : ℂ) * z) ^ 2‖ * 4)
        refine h.congr fun n => ?_
        simp [mul_assoc]
      have hne := tprod_one_add_ne_zero_of_summable hfac_ne hsum
      have heq : (∏' n : ℕ, sigmaNormFactor q z n) =
          ∏' n : ℕ, (1 + Complex.sin ((Real.pi : ℂ) * z) ^ 2 * (4 * sigmaC q n)) :=
        tprod_congr fun n => sigmaNormFactor_eq_one_add hqnorm z n
      exact hne (heq ▸ htprod)
  · rintro ⟨m, n, rfl⟩
    rcases sigmaNormProd_add_lattice hτ hq_eq m n with ⟨c, k, _, hfac⟩
    simpa [sigmaNormProd_zero] using hfac 0

/-- Every zero of `sigmaNormProd q` is simple: `σ'(ω) ≠ 0` for all `ω ∈ ℤ + ℤτ`. -/
private lemma deriv_sigmaNormProd_ne_zero_of_inLattice {τ ω : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (hω : InLattice τ ω) :
    deriv (sigmaNormProd q) ω ≠ 0 := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  rcases hω with ⟨m, n, rfl⟩
  rcases sigmaNormProd_add_lattice hτ hq_eq m n with ⟨c, k, hc, hfac⟩
  have hL : HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ)))
      (deriv (sigmaNormProd q) ((m : ℂ) + (n : ℂ) * τ)) 0 := by
    have hd : HasDerivAt (sigmaNormProd q)
        (deriv (sigmaNormProd q) (0 + ((m : ℂ) + (n : ℂ) * τ)))
        (0 + ((m : ℂ) + (n : ℂ) * τ)) := by
      rw [zero_add]
      exact (differentiable_sigmaNormProd hqnorm ((m : ℂ) + (n : ℂ) * τ)).hasDerivAt
    have ht : HasDerivAt (fun z : ℂ => z + ((m : ℂ) + (n : ℂ) * τ)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).add_const _
    have hcomp := hd.comp (0 : ℂ) ht
    change HasDerivAt (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) _ 0 at hcomp
    rw [zero_add, mul_one] at hcomp
    exact hcomp
  have hR : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z) c 0 := by
    have hE : HasDerivAt (fun z : ℂ => c * Complex.exp (k * z)) (c * k) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => k * z) k 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul k
      have hexp := (Complex.hasDerivAt_exp (k * 0)).comp (0 : ℂ) hlin
      simpa using hexp.const_mul c
    have hσ := hasDerivAt_sigmaNormProd_zero hqnorm
    convert hE.mul hσ using 1
    simp [sigmaNormProd_zero]
  have hfun : (fun z : ℂ => sigmaNormProd q (z + ((m : ℂ) + (n : ℂ) * τ))) =
      fun z : ℂ => c * Complex.exp (k * z) * sigmaNormProd q z := funext hfac
  rw [hfun] at hL
  rw [hL.unique hR]
  exact hc

private noncomputable def weierstrassF (q b c d a : ℂ) : ℂ :=
  sigmaNormProd q (a + b) * sigmaNormProd q (a - b) *
      sigmaNormProd q (c + d) * sigmaNormProd q (c - d) +
    sigmaNormProd q (b + c) * sigmaNormProd q (b - c) *
      sigmaNormProd q (a + d) * sigmaNormProd q (a - d) +
    sigmaNormProd q (c + a) * sigmaNormProd q (c - a) *
      sigmaNormProd q (b + d) * sigmaNormProd q (b - d)

private lemma sigmaPair_add_one (q x a : ℂ) :
    sigmaNormProd q ((a + 1) + x) * sigmaNormProd q ((a + 1) - x) =
      sigmaNormProd q (a + x) * sigmaNormProd q (a - x) := by
  rw [show (a + 1) + x = (a + x) + 1 by ring, show (a + 1) - x = (a - x) + 1 by ring,
    sigmaNormProd_add_one, sigmaNormProd_add_one]
  ring

private lemma sigmaPair_add_tau {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (x a : ℂ) :
    sigmaNormProd q ((a + τ) + x) * sigmaNormProd q ((a + τ) - x) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) *
        (sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) := by
  rw [show (a + τ) + x = (a + x) + τ by ring, show (a + τ) - x = (a - x) + τ by ring,
    sigmaNormProd_add_tau hτ hq_eq, sigmaNormProd_add_tau hτ hq_eq]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
        (Real.pi : ℂ) * Complex.I * τ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
        (Real.pi : ℂ) * Complex.I * τ) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (a + x)) *
        (-Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
          (Real.pi : ℂ) * Complex.I * τ) * sigmaNormProd q (a - x))
      = (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a + x) -
            (Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a - x) -
            (Real.pi : ℂ) * Complex.I * τ)) *
        (sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) := by ring
    _ = _ := by rw [hexp]

private lemma weierstrassF_differentiable {q : ℂ} (hq : ‖q‖ < 1) (b c d : ℂ) :
    Differentiable ℂ (weierstrassF q b c d) := by
  have hσ := differentiable_sigmaNormProd hq
  have hpair : ∀ x : ℂ, Differentiable ℂ (fun a => sigmaNormProd q (a + x) * sigmaNormProd q (a - x)) :=
    fun x => (hσ.comp (differentiable_id.add_const x)).mul (hσ.comp (differentiable_id.sub_const x))
  have h3 : Differentiable ℂ (fun a => sigmaNormProd q (c + a) * sigmaNormProd q (c - a)) :=
    (hσ.comp (differentiable_id.const_add c)).mul (hσ.comp (differentiable_const c |>.sub differentiable_id))
  unfold weierstrassF
  exact (((hpair b).mul_const _).mul_const _ |>.add
    (((differentiable_const _).mul (hσ.comp (differentiable_id.add_const d))).mul
      (hσ.comp (differentiable_id.sub_const d)))).add ((h3.mul_const _).mul_const _)

private lemma weierstrassF_neg (q b c d a : ℂ) :
    weierstrassF q b c d (-a) = weierstrassF q b c d a := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (-a + b) = -sigmaNormProd q (a - b) := by
    rw [show -a + b = -(a - b) by ring, sigmaNormProd_neg]
  have h2 : sigmaNormProd q (-a - b) = -sigmaNormProd q (a + b) := by
    rw [show -a - b = -(a + b) by ring, sigmaNormProd_neg]
  have h3 : sigmaNormProd q (-a + d) = -sigmaNormProd q (a - d) := by
    rw [show -a + d = -(a - d) by ring, sigmaNormProd_neg]
  have h4 : sigmaNormProd q (-a - d) = -sigmaNormProd q (a + d) := by
    rw [show -a - d = -(a + d) by ring, sigmaNormProd_neg]
  rw [h1, h2, h3, h4, show c + -a = c - a by ring, show c - -a = c + a by ring]
  ring

private lemma weierstrassF_self_d (q b c d : ℂ) :
    weierstrassF q b c d d = 0 := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (d - b) = -sigmaNormProd q (b - d) := by
    rw [show d - b = -(b - d) by ring, sigmaNormProd_neg]
  have h2 : sigmaNormProd q (d - d) = 0 := by rw [sub_self, sigmaNormProd_zero]
  have h3 : sigmaNormProd q (d + b) = sigmaNormProd q (b + d) := by rw [add_comm]
  rw [h1, h2, h3]
  ring

private lemma weierstrassF_self_b (q b c d : ℂ) :
    weierstrassF q b c d b = 0 := by
  unfold weierstrassF
  have h1 : sigmaNormProd q (b - b) = 0 := by rw [sub_self, sigmaNormProd_zero]
  have h2 : sigmaNormProd q (c - b) = -sigmaNormProd q (b - c) := by
    rw [show c - b = -(b - c) by ring, sigmaNormProd_neg]
  have h3 : sigmaNormProd q (c + b) = sigmaNormProd q (b + c) := by rw [add_comm]
  rw [h1, h2, h3]
  ring

private lemma weierstrassF_add_one (q b c d a : ℂ) :
    weierstrassF q b c d (a + 1) = weierstrassF q b c d a := by
  unfold weierstrassF
  have hc_eq : ∀ x : ℂ, sigmaNormProd q (c + x) * sigmaNormProd q (c - x) =
      -(sigmaNormProd q (x + c) * sigmaNormProd q (x - c)) := by
    intro x
    rw [show c + x = x + c by ring, show c - x = -(x - c) by ring, sigmaNormProd_neg]
    ring
  rw [hc_eq (a + 1), hc_eq a]
  have h1 := sigmaPair_add_one q b a
  have h2 := sigmaPair_add_one q d a
  have h3 := sigmaPair_add_one q c a
  linear_combination (sigmaNormProd q (c + d) * sigmaNormProd q (c - d)) * h1 +
    (sigmaNormProd q (b + c) * sigmaNormProd q (b - c)) * h2 -
    (sigmaNormProd q (b + d) * sigmaNormProd q (b - d)) * h3

private lemma weierstrassF_add_tau {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) (b c d a : ℂ) :
    weierstrassF q b c d (a + τ) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * a - 2 * (Real.pi : ℂ) * Complex.I * τ) *
        weierstrassF q b c d a := by
  unfold weierstrassF
  have hc_eq : ∀ x : ℂ, sigmaNormProd q (c + x) * sigmaNormProd q (c - x) =
      -(sigmaNormProd q (x + c) * sigmaNormProd q (x - c)) := by
    intro x
    rw [show c + x = x + c by ring, show c - x = -(x - c) by ring, sigmaNormProd_neg]
    ring
  rw [hc_eq (a + τ), hc_eq a]
  have h1 := sigmaPair_add_tau hτ hq_eq b a
  have h2 := sigmaPair_add_tau hτ hq_eq d a
  have h3 := sigmaPair_add_tau hτ hq_eq c a
  linear_combination (sigmaNormProd q (c + d) * sigmaNormProd q (c - d)) * h1 +
    (sigmaNormProd q (b + c) * sigmaNormProd q (b - c)) * h2 -
    (sigmaNormProd q (b + d) * sigmaNormProd q (b - d)) * h3

private lemma weierstrassF_eq_zero_add_lattice {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    {b c d a : ℂ} (ha : weierstrassF q b c d a = 0) (m n : ℤ) :
    weierstrassF q b c d (a + ((m : ℂ) + (n : ℂ) * τ)) = 0 := by
  have h1_sub : ∀ x : ℂ, weierstrassF q b c d x = 0 → weierstrassF q b c d (x - 1) = 0 := by
    intro x hx
    have h := weierstrassF_add_one q b c d (x - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans hx
  have hτ_sub : ∀ x : ℂ, weierstrassF q b c d x = 0 → weierstrassF q b c d (x - τ) = 0 := by
    intro x hx
    have h := weierstrassF_add_tau hτ hq_eq b c d (x - τ)
    rw [sub_add_cancel, hx] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
  have hm : weierstrassF q b c d (a + (m : ℂ)) = 0 := by
    induction m using Int.induction_on with
    | zero => simpa using ha
    | succ m ih =>
      rw [show a + (((m : ℤ) + 1 : ℤ) : ℂ) = (a + ((m : ℤ) : ℂ)) + 1 by push_cast; ring,
        weierstrassF_add_one]
      exact ih
    | pred m ih =>
      rw [show a + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (a + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring]
      exact h1_sub _ ih
  have hn : ∀ x : ℂ, weierstrassF q b c d x = 0 →
      weierstrassF q b c d (x + (n : ℂ) * τ) = 0 := by
    intro x hx
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [show x + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring,
        weierstrassF_add_tau hτ hq_eq]
      rw [ih, mul_zero]
    | pred n ih =>
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring]
      exact hτ_sub _ ih
  rw [show a + ((m : ℂ) + (n : ℂ) * τ) = (a + (m : ℂ)) + (n : ℂ) * τ by ring]
  exact hn _ hm

/-- Any continuous doubly-periodic function `ℂ → ℂ` with periods `1` and `τ` (`0 < Im τ`)
is bounded on `ℂ` (by compactness of the fundamental parallelogram). -/
private lemma isBounded_of_doubly_periodic {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hcont : Continuous H) (h1 : ∀ z, H (z + 1) = H z) (hτp : ∀ z, H (z + τ) = H z) :
    Bornology.IsBounded (Set.range H) := by
  have hlat : ∀ (m n : ℤ) (z : ℂ), H (z + ((m : ℂ) + (n : ℂ) * τ)) = H z := by
    intro m n z
    have h1s : ∀ x, H (x - 1) = H x := fun x => by
      have h := h1 (x - 1); rw [sub_add_cancel] at h; exact h.symm
    have hτs : ∀ x, H (x - τ) = H x := fun x => by
      have h := hτp (x - τ); rw [sub_add_cancel] at h; exact h.symm
    have hm : ∀ x, H (x + (m : ℂ)) = H x := by
      intro x
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show x + (((m : ℤ) + 1 : ℤ) : ℂ) = (x + ((m : ℤ) : ℂ)) + 1 by push_cast; ring, h1]; exact ih
      | pred m ih =>
        rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (x + ((-(m : ℤ) : ℤ) : ℂ)) - 1 by push_cast; ring, h1s]; exact ih
    have hn : ∀ x, H (x + (n : ℂ) * τ) = H x := by
      intro x
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show x + (((n : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((n : ℤ) : ℂ) * τ) + τ by push_cast; ring, hτp]
        exact ih
      | pred n ih =>
        rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ = (x + ((-(n : ℤ) : ℤ) : ℂ) * τ) - τ by push_cast; ring, hτs]
        exact ih
    rw [show z + ((m : ℂ) + (n : ℂ) * τ) = (z + (m : ℂ)) + (n : ℂ) * τ by ring, hn, hm]
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let P : Set ℂ := φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hP_compact : IsCompact P := (isCompact_Icc.prod isCompact_Icc).image hφ
  have hsub : Set.range H ⊆ H '' P := by
    rintro _ ⟨z, rfl⟩
    let t : ℝ := z.im / τ.im
    let s : ℝ := z.re - t * τ.re
    let n : ℤ := ⌊t⌋
    let m : ℤ := ⌊s⌋
    let z₀ : ℂ := φ (s - (m : ℝ), t - (n : ℝ))
    have hz₀_mem : z₀ ∈ P :=
      ⟨(s - (m : ℝ), t - (n : ℝ)),
        ⟨⟨sub_nonneg.mpr (Int.floor_le s),
            by linarith [Int.lt_floor_add_one s]⟩,
         ⟨sub_nonneg.mpr (Int.floor_le t),
            by linarith [Int.lt_floor_add_one t]⟩⟩, rfl⟩
    have hzeq : z = z₀ + ((m : ℂ) + (n : ℂ) * τ) := by
      apply Complex.ext
      · simp [z₀, φ, s, Complex.add_re, Complex.mul_re]
        ring
      · simp [z₀, φ, t, Complex.add_im, Complex.mul_im]
        have hne : τ.im ≠ 0 := hτ.ne'
        field_simp [hne]
        ring
    exact ⟨z₀, hz₀_mem, (by rw [hzeq, hlat m n z₀])⟩
  exact (hP_compact.image hcont).isBounded.subset hsub

/-- Generic case of Weierstrass's three-term identity, proved via the
doubly-periodic Liouville theorem on the fundamental parallelogram. -/
private lemma weierstrassThreeTerm_generic {τ : ℂ} (hτ : 0 < τ.im) {q : ℂ}
    (hq_eq : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ))
    (a b c d : ℂ)
    (h2d : ¬InLattice τ (2 * d))
    (hbd1 : ¬InLattice τ (b + d))
    (hbd2 : ¬InLattice τ (b - d)) :
    weierstrassF q b c d a = 0 := by
  have hqnorm : ‖q‖ < 1 := hq_eq ▸ norm_exp_two_pi_I_mul_lt_one hτ
  let F : ℂ → ℂ := weierstrassF q b c d
  let G : ℂ → ℂ := fun z => sigmaNormProd q (z + d) * sigmaNormProd q (z - d)
  have hF_diff : Differentiable ℂ F := weierstrassF_differentiable hqnorm b c d
  have hG_diff : Differentiable ℂ G := by
    have hσ := differentiable_sigmaNormProd hqnorm
    exact (hσ.comp (differentiable_id.add_const d)).mul (hσ.comp (differentiable_id.sub_const d))
  have hF_zero_of_G : ∀ z, G z = 0 → F z = 0 := by
    intro z hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · rcases (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1 with ⟨m, n, hmn⟩
      have hzeq : z = (-d) + ((m : ℂ) + (n : ℂ) * τ) := by linear_combination hmn
      rw [hzeq]
      exact weierstrassF_eq_zero_add_lattice hτ hq_eq
        ((weierstrassF_neg q b c d d).trans (weierstrassF_self_d q b c d)) m n
    · rcases (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2 with ⟨m, n, hmn⟩
      have hzeq : z = d + ((m : ℂ) + (n : ℂ) * τ) := by linear_combination hmn
      rw [hzeq]
      exact weierstrassF_eq_zero_add_lattice hτ hq_eq (weierstrassF_self_d q b c d) m n
  have hdG_ne : ∀ z, G z = 0 → deriv G z ≠ 0 := by
    intro z hz
    have hσ := differentiable_sigmaNormProd hqnorm
    have hderiv_G : deriv G z = deriv (sigmaNormProd q) (z + d) * sigmaNormProd q (z - d) +
        sigmaNormProd q (z + d) * deriv (sigmaNormProd q) (z - d) := by
      have h1 : HasDerivAt (fun w => sigmaNormProd q (w + d))
          (deriv (sigmaNormProd q) (z + d)) z := by
        have hc := (hσ (z + d)).hasDerivAt.comp z ((hasDerivAt_id z).add_const d)
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun w => sigmaNormProd q (w - d))
          (deriv (sigmaNormProd q) (z - d)) z := by
        have hc := (hσ (z - d)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const d)
        simpa [Function.comp_def] using hc
      exact (h1.mul h2).deriv
    rw [hderiv_G]
    rcases mul_eq_zero.mp hz with h1 | h2
    · have h1L : InLattice τ (z + d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1
      have h2ne : sigmaNormProd q (z - d) ≠ 0 := fun h2' => by
        have h2L : InLattice τ (z - d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2'
        have hsub := h1L.sub h2L
        rw [show (z + d) - (z - d) = 2 * d by ring] at hsub
        exact h2d hsub
      rw [h1, zero_mul, add_zero]
      exact mul_ne_zero (deriv_sigmaNormProd_ne_zero_of_inLattice hτ hq_eq h1L) h2ne
    · have h2L : InLattice τ (z - d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2
      have h1ne : sigmaNormProd q (z + d) ≠ 0 := fun h1' => by
        have h1L : InLattice τ (z + d) := (sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1'
        have hsub := h1L.sub h2L
        rw [show (z + d) - (z - d) = 2 * d by ring] at hsub
        exact h2d hsub
      rw [h2, mul_zero, zero_add]
      exact mul_ne_zero h1ne (deriv_sigmaNormProd_ne_zero_of_inLattice hτ hq_eq h2L)
  let H : ℂ → ℂ := fun z => if G z = 0 then deriv F z / deriv G z else F z / G z
  have hG_ne_ev : ∀ z₀, G z₀ = 0 → ∀ᶠ z in 𝓝[≠] z₀, G z ≠ 0 := by
    intro z₀ hz₀
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hG_diff z₀).hasDerivAt)
    have hne := hdG_ne z₀ hz₀
    have hev : ∀ᶠ z in 𝓝[≠] z₀, slope G z₀ z ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz_ne hGz
    apply hz
    simp [slope_def_field, hGz, hz₀]
  have hH_diff_and_cont : ∀ z₀, DifferentiableAt ℂ H z₀ := by
    intro z₀
    by_cases hz₀ : G z₀ = 0
    · have hF0 : F z₀ = 0 := hF_zero_of_G z₀ hz₀
      have hGne_ev := hG_ne_ev z₀ hz₀
      have hF_sl := hasDerivAt_iff_tendsto_slope.mp (hF_diff z₀).hasDerivAt
      have hG_sl := hasDerivAt_iff_tendsto_slope.mp (hG_diff z₀).hasDerivAt
      have htend : Tendsto (fun z => F z / G z) (𝓝[≠] z₀) (𝓝 (deriv F z₀ / deriv G z₀)) := by
        have hdiv := hF_sl.div hG_sl (hdG_ne z₀ hz₀)
        refine hdiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz_ne
        have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
        rw [Pi.div_apply, slope_def_field, slope_def_field, hF0, hz₀, sub_zero, sub_zero,
          div_div_div_cancel_right₀ hsub]
      have hH_eq_ev : ∀ᶠ z in 𝓝[≠] z₀, H z = F z / G z := by
        filter_upwards [hGne_ev] with z hGz
        simp [H, hGz]
      have hH_cont : ContinuousAt H z₀ := by
        rw [continuousAt_iff_punctured_nhds]
        have : H z₀ = deriv F z₀ / deriv G z₀ := by simp [H, hz₀]
        rw [this]
        exact htend.congr' (hH_eq_ev.mono fun _ h => h.symm)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hGne_ev
      have hdiff_on : DifferentiableOn ℂ H (Metric.ball z₀ r \ {z₀}) := by
        intro z hz
        have hGz : G z ≠ 0 := hball ⟨hz.1, hz.2⟩
        have hnhds : {w | G w ≠ 0} ∈ 𝓝 z :=
          (isOpen_ne.preimage hG_diff.continuous).mem_nhds hGz
        have hfg : DifferentiableAt ℂ (fun w => F w / G w) z :=
          (hF_diff z).div (hG_diff z) hGz
        have heq : H =ᶠ[𝓝 z] fun w => F w / G w := by
          filter_upwards [hnhds] with w hw
          simp [H, hw]
        exact (hfg.congr_of_eventuallyEq heq).differentiableWithinAt
      have hball_nhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
      have hfull := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        hball_nhds).mp ⟨hdiff_on, hH_cont⟩
      exact hfull.differentiableAt hball_nhds
    · have hnhds : {w | G w ≠ 0} ∈ 𝓝 z₀ :=
        (isOpen_ne.preimage hG_diff.continuous).mem_nhds hz₀
      have hfg : DifferentiableAt ℂ (fun w => F w / G w) z₀ :=
        (hF_diff z₀).div (hG_diff z₀) hz₀
      have heq : H =ᶠ[𝓝 z₀] fun w => F w / G w := by
        filter_upwards [hnhds] with w hw
        simp [H, hw]
      exact hfg.congr_of_eventuallyEq heq
  have hH_diff : Differentiable ℂ H := hH_diff_and_cont
  have hH_per_ne : ∀ z, G z ≠ 0 → H (z + 1) = H z ∧ H (z + τ) = H z := by
    intro z hGz
    have hG1 : G (z + 1) = G z := sigmaPair_add_one q d z
    have hGτ : G (z + τ) =
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z - 2 * (Real.pi : ℂ) * Complex.I * τ) *
          G z := sigmaPair_add_tau hτ hq_eq d z
    have hG1_ne : G (z + 1) ≠ 0 := by rw [hG1]; exact hGz
    have hGτ_ne : G (z + τ) ≠ 0 := by rw [hGτ]; exact mul_ne_zero (Complex.exp_ne_zero _) hGz
    constructor
    · have h1 : H (z + 1) = F (z + 1) / G (z + 1) := by dsimp only [H]; exact ite_eq_right hG1_ne
      have h2 : H z = F z / G z := by dsimp only [H]; exact ite_eq_right hGz
      have hF1 : F (z + 1) = F z := weierstrassF_add_one q b c d z
      rw [h1, h2, hG1, hF1]
    · have h1 : H (z + τ) = F (z + τ) / G (z + τ) := by dsimp only [H]; exact ite_eq_right hGτ_ne
      have h2 : H z = F z / G z := by dsimp only [H]; exact ite_eq_right hGz
      have hFτ := weierstrassF_add_tau hτ hq_eq b c d z
      rw [h1, h2, hGτ, show F (z + τ) = _ from hFτ, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hH_1 : ∀ z, H (z + 1) = H z := by
    intro z
    by_cases hGz : G z = 0
    · have ht1 : Tendsto (fun w => H (w + 1)) (𝓝[≠] z) (𝓝 (H (z + 1))) :=
        (hH_diff.continuous.tendsto (z + 1)).comp
          (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
      have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
        hH_diff.continuous.continuousAt.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[≠] z, H (w + 1) = H w :=
        (hG_ne_ev z hGz).mono fun w hw => (hH_per_ne w hw).1
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev.mono fun _ h => h.symm))
    · exact (hH_per_ne z hGz).1
  have hH_τ : ∀ z, H (z + τ) = H z := by
    intro z
    by_cases hGz : G z = 0
    · have ht1 : Tendsto (fun w => H (w + τ)) (𝓝[≠] z) (𝓝 (H (z + τ))) :=
        (hH_diff.continuous.tendsto (z + τ)).comp
          (((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds)
      have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
        hH_diff.continuous.continuousAt.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[≠] z, H (w + τ) = H w :=
        (hG_ne_ev z hGz).mono fun w hw => (hH_per_ne w hw).2
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev.mono fun _ h => h.symm))
    · exact (hH_per_ne z hGz).2
  have hbdd := isBounded_of_doubly_periodic hτ hH_diff.continuous hH_1 hH_τ
  have hconst := hH_diff.apply_eq_apply_of_bounded hbdd a b
  have hGb_ne : G b ≠ 0 := by
    intro hGb
    rcases mul_eq_zero.mp hGb with h1 | h2
    · exact hbd1 ((sigmaNormProd_eq_zero_iff hτ hq_eq).mp h1)
    · exact hbd2 ((sigmaNormProd_eq_zero_iff hτ hq_eq).mp h2)
  have hHb : H b = 0 := by
    simp [H, hGb_ne, F, weierstrassF_self_b]
  have hHa : H a = 0 := hconst.trans hHb
  by_cases hGa : G a = 0
  · exact hF_zero_of_G a hGa
  · simp only [H, hGa, ↓reduceIte] at hHa
    exact (div_eq_zero_iff.mp hHa).resolve_right hGa

/-- Pigeonhole helper: for any `b, d ∈ ℂ` and `ε > 0`, there is a real shift `t ∈ (0, ε)`
avoiding all three discrete lattice-coset obstructions `2(d+t), b+(d+t), b-(d+t) ∈ Λ_τ`. -/
private lemma exists_good_shift {τ b d : ℂ} (hτ : 0 < τ.im) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧
      ¬InLattice τ (2 * (d + (t : ℂ))) ∧
      ¬InLattice τ (b + (d + (t : ℂ))) ∧
      ¬InLattice τ (b - (d + (t : ℂ))) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : δ ≤ ε := min_le_left _ _
  have hsep : ∀ {x : ℂ} {s : ℝ}, s ≠ 0 → |s| ≤ 2 →
      ∀ {t₁ t₂ : ℝ}, |t₁ - t₂| < 1 / 2 →
        InLattice τ (x + ((s * t₁ : ℝ) : ℂ)) →
        InLattice τ (x + ((s * t₂ : ℝ) : ℂ)) →
        t₁ = t₂ := by
    intro x s hs hsle t₁ t₂ hdiff h1 h2
    rcases h1 with ⟨m₁, n₁, hmn₁⟩
    rcases h2 with ⟨m₂, n₂, hmn₂⟩
    have him1 : x.im = (n₁ : ℝ) * τ.im := by
      have h := congr_arg Complex.im hmn₁
      simpa [Complex.add_im, Complex.mul_im] using h
    have him2 : x.im = (n₂ : ℝ) * τ.im := by
      have h := congr_arg Complex.im hmn₂
      simpa [Complex.add_im, Complex.mul_im] using h
    have hn_eq : n₁ = n₂ := by
      have h : (n₁ : ℝ) = (n₂ : ℝ) := mul_right_cancel₀ hτ.ne' (him1.symm.trans him2)
      exact_mod_cast h
    subst hn_eq
    have hre1 : x.re + s * t₁ = (m₁ : ℝ) + (n₁ : ℝ) * τ.re := by
      have h := congr_arg Complex.re hmn₁
      simpa [Complex.add_re, Complex.mul_re] using h
    have hre2 : x.re + s * t₂ = (m₂ : ℝ) + (n₁ : ℝ) * τ.re := by
      have h := congr_arg Complex.re hmn₂
      simpa [Complex.add_re, Complex.mul_re] using h
    have hdiff_re : s * (t₁ - t₂) = ((m₁ - m₂ : ℤ) : ℝ) := by
      push_cast; linarith
    have hlt_one : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by
      rw [← hdiff_re, abs_mul]
      calc |s| * |t₁ - t₂| ≤ 2 * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right hsle (abs_nonneg _)
        _ < 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    have hm_zero : m₁ - m₂ = 0 := by
      have : |m₁ - m₂| < 1 := by exact_mod_cast hlt_one
      rw [abs_lt] at this
      omega
    have hst : s * (t₁ - t₂) = 0 := by rw [hdiff_re, hm_zero]; simp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hst).resolve_left hs)
  let t : Fin 4 → ℝ := fun k => ((k.val : ℝ) + 1) * (δ / 5)
  have ht_pos : ∀ k : Fin 4, 0 < t k := fun k => by positivity
  have ht_lt : ∀ k : Fin 4, t k < ε := fun k => by
    have hk : (k.val : ℝ) + 1 ≤ 4 := by
      have : k.val ≤ 3 := Nat.lt_succ_iff.mp k.isLt
      exact_mod_cast Nat.succ_le_succ this
    calc t k = ((k.val : ℝ) + 1) * (δ / 5) := rfl
      _ ≤ 4 * (δ / 5) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ < δ := by linarith
      _ ≤ ε := hδ_eps
  have ht_diff : ∀ i j : Fin 4, |t i - t j| < 1 / 2 := fun i j => by
    have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have h0i : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h0j : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    rw [abs_lt]
    constructor <;> dsimp [t] <;> nlinarith
  have ht_inj : Function.Injective t := fun i j hij => by
    have h := mul_right_cancel₀ (div_pos hδ_pos (by norm_num)).ne' hij
    have : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  let bad1 : Fin 4 → Prop := fun k => InLattice τ (2 * (d + (t k : ℂ)))
  let bad2 : Fin 4 → Prop := fun k => InLattice τ (b + (d + (t k : ℂ)))
  let bad3 : Fin 4 → Prop := fun k => InLattice τ (b - (d + (t k : ℂ)))
  have hsub1 : ∀ i j : Fin 4, bad1 i → bad1 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((2 * d) + (((2 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((2 * d) + (((2 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  have hsub2 : ∀ i j : Fin 4, bad2 i → bad2 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((b + d) + (((1 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((b + d) + (((1 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  have hsub3 : ∀ i j : Fin 4, bad3 i → bad3 j → i = j := fun i j hi hj => by
    apply ht_inj
    have hi' : InLattice τ ((b - d) + (((-1 * t i : ℝ) : ℂ))) := by
      convert hi using 1; push_cast; ring
    have hj' : InLattice τ ((b - d) + (((-1 * t j : ℝ) : ℂ))) := by
      convert hj using 1; push_cast; ring
    exact hsep (by norm_num) (by norm_num) (ht_diff i j) hi' hj'
  classical
  have hcard1 : (Finset.univ.filter bad1).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard2 : (Finset.univ.filter bad2).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard3 : (Finset.univ.filter bad3).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hsub3 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hlt_univ : ((Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪
      (Finset.univ.filter bad3)).card < (Finset.univ : Finset (Fin 4)).card := by
    have hu1 := Finset.card_union_le ((Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2))
      (Finset.univ.filter bad3)
    have hu2 := Finset.card_union_le (Finset.univ.filter bad1) (Finset.univ.filter bad2)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hex : ∃ k : Fin 4, k ∉ (Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪
      (Finset.univ.filter bad3) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆
        (Finset.univ.filter bad1) ∪ (Finset.univ.filter bad2) ∪ (Finset.univ.filter bad3) :=
      fun k _ => hall k
    exact not_le_of_gt hlt_univ (Finset.card_le_card hsub)
  rcases hex with ⟨k, hk⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
  exact ⟨t k, ht_pos k, ht_lt k, hk.1.1, hk.1.2, hk.2⟩

/-- **Unconditional Weierstrass three-term sigma identity** for every `q` in the
open unit disc `‖q‖ < 1` (zero `sorry`, zero custom axioms). -/
theorem weierstrassThreeTermIdentity_proved {q : ℂ} (hq : ‖q‖ < 1) :
    WeierstrassThreeTermIdentity q := by
  by_cases hq0 : q = 0
  · subst hq0
    exact weierstrassThreeTermIdentity_cusp_zero
  · obtain ⟨τ, hτ, hq_eq⟩ := exists_tau_of_mem_ball_ne_zero hq hq0
    intro a b c d
    choose t ht_pos ht_lt h2d hbd1 hbd2 using
      fun n : ℕ => exists_good_shift (τ := τ) (b := b) (d := d) hτ
        (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hzero : ∀ n : ℕ, weierstrassF q b c (d + (t n : ℂ)) a = 0 :=
      fun n => weierstrassThreeTerm_generic hτ hq_eq a b c (d + (t n : ℂ))
        (h2d n) (hbd1 n) (hbd2 n)
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun n => (ht_pos n).le) (fun n => (ht_lt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hdt : Tendsto (fun n : ℕ => d + (t n : ℂ)) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_zero)
    have hcont_d : Continuous (fun w : ℂ => weierstrassF q b c w a) := by
      have hσ := (differentiable_sigmaNormProd hq).continuous
      unfold weierstrassF
      have hc1 : Continuous (fun w : ℂ => sigmaNormProd q (c + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have hc2 : Continuous (fun w : ℂ => sigmaNormProd q (c - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      have ha1 : Continuous (fun w : ℂ => sigmaNormProd q (a + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have ha2 : Continuous (fun w : ℂ => sigmaNormProd q (a - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      have hb1 : Continuous (fun w : ℂ => sigmaNormProd q (b + w)) :=
        hσ.comp (continuous_const.add continuous_id)
      have hb2 : Continuous (fun w : ℂ => sigmaNormProd q (b - w)) :=
        hσ.comp (continuous_const.sub continuous_id)
      exact ((continuous_const.mul hc1).mul hc2).add
        ((continuous_const.mul ha1).mul ha2) |>.add ((continuous_const.mul hb1).mul hb2)
    have hlim : Tendsto (fun n : ℕ => weierstrassF q b c (d + (t n : ℂ)) a)
        atTop (𝓝 (weierstrassF q b c d a)) :=
      hcont_d.continuousAt.tendsto.comp hdt
    have hlim0 : Tendsto (fun n : ℕ => weierstrassF q b c (d + (t n : ℂ)) a) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr fun n => (hzero n).symm
    have heq := tendsto_nhds_unique hlim hlim0
    simpa [weierstrassF] using heq

/-- **Unconditional Stange elliptic net** from `sigmaNormProd q` for every `‖q‖ < 1`. -/
theorem isEllipticNet_sigmaNormProd {q : ℂ} (hq : ‖q‖ < 1)
    (A : Type*) [AddCommGroup A] (L : A →+ ℂ) :
    IsEllipticNet (fun v => sigmaNormProd q (L v)) :=
  isEllipticNet_of_weierstrassThreeTerm (weierstrassThreeTermIdentity_proved hq) A L

/-- **Unconditional Weierstrass sigma elliptic net** with arbitrary exponential
quadratic factor for every `‖q‖ < 1`. -/
theorem isEllipticNet_weierstrassSigma {q : ℂ} (hq : ‖q‖ < 1)
    {A : Type*} [AddCommGroup A] (L : A →+ ℂ) (c : ℂ) :
    IsEllipticNet (fun v => Complex.exp (c * (L v) ^ 2) * sigmaNormProd q (L v)) :=
  isEllipticNet_weierstrassSigma_of_threeTerm (weierstrassThreeTermIdentity_proved hq) L c

/-! ## 4. Stange's normalized rank-3 Weierstrass-sigma net -/

/-- Nonvanishing of the six Weierstrass sigma values which occur as bases of the
normalization of `sigma3Net`. -/
structure SigmaBaseNonzero (q zP zQ zZ : ℂ) : Prop where
  hP : sigmaNormProd q zP ≠ 0
  hQ : sigmaNormProd q zQ ≠ 0
  hZ : sigmaNormProd q zZ ≠ 0
  hPQ : sigmaNormProd q (zP + zQ) ≠ 0
  hPZ : sigmaNormProd q (zP + zZ) ≠ 0
  hQZ : sigmaNormProd q (zQ + zZ) ≠ 0

/-- Denominator of Stange's normalized rank-3 sigma net. -/
private noncomputable def sigma3Den (q zP zQ zZ : ℂ) (v : Vec3) : ℂ :=
  let u := v 0; let w := v 1; let t := v 2
  sigmaNormProd q zP ^ (u ^ 2 - u * w - u * t) *
    sigmaNormProd q zQ ^ (w ^ 2 - u * w - w * t) *
    sigmaNormProd q zZ ^ (t ^ 2 - u * t - w * t) *
    sigmaNormProd q (zP + zQ) ^ (u * w) *
    sigmaNormProd q (zP + zZ) ^ (u * t) *
    sigmaNormProd q (zQ + zZ) ^ (w * t)

/-- Stange's normalized rank-3 Weierstrass-sigma elliptic net. -/
noncomputable def sigma3Net (q zP zQ zZ : ℂ) (v : Vec3) : ℂ :=
  let σ := sigmaNormProd q
  let u := v 0; let w := v 1; let t := v 2
  σ ((u : ℂ) * zP + (w : ℂ) * zQ + (t : ℂ) * zZ) /
    (σ zP ^ (u ^ 2 - u * w - u * t) *
     σ zQ ^ (w ^ 2 - u * w - w * t) *
     σ zZ ^ (t ^ 2 - u * t - w * t) *
     σ (zP + zQ) ^ (u * w) *
     σ (zP + zZ) ^ (u * t) *
     σ (zQ + zZ) ^ (w * t))

private lemma sigma3Net_eq_div (q zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Net q zP zQ zZ v =
      sigmaNormProd q ((v 0 : ℂ) * zP + (v 1 : ℂ) * zQ + (v 2 : ℂ) * zZ) /
        sigma3Den q zP zQ zZ v := by
  simp only [sigma3Net, sigma3Den]

private lemma sigma3Net_vec3 (q zP zQ zZ : ℂ) (u w t : ℤ) :
    sigma3Net q zP zQ zZ (vec3 u w t) =
      sigmaNormProd q ((u : ℂ) * zP + (w : ℂ) * zQ + (t : ℂ) * zZ) /
        (sigmaNormProd q zP ^ (u ^ 2 - u * w - u * t) *
         sigmaNormProd q zQ ^ (w ^ 2 - u * w - w * t) *
         sigmaNormProd q zZ ^ (t ^ 2 - u * t - w * t) *
         sigmaNormProd q (zP + zQ) ^ (u * w) *
         sigmaNormProd q (zP + zZ) ^ (u * t) *
         sigmaNormProd q (zQ + zZ) ^ (w * t)) := by
  simp [sigma3Net, vec3]

/-! ### 4.1 Coordinate homomorphisms and the quadratic normalization -/

private def coordHom (i : Fin 3) : Vec3 →+ ℤ where
  toFun v := v i
  map_zero' := rfl
  map_add' _ _ := rfl

private def homU : Vec3 →+ ℤ := coordHom 0
private def homW : Vec3 →+ ℤ := coordHom 1
private def homT : Vec3 →+ ℤ := coordHom 2

/-- The inverse normalization factor of `sigma3Net`, written as a product of six
quadratic-exponent powers. -/
private noncomputable def sigma3InvNorm (q zP zQ zZ : ℂ) (v : Vec3) : ℂ :=
  (sigmaNormProd q zP)⁻¹ ^ (homU v * (homU - homW - homT) v) *
  (sigmaNormProd q zQ)⁻¹ ^ (homW v * (homW - homU - homT) v) *
  (sigmaNormProd q zZ)⁻¹ ^ (homT v * (homT - homU - homW) v) *
  (sigmaNormProd q (zP + zQ))⁻¹ ^ (homU v * homW v) *
  (sigmaNormProd q (zP + zZ))⁻¹ ^ (homU v * homT v) *
  (sigmaNormProd q (zQ + zZ))⁻¹ ^ (homW v * homT v)

private lemma inv_sigma3Den_eq (q zP zQ zZ : ℂ) (v : Vec3) :
    (sigma3Den q zP zQ zZ v)⁻¹ = sigma3InvNorm q zP zQ zZ v := by
  have eP : homU v * (homU - homW - homT) v = v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 := by
    simp [homU, homW, homT, coordHom]; ring
  have eQ : homW v * (homW - homU - homT) v = v 1 ^ 2 - v 0 * v 1 - v 1 * v 2 := by
    simp [homU, homW, homT, coordHom]; ring
  have eZ : homT v * (homT - homU - homW) v = v 2 ^ 2 - v 0 * v 2 - v 1 * v 2 := by
    simp [homU, homW, homT, coordHom]; ring
  have ePQ : homU v * homW v = v 0 * v 1 := by
    simp [homU, homW, coordHom]
  have ePZ : homU v * homT v = v 0 * v 2 := by
    simp [homU, homT, coordHom]
  have eQZ : homW v * homT v = v 1 * v 2 := by
    simp [homW, homT, coordHom]
  simp only [sigma3Den, sigma3InvNorm]
  rw [← eP, ← eQ, ← eZ, ← ePQ, ← ePZ, ← eQZ]
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev]
  rw [inv_zpow, inv_zpow, inv_zpow, inv_zpow, inv_zpow, inv_zpow]
  ring

private theorem isQuadraticScaler_sigma3InvNorm {q zP zQ zZ : ℂ}
    (h : SigmaBaseNonzero q zP zQ zZ) :
    IsQuadraticScaler (sigma3InvNorm q zP zQ zZ) := by
  have hPg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q zP)⁻¹ ^ (homU v * (homU - homW - homT) v)) :=
    isQuadraticScaler_zpow_linear_mul homU (homU - homW - homT) _ (inv_ne_zero h.hP)
  have hQg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q zQ)⁻¹ ^ (homW v * (homW - homU - homT) v)) :=
    isQuadraticScaler_zpow_linear_mul homW (homW - homU - homT) _ (inv_ne_zero h.hQ)
  have hZg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q zZ)⁻¹ ^ (homT v * (homT - homU - homW) v)) :=
    isQuadraticScaler_zpow_linear_mul homT (homT - homU - homW) _ (inv_ne_zero h.hZ)
  have hPQg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q (zP + zQ))⁻¹ ^ (homU v * homW v)) :=
    isQuadraticScaler_zpow_linear_mul homU homW _ (inv_ne_zero h.hPQ)
  have hPZg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q (zP + zZ))⁻¹ ^ (homU v * homT v)) :=
    isQuadraticScaler_zpow_linear_mul homU homT _ (inv_ne_zero h.hPZ)
  have hQZg : IsQuadraticScaler (fun v : Vec3 =>
      (sigmaNormProd q (zQ + zZ))⁻¹ ^ (homW v * homT v)) :=
    isQuadraticScaler_zpow_linear_mul homW homT _ (inv_ne_zero h.hQZ)
  have hall := ((((hPg.mul hQg).mul hZg).mul hPQg).mul hPZg).mul hQZg
  unfold sigma3InvNorm
  exact hall

private theorem isQuadraticScaler_sigma3Den_inv {q zP zQ zZ : ℂ}
    (h : SigmaBaseNonzero q zP zQ zZ) :
    IsQuadraticScaler (fun v : Vec3 => (sigma3Den q zP zQ zZ v)⁻¹) := by
  have hfun : (fun v : Vec3 => (sigma3Den q zP zQ zZ v)⁻¹) =
      sigma3InvNorm q zP zQ zZ := by
    funext v
    exact inv_sigma3Den_eq q zP zQ zZ v
  rw [hfun]
  exact isQuadraticScaler_sigma3InvNorm h

private def sigma3Linear (zP zQ zZ : ℂ) : Vec3 →+ ℂ where
  toFun v := (v 0 : ℂ) * zP + (v 1 : ℂ) * zQ + (v 2 : ℂ) * zZ
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply]
    push_cast
    ring

@[simp] private lemma sigma3Linear_apply (zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Linear zP zQ zZ v =
      (v 0 : ℂ) * zP + (v 1 : ℂ) * zQ + (v 2 : ℂ) * zZ := rfl

private lemma sigma3Net_eq_inv_mul (q zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Net q zP zQ zZ v =
      (sigma3Den q zP zQ zZ v)⁻¹ * sigmaNormProd q (sigma3Linear zP zQ zZ v) := by
  rw [sigma3Net_eq_div, div_eq_inv_mul]
  simp only [sigma3Linear_apply]

/-- **`sigma3Net` is an elliptic net**: for `q` in the open unit disc and nonvanishing
normalization bases, Stange's normalized rank-3 sigma net is a Stange elliptic net. -/
theorem isEllipticNet_sigma3Net {q zP zQ zZ : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (h : SigmaBaseNonzero q zP zQ zZ) :
    IsEllipticNet (sigma3Net q zP zQ zZ) := by
  have hq' : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
  have hbase : IsEllipticNet
      (fun v : Vec3 => sigmaNormProd q (sigma3Linear zP zQ zZ v)) :=
    isEllipticNet_of_weierstrassThreeTerm (weierstrassThreeTermIdentity_proved hq')
      Vec3 (sigma3Linear zP zQ zZ)
  have hscale := hbase.scale (isQuadraticScaler_sigma3Den_inv h)
  have hfun : sigma3Net q zP zQ zZ =
      fun v : Vec3 =>
        (sigma3Den q zP zQ zZ v)⁻¹ * sigmaNormProd q (sigma3Linear zP zQ zZ v) := by
    funext v
    exact sigma3Net_eq_inv_mul q zP zQ zZ v
  rw [hfun]
  exact hscale

/-- `sigma3Net` is odd: `W(-v) = -W(v)`. -/
theorem sigma3Net_neg (q zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Net q zP zQ zZ (-v) = -sigma3Net q zP zQ zZ v := by
  rw [sigma3Net_eq_div, sigma3Net_eq_div]
  have hnum : sigmaNormProd q ((((-v) 0 : ℤ) : ℂ) * zP + (((-v) 1 : ℤ) : ℂ) * zQ +
        (((-v) 2 : ℤ) : ℂ) * zZ) =
      -sigmaNormProd q (((v 0 : ℤ) : ℂ) * zP + ((v 1 : ℤ) : ℂ) * zQ +
        ((v 2 : ℤ) : ℂ) * zZ) := by
    have harg : ((((-v) 0 : ℤ) : ℂ) * zP + (((-v) 1 : ℤ) : ℂ) * zQ +
          (((-v) 2 : ℤ) : ℂ) * zZ) =
        -(((v 0 : ℤ) : ℂ) * zP + ((v 1 : ℤ) : ℂ) * zQ + ((v 2 : ℤ) : ℂ) * zZ) := by
      simp only [Pi.neg_apply, Int.cast_neg]
      ring
    rw [harg, sigmaNormProd_neg]
  have hden : sigma3Den q zP zQ zZ (-v) = sigma3Den q zP zQ zZ v := by
    unfold sigma3Den
    simp only [Pi.neg_apply]
    have h1 : (-(v 0)) ^ 2 - (-(v 0)) * (-(v 1)) - (-(v 0)) * (-(v 2)) =
        v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 := by ring
    have h2 : (-(v 1)) ^ 2 - (-(v 0)) * (-(v 1)) - (-(v 1)) * (-(v 2)) =
        v 1 ^ 2 - v 0 * v 1 - v 1 * v 2 := by ring
    have h3 : (-(v 2)) ^ 2 - (-(v 0)) * (-(v 2)) - (-(v 1)) * (-(v 2)) =
        v 2 ^ 2 - v 0 * v 2 - v 1 * v 2 := by ring
    have h4 : (-(v 0)) * (-(v 1)) = v 0 * v 1 := by ring
    have h5 : (-(v 0)) * (-(v 2)) = v 0 * v 2 := by ring
    have h6 : (-(v 1)) * (-(v 2)) = v 1 * v 2 := by ring
    rw [h1, h2, h3, h4, h5, h6]
  rw [hnum, hden, neg_div]

/-! ### 4.2 Exact basis values of `sigma3Net` -/

theorem sigma3Net_e1 {q zP zQ zZ : ℂ} (hP : sigmaNormProd q zP ≠ 0) :
    sigma3Net q zP zQ zZ e1 = 1 := by
  rw [e1_eq, sigma3Net_vec3]
  simp
  exact hP

theorem sigma3Net_e2 {q zP zQ zZ : ℂ} (hQ : sigmaNormProd q zQ ≠ 0) :
    sigma3Net q zP zQ zZ e2 = 1 := by
  rw [e2_eq, sigma3Net_vec3]
  simp
  exact hQ

theorem sigma3Net_e3 {q zP zQ zZ : ℂ} (hZ : sigmaNormProd q zZ ≠ 0) :
    sigma3Net q zP zQ zZ e3 = 1 := by
  rw [e3_eq, sigma3Net_vec3]
  simp
  exact hZ

theorem sigma3Net_e1_add_e2 {q zP zQ zZ : ℂ}
    (hPQ : sigmaNormProd q (zP + zQ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 + e2) = 1 := by
  have hrew : e1 + e2 = vec3 1 1 0 := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  exact hPQ

theorem sigma3Net_e1_add_e3 {q zP zQ zZ : ℂ}
    (hPZ : sigmaNormProd q (zP + zZ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 + e3) = 1 := by
  have hrew : e1 + e3 = vec3 1 0 1 := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  exact hPZ

theorem sigma3Net_e2_add_e3 {q zP zQ zZ : ℂ}
    (hQZ : sigmaNormProd q (zQ + zZ) ≠ 0) :
    sigma3Net q zP zQ zZ (e2 + e3) = 1 := by
  have hrew : e2 + e3 = vec3 0 1 1 := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  exact hQZ

theorem sigma3Net_two_e1 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (2 • e1) =
      sigmaNormProd q (2 * zP) / sigmaNormProd q zP ^ 4 := by
  have hrew : 2 • e1 = vec3 2 0 0 := by
    apply vec3_ext <;> simp [e1, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_two_e2 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (2 • e2) =
      sigmaNormProd q (2 * zQ) / sigmaNormProd q zQ ^ 4 := by
  have hrew : 2 • e2 = vec3 0 2 0 := by
    apply vec3_ext <;> simp [e2, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_two_e3 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (2 • e3) =
      sigmaNormProd q (2 * zZ) / sigmaNormProd q zZ ^ 4 := by
  have hrew : 2 • e3 = vec3 0 0 2 := by
    apply vec3_ext <;> simp [e3, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_three_e1 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (3 • e1) =
      sigmaNormProd q (3 * zP) / sigmaNormProd q zP ^ 9 := by
  have hrew : 3 • e1 = vec3 3 0 0 := by
    apply vec3_ext <;> simp [e1, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_three_e2 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (3 • e2) =
      sigmaNormProd q (3 * zQ) / sigmaNormProd q zQ ^ 9 := by
  have hrew : 3 • e2 = vec3 0 3 0 := by
    apply vec3_ext <;> simp [e2, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_three_e3 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (3 • e3) =
      sigmaNormProd q (3 * zZ) / sigmaNormProd q zZ ^ 9 := by
  have hrew : 3 • e3 = vec3 0 0 3 := by
    apply vec3_ext <;> simp [e3, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_four_e1 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (4 • e1) =
      sigmaNormProd q (4 * zP) / sigmaNormProd q zP ^ 16 := by
  have hrew : 4 • e1 = vec3 4 0 0 := by
    apply vec3_ext <;> simp [e1, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_four_e2 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (4 • e2) =
      sigmaNormProd q (4 * zQ) / sigmaNormProd q zQ ^ 16 := by
  have hrew : 4 • e2 = vec3 0 4 0 := by
    apply vec3_ext <;> simp [e2, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_four_e3 (q zP zQ zZ : ℂ) :
    sigma3Net q zP zQ zZ (4 • e3) =
      sigmaNormProd q (4 * zZ) / sigmaNormProd q zZ ^ 16 := by
  have hrew : 4 • e3 = vec3 0 0 4 := by
    apply vec3_ext <;> simp [e3, vec3]
  rw [hrew, sigma3Net_vec3]
  simp

theorem sigma3Net_e1_sub_e2 {q zP zQ zZ : ℂ}
    (hP : sigmaNormProd q zP ≠ 0) (hQ : sigmaNormProd q zQ ≠ 0)
    (hPQ : sigmaNormProd q (zP + zQ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 - e2) =
      sigmaNormProd q (zP - zQ) * sigmaNormProd q (zP + zQ) /
        (sigmaNormProd q zP ^ 2 * sigmaNormProd q zQ ^ 2) := by
  have hrew : e1 - e2 = vec3 1 (-1) 0 := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  rw [show zP + -zQ = zP - zQ by ring]
  field_simp [hP, hQ, hPQ]

theorem sigma3Net_e1_sub_e3 {q zP zQ zZ : ℂ}
    (hP : sigmaNormProd q zP ≠ 0) (hZ : sigmaNormProd q zZ ≠ 0)
    (hPZ : sigmaNormProd q (zP + zZ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 - e3) =
      sigmaNormProd q (zP - zZ) * sigmaNormProd q (zP + zZ) /
        (sigmaNormProd q zP ^ 2 * sigmaNormProd q zZ ^ 2) := by
  have hrew : e1 - e3 = vec3 1 0 (-1) := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  rw [show zP + -zZ = zP - zZ by ring]
  field_simp [hP, hZ, hPZ]

theorem sigma3Net_e2_sub_e3 {q zP zQ zZ : ℂ}
    (hQ : sigmaNormProd q zQ ≠ 0) (hZ : sigmaNormProd q zZ ≠ 0)
    (hQZ : sigmaNormProd q (zQ + zZ) ≠ 0) :
    sigma3Net q zP zQ zZ (e2 - e3) =
      sigmaNormProd q (zQ - zZ) * sigmaNormProd q (zQ + zZ) /
        (sigmaNormProd q zQ ^ 2 * sigmaNormProd q zZ ^ 2) := by
  have hrew : e2 - e3 = vec3 0 1 (-1) := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  rw [show zQ + -zZ = zQ - zZ by ring]
  field_simp [hQ, hZ, hQZ]

theorem sigma3Net_two_e1_add_e2 {q zP zQ zZ : ℂ}
    (hP : sigmaNormProd q zP ≠ 0) (hQ : sigmaNormProd q zQ ≠ 0)
    (hPQ : sigmaNormProd q (zP + zQ) ≠ 0) :
    sigma3Net q zP zQ zZ (2 • e1 + e2) =
      sigmaNormProd q (2 * zP + zQ) * sigmaNormProd q zQ /
        (sigmaNormProd q zP ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) := by
  have hrew : 2 • e1 + e2 = vec3 2 1 0 := by
    apply vec3_ext <;> simp [e1, e2, vec3]
  rw [hrew, sigma3Net_vec3]
  simp
  field_simp [hP, hQ, hPQ]

theorem sigma3Net_e1_add_two_e2 {q zP zQ zZ : ℂ}
    (hP : sigmaNormProd q zP ≠ 0) (hQ : sigmaNormProd q zQ ≠ 0)
    (hPQ : sigmaNormProd q (zP + zQ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 + 2 • e2) =
      sigmaNormProd q (zP + 2 * zQ) * sigmaNormProd q zP /
        (sigmaNormProd q zQ ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) := by
  have hrew : e1 + 2 • e2 = vec3 1 2 0 := by
    apply vec3_ext <;> simp [e1, e2, vec3]
  rw [hrew, sigma3Net_vec3]
  simp
  field_simp [hP, hQ, hPQ]

theorem sigma3Net_e1_add_e2_add_e3 (q zP zQ zZ : ℂ)
    (hP : sigmaNormProd q zP ≠ 0) (hQ : sigmaNormProd q zQ ≠ 0)
    (hZ : sigmaNormProd q zZ ≠ 0) (hPQ : sigmaNormProd q (zP + zQ) ≠ 0)
    (hPZ : sigmaNormProd q (zP + zZ) ≠ 0) (hQZ : sigmaNormProd q (zQ + zZ) ≠ 0) :
    sigma3Net q zP zQ zZ (e1 + e2 + e3) =
      sigmaNormProd q (zP + zQ + zZ) * sigmaNormProd q zP *
        sigmaNormProd q zQ * sigmaNormProd q zZ /
        (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + zZ) *
          sigmaNormProd q (zQ + zZ)) := by
  have hrew : e1 + e2 + e3 = vec3 1 1 1 := by simp
  rw [hrew, sigma3Net_vec3]
  simp
  field_simp [hP, hQ, hZ, hPQ, hPZ, hQZ]

/-- The exact basis values of `sigma3Net` at the canonical initial vectors. -/
structure Sigma3BasisValues (q zP zQ zZ : ℂ) : Prop where
  v_e1 : sigma3Net q zP zQ zZ e1 = 1
  v_e2 : sigma3Net q zP zQ zZ e2 = 1
  v_e3 : sigma3Net q zP zQ zZ e3 = 1
  v_e1_add_e2 : sigma3Net q zP zQ zZ (e1 + e2) = 1
  v_e1_add_e3 : sigma3Net q zP zQ zZ (e1 + e3) = 1
  v_e2_add_e3 : sigma3Net q zP zQ zZ (e2 + e3) = 1
  v_two_e1 : sigma3Net q zP zQ zZ (2 • e1) =
    sigmaNormProd q (2 * zP) / sigmaNormProd q zP ^ 4
  v_two_e2 : sigma3Net q zP zQ zZ (2 • e2) =
    sigmaNormProd q (2 * zQ) / sigmaNormProd q zQ ^ 4
  v_two_e3 : sigma3Net q zP zQ zZ (2 • e3) =
    sigmaNormProd q (2 * zZ) / sigmaNormProd q zZ ^ 4
  v_e1_sub_e2 : sigma3Net q zP zQ zZ (e1 - e2) =
    sigmaNormProd q (zP - zQ) * sigmaNormProd q (zP + zQ) /
      (sigmaNormProd q zP ^ 2 * sigmaNormProd q zQ ^ 2)
  v_e1_sub_e3 : sigma3Net q zP zQ zZ (e1 - e3) =
    sigmaNormProd q (zP - zZ) * sigmaNormProd q (zP + zZ) /
      (sigmaNormProd q zP ^ 2 * sigmaNormProd q zZ ^ 2)
  v_e2_sub_e3 : sigma3Net q zP zQ zZ (e2 - e3) =
    sigmaNormProd q (zQ - zZ) * sigmaNormProd q (zQ + zZ) /
      (sigmaNormProd q zQ ^ 2 * sigmaNormProd q zZ ^ 2)

/-- **Exact basis values of Stange's normalized rank-3 sigma net.** -/
theorem sigma3Net_basis_values {q zP zQ zZ : ℂ}
    (h : SigmaBaseNonzero q zP zQ zZ) :
    Sigma3BasisValues q zP zQ zZ where
  v_e1 := sigma3Net_e1 h.hP
  v_e2 := sigma3Net_e2 h.hQ
  v_e3 := sigma3Net_e3 h.hZ
  v_e1_add_e2 := sigma3Net_e1_add_e2 h.hPQ
  v_e1_add_e3 := sigma3Net_e1_add_e3 h.hPZ
  v_e2_add_e3 := sigma3Net_e2_add_e3 h.hQZ
  v_two_e1 := sigma3Net_two_e1 q zP zQ zZ
  v_two_e2 := sigma3Net_two_e2 q zP zQ zZ
  v_two_e3 := sigma3Net_two_e3 q zP zQ zZ
  v_e1_sub_e2 := sigma3Net_e1_sub_e2 h.hP h.hQ h.hPQ
  v_e1_sub_e3 := sigma3Net_e1_sub_e3 h.hP h.hZ h.hPZ
  v_e2_sub_e3 := sigma3Net_e2_sub_e3 h.hQ h.hZ h.hQZ

/-! ## 5. Algebraic division-polynomial rank-3 nets and Stange (2011) Theorem 3.7 -/

@[simp] theorem vec3_nsmul (n : ℕ) (a b c : ℤ) :
    n • vec3 a b c = vec3 ((n : ℤ) * a) ((n : ℤ) * b) ((n : ℤ) * c) := by
  apply vec3_ext <;> simp [vec3]

@[simp] theorem vec3_zsmul (n : ℤ) (a b c : ℤ) :
    n • vec3 a b c = vec3 (n * a) (n * b) (n * c) := by
  apply vec3_ext <;> simp [vec3]

/-- A point of the short Weierstrass curve `y² = x³ + A x + B` over `ℂ`. -/
structure ShortWeierstrassPoint (A B : ℂ) where
  x : ℂ
  y : ℂ
  onCurve : y ^ 2 = x ^ 3 + A * x + B

/-- The short Weierstrass curve `Y² = X³ + A X + B` as a Mathlib `WeierstrassCurve`. -/
abbrev shortWeierstrassCurve (A B : ℂ) : WeierstrassCurve ℂ := ⟨0, 0, 0, A, B⟩

/-- The `2`-division polynomial `ψ₂ = 2y`. -/
noncomputable def psi2 {A B : ℂ} (P : ShortWeierstrassPoint A B) : ℂ := 2 * P.y

/-- The `3`-division polynomial `ψ₃ = 3x⁴ + 6Ax² + 12Bx - A²`. -/
noncomputable def psi3 (A B : ℂ) (P : ShortWeierstrassPoint A B) : ℂ :=
  3 * P.x ^ 4 + 6 * A * P.x ^ 2 + 12 * B * P.x - A ^ 2

/-- The `4`-division polynomial
`ψ₄ = 4y (x⁶ + 5Ax⁴ + 20Bx³ - 5A²x² - 4ABx - 8B² - A³)`. -/
noncomputable def psi4 (A B : ℂ) (P : ShortWeierstrassPoint A B) : ℂ :=
  4 * P.y * (P.x ^ 6 + 5 * A * P.x ^ 4 + 20 * B * P.x ^ 3 -
    5 * A ^ 2 * P.x ^ 2 - 4 * A * B * P.x - 8 * B ^ 2 - A ^ 3)

/-- `psi2` agrees with Mathlib's bivariate division polynomial `ψ₂`. -/
theorem psi2_eq_divisionPolynomial (A B : ℂ) (P : ShortWeierstrassPoint A B) :
    psi2 P =
      (((shortWeierstrassCurve A B).ψ₂.eval (Polynomial.C P.y)).eval P.x) := by
  rw [psi2]
  simp [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY]

/-- `psi3` agrees with Mathlib's univariate division polynomial `Ψ₃`. -/
theorem psi3_eq_divisionPolynomial (A B : ℂ) (P : ShortWeierstrassPoint A B) :
    psi3 A B P = (shortWeierstrassCurve A B).Ψ₃.eval P.x := by
  rw [psi3]
  simp [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `psi4` agrees with Mathlib's `preΨ₄ · ψ₂`. -/
theorem psi4_eq_divisionPolynomial (A B : ℂ) (P : ShortWeierstrassPoint A B) :
    psi4 A B P =
      ((shortWeierstrassCurve A B).preΨ₄.eval P.x) *
        (((shortWeierstrassCurve A B).ψ₂.eval (Polynomial.C P.y)).eval P.x) := by
  rw [psi4]
  simp [WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂,
    WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The `x`-coordinate of the chord sum `P + Q` on a short Weierstrass curve. -/
noncomputable def chordX {A B : ℂ} (P Q : ShortWeierstrassPoint A B) : ℂ :=
  ((Q.y - P.y) / (Q.x - P.x)) ^ 2 - P.x - Q.x

/-- The Frobenius–Stickelberger determinant `det [[1, xᵢ, yᵢ]]` of three points. -/
noncomputable def fsDet {A B : ℂ} (P Q Z : ShortWeierstrassPoint A B) : ℂ :=
  (Q.x - P.x) * (Z.y - P.y) - (Z.x - P.x) * (Q.y - P.y)

/-- The Vandermonde determinant `(x_Q - x_P)(x_Z - x_P)(x_Z - x_Q)` of three points. -/
noncomputable def fsVandermonde {A B : ℂ} (P Q Z : ShortWeierstrassPoint A B) : ℂ :=
  (Q.x - P.x) * (Z.x - P.x) * (Z.x - Q.x)

/-- Canonical Stange (2011) algebraic initial conditions for the rank-3
division-polynomial net attached to `(P, Q, Z)` on `y² = x³ + A x + B`. -/
structure IsAlgebraicRank3Net (A B : ℂ) (P Q Z : ShortWeierstrassPoint A B)
    (W : Vec3 → ℂ) : Prop where
  net : IsEllipticNet W
  W_e1 : W e1 = 1
  W_e2 : W e2 = 1
  W_e3 : W e3 = 1
  W_e1_add_e2 : W (e1 + e2) = 1
  W_e1_add_e3 : W (e1 + e3) = 1
  W_e2_add_e3 : W (e2 + e3) = 1
  W_two_e1 : W (2 • e1) = psi2 P
  W_two_e2 : W (2 • e2) = psi2 Q
  W_two_e3 : W (2 • e3) = psi2 Z
  W_three_e1 : W (3 • e1) = psi3 A B P
  W_three_e2 : W (3 • e2) = psi3 A B Q
  W_three_e3 : W (3 • e3) = psi3 A B Z
  W_four_e1 : W (4 • e1) = psi4 A B P
  W_four_e2 : W (4 • e2) = psi4 A B Q
  W_four_e3 : W (4 • e3) = psi4 A B Z
  W_e1_sub_e2 : W (e1 - e2) = Q.x - P.x
  W_e1_sub_e3 : W (e1 - e3) = Z.x - P.x
  W_e2_sub_e3 : W (e2 - e3) = Z.x - Q.x
  W_two_e1_add_e2 : W (2 • e1 + e2) = P.x - chordX P Q
  W_e1_add_two_e2 : W (e1 + 2 • e2) = Q.x - chordX P Q
  W_e1_add_e2_add_e3 : W (e1 + e2 + e3) = fsDet P Q Z / fsVandermonde P Q Z

/-- Analytic-to-algebraic uniformization data at the triple of points `(zP, zQ, zZ)`:
the six division-polynomial values, the three pairwise Frobenius–Stickelberger
identities, the two chord identities `(2,1,0)`/`(1,2,0)`, and the three-point
Frobenius–Stickelberger identity. -/
structure UniformizesTriple (q A B : ℂ) (zP zQ zZ : ℂ)
    (P Q Z : ShortWeierstrassPoint A B) : Prop where
  two_P : sigmaNormProd q (2 * zP) / sigmaNormProd q zP ^ 4 = psi2 P
  two_Q : sigmaNormProd q (2 * zQ) / sigmaNormProd q zQ ^ 4 = psi2 Q
  two_Z : sigmaNormProd q (2 * zZ) / sigmaNormProd q zZ ^ 4 = psi2 Z
  three_P : sigmaNormProd q (3 * zP) / sigmaNormProd q zP ^ 9 = psi3 A B P
  three_Q : sigmaNormProd q (3 * zQ) / sigmaNormProd q zQ ^ 9 = psi3 A B Q
  three_Z : sigmaNormProd q (3 * zZ) / sigmaNormProd q zZ ^ 9 = psi3 A B Z
  four_P : sigmaNormProd q (4 * zP) / sigmaNormProd q zP ^ 16 = psi4 A B P
  four_Q : sigmaNormProd q (4 * zQ) / sigmaNormProd q zQ ^ 16 = psi4 A B Q
  four_Z : sigmaNormProd q (4 * zZ) / sigmaNormProd q zZ ^ 16 = psi4 A B Z
  pair_PQ : sigmaNormProd q (zP - zQ) * sigmaNormProd q (zP + zQ) /
      (sigmaNormProd q zP ^ 2 * sigmaNormProd q zQ ^ 2) = Q.x - P.x
  pair_PZ : sigmaNormProd q (zP - zZ) * sigmaNormProd q (zP + zZ) /
      (sigmaNormProd q zP ^ 2 * sigmaNormProd q zZ ^ 2) = Z.x - P.x
  pair_QZ : sigmaNormProd q (zQ - zZ) * sigmaNormProd q (zQ + zZ) /
      (sigmaNormProd q zQ ^ 2 * sigmaNormProd q zZ ^ 2) = Z.x - Q.x
  chord_PQ : sigmaNormProd q (2 * zP + zQ) * sigmaNormProd q zQ /
      (sigmaNormProd q zP ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) = P.x - chordX P Q
  chord_QP : sigmaNormProd q (zP + 2 * zQ) * sigmaNormProd q zP /
      (sigmaNormProd q zQ ^ 2 * sigmaNormProd q (zP + zQ) ^ 2) = Q.x - chordX P Q
  three_point : sigmaNormProd q (zP + zQ + zZ) * sigmaNormProd q zP *
      sigmaNormProd q zQ * sigmaNormProd q zZ /
      (sigmaNormProd q (zP + zQ) * sigmaNormProd q (zP + zZ) *
        sigmaNormProd q (zQ + zZ)) = fsDet P Q Z / fsVandermonde P Q Z

/-- `Slice1Nonvanishing` of `sigma3Net` implies the six base sigma values are nonzero. -/
theorem sigmaBaseNonzero_of_slice1Nonvanishing {q zP zQ zZ : ℂ}
    (hne : Slice1Nonvanishing (sigma3Net q zP zQ zZ)) :
    SigmaBaseNonzero q zP zQ zZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    refine hne.slice0 1 0 (by norm_num) ?_
    rw [sigma3Net_vec3]
    simp [hc]
  · intro hc
    refine hne.slice0 0 1 (by norm_num) ?_
    rw [sigma3Net_vec3]
    simp [hc]
  · intro hc
    refine hne.h00 ?_
    rw [sigma3Net_vec3]
    simp [hc]
  · intro hc
    refine hne.slice0 1 1 (by norm_num) ?_
    rw [sigma3Net_vec3]
    simp [hc]
  · intro hc
    refine hne.h10 ?_
    rw [sigma3Net_vec3]
    simp [hc]
  · intro hc
    refine hne.h01 ?_
    rw [sigma3Net_vec3]
    simp [hc]

/-- **Stange (2011), Theorem 3.7**: an algebraic rank-3 division-polynomial elliptic
net, under the analytic uniformization hypotheses, agrees with `sigma3Net` on the
rank-2 slice `w = 0` and on the rank-3 slice `w = 1`. -/
theorem stange_2011_thm_3_7 {q A B zP zQ zZ : ℂ}
    {P Q Z : ShortWeierstrassPoint A B} {W : Vec3 → ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (hU : UniformizesTriple q A B zP zQ zZ P Q Z)
    (hW : IsAlgebraicRank3Net A B P Q Z W)
    (hne : Slice1Nonvanishing (sigma3Net q zP zQ zZ)) :
    (∀ u v : ℤ, W (vec3 u v 0) = sigma3Net q zP zQ zZ (vec3 u v 0)) ∧
    (∀ u v : ℤ, W (vec3 u v 1) = sigma3Net q zP zQ zZ (vec3 u v 1)) := by
  have hb : SigmaBaseNonzero q zP zQ zZ :=
    sigmaBaseNonzero_of_slice1Nonvanishing hne
  have hS : IsEllipticNet (sigma3Net q zP zQ zZ) := isEllipticNet_sigma3Net hq hb
  have hbase : Rank2BasisAgreement (sigma3Net q zP zQ zZ) W := by
    have h2e1 : vec3 2 0 0 = (2 • e1 : Vec3) := by
      apply vec3_ext <;> simp [e1, vec3]
    have h3e1 : vec3 3 0 0 = (3 • e1 : Vec3) := by
      apply vec3_ext <;> simp [e1, vec3]
    have h4e1 : vec3 4 0 0 = (4 • e1 : Vec3) := by
      apply vec3_ext <;> simp [e1, vec3]
    have h2e2 : vec3 0 2 0 = (2 • e2 : Vec3) := by
      apply vec3_ext <;> simp [e2, vec3]
    have h3e2 : vec3 0 3 0 = (3 • e2 : Vec3) := by
      apply vec3_ext <;> simp [e2, vec3]
    have h4e2 : vec3 0 4 0 = (4 • e2 : Vec3) := by
      apply vec3_ext <;> simp [e2, vec3]
    have h21 : vec3 2 1 0 = (2 • e1 + e2 : Vec3) := by
      apply vec3_ext <;> simp [e1, e2, vec3]
    have h12 : vec3 1 2 0 = (e1 + 2 • e2 : Vec3) := by
      apply vec3_ext <;> simp [e1, e2, vec3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← e1_eq, sigma3Net_e1 hb.hP, hW.W_e1]
    · rw [h2e1, sigma3Net_two_e1 q zP zQ zZ, hU.two_P, hW.W_two_e1]
    · rw [h3e1, sigma3Net_three_e1 q zP zQ zZ, hU.three_P, hW.W_three_e1]
    · rw [h4e1, sigma3Net_four_e1 q zP zQ zZ, hU.four_P, hW.W_four_e1]
    · rw [← e2_eq, sigma3Net_e2 hb.hQ, hW.W_e2]
    · rw [h2e2, sigma3Net_two_e2 q zP zQ zZ, hU.two_Q, hW.W_two_e2]
    · rw [h3e2, sigma3Net_three_e2 q zP zQ zZ, hU.three_Q, hW.W_three_e2]
    · rw [h4e2, sigma3Net_four_e2 q zP zQ zZ, hU.four_Q, hW.W_four_e2]
    · rw [show vec3 1 1 0 = e1 + e2 by simp,
        sigma3Net_e1_add_e2 hb.hPQ, hW.W_e1_add_e2]
    · rw [show vec3 1 (-1) 0 = e1 - e2 by simp,
        sigma3Net_e1_sub_e2 hb.hP hb.hQ hb.hPQ, hU.pair_PQ, hW.W_e1_sub_e2]
    · rw [h21, sigma3Net_two_e1_add_e2 hb.hP hb.hQ hb.hPQ, hU.chord_PQ,
        hW.W_two_e1_add_e2]
    · rw [h12, sigma3Net_e1_add_two_e2 hb.hP hb.hQ hb.hPQ, hU.chord_QP,
        hW.W_e1_add_two_e2]
  have h0 : ∀ u v : ℤ,
      sigma3Net q zP zQ zZ (vec3 u v 0) = W (vec3 u v 0) :=
    rank2_slice_unique hS hW.net hbase hne.slice0
  have hslice : Slice1InitialAgreement (sigma3Net q zP zQ zZ) W := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← e3_eq, sigma3Net_e3 hb.hZ, hW.W_e3]
    · rw [show vec3 1 0 1 = e1 + e3 by simp,
        sigma3Net_e1_add_e3 hb.hPZ, hW.W_e1_add_e3]
    · have hvec : vec3 (-1) 0 1 = -(e1 - e3) := by
        apply vec3_ext <;> simp [e1, e3, vec3]
      rw [hvec, sigma3Net_neg, sigma3Net_e1_sub_e3 hb.hP hb.hZ hb.hPZ, hU.pair_PZ,
        hW.net.map_neg (e1 - e3), hW.W_e1_sub_e3]
    · rw [show vec3 0 1 1 = e2 + e3 by simp,
        sigma3Net_e2_add_e3 hb.hQZ, hW.W_e2_add_e3]
    · have hvec : vec3 0 (-1) 1 = -(e2 - e3) := by
        apply vec3_ext <;> simp [e2, e3, vec3]
      rw [hvec, sigma3Net_neg, sigma3Net_e2_sub_e3 hb.hQ hb.hZ hb.hQZ, hU.pair_QZ,
        hW.net.map_neg (e2 - e3), hW.W_e2_sub_e3]
    · rw [show vec3 1 1 1 = e1 + e2 + e3 by simp,
        sigma3Net_e1_add_e2_add_e3 q zP zQ zZ hb.hP hb.hQ hb.hZ hb.hPQ hb.hPZ hb.hQZ,
        hU.three_point, hW.W_e1_add_e2_add_e3]
  have h1 : ∀ u v : ℤ,
      sigma3Net q zP zQ zZ (vec3 u v 1) = W (vec3 u v 1) :=
    rank3_elliptic_net_unique_slice_one hS hW.net hbase hslice hne
  exact ⟨fun u v => (h0 u v).symm, fun u v => (h1 u v).symm⟩

/-- **Cusp / nodal degeneration witness (`q = 0`)**: at `q = 0`, where
`σ₀(z) = sin(πz)/π` (`sigmaNormProd_cusp_zero`), Stange's rank-3 sigma net is an
elliptic net whenever its six sine bases are nonzero. -/
theorem isEllipticNet_sigma3Net_cusp {zP zQ zZ : ℂ}
    (h : SigmaBaseNonzero 0 zP zQ zZ) :
    IsEllipticNet (sigma3Net 0 zP zQ zZ) :=
  isEllipticNet_sigma3Net (q := 0)
    (by norm_num [Metric.mem_ball, dist_zero_right]) h



end ClassicalEllipticModular.Rank3EllipticNet
