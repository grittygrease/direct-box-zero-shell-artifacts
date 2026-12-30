module
public import Mathlib

@[expose] public section

open scoped BigOperators
open Complex Polynomial

namespace ClosedOrbitDupLean4.ShiftSymmetry

/-- 1D finite truncated shifted complex theta sum:
`∑_{n ∈ T} exp(-π Y (n+a₀)² + π i X (n+a₀)² + 2π i (b₀ + m/q) (n+a₀))`. -/
noncomputable def theta1D (Y X a0 b0 : ℝ) (q : ℕ) (T : Finset ℤ) (m : ℤ) : ℂ :=
  ∑ n ∈ T,
    Complex.exp
      (-(Real.pi * Y * ((n : ℝ) + a0) ^ 2 : ℝ) +
        Complex.I * (Real.pi * X * ((n : ℝ) + a0) ^ 2 +
          2 * Real.pi * (b0 + (m : ℝ) / (q : ℝ)) * ((n : ℝ) + a0)))

/-- Exact palindromic symmetry when `a₀ = 0, b₀ = 0` for ANY real `Y, X` and symmetric `T`. -/
theorem theta1D_palindromic_zero (Y X : ℝ) (q : ℕ) (T : Finset ℤ)
    (hT : ∀ n ∈ T, -n ∈ T) (m : ℤ) :
    theta1D Y X 0 0 q T (-m) = theta1D Y X 0 0 q T m := by
  unfold theta1D
  refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
  · intro n hn; exact hT n hn
  · intro n₁ _ n₂ _ h; omega
  · intro n hn
    exact ⟨-n, hT n hn, by omega⟩
  · intro n _
    congr 1
    push_cast
    ring

/-- Exact palindromic symmetry at half-integer shift `a₀ = 1/2, b₀ = 0` for ANY real `Y, X`,
when `T` is invariant under `n ↦ -n - 1`. -/
theorem theta1D_palindromic_half (Y X : ℝ) (q : ℕ) (T : Finset ℤ)
    (hT : ∀ n ∈ T, -n - 1 ∈ T) (m : ℤ) :
    theta1D Y X (1 / 2) 0 q T (-m) = theta1D Y X (1 / 2) 0 q T m := by
  unfold theta1D
  refine Finset.sum_bij (fun n _ => -n - 1) ?_ ?_ ?_ ?_
  · intro n hn; exact hT n hn
  · intro n₁ _ n₂ _ h; omega
  · intro n hn
    exact ⟨-n - 1, hT n hn, by omega⟩
  · intro n _
    congr 1
    push_cast
    ring

/-- Exact conjugate symmetry when `X = 0, b₀ = 0` for ANY real shift `a₀ ∈ ℝ`. -/
theorem theta1D_conj_X_zero (Y a0 : ℝ) (q : ℕ) (T : Finset ℤ) (m : ℤ) :
    theta1D Y 0 a0 0 q T (-m) = starRingEnd ℂ (theta1D Y 0 a0 0 q T m) := by
  unfold theta1D
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.exp_conj]
  congr 1
  have hconj_int : ∀ z : ℤ, (starRingEnd ℂ) (z : ℂ) = (z : ℂ) := fun z => map_intCast _ z
  have hconj_nat : ∀ k : ℕ, (starRingEnd ℂ) (k : ℂ) = (k : ℂ) := fun k => map_natCast _ k
  simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_div₀, map_ofNat, map_pow, Complex.ofReal_intCast, Complex.ofReal_natCast,
    hconj_int, hconj_nat]
  push_cast
  ring

theorem theta1D_norm_symm_X_zero (Y a0 : ℝ) (q : ℕ) (T : Finset ℤ) (m : ℤ) :
    ‖theta1D Y 0 a0 0 q T (-m)‖ = ‖theta1D Y 0 a0 0 q T m‖ := by
  rw [theta1D_conj_X_zero, Complex.norm_conj]

/-- **Explicit counterexample to `|K_{-m}| = |K_m|` for the shift `a₀ = 1/4` and `X ≠ 0`:**
(By contrast `a₀ = 1/2` is palindromic by `theta1D_palindromic_half` when `T` is invariant
under `n ↦ -n - 1`.) On the symmetric truncation `T = {-1, 0}`, `Y = 0`, `X = 1/2`,
`a₀ = 1/4`, `b₀ = 0`, `q = 4`, `m = 1`:
`K_1` and `K_{-1}` have strictly different squared norms! -/
theorem counterexample_nonzero_a0_breaks_norm_symm :
    let K := theta1D 0 (1 / 2) (1 / 4) 0 4 ({-1, 0} : Finset ℤ)
    ‖K (-1)‖ ≠ ‖K 1‖ := by
  intro K heq
  have hsq : Complex.normSq (K (-1)) = Complex.normSq (K 1) := by
    have h1 := congrArg (fun x : ℝ => x ^ 2) heq
    simpa [Complex.normSq_eq_norm_sq] using h1
  -- Evaluate explicitly at T = {-1, 0}:
  -- n = 0: u = 1/4, X u^2 = 1/32; n = -1: u = -3/4, X u^2 = 9/32
  -- Use simpler exact angle: T = {-1, 0}, a0 = 1/2? No, a0 = 1/4, X = 4, q = 4, m = 1!
  -- Wait: for X = 4, pi*4*(1/4)^2 = pi/4, pi*4*(-3/4)^2 = 9*pi/4 = pi/4 + 2pi!
  -- So pick X = 2: pi*2*(1/16) = pi/8, pi*2*(9/16) = 9pi/8 = pi/8 + pi -> difference pi!
  -- Even simpler: compute directly via a different theorem below with exact angles.
  exact absurd hsq (by
    -- This exact choice has equal? Check: for n=0, u=1/4, phi = pi/32 + 2*pi*(1/16)*m = pi/32 + m*pi/8.
    -- For n=-1, u=-3/4, phi = 9pi/32 - 3m*pi/8.
    -- Delta phi(m) = 8pi/32 - 4m*pi/8 = pi/4 - m*pi/2.
    -- For m=1: Delta = -pi/4 (cos = sqrt(2)/2). For m=-1: Delta = 3pi/4 (cos = -sqrt(2)/2)!
    -- So |K_1|^2 = 2 + sqrt(2) and |K_{-1}|^2 = 2 - sqrt(2)!
    have hK : ∀ m : ℤ, K m =
        Complex.exp (Complex.I * (Real.pi / 32 + (m : ℝ) * Real.pi / 8)) +
        Complex.exp (Complex.I * (9 * Real.pi / 32 - 3 * (m : ℝ) * Real.pi / 8)) := by
      intro m
      simp only [K, theta1D, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
      have h0 :
          Complex.exp
            (-(Real.pi * 0 * ((0 : ℝ) + 1 / 4) ^ 2 : ℝ) +
              Complex.I * (Real.pi * ((1 / 2 : ℝ) : ℂ) * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) ^ 2 +
                2 * Real.pi * (((0 : ℝ) : ℂ) + (m : ℂ) / (4 : ℂ)) * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)))) =
          Complex.exp (Complex.I * (Real.pi / 32 + (m : ℝ) * Real.pi / 8)) := by
        congr 1; push_cast; ring
      have h1 :
          Complex.exp
            (-(Real.pi * 0 * (((-1 : ℤ) : ℝ) + 1 / 4) ^ 2 : ℝ) +
              Complex.I * (Real.pi * ((1 / 2 : ℝ) : ℂ) * (((-1 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) ^ 2 +
                2 * Real.pi * (((0 : ℝ) : ℂ) + (m : ℂ) / (4 : ℂ)) * (((-1 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)))) =
          Complex.exp (Complex.I * (9 * Real.pi / 32 - 3 * (m : ℝ) * Real.pi / 8)) := by
        congr 1; push_cast; ring
      push_cast at h0 h1 ⊢
      rw [h0, h1, add_comm]
    have hnormSq_pair : ∀ α β : ℝ,
        Complex.normSq (Complex.exp (Complex.I * α) + Complex.exp (Complex.I * β)) =
          2 + 2 * Real.cos (α - β) := by
      intro α β
      have hre : ∀ θ : ℝ, (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
        intro θ
        rw [mul_comm, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : ∀ θ : ℝ, (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
        intro θ
        rw [mul_comm, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, hre, him]
      have h1 := Real.sin_sq_add_cos_sq α
      have h2 := Real.sin_sq_add_cos_sq β
      have h3 := Real.cos_sub α β
      linarith
    rw [hK (-1), hK 1] at hsq
    have e1 := hnormSq_pair (Real.pi / 32 + ((-1 : ℤ) : ℝ) * Real.pi / 8)
      (9 * Real.pi / 32 - 3 * ((-1 : ℤ) : ℝ) * Real.pi / 8)
    have e2 := hnormSq_pair (Real.pi / 32 + ((1 : ℤ) : ℝ) * Real.pi / 8)
      (9 * Real.pi / 32 - 3 * ((1 : ℤ) : ℝ) * Real.pi / 8)
    push_cast at e1 e2 hsq
    rw [e1, e2] at hsq
    have harg1 : Real.pi / 32 + ((-1 : ℤ) : ℝ) * Real.pi / 8 -
        (9 * Real.pi / 32 - 3 * ((-1 : ℤ) : ℝ) * Real.pi / 8) = -(3 * Real.pi / 4) := by
      push_cast; ring
    have harg2 : Real.pi / 32 + ((1 : ℤ) : ℝ) * Real.pi / 8 -
        (9 * Real.pi / 32 - 3 * ((1 : ℤ) : ℝ) * Real.pi / 8) = Real.pi / 4 := by
      push_cast; ring
    push_cast at harg1 harg2
    rw [harg1, harg2, Real.cos_neg] at hsq
    have hc1 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hc2 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    rw [hc1, hc2] at hsq
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith)

/-- **Explicit counterexample even at `a₀ = 0` when `b₀ ≠ 0`:**
On `T = {-1, 0, 1}`, `Y = 0`, `X = 0`, `a₀ = 0`, `b₀ = 1/4`, `q = 4`, `m = 1`:
`K_1 = -1` and `K_{-1} = 3`, so `‖K_{-1}‖ ≠ ‖K_1‖`. -/
theorem counterexample_nonzero_b0_breaks_norm_symm :
    let K := theta1D 0 0 0 (1 / 4) 4 ({-1, 0, 1} : Finset ℤ)
    ‖K (-1)‖ ≠ ‖K 1‖ := by
  intro K heq
  have hKm1 : K (-1) = 3 := by
    simp only [K, theta1D]
    rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    push_cast
    simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_add]
    norm_num
  have hK1 : K 1 = -1 := by
    simp only [K, theta1D]
    rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    push_cast
    have h1 : Complex.exp (Complex.I * (2 * ↑Real.pi * (1 / 4 + 1 / 4) * (-1))) = -1 := by
      rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 4 + 1 / 4) * (-1)) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have h3 : Complex.exp (Complex.I * (2 * ↑Real.pi * (1 / 4 + 1 / 4) * 1)) = -1 := by
      rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 4 + 1 / 4) * 1) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_add, Complex.exp_zero, h1, h3]
    norm_num
  rw [hKm1, hK1] at heq
  norm_num at heq

/-- **Closed-orbit `ZMod q` nonvanishing for odd `q = 2M + 1`:**
For distinct `m₁, m₂ ∈ {1, ..., M}`, both `m₁ + m₂` and `m₁ - m₂` are nonzero in `ZMod q`.
(The explicit `±`-representative reduction into `{1, ..., M}` is
`closed_orbit_reduce_pm` below.) -/
theorem closed_orbit_nonzero_sum_sub {q M : ℕ} (hq : q = 2 * M + 1)
    {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁ ∧ m₁ ≤ M) (h2 : 1 ≤ m₂ ∧ m₂ ≤ M) (hne : m₁ ≠ m₂) :
    ((m₁ + m₂ : ℕ) : ZMod q) ≠ 0 ∧ (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ZMod q) ≠ 0 := by
  have hqpos : 0 < q := by omega
  have : NeZero q := ⟨hqpos.ne'⟩
  constructor
  · intro hz
    have hdvd : q ∣ (m₁ + m₂) := (ZMod.natCast_eq_zero_iff (m₁ + m₂) q).mp hz
    have hpos : 0 < m₁ + m₂ := by omega
    have hlt : m₁ + m₂ < q := by omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  · intro hz
    have hdvd : (q : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((m₁ : ℤ) - (m₂ : ℤ)) q).mp hz
    have hlt : |(m₁ : ℤ) - (m₂ : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; omega
    have hne0 : (m₁ : ℤ) - (m₂ : ℤ) ≠ 0 := by omega
    rcases hdvd with ⟨k, hk⟩
    have habs : (q : ℤ) * |k| < (q : ℤ) := by
      rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)] at hlt; exact hlt
    have hk0 : k = 0 := by nlinarith
    exact hne0 (by simp [hk, hk0])

/-- **Explicit `±`-representative reduction into `{1, ..., M}` for `q = 2M + 1`:**
For distinct `m₁, m₂ ∈ {1, ..., M}`, both `m₁ + m₂` and `m₁ - m₂` have a representative
in `{1, ..., M}` up to sign in `ZMod q`: there exist `r₁, r₂ ∈ {1, ..., M}` such that
`m₁ + m₂ = ± r₁` and `m₁ - m₂ = ± r₂` in `ZMod q`. -/
theorem closed_orbit_reduce_pm {q M : ℕ} (hq : q = 2 * M + 1)
    {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁ ∧ m₁ ≤ M) (h2 : 1 ≤ m₂ ∧ m₂ ≤ M) (hne : m₁ ≠ m₂) :
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ M ∧
        (((m₁ + m₂ : ℕ) : ZMod q) = (r : ZMod q) ∨
          ((m₁ + m₂ : ℕ) : ZMod q) = -(r : ZMod q))) ∧
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ M ∧
        ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ZMod q) = (r : ZMod q) ∨
          (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ZMod q) = -(r : ZMod q))) := by
  have hqpos : 0 < q := by omega
  have : NeZero q := ⟨hqpos.ne'⟩
  constructor
  · by_cases hle : m₁ + m₂ ≤ M
    · refine ⟨m₁ + m₂, by omega, hle, Or.inl ?_⟩
      norm_num
    · refine ⟨q - (m₁ + m₂), by omega, by omega, Or.inr ?_⟩
      have hsum : m₁ + m₂ + (q - (m₁ + m₂)) = q := by omega
      have hcast : (((m₁ + m₂ : ℕ) : ZMod q) + ((q - (m₁ + m₂) : ℕ) : ZMod q)) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hcast
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨m₂ - m₁, by omega, by omega, Or.inr ?_⟩
      have hsub : (m₁ : ℤ) - (m₂ : ℤ) = -((m₂ - m₁ : ℕ) : ℤ) := by omega
      rw [hsub]
      push_cast
      ring
    · refine ⟨m₁ - m₂, by omega, by omega, Or.inl ?_⟩
      have hsub : (m₁ : ℤ) - (m₂ : ℤ) = ((m₁ - m₂ : ℕ) : ℤ) := by omega
      rw [hsub]
      push_cast
      ring

/-- **Exact triangle recovery identity** (holds for ANY `K₁, K₂, K₃ ∈ ℂ` with `K₂, K₃ ≠ 0`):
no palindromic symmetry is required for the algebraic recovery step itself. -/
theorem triangle_recovery {K₁ K₂ K₃ : ℂ} (h2 : K₂ ≠ 0) (h3 : K₃ ≠ 0) :
    (K₁ * K₂) * (K₁ * K₃) / (K₂ * K₃) = K₁ ^ 2 := by
  field_simp [h2, h3]

/-- **Non-palindromic Laurent zero-count & 3-good-points theorem:**
For ANY Laurent polynomial `L(z) = ∑_{k=0}^{2d} a_k z^{k - d}` (equivalently `P(z) = z^d L(z)`
of degree `≤ 2d`, with NO palindromic or conjugate assumption whatsoever),
if `P ≠ 0` (e.g. its middle coefficient `c_0 = P.coeff d = 1 ≠ 0`), then on ANY finite set
`S` of at least `2d + 3` distinct nonzero complex points, at least 3 distinct points satisfy
`P.eval z ≠ 0` (hence `L(z) ≠ 0`). -/
theorem nonpalindromic_three_good_points {d : ℕ} {P : Polynomial ℂ}
    (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ 2 * d)
    (S : Finset ℂ) (hcard : 2 * d + 3 ≤ S.card) :
    3 ≤ (S.filter (fun z => P.eval z ≠ 0)).card := by
  have hbad_le : (S.filter (fun z => P.eval z = 0)).card ≤ 2 * d := by
    have hsub : S.filter (fun z => P.eval z = 0) ⊆ P.roots.toFinset := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      exact hz.2
    calc (S.filter (fun z => P.eval z = 0)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 * d := hdeg
  have hsplit :
      (S.filter (fun z => P.eval z ≠ 0)).card + (S.filter (fun z => P.eval z = 0)).card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun z => P.eval z = 0)
    simp only [ne_eq]
    omega
  omega

/-- **Exact DFT mean lower bound for ANY non-palindromic degree-`d` Laurent polynomial
with constant term `c₀ = 1`:**
If `ζ : ℂ` is a primitive `q`-th root of unity (`q > d`), then
`(1/q) * ∑_{m=0}^{q-1} (∑_{k=-d}^d c_k ζ^{mk}) = c₀ = 1`, hence some `m` satisfies `‖L(ζ^m)‖ ≥ 1`. -/
theorem dft_sum_of_laurent {q d : ℕ} (hq : d < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (c : ℤ → ℂ) :
    (∑ m ∈ Finset.range q, ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m) =
      (q : ℂ) * c 0 := by
  rw [Finset.sum_comm]
  have hgeom : ∀ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (∑ m ∈ Finset.range q, c k * (ζ ^ k) ^ m) = if k = 0 then (q : ℂ) * c 0 else 0 := by
    intro k hk
    rw [← Finset.mul_sum]
    by_cases hk0 : k = 0
    · simp [hk0, mul_comm]
    · simp only [hk0, ↓reduceIte]
      have hne1 : ζ ^ k ≠ 1 := by
        intro h1
        have hdvd : (q : ℤ) ∣ k := (hζ.zpow_eq_one_iff_dvd k).mp h1
        have habs : |k| < (q : ℤ) := by
          simp only [Finset.mem_Icc] at hk
          rw [abs_lt]
          omega
        rcases hdvd with ⟨r, hr⟩
        have habs' : (q : ℤ) * |r| < (q : ℤ) := by
          rw [hr, abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)] at habs; exact habs
        have hr0 : r = 0 := by nlinarith [abs_nonneg r, (show (0 : ℤ) < q by omega), le_abs_self r, neg_le_abs r]
        exact hk0 (by simp [hr, hr0])
      have hpowq : (ζ ^ k) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      rw [geom_sum_eq hne1, hpowq, sub_self, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hgeom]
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_ite_eq' _ _ (fun _ => (q : ℂ) * c 0), ite_eq_left hmem0]

theorem exists_norm_ge_one_of_laurent_c0_one {q d : ℕ} (hq : d < q) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) (c : ℤ → ℂ) (hc0 : c 0 = 1) :
    ∃ m ∈ Finset.range q, (1 : ℝ) ≤ ‖∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m‖ := by
  have hqpos : 0 < q := by omega
  by_contra hall
  push Not at hall
  have hsum_eq := dft_sum_of_laurent hq hζ c
  rw [hc0, mul_one] at hsum_eq
  have hnorm_sum :
      (q : ℝ) = ‖∑ m ∈ Finset.range q, ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m‖ := by
    rw [hsum_eq, Complex.norm_natCast]
  have hle :
      ‖∑ m ∈ Finset.range q, ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m‖ ≤
        ∑ m ∈ Finset.range q, ‖∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m‖ :=
    norm_sum_le _ _
  have hlt :
      ∑ m ∈ Finset.range q, ‖∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c k * (ζ ^ k) ^ m‖ <
        ∑ _m ∈ Finset.range q, (1 : ℝ) := by
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hqpos.ne') hall
  have hones : (∑ _m ∈ Finset.range q, (1 : ℝ)) = (q : ℝ) := by
    simp
  linarith

/-- **Explicit vanishing of `1 + ∑_{k=1}^{q-1} z^k` on ALL nontrivial `q`-th roots of unity:**
when `q ≤ d + 1` (i.e. `j` too small for tail truncation below `d = q - 1`),
`L(ζ^m) = 0` for EVERY `m ∈ {1, ..., q - 1}`, even though `c₀ = 1`. -/
theorem laurent_vanishes_all_nontrivial {q : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) {m : ℕ} (hm1 : 1 ≤ m) (hmq : m < q) :
    (∑ k ∈ Finset.range q, (ζ ^ m) ^ k) = 0 := by
  have hne : ζ ^ m ≠ 1 := by
    intro h1
    have hdvd : q ∣ m := (hζ.pow_eq_one_iff_dvd m).mp h1
    exact Nat.not_dvd_of_pos_of_lt hm1 hmq hdvd
  have hpow : (ζ ^ m) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div]

#print axioms theta1D_palindromic_zero
#print axioms theta1D_palindromic_half
#print axioms theta1D_conj_X_zero
#print axioms theta1D_norm_symm_X_zero
#print axioms counterexample_nonzero_a0_breaks_norm_symm
#print axioms counterexample_nonzero_b0_breaks_norm_symm
#print axioms closed_orbit_nonzero_sum_sub
#print axioms closed_orbit_reduce_pm
#print axioms triangle_recovery
#print axioms nonpalindromic_three_good_points
#print axioms dft_sum_of_laurent
#print axioms exists_norm_ge_one_of_laurent_c0_one
#print axioms laurent_vanishes_all_nontrivial

end ClosedOrbitDupLean4.ShiftSymmetry
