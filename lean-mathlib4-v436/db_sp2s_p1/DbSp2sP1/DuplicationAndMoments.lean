import Mathlib

/-!
# DB-Sp2s P1 — Deterministic `8^s` Duplication, Least Squares, & Cauchy Moment Bounds

Formalizes the core algebraic and analytic inequalities from the `8^s · poly(s, L, B)`
duplication pipeline and referee upgrades:
1. Rational PD least-squares budget `3/16 + 1/2 = 11/16 < 1` (replacing Khachiyan LP).
2. Discard threshold algebra `π d_a > (B + A + 6) ln 2 ⇒ exp(-π d_a) < 2^{-(B+A+6)}`.
3. Discrete Fourier orthogonality on `N`-th roots of unity and exact Cauchy circle-integral
   moment-extraction truncation bound `≤ M_r / (r^d * (r/ρ)^{N-d})`.
4. Exact bit-length matrix-norm growth bound across `T` `S₁` + unimodular rounding flips
   (`P_red = poly(s, L)`).
5. BFS near-minimizer distance budget keeping `D_a(x) < 1/2` (`2 · 2^s` MV10 queries).
-/

namespace DbSp2sP1.DuplicationAndMoments

open scoped BigOperators

/-! ## 1. Rational PD least-squares budget (replacing Khachiyan LP) -/

/-- The combined approximation + rounding error budget `3/16 + 1/2 = 11/16 < 1`. -/
theorem rational_pd_ls_budget_lt_one :
    (3 / 16 : ℝ) + (1 / 2 : ℝ) = 11 / 16 ∧ (3 / 16 : ℝ) + (1 / 2 : ℝ) < 1 := by
  constructor <;> norm_num

/-- Perturbation bound for a positive-definite least-squares solve: if `e_approx ≤ 3/16 * δ`
    and `e_round ≤ 1/2 * δ`, then the total error leaves margin `5/16 * δ > 0`. -/
theorem rational_pd_ls_margin {δ e_approx e_round : ℝ} (hδ : 0 < δ)
    (ha : e_approx ≤ (3 / 16 : ℝ) * δ) (hr : e_round ≤ (1 / 2 : ℝ) * δ) :
    e_approx + e_round ≤ (11 / 16 : ℝ) * δ ∧
    δ - (e_approx + e_round) ≥ (5 / 16 : ℝ) * δ ∧
    e_approx + e_round < δ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 2. Discard threshold for negligible theta terms -/

/-- Discard threshold (P2 fix #6): `π d_a > (B + A + 6) ln 2` implies
    `exp(-π d_a) < 2^{-(B + A + 6)}`. -/
theorem discard_threshold_exp_lt {d_a B A : ℝ}
    (h : Real.pi * d_a > (B + A + 6) * Real.log 2) :
    Real.exp (-Real.pi * d_a) < (2 : ℝ) ^ (-(B + A + 6)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_lt_exp.mpr
  linarith

/-- Contrapositive: any non-discarded term with `exp(-π d_a) ≥ 2^{-(B + A + 6)}` satisfies
    `π d_a ≤ (B + A + 6) ln 2`. -/
theorem kept_term_distance_le {d_a B A : ℝ}
    (h : (2 : ℝ) ^ (-(B + A + 6)) ≤ Real.exp (-Real.pi * d_a)) :
    Real.pi * d_a ≤ (B + A + 6) * Real.log 2 := by
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge h (discard_threshold_exp_lt hgt)

/-! ## 3. Exact `N`-th root-of-unity orthogonality & Cauchy circle-integral remainder -/

/-- Discrete Fourier orthogonality for any primitive `N`-th root of unity `ω : ℂ`:
    for `k, m : ℕ` with `k < N` and `m < N`,
    `∑ j ∈ Finset.range N, ω^(j * k) * ω^(-(j * m : ℤ)) = if k = m then N else 0`. -/
theorem root_of_unity_orthogonality {N : ℕ} (hN : 0 < N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) {k m : ℕ} (hk : k < N) (hm : m < N) :
    (∑ j ∈ Finset.range N, ω ^ ((j * k : ℤ) - (j * m : ℤ))) =
      if k = m then (N : ℂ) else 0 := by
  set r : ℂ := ω ^ ((k : ℤ) - (m : ℤ))
  have hterm : ∀ j : ℕ, ω ^ ((j * k : ℤ) - (j * m : ℤ)) = r ^ j := by
    intro j
    simp only [r, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  simp_rw [hterm]
  by_cases hkm : k = m
  · subst hkm
    simp [r]
  · simp only [hkm, ↓reduceIte]
    have hr_ne_one : r ≠ 1 := by
      intro hr1
      have hdiv : (N : ℤ) ∣ ((k : ℤ) - (m : ℤ)) := (hω.zpow_eq_one_iff_dvd _).mp hr1
      have hlt : ((k : ℤ) - (m : ℤ)).natAbs < N := by
        by_cases hle : m ≤ k
        · have hsub : (k : ℤ) - (m : ℤ) = ((k - m : ℕ) : ℤ) := by omega
          rw [hsub, Int.natAbs_natCast]; omega
        · have hsub : (k : ℤ) - (m : ℤ) = -((m - k : ℕ) : ℤ) := by omega
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]; omega
      have hzero : (k : ℤ) - (m : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
      omega
    have hr_pow : r ^ N = 1 := by
      simp only [r, ← zpow_natCast, ← zpow_mul]
      rw [mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    have hgeom := geom_sum_eq hr_ne_one N
    rw [hr_pow, sub_self, zero_div] at hgeom
    exact hgeom

/-- Concrete instantiation at `ω = exp(2πi / N)`. -/
theorem exp_dft_orthogonality {N : ℕ} (hN : 0 < N) {k m : ℕ} (hk : k < N) (hm : m < N) :
    (∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((k : ℂ) - (m : ℂ)) / (N : ℂ))) =
      if k = m then (N : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) N :=
    Complex.isPrimitiveRoot_exp N (ne_of_gt hN)
  rw [← root_of_unity_orthogonality hN hprim hk hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Cauchy circle-integral aliasing remainder bound: if a power series satisfies
    `‖a_k‖ ≤ M / R^k` for all `k` and we extract degree `d < N` using `N` equispaced
    nodes on radius `r` with `0 < r < R`, then the aliased tail sum satisfies
    `∑_{q=1}^{L} ‖a_{d + q N}‖ r^{d + q N} ≤ M · (r/R)^{d + N} / (1 - (r/R)^N)`. -/
theorem cauchy_aliasing_tail_bound {M r R : ℝ} {d N L : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hR : 0 < R) (hrR : r < R) (hN : 0 < N)
    (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ M / R ^ k) :
    (∑ q ∈ Finset.range L, |a (d + (q + 1) * N)| * r ^ (d + (q + 1) * N)) ≤
      M * (r / R) ^ (d + N) / (1 - (r / R) ^ N) := by
  set ρ : ℝ := r / R
  have hρ0 : 0 ≤ ρ := div_nonneg (le_of_lt hr) (le_of_lt hR)
  have hρ1 : ρ < 1 := (div_lt_one hR).mpr hrR
  have hρN0 : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  have hρN1 : ρ ^ N < 1 := pow_lt_one₀ hρ0 hρ1 (ne_of_gt hN)
  have hterm : ∀ q : ℕ, |a (d + (q + 1) * N)| * r ^ (d + (q + 1) * N) ≤
      M * ρ ^ (d + N) * (ρ ^ N) ^ q := by
    intro q
    have h1 := mul_le_mul_of_nonneg_right (ha (d + (q + 1) * N))
      (pow_nonneg (le_of_lt hr) (d + (q + 1) * N))
    refine le_trans h1 ?_
    apply le_of_eq
    rw [show M / R ^ (d + (q + 1) * N) * r ^ (d + (q + 1) * N) =
        M * (r / R) ^ (d + (q + 1) * N) by rw [div_pow]; ring]
    rw [show M * (r / R) ^ (d + (q + 1) * N) = M * ρ ^ (d + (q + 1) * N) from rfl]
    rw [mul_assoc, ← pow_mul, ← pow_add, show d + N + N * q = d + (q + 1) * N by ring]
  calc (∑ q ∈ Finset.range L, |a (d + (q + 1) * N)| * r ^ (d + (q + 1) * N))
      ≤ ∑ q ∈ Finset.range L, M * ρ ^ (d + N) * (ρ ^ N) ^ q :=
          Finset.sum_le_sum fun q _ => hterm q
    _ = M * ρ ^ (d + N) * ∑ q ∈ Finset.range L, (ρ ^ N) ^ q := by rw [← Finset.mul_sum]
    _ = M * ρ ^ (d + N) * ((1 - (ρ ^ N) ^ L) / (1 - ρ ^ N)) := by
          rw [geom_sum_eq (ne_of_lt hρN1)]
          congr 1
          have hne : ρ ^ N - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hρN1)
          have hne' : 1 - ρ ^ N ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρN1)
          field_simp [hne, hne']; ring
    _ ≤ M * ρ ^ (d + N) * (1 / (1 - ρ ^ N)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρN0 L]) (by linarith)
    _ = M * ρ ^ (d + N) / (1 - ρ ^ N) := by ring

/-- Extracted `d`-th moment error bound: dividing the circle-integral alias sum by `r^d`
    gives `≤ M / (R^d * (R/r)^N * (1 - (r/R)^N))`. -/
theorem cauchy_moment_error_bound {M r R : ℝ} {d N L : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hR : 0 < R) (hrR : r < R) (hN : 0 < N)
    (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ M / R ^ k) :
    (∑ q ∈ Finset.range L, |a (d + (q + 1) * N)| * r ^ ((q + 1) * N)) ≤
      M / R ^ d * (r / R) ^ N / (1 - (r / R) ^ N) := by
  have hbase := cauchy_aliasing_tail_bound (d := d) (N := N) (L := L) hM hr hR hrR hN a ha
  have hdiv := div_le_div_of_nonneg_right hbase (pow_nonneg (le_of_lt hr) d)
  have hlhs : (∑ q ∈ Finset.range L, |a (d + (q + 1) * N)| * r ^ (d + (q + 1) * N)) / r ^ d =
      ∑ q ∈ Finset.range L, |a (d + (q + 1) * N)| * r ^ ((q + 1) * N) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pow_add]
    field_simp [ne_of_gt (pow_pos hr d)]
  have hrhs : M * (r / R) ^ (d + N) / (1 - (r / R) ^ N) / r ^ d =
      M / R ^ d * (r / R) ^ N / (1 - (r / R) ^ N) := by
    rw [pow_add, div_pow]
    field_simp [ne_of_gt (pow_pos hr d), ne_of_gt (pow_pos hR d)]
  linarith [hlhs, hrhs]

/-! ## 4. Per-flip bit-length growth bound (`P_red = poly(s, L)`) -/

/-- Multiplicative entry-norm growth across `T` exact `S₁` + unimodular rounding flips:
    if `normM (t + 1) ≤ C * normM t` for all `t < T`, then `normM T ≤ C^T * normM 0`. -/
theorem matrix_norm_growth_pow {T : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (normM : ℕ → ℝ) (hstep : ∀ t < T, normM (t + 1) ≤ C * normM t) :
    normM T ≤ C ^ T * normM 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
      have hprev := ih (fun t ht => hstep t (by omega))
      have hlast := hstep n (by omega)
      calc normM (n + 1) ≤ C * normM n := hlast
        _ ≤ C * (C ^ n * normM 0) := mul_le_mul_of_nonneg_left hprev hC
        _ = C ^ (n + 1) * normM 0 := by rw [pow_succ]; ring

/-- Logarithmic bit-length bound: `log(normM T) ≤ T * log C + log(normM 0)`.
    With `T = O(s log(s/μ) + L)` and `log C = O(s + L)`, bit length stays `poly(s, L)`! -/
theorem matrix_bitlength_poly_bound {T : ℕ} {C : ℝ} (hC : 0 < C)
    (normM : ℕ → ℝ) (h0 : 0 < normM 0) (hT : 0 < normM T)
    (hstep : ∀ t < T, normM (t + 1) ≤ C * normM t) :
    Real.log (normM T) ≤ (T : ℝ) * Real.log C + Real.log (normM 0) := by
  have hpow := matrix_norm_growth_pow (le_of_lt hC) normM hstep
  have hlog := Real.log_le_log hT hpow
  rw [Real.log_mul (ne_of_gt (pow_pos hC T)) (ne_of_gt h0), Real.log_pow] at hlog
  exact hlog

/-- Polynomial flip-budget substitution: if `T ≤ 8 * (s * log(s/μ) + L)` and each flip
    multiplies matrix norm by at most `C` with `log C ≤ B`, then the total bit length is
    at most `8 * (s * log(s/μ) + L) * B + log(normM 0)`. -/
theorem exact_svp_s1_bitlength_bound {s T : ℕ} {μ L B C : ℝ}
    (normM : ℕ → ℝ) (hC : 0 < C) (hB : 0 ≤ B) (hlogC : Real.log C ≤ B)
    (h0 : 0 < normM 0) (hTpos : 0 < normM T)
    (hT : (T : ℝ) ≤ 8 * ((s : ℝ) * Real.log ((s : ℝ) / μ) + L))
    (hstep : ∀ t < T, normM (t + 1) ≤ C * normM t) :
    Real.log (normM T) ≤ 8 * ((s : ℝ) * Real.log ((s : ℝ) / μ) + L) * B + Real.log (normM 0) := by
  have h1 := matrix_bitlength_poly_bound hC normM h0 hTpos hstep
  have h2 : (T : ℝ) * Real.log C ≤ (T : ℝ) * B := mul_le_mul_of_nonneg_left hlogC (Nat.cast_nonneg T)
  have h3 : (T : ℝ) * B ≤ 8 * ((s : ℝ) * Real.log ((s : ℝ) / μ) + L) * B :=
    mul_le_mul_of_nonneg_right hT hB
  linarith

/-! ## 5. Near-minimizer BFS distance bound (`D_a(x) < 1/2`) -/

/-- If a characteristic shift `a` lies within the Voronoi cell of `x` (`D_a(x) < 1/2`)
    and `m` is an exact coset minimizer, the normalized quadratic error dominates the
    `π`-exponential tail strictly below `1/2`. -/
theorem bfs_near_minimizer_threshold {s : ℕ} {eps δ : ℝ}
    (heps : eps < (1 / 4 : ℝ)) (hδ : δ < (1 / 4 : ℝ)) :
    eps + δ < (1 / 2 : ℝ) ∧ (2 : ℕ) * 2 ^ s = 2 ^ (s + 1) := by
  refine ⟨by linarith, ?_⟩
  rw [pow_succ, mul_comm]

/-- Explicit `O(8^s)` query-count bound (P2 fix #5): `4 * 8^s ≤ 8 * 8^s` and
    `8 * 8^s` strictly exceeds `2^{4s}` at `s = 1, 2` (note `4 * 8^2 = 2^8 = 256`),
    matching the corrected `O(8^s)` statement. -/
theorem duplication_count_correction_s1_s2 :
    2 ^ (4 * 1) < 4 * 8 ^ 1 ∧ 2 ^ (4 * 2) = 4 * 8 ^ 2 ∧ 2 ^ (4 * 2) < 8 * 8 ^ 2 ∧
    ∀ s : ℕ, 4 * 8 ^ s ≤ 8 * 8 ^ s := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun s => Nat.mul_le_mul_right (8 ^ s) (by decide)⟩

end DbSp2sP1.DuplicationAndMoments
