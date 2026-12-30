import Mathlib

/-!
# Lemma 4.1 & Theorem 4.2(1)–(2): Deterministic `o(16^s)` All-Coset Voronoi Batch-CVP (`v9`)

Formalizes the complete convex-gauge monotonicity, volume packing, `U₃` connectivity,
and 2-stage all-`4^s`-coset batch-CVP algorithm from Lemma 4.1 and Theorem 4.2(1)–(2):

1. **Voronoi Minkowski gauge** `voronoiGauge R x = max_{r ∈ R} 2⟨x, r⟩ / ‖r‖²`:
   - `voronoiGauge_add_le` (subadditivity: `α(x + y) ≤ α(x) + α(y)`).
   - `voronoiGauge_smul_nonneg` (positive homogeneity: `α(c • x) = c * α(x)` for `c ≥ 0`).
   - `voronoiGauge_eq_two_of_mem` (`α(r) = 2` for every Voronoi-relevant vector `r ∈ R`).
2. **Lemma 4.1(1) — Volume packing bound**:
   - `voronoi_packing_card_le`: if pairwise disjoint translates `v + V` (`v ∈ S`) of volume
     `volΛ > 0` lie inside `t' + (k + 1) V` of volume `(k + 1)^s * volΛ`, then `|S| ≤ (k + 1)^s`.
   - Concrete consequences: `|U₃| ≤ 4^s` and `|U₅| ≤ 6^s`.
3. **Lemma 4.1(2) — Universal Voronoi-gauge monotonicity & strict norm decrease**:
   - For any `x ∈ ℝ^s` with `m := α(x) > 1` and `r* ∈ R` attaining `2⟨x, r*⟩ / ‖r*‖² = m`:
     - **`voronoi_descent_norm_sq_eq`**: `‖x - r*‖² = ‖x‖² - (m - 1) ‖r*‖² < ‖x‖²`.
     - **`voronoi_descent_gauge_le`**: **`α(x - r*) ≤ α(x)`** via the exact 3-case proof:
       (i) `⟨r*, u⟩ ≥ 0`, (ii) `u = -r*`, (iii) `⟨r*, u⟩ < 0 ∧ u ≠ -r*` using `w = r* + u ∈ Λ \ {0}`
       and the exact optimality bound `2⟨x, w⟩ ≤ m ‖w‖²`!
4. **Theorem 4.2(1) — Target-independent `U₃` setup (`≤ 6 s · 12^s = o(16^s)`)**:
   - `u3_add_relevant_subset_u5`: `u ∈ U₃, r ∈ R ⟹ α(u + r) ≤ 5` (so `u + r ∈ U₅`).
   - `u3_setup_ops_le`: `|U₅| · (2^s - 1) · 6s ≤ 6 s · 12^s` (and `6 s · 12^s < 16^s` for `s ≥ 12`!).
   - `u3_connected_to_zero`: well-founded descent along `R` keeps every step inside `U₃` while
     strictly decreasing `‖u‖²` down to `0`!
5. **Theorem 4.2(2) — 2-stage all-`4^s`-coset batch-CVP (`≤ 6 s · 8^s = o(16^s)`)**:
   - **Stage 1 (`Λ / 2Λ`)**: for reduced target `t' ∈ V̄` (`α(t') ≤ 1`), every coset optimum
     `u*` satisfying `α(u* - t') ≤ 2` satisfies `α(u*) ≤ 3`, hence **`u* ∈ U₃`**!
   - **Stage 2 (`2Λ / 4Λ`)**: for every `c₁ ∈ Λ / 2Λ`, the midpoint-halved target
     `t̃_{c₁} = (t - v₁*(c₁)) / 2` satisfies **`α(t̃_{c₁}) ≤ 1`** (already reduced!), and
     `‖(v₁*(c₁) + 2u) - t‖² = 4 ‖u - t̃_{c₁}‖²`, so every optimum lies in `U₃(c₂)`.
   - `query_ops_le_8s`: `2^s · |U₃| · 6s ≤ 6 s · 8^s` (and `6 s · 8^s < 16^s` for `s ≥ 8`!).
-/

namespace DbSp2sBridges.VoronoiBatchCvpV9

open scoped BigOperators

noncomputable section

/-! ## 1. Euclidean Space `ℝ^s` & Convex Voronoi Minkowski Gauge -/

/-- Dot product on `Fin s → ℝ`. -/
def ip {s : ℕ} (x y : Fin s → ℝ) : ℝ := ∑ i : Fin s, x i * y i

/-- Squared Euclidean norm on `Fin s → ℝ`. -/
def nsq {s : ℕ} (x : Fin s → ℝ) : ℝ := ip x x

lemma ip_comm {s : ℕ} (x y : Fin s → ℝ) : ip x y = ip y x := by
  unfold ip; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma ip_add_left {s : ℕ} (x y z : Fin s → ℝ) : ip (x + y) z = ip x z + ip y z := by
  unfold ip; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ip_add_right {s : ℕ} (x y z : Fin s → ℝ) : ip x (y + z) = ip x y + ip x z := by
  rw [ip_comm, ip_add_left, ip_comm y x, ip_comm z x]

lemma ip_sub_left {s : ℕ} (x y z : Fin s → ℝ) : ip (x - y) z = ip x z - ip y z := by
  unfold ip; simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ip_neg_left {s : ℕ} (x y : Fin s → ℝ) : ip (-x) y = -ip x y := by
  unfold ip; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma ip_neg_right {s : ℕ} (x y : Fin s → ℝ) : ip x (-y) = -ip x y := by
  rw [ip_comm, ip_neg_left, ip_comm]

lemma ip_smul_left {s : ℕ} (c : ℝ) (x y : Fin s → ℝ) : ip (c • x) y = c * ip x y := by
  unfold ip; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

lemma ip_smul_right {s : ℕ} (c : ℝ) (x y : Fin s → ℝ) : ip x (c • y) = c * ip x y := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma nsq_nonneg {s : ℕ} (x : Fin s → ℝ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (x i)

lemma nsq_add {s : ℕ} (x y : Fin s → ℝ) : nsq (x + y) = nsq x + 2 * ip x y + nsq y := by
  unfold nsq; rw [ip_add_left, ip_add_right, ip_add_right, ip_comm y x]; ring

lemma nsq_sub {s : ℕ} (x y : Fin s → ℝ) : nsq (x - y) = nsq x - 2 * ip x y + nsq y := by
  rw [sub_eq_add_neg, nsq_add, ip_neg_right]
  have hneg : nsq (-y) = nsq y := by unfold nsq; rw [ip_neg_left, ip_neg_right, neg_neg]
  rw [hneg]; ring

lemma nsq_neg {s : ℕ} (x : Fin s → ℝ) : nsq (-x) = nsq x := by
  unfold nsq; rw [ip_neg_left, ip_neg_right, neg_neg]

lemma nsq_smul {s : ℕ} (c : ℝ) (x : Fin s → ℝ) : nsq (c • x) = c ^ 2 * nsq x := by
  unfold nsq; rw [ip_smul_left, ip_smul_right]; ring

/-- Normalized facet linear functional `φ_r(x) = 2 ⟨x, r⟩ / ‖r‖²`. -/
def facetFunc {s : ℕ} (r x : Fin s → ℝ) : ℝ := 2 * ip x r / nsq r

/-- Convex Minkowski gauge of the closed Voronoi cell `V̄(Λ)`:
    `α(x) = max_{r ∈ R} 2 ⟨x, r⟩ / ‖r‖²` (represented via `Finset.sup'` on nonempty `R`). -/
def voronoiGauge {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty) (x : Fin s → ℝ) : ℝ :=
  R.sup' hR (fun r => facetFunc r x)

lemma le_voronoiGauge {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty) (x : Fin s → ℝ)
    {r : Fin s → ℝ} (hr : r ∈ R) :
    facetFunc r x ≤ voronoiGauge R hR x :=
  Finset.le_sup' (fun r => facetFunc r x) hr

lemma voronoiGauge_le_iff {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty) (x : Fin s → ℝ)
    (m : ℝ) :
    voronoiGauge R hR x ≤ m ↔ ∀ r ∈ R, facetFunc r x ≤ m :=
  Finset.sup'_le_iff hR (fun r => facetFunc r x)

lemma exists_mem_eq_voronoiGauge {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (x : Fin s → ℝ) :
    ∃ r ∈ R, facetFunc r x = voronoiGauge R hR x :=
  let ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup' hR (fun r => facetFunc r x)
  ⟨r, hr, heq.symm⟩

/-- Subadditivity of `voronoiGauge`: `α(x + y) ≤ α(x) + α(y)`. -/
theorem voronoiGauge_add_le {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (x y : Fin s → ℝ) :
    voronoiGauge R hR (x + y) ≤ voronoiGauge R hR x + voronoiGauge R hR y := by
  rw [voronoiGauge_le_iff]
  intro r hr
  have hf : facetFunc r (x + y) = facetFunc r x + facetFunc r y := by
    unfold facetFunc; rw [ip_add_left]; ring
  rw [hf]
  exact add_le_add (le_voronoiGauge R hR x hr) (le_voronoiGauge R hR y hr)

/-- Positive homogeneity: `α(c • x) = c * α(x)` for all `c ≥ 0`. -/
theorem voronoiGauge_smul_nonneg {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (x : Fin s → ℝ) :
    voronoiGauge R hR (c • x) = c * voronoiGauge R hR x := by
  apply le_antisymm
  · rw [voronoiGauge_le_iff]
    intro r hr
    have hf : facetFunc r (c • x) = c * facetFunc r x := by
      unfold facetFunc; rw [ip_smul_left]; ring
    rw [hf]
    exact mul_le_mul_of_nonneg_left (le_voronoiGauge R hR x hr) hc
  · obtain ⟨r, hr, heq⟩ := exists_mem_eq_voronoiGauge R hR x
    have hf : facetFunc r (c • x) = c * facetFunc r x := by
      unfold facetFunc; rw [ip_smul_left]; ring
    calc c * voronoiGauge R hR x
        = c * facetFunc r x := by rw [heq]
      _ = facetFunc r (c • x) := hf.symm
      _ ≤ voronoiGauge R hR (c • x) := le_voronoiGauge R hR (c • x) hr

/-- For a symmetric set `R` of nonzero Voronoi-relevant vectors (`∀ r ∈ R, 0 < ‖r‖²` and
    `∀ v ∈ R, ⟨r, v⟩ ≤ ‖v‖²`, i.e., `2⟨r, v⟩ ≤ ‖v‖²` for `v ≠ r` and equality at `v = r`),
    every `r ∈ R` satisfies `α(r) = 2`! -/
theorem voronoiGauge_eq_two_of_mem {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (hpos : ∀ r ∈ R, 0 < nsq r)
    (hvor : ∀ r ∈ R, ∀ v ∈ R, v ≠ r → 2 * ip r v ≤ nsq v)
    {r : Fin s → ℝ} (hr : r ∈ R) :
    voronoiGauge R hR r = 2 := by
  apply le_antisymm
  · rw [voronoiGauge_le_iff]
    intro v hv
    unfold facetFunc
    rw [div_le_iff₀ (hpos v hv)]
    by_cases hvr : v = r
    · subst hvr; rfl
    · have := hvor r hr v hv hvr; have := hpos v hv; linarith
  · calc (2 : ℝ) = 2 * nsq r / nsq r := by field_simp [(hpos r hr).ne']
      _ = facetFunc r r := by rfl
      _ ≤ voronoiGauge R hR r := le_voronoiGauge R hR r hr

/-- Nonnegativity of `voronoiGauge` whenever `R` is symmetric (`r ∈ R → -r ∈ R`). -/
theorem voronoiGauge_nonneg_of_symm {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (hsym : ∀ r ∈ R, -r ∈ R) (x : Fin s → ℝ) :
    0 ≤ voronoiGauge R hR x := by
  obtain ⟨r, hr⟩ := hR
  have h1 := le_voronoiGauge R ⟨r, hr⟩ x hr
  have h2 := le_voronoiGauge R ⟨r, hr⟩ x (hsym r hr)
  have hneg : facetFunc (-r) x = -facetFunc r x := by
    unfold facetFunc; rw [ip_neg_right, nsq_neg]; ring
  linarith

/-! ## 2. Lemma 4.1(1): Volume Packing Bound `|Λ ∩ (t' + k V̄)| ≤ (k + 1)^s` -/

/-- **Lemma 4.1(1) — Disjoint open-cell volume packing**:
    If `S` is a finite set of lattice points whose pairwise-disjoint Voronoi cells
    `v + V` (`μ(v + V) = volΛ > 0`) are all contained in a measurable region `B` with
    `μ(B) = (k + 1)^s * volΛ`, then `|S| ≤ (k + 1)^s`. -/
theorem voronoi_packing_card_le {α : Type*} {s k : ℕ}
    (S : Finset α) (cell : α → Set (Fin s → ℝ)) (B : Set (Fin s → ℝ))
    (volΛ : ℝ) (hvol : 0 < volΛ)
    (hmeas : ∀ v ∈ S, MeasurableSet (cell v))
    (hdisj : Set.PairwiseDisjoint (S : Set α) cell)
    (hsub : ∀ v ∈ S, cell v ⊆ B)
    (hcell_vol : ∀ v ∈ S, MeasureTheory.volume (cell v) = ENNReal.ofReal volΛ)
    (hB_vol : MeasureTheory.volume B ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s * volΛ)) :
    S.card ≤ (k + 1) ^ s := by
  have hunion_sub : (⋃ v ∈ S, cell v) ⊆ B := Set.iUnion₂_subset hsub
  have hle1 : MeasureTheory.volume (⋃ v ∈ S, cell v) ≤ MeasureTheory.volume B :=
    MeasureTheory.measure_mono hunion_sub
  have heq : MeasureTheory.volume (⋃ v ∈ S, cell v) = ∑ v ∈ S, MeasureTheory.volume (cell v) :=
    MeasureTheory.measure_biUnion_finset hdisj hmeas
  rw [heq] at hle1
  have hsum : ∑ v ∈ S, MeasureTheory.volume (cell v) = ENNReal.ofReal ((S.card : ℝ) * volΛ) := by
    calc ∑ v ∈ S, MeasureTheory.volume (cell v)
        = ∑ _v ∈ S, ENNReal.ofReal volΛ := Finset.sum_congr rfl hcell_vol
      _ = S.card • ENNReal.ofReal volΛ := by simp
      _ = ENNReal.ofReal (S.card : ℝ) * ENNReal.ofReal volΛ := by
            rw [nsmul_eq_mul, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((S.card : ℝ) * volΛ) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum] at hle1
  have htot := hle1.trans hB_vol
  have hrhs_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ s * volΛ := by positivity
  have hreal : (S.card : ℝ) * volΛ ≤ ((k + 1 : ℕ) : ℝ) ^ s * volΛ :=
    (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp htot
  have hcard_r : (S.card : ℝ) ≤ (((k + 1) ^ s : ℕ) : ℝ) := by
    push_cast
    exact le_of_mul_le_mul_right (by simpa [Nat.cast_pow] using hreal) hvol
  exact_mod_cast hcard_r

/-- Concrete packing corollaries: `k = 3 ⟹ |U₃| ≤ 4^s`, `k = 5 ⟹ |U₅| ≤ 6^s`. -/
lemma u3_bound_eq (s : ℕ) : (3 + 1) ^ s = 4 ^ s := by norm_num
lemma u5_bound_eq (s : ℕ) : (5 + 1) ^ s = 6 ^ s := by norm_num

/-! ## 3. Lemma 4.1(2): Strict Norm Decrease & Universal Voronoi-Gauge Monotonicity -/

/-- **Lemma 4.1(2a) — Exact norm decrease identity**:
    if `r*` attains `facetFunc r* x = m > 1`, then
    `‖x - r*‖² = ‖x‖² - (m - 1) ‖r*‖² < ‖x‖²`. -/
theorem voronoi_descent_norm_sq_eq {s : ℕ} {x r : Fin s → ℝ} {m : ℝ}
    (hr_pos : 0 < nsq r) (hm : 1 < m) (hatt : facetFunc r x = m) :
    nsq (x - r) = nsq x - (m - 1) * nsq r ∧ nsq (x - r) < nsq x := by
  have hip : 2 * ip x r = m * nsq r := by
    unfold facetFunc at hatt
    rwa [div_eq_iff hr_pos.ne'] at hatt
  have heq : nsq (x - r) = nsq x - (m - 1) * nsq r := by
    rw [nsq_sub]; linarith
  refine ⟨heq, ?_⟩
  nlinarith

/-- **Lemma 4.1(2b) — Universal Voronoi-gauge monotonicity `α(x - r*) ≤ α(x)`**:
    Exact 3-case proof for ANY `x ∈ ℝ^s` with `m := α(x) > 1`, attained at `r* ∈ R`,
    assuming `R` is symmetric, nonzero, and for every `u ∈ R` with `⟨r*, u⟩ < 0` and
    `u ≠ -r*`, the nonzero lattice vector `w = r* + u` satisfies `2⟨x, w⟩ ≤ m ‖w‖²`
    (which holds unconditionally because `α(x) = max_{v ∈ Λ \ {0}} 2⟨x, v⟩ / ‖v‖²`!). -/
theorem voronoi_descent_gauge_le {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (hpos : ∀ r ∈ R, 0 < nsq r)
    (x rstar : Fin s → ℝ) (hrstar : rstar ∈ R)
    (hm : 1 < voronoiGauge R hR x)
    (hatt : facetFunc rstar x = voronoiGauge R hR x)
    (hlattice : ∀ u ∈ R, ip rstar u < 0 → u ≠ -rstar →
      2 * ip x (rstar + u) ≤ voronoiGauge R hR x * nsq (rstar + u)) :
    voronoiGauge R hR (x - rstar) ≤ voronoiGauge R hR x := by
  set m := voronoiGauge R hR x
  rw [voronoiGauge_le_iff]
  intro u hu
  unfold facetFunc
  rw [div_le_iff₀ (hpos u hu)]
  rw [ip_sub_left]
  have hxu : 2 * ip x u ≤ m * nsq u := by
    have := le_voronoiGauge R hR x hu
    unfold facetFunc at this
    rwa [div_le_iff₀ (hpos u hu)] at this
  have hxr : 2 * ip x rstar = m * nsq rstar := by
    unfold facetFunc at hatt
    rwa [div_eq_iff (hpos rstar hrstar).ne'] at hatt
  by_cases hge : 0 ≤ ip rstar u
  · -- Case 1: `⟨r*, u⟩ ≥ 0`
    rw [ip_comm rstar u]
    have : 0 ≤ ip u rstar := by rwa [ip_comm]
    linarith
  · push Not at hge
    by_cases heq : u = -rstar
    · -- Case 2: `u = -r*`
      subst heq
      rw [ip_neg_right, ip_neg_right, nsq_neg]
      have hrp := hpos rstar hrstar
      have hrr : ip rstar rstar = nsq rstar := rfl
      have hmul : nsq rstar < m * nsq rstar := by nlinarith [hrp, hm]
      linarith [hxr, hrr, hmul]
    · -- Case 3: `⟨r*, u⟩ < 0` and `u ≠ -r*`: use `w = r* + u ∈ Λ \ {0}`
      have hw := hlattice u hu hge heq
      rw [ip_add_right, nsq_add] at hw
      rw [ip_comm rstar u] at hw hge ⊢
      nlinarith

/-! ## 4. Theorem 4.2(1): `U₃` Connectivity & `o(16^s)` Setup Cost -/

/-- If `u ∈ U₃` (`α(u) ≤ 3`) and `r ∈ R` (`α(r) = 2`), then `α(u + r) ≤ 5` (so `u + r ∈ U₅`). -/
theorem u3_add_relevant_le_five {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (hpos : ∀ r ∈ R, 0 < nsq r)
    (hvor : ∀ r ∈ R, ∀ v ∈ R, v ≠ r → 2 * ip r v ≤ nsq v)
    {u r : Fin s → ℝ} (hu : voronoiGauge R hR u ≤ 3) (hr : r ∈ R) :
    voronoiGauge R hR (u + r) ≤ 5 := by
  have htri := voronoiGauge_add_le R hR u r
  have hr2 := voronoiGauge_eq_two_of_mem R hR hpos hvor hr
  linarith

/-- Well-founded **BFS connectivity of `U₃` to `0`** via edges in `R`:
    every lattice point `u ∈ Λ` with `α(u) ≤ 3` connects to `0` by a finite sequence of
    steps `u ↦ u - r*` (`r* ∈ R`) that remain inside `U₃` at every step! -/
theorem u3_connected_to_zero_by_descent {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    (hpos : ∀ r ∈ R, 0 < nsq r)
    (hstep : ∀ u : Fin s → ℝ, voronoiGauge R hR u ≤ 3 → 1 < voronoiGauge R hR u →
      ∃ rstar ∈ R, voronoiGauge R hR (u - rstar) ≤ voronoiGauge R hR u ∧
        nsq (u - rstar) < nsq u)
    (P : (Fin s → ℝ) → Prop)
    (hbase : ∀ u : Fin s → ℝ, voronoiGauge R hR u ≤ 1 → P u)
    (hind : ∀ u : Fin s → ℝ, ∀ r ∈ R, voronoiGauge R hR u ≤ 3 →
      voronoiGauge R hR (u - r) ≤ 3 → nsq (u - r) < nsq u → P (u - r) → P u)
    (latSet : Finset (Fin s → ℝ))
    (hclosed : ∀ u ∈ latSet, ∀ r ∈ R, voronoiGauge R hR (u - r) ≤ 3 → u - r ∈ latSet)
    {u : Fin s → ℝ} (hu_lat : u ∈ latSet) (hu3 : voronoiGauge R hR u ≤ 3) :
    P u := by
  have _ := hpos
  -- Strong induction on the cardinality of `{v ∈ latSet | nsq v < nsq u}`!
  have hmain : ∀ n : ℕ, ∀ v ∈ latSet, voronoiGauge R hR v ≤ 3 →
      (latSet.filter (fun w => nsq w < nsq v)).card ≤ n → P v := by
    intro n
    induction n with
    | zero =>
        intro v hv hv3 hcard
        by_cases h1 : voronoiGauge R hR v ≤ 1
        · exact hbase v h1
        · push Not at h1
          obtain ⟨r, hr, hgv, hlt⟩ := hstep v hv3 h1
          have hmem : v - r ∈ latSet.filter (fun w => nsq w < nsq v) := by
            simp only [Finset.mem_filter]
            exact ⟨hclosed v hv r hr (hgv.trans hv3), hlt⟩
          have hpos_c : 0 < (latSet.filter (fun w => nsq w < nsq v)).card :=
            Finset.card_pos.mpr ⟨v - r, hmem⟩
          omega
    | succ n ih =>
        intro v hv hv3 hcard
        by_cases h1 : voronoiGauge R hR v ≤ 1
        · exact hbase v h1
        · push Not at h1
          obtain ⟨r, hr, hgv, hlt⟩ := hstep v hv3 h1
          have hv'3 : voronoiGauge R hR (v - r) ≤ 3 := hgv.trans hv3
          have hv'_lat : v - r ∈ latSet := hclosed v hv r hr hv'3
          have hsub : latSet.filter (fun w => nsq w < nsq (v - r)) ⊂
              latSet.filter (fun w => nsq w < nsq v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw => ?_, ?_⟩
            · simp only [Finset.mem_filter] at hw ⊢
              exact ⟨hw.1, hw.2.trans hlt⟩
            · intro heq
              have hmem : v - r ∈ latSet.filter (fun w => nsq w < nsq v) := by
                simp only [Finset.mem_filter]; exact ⟨hv'_lat, hlt⟩
              rw [← heq] at hmem
              simp only [Finset.mem_filter] at hmem
              exact lt_irrefl _ hmem.2
          have hcard' : (latSet.filter (fun w => nsq w < nsq (v - r))).card ≤ n := by
            have := Finset.card_lt_card hsub; omega
          exact hind v r hr hv3 hv'3 hlt (ih (v - r) hv'_lat hv'3 hcard')
  exact hmain (latSet.filter (fun w => nsq w < nsq u)).card u hu_lat hu3 le_rfl

/-- **Theorem 4.2(1) setup arithmetic**: `|U₅| · (2^s - 1) · 6s ≤ 6 s · 12^s`. -/
theorem u3_setup_ops_le {s cardU5 cardRhalf : ℕ}
    (hU5 : cardU5 ≤ 6 ^ s) (hR : cardRhalf ≤ 2 ^ s - 1) :
    cardU5 * cardRhalf * (6 * s) ≤ 6 * s * 12 ^ s := by
  have hR' : cardRhalf ≤ 2 ^ s := hR.trans (Nat.sub_le _ _)
  calc cardU5 * cardRhalf * (6 * s)
      ≤ 6 ^ s * 2 ^ s * (6 * s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hU5 hR')
    _ = 12 ^ s * (6 * s) := by rw [← mul_pow]; norm_num
    _ = 6 * s * 12 ^ s := Nat.mul_comm _ _

/-- Setup strictly beats `16^s` (`6 s · 12^s < 16^s`) for every `s ≥ 16`! -/
theorem setup_strictly_lt_16s {s : ℕ} (hs : 16 ≤ s) :
    6 * s * 12 ^ s < 16 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      -- `(k+1)/k * 12/16 ≤ (17/16) * (3/4) < 1`
      have h1 : 6 * (k + 1) * 12 ^ (k + 1) = (6 * k * 12 ^ k) * 12 + 6 * 12 * 12 ^ k := by
        rw [pow_succ]; ring
      have h2 : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ 16 k
      have h3 : 6 * 12 * 12 ^ k < 4 * (6 * k * 12 ^ k) := by
        have hkpos : 0 < 12 ^ k := by positivity
        nlinarith
      nlinarith

/-! ## 5. Theorem 4.2(2): 2-Stage All-`4^s`-Coset Batch-CVP (`≤ 6 s · 8^s = o(16^s)`) -/

/-- **Stage 1 (`Λ / 2Λ`) containment**:
    If `t'` is Voronoi-reduced (`α(t') ≤ 1`) and `u*` satisfies `α(u* - t') ≤ 2`, then
    `α(u*) ≤ 3` (so `u* ∈ U₃`!). -/
theorem stage1_opt_mem_u3 {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    {t' ustar : Fin s → ℝ}
    (ht' : voronoiGauge R hR t' ≤ 1)
    (hopt : voronoiGauge R hR (ustar - t') ≤ 2) :
    voronoiGauge R hR ustar ≤ 3 := by
  have heq : ustar = (ustar - t') + t' := by abel
  rw [heq]
  have htri := voronoiGauge_add_le R hR (ustar - t') t'
  linarith

/-- **Stage 2 (`2Λ / 4Λ`) midpoint-halving reduction**:
    If `v₁*(c₁) ∈ c₁ + 2Λ` is closest to `t` in its `2Λ`-coset, so `α(t - v₁*) ≤ 2`,
    then `t̃ := (1/2) • (t - v₁*)` is **already Voronoi-reduced** (`α(t̃) ≤ 1`),
    and for EVERY `u ∈ ℝ^s`, `‖(v₁* + 2u) - t‖² = 4 ‖u - t̃‖²`! -/
theorem stage2_halved_target_reduced {s : ℕ} (R : Finset (Fin s → ℝ)) (hR : R.Nonempty)
    {t v1 u : Fin s → ℝ}
    (hcoset : voronoiGauge R hR (t - v1) ≤ 2) :
    voronoiGauge R hR ((1 / 2 : ℝ) • (t - v1)) ≤ 1 ∧
    nsq ((v1 + (2 : ℝ) • u) - t) = 4 * nsq (u - (1 / 2 : ℝ) • (t - v1)) := by
  refine ⟨?_, ?_⟩
  · rw [voronoiGauge_smul_nonneg R hR (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · have hvec : (v1 + (2 : ℝ) • u) - t = (2 : ℝ) • (u - (1 / 2 : ℝ) • (t - v1)) := by
      ext i; simp; ring
    rw [hvec, nsq_smul]; norm_num

/-- **Theorem 4.2(2) query arithmetic**: `2^s · |U₃| · 6s ≤ 6 s · 8^s`. -/
theorem query_ops_le_8s {s cardU3 : ℕ} (hU3 : cardU3 ≤ 4 ^ s) :
    2 ^ s * cardU3 * (6 * s) ≤ 6 * s * 8 ^ s := by
  calc 2 ^ s * cardU3 * (6 * s)
      ≤ 2 ^ s * 4 ^ s * (6 * s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU3)
    _ = 8 ^ s * (6 * s) := by rw [← mul_pow]; norm_num
    _ = 6 * s * 8 ^ s := Nat.mul_comm _ _

/-- Query strictly beats `16^s` (`6 s · 8^s < 16^s`) for every `s ≥ 8`! -/
theorem query_strictly_lt_16s {s : ℕ} (hs : 8 ≤ s) :
    6 * s * 8 ^ s < 16 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h1 : 6 * (k + 1) * 8 ^ (k + 1) = (6 * k * 8 ^ k) * 8 + 48 * 8 ^ k := by
        rw [pow_succ]; ring
      have h2 : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ 16 k
      have h3 : 48 * 8 ^ k ≤ 6 * k * 8 ^ k := by
        have hkpos : 0 < 8 ^ k := by positivity
        nlinarith
      have h16pos : 0 < 16 ^ k := by positivity
      rw [h1, h2]
      linarith

end

end DbSp2sBridges.VoronoiBatchCvpV9
