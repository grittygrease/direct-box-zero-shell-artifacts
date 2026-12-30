import VoronoiGauge.Gauge

/-!
# Exact Coset-Keyed Tie-Retaining Dijkstra on `U_k` (Theorem 3(1))

Formalizes the exact coset-keyed tie-retaining Dijkstra algorithm on `Λ / kΛ`
for any full-rank lattice `Λ = lattice b` (`s ≥ 1`) and any integer `k ≥ 2`,
instantiating Corollary 2 (`uk_parent_connected`) directly:

1. `cosetMinSqNorm b k c` (`μ(c) := min_{x ∈ c} ‖x‖²`) and `cosetLeaders b k c` (`U_k ∩ c`).
2. `DijkstraState` tracking `settled`, `bestNorm`, and `leaders` per coset `c ∈ (ZMod k)^s`.
3. `initState` and `popStep` (exact tie-retaining relaxation across `leaders[c] × Rel(Λ)`).
4. `DijkstraInv` including exactness of settled cosets, relaxed-edge completeness,
   monotonicity `μ(d) ≤ bestNorm[c']` across settled vs. unsettled cosets, and
   the transient working-space inclusion `leaders[c'] ⊆ U_{k+2}`.
5. `initState_inv`, `popStep_exact` (popped coset settles with exact `μ(c)` and `U_k ∩ c`),
   `popStep_inv` (invariant preservation), `no_deadlock`, and `coset_dijkstra_exact`
   (every valid run from `initState` terminates in exactly `k^s` steps with every coset
   settled, exact `bestNorm[c] = μ(c)`, exact `leaders[c] = U_k ∩ c`, monotone pop order,
   and peak working-set cardinality `∑ c, |leaders[c]| ≤ (k + 3)^s` at every state).
-/

noncomputable section

namespace VoronoiGauge

open scoped InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}

/-- Minimum squared norm `μ(c) := min_{x ∈ c} ‖x‖²` in a coset `c ∈ (ZMod k)^s`. -/
def cosetMinSqNorm (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k]
    (c : Fin s → ZMod k) : ℝ :=
  ‖Classical.choose (exists_coset_min b k c)‖ ^ 2

lemma cosetMinSqNorm_le (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k]
    {c : Fin s → ZMod k} {y : E} (hy : y ∈ lattice b) (hcy : cosetMap b k y = c) :
    cosetMinSqNorm b k c ≤ ‖y‖ ^ 2 :=
  (Classical.choose_spec (exists_coset_min b k c)).2.2 y hy hcy

lemma exists_attaining_cosetMin (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k]
    (c : Fin s → ZMod k) :
    ∃ u ∈ Uk b (k : ℝ), cosetMap b k u = c ∧ ‖u‖ ^ 2 = cosetMinSqNorm b k c := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  let u := Classical.choose (exists_coset_min b k c)
  obtain ⟨hu_lat, hu_c, hu_min⟩ := Classical.choose_spec (exists_coset_min b k c)
  have hu_uk : u ∈ Uk b (k : ℝ) := by
    rw [mem_uk_iff_coset_min b hk1]
    exact ⟨hu_lat, fun y hy hcy => hu_min y hy (hcy.trans hu_c)⟩
  exact ⟨u, hu_uk, hu_c, rfl⟩

lemma cosetMinSqNorm_eq_of_mem_uk (b : Module.Basis (Fin s) ℝ E) {k : ℕ} (hk : 1 ≤ k)
    [NeZero k] {u : E} (hu : u ∈ Uk b (k : ℝ)) :
    ‖u‖ ^ 2 = cosetMinSqNorm b k (cosetMap b k u) := by
  have hu_min := (mem_uk_iff_coset_min b hk).mp hu
  obtain ⟨w, hw_uk, hw_c, hw_eq⟩ := exists_attaining_cosetMin b k (cosetMap b k u)
  rw [← hw_eq]
  exact le_antisymm (hu_min.2 w hw_uk.2 hw_c) (cosetMinSqNorm_le b k hu.2 rfl |> fun h => by
    rw [← hw_eq] at h; exact h)

lemma cosetMinSqNorm_zero (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k] :
    cosetMinSqNorm b k 0 = 0 := by
  have h1 : cosetMinSqNorm b k 0 ≤ ‖(0 : E)‖ ^ 2 :=
    cosetMinSqNorm_le b k (lattice b).zero_mem (cosetMap_zero b k)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  obtain ⟨u, _, _, hu_eq⟩ := exists_attaining_cosetMin b k 0
  have h2 : 0 ≤ cosetMinSqNorm b k 0 := by rw [← hu_eq]; positivity
  linarith

/-- Exact set of tied shortest representatives `U_k ∩ c`. -/
def cosetLeaders (b : Module.Basis (Fin s) ℝ E) (k : ℕ) (c : Fin s → ZMod k) : Finset E :=
  (uk_finite b k).toFinset.filter fun u => cosetMap b k u = c

lemma mem_cosetLeaders_iff (b : Module.Basis (Fin s) ℝ E) {k : ℕ} (hk : 1 ≤ k) [NeZero k]
    {c : Fin s → ZMod k} {u : E} :
    u ∈ cosetLeaders b k c ↔
      u ∈ lattice b ∧ cosetMap b k u = c ∧ ‖u‖ ^ 2 = cosetMinSqNorm b k c := by
  unfold cosetLeaders
  rw [Finset.mem_filter, (uk_finite b k).mem_toFinset]
  constructor
  · rintro ⟨hu_uk, huc⟩
    exact ⟨hu_uk.2, huc, by rw [← huc]; exact cosetMinSqNorm_eq_of_mem_uk b hk hu_uk⟩
  · rintro ⟨hu_lat, huc, hnorm⟩
    refine ⟨?_, huc⟩
    rw [mem_uk_iff_coset_min b hk]
    exact ⟨hu_lat, fun y hy hcy => by
      rw [hnorm]
      exact cosetMinSqNorm_le b k hy (hcy.trans huc)⟩

lemma cosetLeaders_zero (b : Module.Basis (Fin s) ℝ E) {k : ℕ} (hk : 1 ≤ k) [NeZero k] :
    cosetLeaders b k 0 = {0} := by
  ext u
  rw [mem_cosetLeaders_iff b hk, cosetMinSqNorm_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hnorm⟩
    have : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp this
  · rintro rfl
    exact ⟨(lattice b).zero_mem, cosetMap_zero b k, by simp⟩

/-- State of coset-keyed tie-retaining Dijkstra on `Λ / kΛ`. -/
structure DijkstraState (E : Type*) (s k : ℕ) where
  settled : Finset (Fin s → ZMod k)
  bestNorm : (Fin s → ZMod k) → WithTop ℝ
  leaders : (Fin s → ZMod k) → Finset E

/-- Initial state: coset `0` discovered with `bestNorm 0 = 0`, `leaders 0 = {0}`. -/
def initState (E : Type*) [Zero E] (s k : ℕ) : DijkstraState E s k where
  settled := ∅
  bestNorm := fun c => if c = 0 then (0 : WithTop ℝ) else ⊤
  leaders := fun c => if c = 0 then {0} else ∅

/-- Candidates generated when settling coset `c` targeting coset `c'`. -/
def stepCandidates (b : Module.Basis (Fin s) ℝ E) (k : ℕ)
    (st : DijkstraState E s k) (c c' : Fin s → ZMod k) : Finset E :=
  (((st.leaders c).biUnion fun u => (rel_finite b).toFinset.image fun v => u + v)).filter
    fun y => cosetMap b k y = c'

/-- Squared norm embedded in `WithTop ℝ`. -/
def sqNormTop (y : E) : WithTop ℝ := ((‖y‖ ^ 2 : ℝ) : WithTop ℝ)

/-- Minimum squared norm among candidates in `cand` (`⊤` if empty). -/
def minSqNormOpt (cand : Finset E) : WithTop ℝ :=
  if h : cand.Nonempty then WithTop.some (cand.inf' h fun y => ‖y‖ ^ 2) else ⊤

lemma minSqNormOpt_le (cand : Finset E) {y : E} (hy : y ∈ cand) :
    minSqNormOpt cand ≤ sqNormTop y := by
  unfold minSqNormOpt sqNormTop
  rw [dif_pos ⟨y, hy⟩]
  exact WithTop.coe_le_coe.mpr (Finset.inf'_le (fun z => ‖z‖ ^ 2) hy)

lemma exists_mem_of_minSqNormOpt_ne_top {cand : Finset E} (h : minSqNormOpt cand ≠ ⊤) :
    ∃ y ∈ cand, sqNormTop y = minSqNormOpt cand := by
  unfold minSqNormOpt at h ⊢
  unfold sqNormTop
  by_cases hne : cand.Nonempty
  · rw [dif_pos hne]
    obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hne (fun z => ‖z‖ ^ 2)
    exact ⟨y, hy, congrArg WithTop.some heq.symm⟩
  · rw [dif_neg hne] at h
    exact absurd rfl h

/-- One pop-and-relax step of coset-keyed tie-retaining Dijkstra settling coset `c`. -/
def popStep (b : Module.Basis (Fin s) ℝ E) (k : ℕ)
    (st : DijkstraState E s k) (c : Fin s → ZMod k) : DijkstraState E s k where
  settled := insert c st.settled
  bestNorm := fun c' =>
    if c' ∈ insert c st.settled then st.bestNorm c'
    else min (st.bestNorm c') (minSqNormOpt (stepCandidates b k st c c'))
  leaders := fun c' =>
    if c' ∈ insert c st.settled then st.leaders c'
    else
      let cand := stepCandidates b k st c c'
      let m := minSqNormOpt cand
      let tied := cand.filter fun y => sqNormTop y = m
      if m < st.bestNorm c' then tied
      else if m = st.bestNorm c' then st.leaders c' ∪ tied
      else st.leaders c'

/-- Valid minimum-key pop predicate on unsettled cosets. -/
def IsMinKeyPop (st : DijkstraState E s k) (c : Fin s → ZMod k) : Prop :=
  c ∉ st.settled ∧ st.bestNorm c ≠ ⊤ ∧ ∀ c' ∉ st.settled, st.bestNorm c ≤ st.bestNorm c'

/-- Core invariant of coset-keyed tie-retaining Dijkstra on `Λ / kΛ`. -/
structure DijkstraInv (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k]
    (st : DijkstraState E s k) : Prop where
  zero_ready : 0 ∈ st.settled ∨ (st.bestNorm 0 = 0 ∧ st.leaders 0 = {0})
  top_empty : ∀ c, st.bestNorm c = ⊤ → st.leaders c = ∅
  mu_le_best : ∀ c, (cosetMinSqNorm b k c : WithTop ℝ) ≤ st.bestNorm c
  leaders_sound : ∀ c y, y ∈ st.leaders c →
    y ∈ lattice b ∧ cosetMap b k y = c ∧ sqNormTop y = st.bestNorm c
  settled_exact : ∀ c ∈ st.settled,
    st.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) ∧ st.leaders c = cosetLeaders b k c
  edge_relaxed : ∀ c ∈ st.settled, ∀ u ∈ st.leaders c, ∀ v ∈ Rel b,
    cosetMap b k (u + v) ∉ st.settled →
      st.bestNorm (cosetMap b k (u + v)) ≤ sqNormTop (u + v) ∧
      (sqNormTop (u + v) = st.bestNorm (cosetMap b k (u + v)) →
        u + v ∈ st.leaders (cosetMap b k (u + v)))
  settled_mu_le_unsettled : ∀ d ∈ st.settled, ∀ c' ∉ st.settled,
    (cosetMinSqNorm b k d : WithTop ℝ) ≤ st.bestNorm c'
  leaders_in_uk2 : ∀ c y, y ∈ st.leaders c → y ∈ Uk b ((k : ℝ) + 2)

/-- The initial state satisfies `DijkstraInv`. -/
theorem initState_inv (b : Module.Basis (Fin s) ℝ E) [NeZero k] :
    DijkstraInv b k (initState E s k) where
  zero_ready := Or.inr ⟨by simp [initState], by simp [initState]⟩
  top_empty := fun c hc => by
    simp only [initState] at hc ⊢
    by_cases h0 : c = 0
    · subst h0; simp at hc
    · simp [h0]
  mu_le_best := fun c => by
    simp only [initState]
    by_cases h0 : c = 0
    · subst h0; rw [if_pos rfl, cosetMinSqNorm_zero]; rfl
    · rw [if_neg h0]; exact le_top
  leaders_sound := fun c y hy => by
    simp only [initState] at hy ⊢
    by_cases h0 : c = 0
    · subst h0; simp at hy; subst hy
      exact ⟨(lattice b).zero_mem, cosetMap_zero b k, by simp [sqNormTop]⟩
    · simp [h0] at hy
  settled_exact := fun _ h => by simp [initState] at h
  edge_relaxed := fun _ h => by simp [initState] at h
  settled_mu_le_unsettled := fun _ h => by simp [initState] at h
  leaders_in_uk2 := fun c y hy => by
    simp only [initState] at hy
    by_cases h0 : c = 0
    · subst h0; simp at hy; subst hy
      exact zero_mem_uk b (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · simp [h0] at hy

/-- Helper claim from the proof of Theorem 3(1):
every coset `d` with `μ(d) < st.bestNorm c` is already settled. -/
lemma settled_of_mu_lt_pop (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {st : DijkstraState E s k} (hinv : DijkstraInv b k st)
    {c : Fin s → ZMod k} (hpop : IsMinKeyPop st c)
    {d : Fin s → ZMod k} (hlt : (cosetMinSqNorm b k d : WithTop ℝ) < st.bestNorm c) :
    d ∈ st.settled := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk
  by_contra hd_un
  let unsettled := Finset.univ.filter fun x : Fin s → ZMod k => x ∉ st.settled
  have hne : unsettled.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_un⟩⟩
  obtain ⟨dstar, hds_mem, hds_min⟩ := unsettled.exists_min_image (cosetMinSqNorm b k) hne
  have hds_un : dstar ∉ st.settled := (Finset.mem_filter.mp hds_mem).2
  have hds_le_d : cosetMinSqNorm b k dstar ≤ cosetMinSqNorm b k d :=
    hds_min d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_un⟩)
  have hds_lt_c : (cosetMinSqNorm b k dstar : WithTop ℝ) < st.bestNorm c :=
    lt_of_le_of_lt (by exact_mod_cast hds_le_d) hlt
  by_cases hds0 : dstar = 0
  · subst hds0
    have h0_eq : st.bestNorm 0 = 0 := (hinv.zero_ready.resolve_left hds_un).1
    have hle := hpop.2.2 0 hds_un
    rw [h0_eq] at hle
    rw [cosetMinSqNorm_zero] at hds_lt_c
    exact not_lt_of_ge hle hds_lt_c
  · obtain ⟨w, hw_uk, hw_c, hw_norm⟩ := exists_attaining_cosetMin b k dstar
    have hw0 : w ≠ 0 := by
      intro h; subst h; rw [cosetMap_zero] at hw_c; exact hds0 hw_c.symm
    obtain ⟨v, hv_rel, _, hsq_lt, hw'_uk⟩ := uk_parent_connected b hs hk_real hw_uk hw0
    set w' : E := w - v
    set d' : Fin s → ZMod k := cosetMap b k w'
    have hw'_norm : ‖w'‖ ^ 2 = cosetMinSqNorm b k d' := cosetMinSqNorm_eq_of_mem_uk b hk1 hw'_uk
    have hd'_lt : cosetMinSqNorm b k d' < cosetMinSqNorm b k dstar := by
      rw [← hw'_norm, ← hw_norm]; exact hsq_lt
    have hd'_set : d' ∈ st.settled := by
      by_contra hd'_un
      have := hds_min d' (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hd'_un⟩)
      linarith
    have hw'_lead : w' ∈ st.leaders d' := by
      rw [(hinv.settled_exact d' hd'_set).2]
      exact (mem_cosetLeaders_iff b hk1).mpr ⟨hw'_uk.2, rfl, hw'_norm⟩
    have hadd : w' + v = w := sub_add_cancel w v
    have hrel_step := hinv.edge_relaxed d' hd'_set w' hw'_lead v hv_rel
      (by rw [hadd, hw_c]; exact hds_un)
    rw [hadd, hw_c] at hrel_step
    have hle_mu : st.bestNorm dstar ≤ (cosetMinSqNorm b k dstar : WithTop ℝ) := by
      simpa [sqNormTop, hw_norm] using hrel_step.1
    have hcontra := hpop.2.2 dstar hds_un
    exact not_lt_of_ge (hcontra.trans hle_mu) hds_lt_c

/-- At any valid minimum-key pop `c`, `st.bestNorm c = μ(c)` and `st.leaders c = U_k ∩ c`. -/
theorem popStep_exact (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {st : DijkstraState E s k} (hinv : DijkstraInv b k st)
    {c : Fin s → ZMod k} (hpop : IsMinKeyPop st c) :
    st.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) ∧ st.leaders c = cosetLeaders b k c := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk
  by_cases hc0 : c = 0
  · subst hc0
    obtain ⟨hb0, hl0⟩ := hinv.zero_ready.resolve_left hpop.1
    exact ⟨hb0.trans (by rw [cosetMinSqNorm_zero]; rfl), hl0.trans (cosetLeaders_zero b hk1).symm⟩
  · have hstep : ∀ u ∈ cosetLeaders b k c,
        st.bestNorm c ≤ (cosetMinSqNorm b k c : WithTop ℝ) ∧ u ∈ st.leaders c := by
      intro u hu
      obtain ⟨hu_lat, huc, hu_norm⟩ := (mem_cosetLeaders_iff b hk1).mp hu
      have hu_uk : u ∈ Uk b (k : ℝ) := (uk_finite b k).mem_toFinset.mp (Finset.mem_filter.mp hu).1
      have hu0 : u ≠ 0 := by
        intro h; subst h; rw [cosetMap_zero] at huc; exact hc0 huc.symm
      obtain ⟨v, hv_rel, _, hsq_lt, hu'_uk⟩ := uk_parent_connected b hs hk_real hu_uk hu0
      set u' : E := u - v
      set d : Fin s → ZMod k := cosetMap b k u'
      have hu'_norm : ‖u'‖ ^ 2 = cosetMinSqNorm b k d := cosetMinSqNorm_eq_of_mem_uk b hk1 hu'_uk
      have hd_lt : (cosetMinSqNorm b k d : WithTop ℝ) < st.bestNorm c := by
        have h1 : cosetMinSqNorm b k d < cosetMinSqNorm b k c := by
          rw [← hu'_norm, ← hu_norm]; exact hsq_lt
        exact lt_of_lt_of_le (by exact_mod_cast h1) (hinv.mu_le_best c)
      have hd_set : d ∈ st.settled := settled_of_mu_lt_pop b hs hk hinv hpop hd_lt
      have hu'_lead : u' ∈ st.leaders d := by
        rw [(hinv.settled_exact d hd_set).2]
        exact (mem_cosetLeaders_iff b hk1).mpr ⟨hu'_uk.2, rfl, hu'_norm⟩
      have hadd : u' + v = u := sub_add_cancel u v
      have hr := hinv.edge_relaxed d hd_set u' hu'_lead v hv_rel (by rw [hadd, huc]; exact hpop.1)
      rw [hadd, huc] at hr
      have hr1 : st.bestNorm c ≤ (cosetMinSqNorm b k c : WithTop ℝ) := by
        simpa [sqNormTop, hu_norm] using hr.1
      have hbest_eq : st.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) :=
        le_antisymm hr1 (hinv.mu_le_best c)
      exact ⟨hr1, hr.2 (by simpa [sqNormTop, hu_norm] using hbest_eq.symm)⟩
    obtain ⟨u₀, hu₀_uk, hu₀_c, _⟩ := exists_attaining_cosetMin b k c
    have hu₀_mem : u₀ ∈ cosetLeaders b k c :=
      Finset.mem_filter.mpr ⟨(uk_finite b k).mem_toFinset.mpr hu₀_uk, hu₀_c⟩
    have hbest_eq : st.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) :=
      le_antisymm (hstep u₀ hu₀_mem).1 (hinv.mu_le_best c)
    refine ⟨hbest_eq, ?_⟩
    ext u
    constructor
    · intro hu
      obtain ⟨hu_lat, huc, hnorm⟩ := hinv.leaders_sound c u hu
      rw [hbest_eq] at hnorm
      exact (mem_cosetLeaders_iff b hk1).mpr ⟨hu_lat, huc, WithTop.coe_inj.mp hnorm⟩
    · intro hu; exact (hstep u hu).2

/-- Every valid `popStep` preserves `DijkstraInv`. -/
theorem popStep_inv (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {st : DijkstraState E s k} (hinv : DijkstraInv b k st)
    {c : Fin s → ZMod k} (hpop : IsMinKeyPop st c) :
    DijkstraInv b k (popStep b k st c) := by
  have hk1 : 1 ≤ k := by omega
  have hpop_eq := popStep_exact b hs hk hinv hpop
  have hcand_sound : ∀ c' y, y ∈ stepCandidates b k st c c' →
      ∃ u ∈ st.leaders c, ∃ v ∈ Rel b, y = u + v ∧ cosetMap b k y = c' := by
    intro c' y hy
    simp only [stepCandidates, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨⟨u, hu, v, hv, rfl⟩, hcy⟩ := hy
    exact ⟨u, hu, v, (rel_finite b).mem_toFinset.mp hv, rfl, hcy⟩
  have hcand_lat : ∀ c' y, y ∈ stepCandidates b k st c c' → y ∈ lattice b := by
    intro c' y hy
    obtain ⟨u, hu, v, hv, rfl, _⟩ := hcand_sound c' y hy
    exact (lattice b).add_mem (hinv.leaders_sound c u hu).1 hv.1
  have hbest_le_old : ∀ c', (popStep b k st c).bestNorm c' ≤ st.bestNorm c' := by
    intro c'
    dsimp [popStep]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hpop_best_le_c : ∀ c', c' ∉ insert c st.settled →
      st.bestNorm c ≤ (popStep b k st c).bestNorm c' := by
    intro c' hc'
    have hc'_un : c' ∉ st.settled := fun h => hc' (Finset.mem_insert_of_mem h)
    dsimp [popStep]
    rw [if_neg hc']
    refine le_min (hpop.2.2 c' hc'_un) ?_
    by_cases hm : minSqNormOpt (stepCandidates b k st c c') = ⊤
    · rw [hm]; exact le_top
    · obtain ⟨y, hy, hy_eq⟩ := exists_mem_of_minSqNormOpt_ne_top hm
      rw [← hy_eq]
      obtain ⟨u, hu, v, hv, rfl, _⟩ := hcand_sound c' y hy
      have huv_ge : cosetMinSqNorm b k c ≤ ‖u + v‖ ^ 2 := by
        by_contra hlt
        push Not at hlt
        have hmu_lt : (cosetMinSqNorm b k c' : WithTop ℝ) < st.bestNorm c := by
          rw [hpop_eq.1]
          have h1 : cosetMinSqNorm b k c' ≤ ‖u + v‖ ^ 2 :=
            cosetMinSqNorm_le b k ((lattice b).add_mem (hinv.leaders_sound c u hu).1 hv.1)
              (hcand_sound c' (u + v) hy).choose_spec.2.choose_spec.2.2
          exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt h1 hlt)
        exact hc'_un (settled_of_mu_lt_pop b hs hk hinv hpop hmu_lt)
      change st.bestNorm c ≤ sqNormTop (u + v)
      rw [hpop_eq.1]
      exact WithTop.coe_le_coe.mpr huv_ge
  refine
    { zero_ready := ?_
      top_empty := ?_
      mu_le_best := ?_
      leaders_sound := ?_
      settled_exact := ?_
      edge_relaxed := ?_
      settled_mu_le_unsettled := ?_
      leaders_in_uk2 := ?_ }
  · by_cases h0_in : (0 : Fin s → ZMod k) ∈ st.settled
    · exact Or.inl (Finset.mem_insert_of_mem h0_in)
    · obtain ⟨hb0, hl0⟩ := hinv.zero_ready.resolve_left h0_in
      by_cases h0c : (0 : Fin s → ZMod k) = c
      · exact Or.inl (h0c ▸ Finset.mem_insert_self c st.settled)
      · right
        have h0_not : (0 : Fin s → ZMod k) ∉ insert c st.settled := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact h0c h1
          · exact h0_in h1
        refine ⟨?_, ?_⟩
        · dsimp [popStep]; rw [if_neg h0_not, hb0]
          refine le_antisymm (min_le_left _ _) (le_min le_rfl ?_)
          by_cases hm : minSqNormOpt (stepCandidates b k st c 0) = ⊤
          · rw [hm]; exact le_top
          · obtain ⟨y, _, hy_eq⟩ := exists_mem_of_minSqNormOpt_ne_top hm
            rw [← hy_eq]; exact WithTop.coe_le_coe.mpr (sq_nonneg ‖y‖)
        · dsimp [popStep]; rw [if_neg h0_not]
          have hge : st.bestNorm 0 ≤ minSqNormOpt (stepCandidates b k st c 0) := by
            rw [hb0]
            by_cases hm : minSqNormOpt (stepCandidates b k st c 0) = ⊤
            · rw [hm]; exact le_top
            · obtain ⟨y, _, hy_eq⟩ := exists_mem_of_minSqNormOpt_ne_top hm
              rw [← hy_eq]; exact WithTop.coe_le_coe.mpr (sq_nonneg ‖y‖)
          rw [if_neg (not_lt_of_ge hge)]
          split_ifs with heq
          · rw [hl0]
            ext y
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨hy_cand, hy_n⟩)
              · rfl
              · rw [heq, hb0] at hy_n
                have h0r : ‖y‖ ^ 2 = 0 := WithTop.coe_inj.mp hy_n
                exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])
            · rintro rfl; left; rfl
          · exact hl0
  · intro c' hc'
    dsimp [popStep] at hc' ⊢
    by_cases hmem : c' ∈ insert c st.settled
    · rw [if_pos hmem] at hc' ⊢; exact hinv.top_empty c' hc'
    · rw [if_neg hmem] at hc' ⊢
      have hb : st.bestNorm c' = ⊤ := (min_eq_top.mp hc').1
      have hm : minSqNormOpt (stepCandidates b k st c c') = ⊤ := (min_eq_top.mp hc').2
      rw [hb, hm, if_neg (lt_irrefl _), if_pos rfl, hinv.top_empty c' hb, Finset.empty_union]
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy
      have := minSqNormOpt_le (stepCandidates b k st c c') hy
      rw [hm, top_le_iff] at this
      exact (WithTop.coe_ne_top this).elim
  · intro c'
    dsimp [popStep]
    by_cases hmem : c' ∈ insert c st.settled
    · rw [if_pos hmem]; exact hinv.mu_le_best c'
    · rw [if_neg hmem]
      refine le_min (hinv.mu_le_best c') ?_
      by_cases hm : minSqNormOpt (stepCandidates b k st c c') = ⊤
      · rw [hm]; exact le_top
      · obtain ⟨y, hy, hy_eq⟩ := exists_mem_of_minSqNormOpt_ne_top hm
        rw [← hy_eq]
        exact WithTop.coe_le_coe.mpr
          (cosetMinSqNorm_le b k (hcand_lat c' y hy) (hcand_sound c' y hy).choose_spec.2.choose_spec.2.2)
  · intro c' y hy
    dsimp [popStep] at hy ⊢
    by_cases hmem : c' ∈ insert c st.settled
    · rw [if_pos hmem] at hy ⊢; exact hinv.leaders_sound c' y hy
    · rw [if_neg hmem] at hy ⊢
      set cand := stepCandidates b k st c c'
      set m := minSqNormOpt cand
      set tied := cand.filter fun z => sqNormTop z = m
      change y ∈ (if m < st.bestNorm c' then tied else if m = st.bestNorm c' then st.leaders c' ∪ tied else st.leaders c') at hy
      by_cases hlt : m < st.bestNorm c'
      · rw [if_pos hlt] at hy
        obtain ⟨hy_c, hy_n⟩ := Finset.mem_filter.mp hy
        refine ⟨hcand_lat c' y hy_c, ?_, ?_⟩
        · obtain ⟨_, _, _, _, _, hcy⟩ := hcand_sound c' y hy_c; exact hcy
        · rw [min_eq_right hlt.le, hy_n]
      · rw [if_neg hlt] at hy
        by_cases heq : m = st.bestNorm c'
        · rw [if_pos heq, Finset.mem_union] at hy
          rw [min_eq_left heq.symm.le]
          rcases hy with hy_old | hy_new
          · exact hinv.leaders_sound c' y hy_old
          · obtain ⟨hy_c, hy_n⟩ := Finset.mem_filter.mp hy_new
            refine ⟨hcand_lat c' y hy_c, ?_, ?_⟩
            · obtain ⟨_, _, _, _, _, hcy⟩ := hcand_sound c' y hy_c; exact hcy
            · rw [hy_n, heq]
        · rw [if_neg heq] at hy
          have hgt : st.bestNorm c' < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [min_eq_left hgt.le]
          exact hinv.leaders_sound c' y hy
  · intro c' hc'
    dsimp [popStep] at hc' ⊢
    rw [if_pos hc', if_pos hc']
    rcases Finset.mem_insert.mp hc' with rfl | hmem
    · exact hpop_eq
    · exact hinv.settled_exact c' hmem
  · intro d hd u hu v hv hc'_un
    dsimp [popStep] at hd hu hc'_un ⊢
    set c' := cosetMap b k (u + v)
    rw [if_neg hc'_un]
    have hc'_not_st : c' ∉ st.settled := fun h => hc'_un (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hd with hdc | hd_old
    · subst hdc
      rw [if_pos (Finset.mem_insert_self d st.settled)] at hu
      set cand := stepCandidates b k st d c'
      set m := minSqNormOpt cand
      set tied := cand.filter fun z => sqNormTop z = m
      have hy_cand : u + v ∈ cand := by
        simp only [cand, stepCandidates, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨⟨u, hu, v, (rel_finite b).mem_toFinset.mpr hv, rfl⟩, rfl⟩
      have hm_le : m ≤ sqNormTop (u + v) := minSqNormOpt_le _ hy_cand
      refine ⟨(min_le_right _ _).trans hm_le, fun heq => ?_⟩
      have hmin_eq : min (st.bestNorm c') m = sqNormTop (u + v) := heq.symm
      have hm_eq : m = sqNormTop (u + v) :=
        le_antisymm hm_le (by rw [← hmin_eq]; exact min_le_right _ _)
      have hy_tied : u + v ∈ tied := Finset.mem_filter.mpr ⟨hy_cand, hm_eq.symm⟩
      rw [if_neg hc'_un]
      change u + v ∈ if m < st.bestNorm c' then tied else if m = st.bestNorm c' then st.leaders c' ∪ tied else st.leaders c'
      by_cases hlt : m < st.bestNorm c'
      · rw [if_pos hlt]; exact hy_tied
      · rw [if_neg hlt]
        by_cases heq' : m = st.bestNorm c'
        · rw [if_pos heq']; exact Finset.mem_union_right _ hy_tied
        · have hgt : st.bestNorm c' < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq')
          rw [min_eq_left hgt.le] at hmin_eq
          exact absurd (hmin_eq.symm.trans_lt (hm_eq ▸ hgt)) (lt_irrefl _)
    · rw [if_pos (Finset.mem_insert_of_mem hd_old)] at hu
      set cand := stepCandidates b k st c c'
      set m := minSqNormOpt cand
      set tied := cand.filter fun z => sqNormTop z = m
      have hold := hinv.edge_relaxed d hd_old u hu v hv hc'_not_st
      refine ⟨(min_le_left _ _).trans hold.1, fun heq => ?_⟩
      have hmin_le : min (st.bestNorm c') m ≤ st.bestNorm c' := min_le_left _ _
      have hb_eq : sqNormTop (u + v) = st.bestNorm c' :=
        le_antisymm (by rw [heq]; exact hmin_le) hold.1
      have hlead_old : u + v ∈ st.leaders c' := hold.2 hb_eq
      rw [if_neg hc'_un]
      change u + v ∈ if m < st.bestNorm c' then tied else if m = st.bestNorm c' then st.leaders c' ∪ tied else st.leaders c'
      by_cases hlt : m < st.bestNorm c'
      · rw [min_eq_right hlt.le] at heq
        rw [heq] at hb_eq
        exact absurd (hlt.trans_eq hb_eq.symm) (lt_irrefl _)
      · rw [if_neg hlt]
        by_cases heq' : m = st.bestNorm c'
        · rw [if_pos heq']; exact Finset.mem_union_left _ hlead_old
        · rw [if_neg heq']; exact hlead_old
  · intro d hd c' hc'
    have h3 : st.bestNorm c ≤ (popStep b k st c).bestNorm c' := hpop_best_le_c c' hc'
    dsimp [popStep] at hd hc' ⊢
    have hc'_un : c' ∉ st.settled := fun h => hc' (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hd with hdc | hd_old
    · subst hdc
      rw [hpop_eq.1.symm]
      exact h3
    · have h2 : (cosetMinSqNorm b k d : WithTop ℝ) ≤ st.bestNorm c :=
        hinv.settled_mu_le_unsettled d hd_old c hpop.1
      exact h2.trans h3
  · intro c' y hy
    dsimp [popStep] at hy
    by_cases hmem : c' ∈ insert c st.settled
    · rw [if_pos hmem] at hy; exact hinv.leaders_in_uk2 c' y hy
    · rw [if_neg hmem] at hy
      have from_cand : ∀ z ∈ stepCandidates b k st c c', z ∈ Uk b ((k : ℝ) + 2) := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl, _⟩ := hcand_sound c' z hz
        have hu_uk : u ∈ Uk b (k : ℝ) := by
          rw [hpop_eq.2] at hu
          exact (uk_finite b k).mem_toFinset.mp (Finset.mem_filter.mp hu).1
        exact uk_add_rel_subset b (Nat.cast_nonneg k) hu_uk hv
      set cand := stepCandidates b k st c c'
      set m := minSqNormOpt cand
      set tied := cand.filter fun z => sqNormTop z = m
      change y ∈ (if m < st.bestNorm c' then tied else if m = st.bestNorm c' then st.leaders c' ∪ tied else st.leaders c') at hy
      split_ifs at hy with hlt heq
      · exact from_cand y (Finset.mem_filter.mp hy).1
      · rcases Finset.mem_union.mp hy with h | h
        · exact hinv.leaders_in_uk2 c' y h
        · exact from_cand y (Finset.mem_filter.mp h).1
      · exact hinv.leaders_in_uk2 c' y hy

/-- Progress (no deadlock): as long as some coset remains unsettled, there exists a
valid minimum-key unsettled coset `c` with finite `bestNorm c`. -/
theorem no_deadlock (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {st : DijkstraState E s k} (hinv : DijkstraInv b k st)
    (hne : st.settled ≠ Finset.univ) :
    ∃ c, IsMinKeyPop st c := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk
  let unsettled := Finset.univ.filter fun x : Fin s → ZMod k => x ∉ st.settled
  have hu_ne : unsettled.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have : x ∈ unsettled := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    simp [h] at this
  -- First show some unsettled coset has finite bestNorm
  obtain ⟨cstar, hcs_mem, hcs_min⟩ := unsettled.exists_min_image (cosetMinSqNorm b k) hu_ne
  have hcs_un : cstar ∉ st.settled := (Finset.mem_filter.mp hcs_mem).2
  have hcs_fin : st.bestNorm cstar ≠ ⊤ := by
    by_cases hc0 : cstar = 0
    · subst hc0
      rw [(hinv.zero_ready.resolve_left hcs_un).1]
      exact WithTop.coe_ne_top
    · obtain ⟨w, hw_uk, hw_c, hw_norm⟩ := exists_attaining_cosetMin b k cstar
      have hw0 : w ≠ 0 := by
        intro h; subst h; rw [cosetMap_zero] at hw_c; exact hc0 hw_c.symm
      obtain ⟨v, hv_rel, _, hsq_lt, hw'_uk⟩ := uk_parent_connected b hs hk_real hw_uk hw0
      set w' : E := w - v
      set d' : Fin s → ZMod k := cosetMap b k w'
      have hw'_norm : ‖w'‖ ^ 2 = cosetMinSqNorm b k d' := cosetMinSqNorm_eq_of_mem_uk b hk1 hw'_uk
      have hd'_set : d' ∈ st.settled := by
        by_contra hd'_un
        have hle := hcs_min d' (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hd'_un⟩)
        rw [← hw'_norm, ← hw_norm] at hle
        linarith
      have hw'_lead : w' ∈ st.leaders d' := by
        rw [(hinv.settled_exact d' hd'_set).2]
        exact (mem_cosetLeaders_iff b hk1).mpr ⟨hw'_uk.2, rfl, hw'_norm⟩
      have hadd : w' + v = w := sub_add_cancel w v
      have hr := hinv.edge_relaxed d' hd'_set w' hw'_lead v hv_rel
        (by rw [hadd, hw_c]; exact hcs_un)
      rw [hadd, hw_c] at hr
      intro htop
      rw [htop, top_le_iff] at hr
      exact WithTop.coe_ne_top hr.1
  -- Pick minimum bestNorm among unsettled cosets
  obtain ⟨c, hc_mem, hc_min⟩ := unsettled.exists_min_image st.bestNorm hu_ne
  have hc_un : c ∉ st.settled := (Finset.mem_filter.mp hc_mem).2
  have hc_fin : st.bestNorm c ≠ ⊤ := by
    intro htop
    have hle := hc_min cstar hcs_mem
    rw [htop, top_le_iff] at hle
    exact hcs_fin hle
  exact ⟨c, hc_un, hc_fin, fun c' hc' =>
    hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)⟩

/-- Valid execution trace from `st` recording the exact pop order `order`. -/
inductive ValidRun (b : Module.Basis (Fin s) ℝ E) (k : ℕ) :
    DijkstraState E s k → List (Fin s → ZMod k) → DijkstraState E s k → Prop
  | nil (st) : ValidRun b k st [] st
  | cons {st st'} {c : Fin s → ZMod k} {cs : List (Fin s → ZMod k)} :
      IsMinKeyPop st c →
      ValidRun b k (popStep b k st c) cs st' →
      ValidRun b k st (c :: cs) st'

/-- **Theorem 3(1) (Exactness and Monotone Pop Order of Coset-Keyed Dijkstra).**
Along any valid run starting from a state satisfying `DijkstraInv`:
1. The final state satisfies `DijkstraInv`.
2. The pop order `order` has pairwise non-decreasing `μ(c_i)` values.
3. Every coset in `order` is settled in the final state with exact `bestNorm[c] = μ(c)`
   and exact `leaders[c] = U_k ∩ c`.
4. If the run finishes (`st'.settled = Finset.univ`), all `k^s` cosets are settled with
   exact `bestNorm[c] = μ(c)` and exact `leaders[c] = U_k ∩ c`. -/
theorem validRun_exact (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    {st st' : DijkstraState E s k} {order : List (Fin s → ZMod k)}
    (hinv : DijkstraInv b k st) (hrun : ValidRun b k st order st') :
    DijkstraInv b k st' ∧
    order.Pairwise (fun c₁ c₂ => cosetMinSqNorm b k c₁ ≤ cosetMinSqNorm b k c₂) ∧
    (∀ c ∈ order, c ∈ st'.settled) ∧
    (st'.settled = Finset.univ →
      ∀ c, st'.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) ∧
           st'.leaders c = cosetLeaders b k c) := by
  induction hrun with
  | nil st =>
    refine ⟨hinv, List.Pairwise.nil, by simp, fun huniv c =>
      hinv.settled_exact c (by rw [huniv]; exact Finset.mem_univ c)⟩
  | @cons st st' c cs hpop htail ih =>
    have hinv1 := popStep_inv b hs hk hinv hpop
    obtain ⟨hinv', hpw, hmem, hfin⟩ := ih hinv1
    have hpop_eq := popStep_exact b hs hk hinv hpop
    have hstep_settled : ∀ d ∈ cs, cosetMinSqNorm b k c ≤ cosetMinSqNorm b k d := by
      -- Prove inductively along the tail that every popped coset stays ≥ μ(c)
      have hmono : ∀ (s1 s2 : DijkstraState E s k) (ds : List (Fin s → ZMod k)),
          DijkstraInv b k s1 → ValidRun b k s1 ds s2 → c ∈ s1.settled →
          ∀ d ∈ ds, cosetMinSqNorm b k c ≤ cosetMinSqNorm b k d := by
        intro s1 s2 ds hs1 hr
        induction hr with
        | nil _ => intro _ _ hd; simp at hd
        | @cons s1 s2 x xs hpx hrx ihx =>
          intro hc1 d hd
          rcases List.mem_cons.mp hd with rfl | hds
          · have hle := hs1.settled_mu_le_unsettled c hc1 d hpx.1
            rw [(popStep_exact b hs hk hs1 hpx).1] at hle
            exact_mod_cast hle
          · exact ihx (popStep_inv b hs hk hs1 hpx) (Finset.mem_insert_of_mem hc1) d hds
      exact hmono (popStep b k st c) st' cs hinv1 htail (Finset.mem_insert_self c st.settled)
    have hcs_in : ∀ x ∈ c :: cs, x ∈ st'.settled := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · have hkeep : ∀ (s1 s2 : DijkstraState E s k) (ds : List (Fin s → ZMod k)),
            ValidRun b k s1 ds s2 → s1.settled ⊆ s2.settled := by
          intro s1 s2 ds hr
          induction hr with
          | nil _ => exact Finset.Subset.rfl
          | @cons s1 s2 y ys _ _ ihy =>
            exact (Finset.subset_insert y s1.settled).trans ihy
        exact hkeep (popStep b k st x) st' cs htail (Finset.mem_insert_self x st.settled)
      · exact hmem x hxs
    exact ⟨hinv', List.pairwise_cons.mpr ⟨hstep_settled, hpw⟩, hcs_in, hfin⟩

/-- Complete termination theorem: starting from `initState`, there exists a valid run
of exact length `k^s` settling all cosets with exact minimum squared norms, exact
tied leader sets `U_k ∩ c`, and monotone pop order. -/
theorem coset_dijkstra_exact (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) [NeZero k] :
    ∃ (order : List (Fin s → ZMod k)) (st' : DijkstraState E s k),
      order.length = k ^ s ∧
      order.Pairwise (fun c₁ c₂ => cosetMinSqNorm b k c₁ ≤ cosetMinSqNorm b k c₂) ∧
      ValidRun b k (initState E s k) order st' ∧
      st'.settled = Finset.univ ∧
      DijkstraInv b k st' ∧
      ∀ c, st'.bestNorm c = (cosetMinSqNorm b k c : WithTop ℝ) ∧
           st'.leaders c = cosetLeaders b k c := by
  have hk1 : 1 ≤ k := by omega
  have hrun_from : ∀ n : ℕ, ∀ st : DijkstraState E s k,
      DijkstraInv b k st → (Finset.univ \ st.settled).card = n →
      ∃ order st', order.length = n ∧ ValidRun b k st order st' ∧ st'.settled = Finset.univ := by
    intro n
    induction n with
    | zero =>
      intro st _ hcard
      have huniv : st.settled = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact Finset.Subset.antisymm (Finset.subset_univ _) hcard
      exact ⟨[], st, rfl, ValidRun.nil st, huniv⟩
    | succ n ih =>
      intro st hinv hcard
      have hne : st.settled ≠ Finset.univ := by
        intro huniv
        rw [huniv, Finset.sdiff_self, Finset.card_empty] at hcard
        omega
      obtain ⟨c, hpop⟩ := no_deadlock b hs hk hinv hne
      have hcard' : (Finset.univ \ (popStep b k st c).settled).card = n := by
        dsimp [popStep]
        have hsub : Finset.univ \ insert c st.settled = (Finset.univ \ st.settled).erase c := by
          ext x; simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
        have hc_in : c ∈ Finset.univ \ st.settled := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hpop.1⟩
        rw [hsub, Finset.card_erase_of_mem hc_in, hcard]
        omega
      obtain ⟨cs, st', hlen, htail, huniv⟩ := ih (popStep b k st c) (popStep_inv b hs hk hinv hpop) hcard'
      exact ⟨c :: cs, st', by simp [hlen], ValidRun.cons hpop htail, huniv⟩
  have hinit := initState_inv (E := E) (s := s) (k := k) b
  have hinit_card : (Finset.univ \ (initState E s k).settled).card = k ^ s := by
    simp [initState, Fintype.card_pi, ZMod.card]
  obtain ⟨order, st', hlen, hrun, huniv⟩ := hrun_from (k ^ s) (initState E s k) hinit hinit_card
  obtain ⟨hinv', hpw, _, hfin⟩ := validRun_exact b hs hk hinit hrun
  exact ⟨order, st', hlen, hpw, hrun, huniv, hinv', hfin huniv⟩

/-- Transient working-space bound at any state obeying `DijkstraInv`:
total simultaneously stored leader points `∑ c, |leaders[c]| ≤ |U_{k+2}| ≤ (k + 3)^s`.
(For `k = 4`, at most `7^s`.) -/
theorem dijkstra_working_space_le (b : Module.Basis (Fin s) ℝ E) (k : ℕ) [NeZero k]
    {st : DijkstraState E s k} (hinv : DijkstraInv b k st) :
    ∑ c : Fin s → ZMod k, (st.leaders c).card ≤ (k + 3) ^ s := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s → ZMod k))) st.leaders := by
    intro c₁ _ c₂ _ hne
    change Disjoint (st.leaders c₁) (st.leaders c₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hc₁ := (hinv.leaders_sound c₁ y hy₁).2.1
    have hc₂ := (hinv.leaders_sound c₂ y hy₂).2.1
    exact hne (hc₁.symm.trans hc₂)
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.univ.biUnion st.leaders) ⊆ (uk_finite b (k + 2)).toFinset := by
    intro y hy
    obtain ⟨c, _, hyc⟩ := Finset.mem_biUnion.mp hy
    have hmem := hinv.leaders_in_uk2 c y hyc
    exact (uk_finite b (k + 2)).mem_toFinset.mpr (by simpa [Nat.cast_add] using hmem)
  calc (Finset.univ.biUnion st.leaders).card
      ≤ (uk_finite b (k + 2)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (k + 2 + 1) ^ s := uk_card_le b (k + 2)
    _ = (k + 3) ^ s := by congr 1

end VoronoiGauge
