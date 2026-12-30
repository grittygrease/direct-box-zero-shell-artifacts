import VoronoiGauge.Basic

/-!
# Voronoi Gauge and Monotone Parent-Connectedness (Theorem 1 and Corollary 2)

Defines the Voronoi gauge (Minkowski functional of `V̄(Λ)`):
  `α(x) := max_{w ∈ Rel(Λ)} 2⟨x, w⟩ / ‖w‖²`
and proves unconditionally for every full-rank lattice `Λ = lattice b` (`s ≥ 1`):

1. Basic gauge properties: `0 ≤ α(x)`, `α(x) = 0 ↔ x = 0`,
   `x ∈ t • V̄(Λ) ↔ α(x) ≤ t`, `x ∈ t • V(Λ) ↔ α(x) < t` for `t > 0`.
2. `voronoi_gauge_descent` (Theorem 1): if `α(x) > 1` and `v ∈ Rel(Λ)` attains
   `2⟨x, v⟩ / ‖v‖² = α(x)`, then
     `‖x - v‖² = ‖x‖² - (α(x) - 1) ‖v‖² < ‖x‖²`
   and `α(x - v) ≤ α(x)`.
3. `uk_parent_connected` & `uk_open_parent_connected` (Corollary 2): for every
   real `k > 1` and nonzero `u ∈ U_k` (resp. `u ∈ U_k°`), there exists `v ∈ Rel(Λ)`
   with `‖u - v‖ < ‖u‖` and `u - v ∈ U_k` (resp. `u - v ∈ U_k°`).
4. Specializations `u4_parent_connected` and `u4_open_parent_connected` for `k = 4`.
-/

noncomputable section

namespace VoronoiGauge

open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}

/-- The Voronoi gauge `α(x) = max_{w ∈ Rel(Λ)} 2⟨x, w⟩ / ‖w‖²` (for `s ≥ 1`). -/
def voronoiGauge (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) : ℝ :=
  (rel_finite b).toFinset.sup'
    (by
      obtain ⟨v, hv⟩ := rel_nonempty b hs
      exact ⟨v, (rel_finite b).mem_toFinset.mpr hv⟩)
    (fun w => 2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2)

lemma exists_gauge_maximizer (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) :
    ∃ v ∈ Rel b, 2 * ⟪x, v⟫_ℝ / ‖v‖ ^ 2 = voronoiGauge b hs x := by
  have hne : (rel_finite b).toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := rel_nonempty b hs
    exact ⟨v, (rel_finite b).mem_toFinset.mpr hv⟩
  obtain ⟨v, hv_mem, hv_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun w => 2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2)
  exact ⟨v, (rel_finite b).mem_toFinset.mp hv_mem, hv_eq.symm⟩

lemma ratio_le_voronoiGauge (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    (x : E) {w : E} (hw : w ∈ Rel b) :
    2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2 ≤ voronoiGauge b hs x :=
  Finset.le_sup' (f := fun w => 2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) ((rel_finite b).mem_toFinset.mpr hw)

lemma two_inner_le_gauge_mul_sq (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    (x : E) {w : E} (hw : w ∈ Rel b) :
    2 * ⟪x, w⟫_ℝ ≤ voronoiGauge b hs x * ‖w‖ ^ 2 := by
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw.2.1)
  exact (div_le_iff₀ hpos).mp (ratio_le_voronoiGauge b hs x hw)

lemma voronoiGauge_le_iff (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) (t : ℝ) :
    voronoiGauge b hs x ≤ t ↔ ∀ w ∈ Rel b, 2 * ⟪x, w⟫_ℝ ≤ t * ‖w‖ ^ 2 := by
  unfold voronoiGauge
  rw [Finset.sup'_le_iff]
  constructor
  · intro h w hw
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw.2.1)
    exact (div_le_iff₀ hpos).mp (h w ((rel_finite b).mem_toFinset.mpr hw))
  · intro h w hw
    have hwR : w ∈ Rel b := (rel_finite b).mem_toFinset.mp hw
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwR.2.1)
    exact (div_le_iff₀ hpos).mpr (h w hwR)

lemma voronoiGauge_lt_iff (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) (t : ℝ) :
    voronoiGauge b hs x < t ↔ ∀ w ∈ Rel b, 2 * ⟪x, w⟫_ℝ < t * ‖w‖ ^ 2 := by
  unfold voronoiGauge
  rw [Finset.sup'_lt_iff]
  constructor
  · intro h w hw
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw.2.1)
    exact (div_lt_iff₀ hpos).mp (h w ((rel_finite b).mem_toFinset.mpr hw))
  · intro h w hw
    have hwR : w ∈ Rel b := (rel_finite b).mem_toFinset.mp hw
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwR.2.1)
    exact (div_lt_iff₀ hpos).mpr (h w hwR)

lemma voronoiGauge_nonneg (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) :
    0 ≤ voronoiGauge b hs x := by
  obtain ⟨w, hw⟩ := rel_nonempty b hs
  have h1 := ratio_le_voronoiGauge b hs x hw
  have h2 := ratio_le_voronoiGauge b hs x (rel_neg_mem b hw)
  rw [inner_neg_right, norm_neg] at h2
  have : -(2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) = 2 * -⟪x, w⟫_ℝ / ‖w‖ ^ 2 := by ring
  linarith

lemma voronoiGauge_zero (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) :
    voronoiGauge b hs 0 = 0 := by
  refine le_antisymm ?_ (voronoiGauge_nonneg b hs 0)
  rw [voronoiGauge_le_iff]
  intro w _
  simp

lemma voronoiGauge_eq_zero_iff (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s) (x : E) :
    voronoiGauge b hs x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hle := (voronoiGauge_le_iff b hs x 0).mp hx.le
    have hzero : ∀ w ∈ Rel b, ⟪x, w⟫_ℝ = 0 := by
      intro w hw
      have h1 := hle w hw
      have h2 := hle (-w) (rel_neg_mem b hw)
      rw [inner_neg_right] at h2
      linarith
    have hspan : ∀ y ∈ Submodule.span ℝ (Rel b), ⟪x, y⟫_ℝ = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro v hv; exact hzero v hv
      · simp
      · intro a c _ _ ha hc; rw [inner_add_right, ha, hc, add_zero]
      · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
    have hxx : ⟪x, x⟫_ℝ = 0 := hspan x (by rw [rel_span_top b]; trivial)
    exact inner_self_eq_zero.mp hxx
  · rintro rfl; exact voronoiGauge_zero b hs

lemma mem_smul_closedVoronoi_iff_gauge (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (x : E) :
    x ∈ t • closedVoronoi b ↔ voronoiGauge b hs x ≤ t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_closedVoronoi_iff_rel, voronoiGauge_le_iff]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [inner_smul_left]; simp only [conj_trivial]
  constructor
  · intro h
    calc 2 * ⟪x, w⟫_ℝ = t * (2 * (t⁻¹ * ⟪x, w⟫_ℝ)) := by field_simp
      _ ≤ t * ‖w‖ ^ 2 := by gcongr
  · intro h
    calc 2 * (t⁻¹ * ⟪x, w⟫_ℝ) = t⁻¹ * (2 * ⟪x, w⟫_ℝ) := by ring
      _ ≤ t⁻¹ * (t * ‖w‖ ^ 2) := by gcongr
      _ = ‖w‖ ^ 2 := by field_simp

lemma mem_smul_openVoronoi_iff_gauge (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (x : E) :
    x ∈ t • openVoronoi b ↔ voronoiGauge b hs x < t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_openVoronoi_iff_rel, voronoiGauge_lt_iff]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [inner_smul_left]; simp only [conj_trivial]
  constructor
  · intro h
    calc 2 * ⟪x, w⟫_ℝ = t * (2 * (t⁻¹ * ⟪x, w⟫_ℝ)) := by field_simp
      _ < t * ‖w‖ ^ 2 := by gcongr
  · intro h
    calc 2 * (t⁻¹ * ⟪x, w⟫_ℝ) = t⁻¹ * (2 * ⟪x, w⟫_ℝ) := by ring
      _ < t⁻¹ * (t * ‖w‖ ^ 2) := by gcongr
      _ = ‖w‖ ^ 2 := by field_simp

/-- **Theorem 1 (Monotone Voronoi-Gauge Descent).**
For every full-rank lattice `Λ = lattice b` (`s ≥ 1`), every `x ∈ E` with `α := α(x) > 1`,
and **every** `v ∈ Rel(Λ)` attaining `2⟨x, v⟩ / ‖v‖² = α`:
1. `‖x - v‖² = ‖x‖² - (α - 1) * ‖v‖²`,
2. `‖x - v‖² < ‖x‖²` (and `‖x - v‖ < ‖x‖`),
3. `α(x - v) ≤ α`. -/
theorem voronoi_gauge_descent (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    (x : E) (hα : 1 < voronoiGauge b hs x)
    {v : E} (hv : v ∈ Rel b) (hmax : 2 * ⟪x, v⟫_ℝ / ‖v‖ ^ 2 = voronoiGauge b hs x) :
    ‖x - v‖ ^ 2 = ‖x‖ ^ 2 - (voronoiGauge b hs x - 1) * ‖v‖ ^ 2 ∧
    ‖x - v‖ ^ 2 < ‖x‖ ^ 2 ∧
    ‖x - v‖ < ‖x‖ ∧
    voronoiGauge b hs (x - v) ≤ voronoiGauge b hs x := by
  set α : ℝ := voronoiGauge b hs x
  have hα_pos : 0 < α := by linarith
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv.2.1)
  have hxv : 2 * ⟪x, v⟫_ℝ = α * ‖v‖ ^ 2 := (div_eq_iff hv_sq_pos.ne').mp hmax
  -- Part 1: exact norm identity and strict decrease
  have hsq_eq : ‖x - v‖ ^ 2 = ‖x‖ ^ 2 - (α - 1) * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith
  have hsq_lt : ‖x - v‖ ^ 2 < ‖x‖ ^ 2 := by
    have : 0 < (α - 1) * ‖v‖ ^ 2 := mul_pos (by linarith) hv_sq_pos
    linarith
  have hnorm_lt : ‖x - v‖ < ‖x‖ := by
    nlinarith [norm_nonneg (x - v), norm_nonneg x]
  -- Part 2: x* := α⁻¹ • x ∈ closedVoronoi b
  have hxstar : α⁻¹ • x ∈ closedVoronoi b := by
    rw [mem_closedVoronoi_iff_rel]
    intro w hw
    rw [inner_smul_left]; simp only [conj_trivial]
    have h1 : 2 * ⟪x, w⟫_ℝ ≤ α * ‖w‖ ^ 2 := two_inner_le_gauge_mul_sq b hs x hw
    calc 2 * (α⁻¹ * ⟪x, w⟫_ℝ) = α⁻¹ * (2 * ⟪x, w⟫_ℝ) := by ring
      _ ≤ α⁻¹ * (α * ‖w‖ ^ 2) := by gcongr
      _ = ‖w‖ ^ 2 := by field_simp
  have hxstar_v : 2 * ⟪α⁻¹ • x, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [inner_smul_left]; simp only [conj_trivial]
    calc 2 * (α⁻¹ * ⟪x, v⟫_ℝ) = α⁻¹ * (2 * ⟪x, v⟫_ℝ) := by ring
      _ = α⁻¹ * (α * ‖v‖ ^ 2) := by rw [hxv]
      _ = ‖v‖ ^ 2 := by field_simp
  have hgauge_le : voronoiGauge b hs (x - v) ≤ α := by
    rw [voronoiGauge_le_iff]
    intro w hw
    by_cases hvw : 0 ≤ ⟪v, w⟫_ℝ
    · -- Case 1: ⟨v, w⟩ ≥ 0
      rw [inner_sub_left]
      linarith [two_inner_le_gauge_mul_sq b hs x hw]
    · -- Case 2: ⟨v, w⟩ < 0; apply x* ∈ closedVoronoi to z = v + w ∈ Λ
      push Not at hvw
      have hvw_lat : v + w ∈ lattice b := (lattice b).add_mem hv.1 hw.1
      have hsum_ineq : 2 * ⟪α⁻¹ • x, v + w⟫_ℝ ≤ ‖v + w‖ ^ 2 := by
        by_cases hz : v + w = 0
        · rw [hz, inner_zero_right, norm_zero]; norm_num
        · exact hxstar (v + w) hvw_lat hz
      rw [inner_add_right, norm_add_sq_real] at hsum_ineq
      have hxstar_w : 2 * ⟪α⁻¹ • x, w⟫_ℝ ≤ ‖w‖ ^ 2 + 2 * ⟪v, w⟫_ℝ := by linarith
      have hxw : 2 * ⟪x, w⟫_ℝ ≤ α * ‖w‖ ^ 2 + 2 * α * ⟪v, w⟫_ℝ := by
        rw [inner_smul_left] at hxstar_w; simp only [conj_trivial] at hxstar_w
        have hmul := mul_le_mul_of_nonneg_left hxstar_w hα_pos.le
        have hlhs : α * (2 * (α⁻¹ * ⟪x, w⟫_ℝ)) = 2 * ⟪x, w⟫_ℝ := by field_simp
        linarith
      rw [inner_sub_left]
      have hneg : 2 * (α - 1) * ⟪v, w⟫_ℝ < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hvw
      linarith
  exact ⟨hsq_eq, hsq_lt, hnorm_lt, hgauge_le⟩

/-- **Corollary 2 (Universal `U_k` Parent-Connectedness, closed cell).**
For every full-rank lattice `Λ = lattice b` (`s ≥ 1`), every real `k > 1`, and every
nonzero `u ∈ U_k = k V̄(Λ) ∩ Λ`, there exists `v ∈ Rel(Λ)` such that `‖u - v‖ < ‖u‖`
and `u - v ∈ U_k`. -/
theorem uk_parent_connected (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℝ} (hk : 1 < k) {u : E} (hu : u ∈ Uk b k) (hu0 : u ≠ 0) :
    ∃ v ∈ Rel b, ‖u - v‖ < ‖u‖ ∧ ‖u - v‖ ^ 2 < ‖u‖ ^ 2 ∧ u - v ∈ Uk b k := by
  have hk_pos : 0 < k := by linarith
  have hα_le : voronoiGauge b hs u ≤ k :=
    (mem_smul_closedVoronoi_iff_gauge b hs hk_pos u).mp hu.1
  have hα_gt : 1 < voronoiGauge b hs u := by
    by_contra hle
    push Not at hle
    have hu_in_V : u ∈ closedVoronoi b := by
      simpa using (mem_smul_closedVoronoi_iff_gauge b hs (by norm_num : (0 : ℝ) < 1) u).mpr hle
    have : u ∈ ({0} : Set E) := by
      rw [← closedVoronoi_inter_lattice b]
      exact ⟨hu_in_V, hu.2⟩
    exact hu0 this
  obtain ⟨v, hv, hmax⟩ := exists_gauge_maximizer b hs u
  obtain ⟨_, hsq_lt, hnorm_lt, hgauge_le⟩ := voronoi_gauge_descent b hs u hα_gt hv hmax
  refine ⟨v, hv, hnorm_lt, hsq_lt, ?_⟩
  refine ⟨(mem_smul_closedVoronoi_iff_gauge b hs hk_pos (u - v)).mpr (hgauge_le.trans hα_le),
    (lattice b).sub_mem hu.2 hv.1⟩

/-- **Corollary 2 (Universal `U_k°` Parent-Connectedness, open cell).**
For every full-rank lattice `Λ = lattice b` (`s ≥ 1`), every real `k > 1`, and every
nonzero `u ∈ U_k° = k V(Λ) ∩ Λ`, there exists `v ∈ Rel(Λ)` such that `‖u - v‖ < ‖u‖`
and `u - v ∈ U_k°`. -/
theorem uk_open_parent_connected (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {k : ℝ} (hk : 1 < k) {u : E} (hu : u ∈ UkOpen b k) (hu0 : u ≠ 0) :
    ∃ v ∈ Rel b, ‖u - v‖ < ‖u‖ ∧ ‖u - v‖ ^ 2 < ‖u‖ ^ 2 ∧ u - v ∈ UkOpen b k := by
  have hk_pos : 0 < k := by linarith
  have hα_lt : voronoiGauge b hs u < k :=
    (mem_smul_openVoronoi_iff_gauge b hs hk_pos u).mp hu.1
  have hα_gt : 1 < voronoiGauge b hs u := by
    by_contra hle
    push Not at hle
    have hu_in_V : u ∈ closedVoronoi b := by
      simpa using (mem_smul_closedVoronoi_iff_gauge b hs (by norm_num : (0 : ℝ) < 1) u).mpr hle
    have : u ∈ ({0} : Set E) := by
      rw [← closedVoronoi_inter_lattice b]
      exact ⟨hu_in_V, hu.2⟩
    exact hu0 this
  obtain ⟨v, hv, hmax⟩ := exists_gauge_maximizer b hs u
  obtain ⟨_, hsq_lt, hnorm_lt, hgauge_le⟩ := voronoi_gauge_descent b hs u hα_gt hv hmax
  refine ⟨v, hv, hnorm_lt, hsq_lt, ?_⟩
  refine ⟨(mem_smul_openVoronoi_iff_gauge b hs hk_pos (u - v)).mpr (lt_of_le_of_lt hgauge_le hα_lt),
    (lattice b).sub_mem hu.2 hv.1⟩

/-- Specialization of Corollary 2 to `U_4`. -/
theorem u4_parent_connected (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {u : E} (hu : u ∈ Uk b 4) (hu0 : u ≠ 0) :
    ∃ v ∈ Rel b, ‖u - v‖ < ‖u‖ ∧ ‖u - v‖ ^ 2 < ‖u‖ ^ 2 ∧ u - v ∈ Uk b 4 :=
  uk_parent_connected b hs (by norm_num) hu hu0

/-- Specialization of Corollary 2 to `U_4°`. -/
theorem u4_open_parent_connected (b : Module.Basis (Fin s) ℝ E) (hs : 0 < s)
    {u : E} (hu : u ∈ UkOpen b 4) (hu0 : u ≠ 0) :
    ∃ v ∈ Rel b, ‖u - v‖ < ‖u‖ ∧ ‖u - v‖ ^ 2 < ‖u‖ ^ 2 ∧ u - v ∈ UkOpen b 4 :=
  uk_open_parent_connected b hs (by norm_num) hu hu0

end VoronoiGauge
