import VoronoiGauge.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sqrt

/-!
# Exact Rational/Integer Counter-Witnesses

Machine-checked instances of the general `VoronoiGauge` definitions and theorems:

1. `relWeak_formula_witness_z2`: In `ℤ²` with standard basis, `v = (1, 1)` satisfies
   `v ∈ RelWeak` (`v / 2 ∈ V̄(ℤ²)`), yet for `w = (1, 0)` we have `⟨v, w⟩ = 1 = ‖w‖²`
   and `‖v - w‖² = 1 < 2 = ‖v‖²`, so `¬(⟨v, w⟩ < ‖w‖² ∨ ‖v‖ ≤ ‖v - w‖)` and `v ∉ Rel`.
2. `argmin_exit_witness_s3_k3`: Exact `s = 3, k = 3` Gram lattice
   `G₃ = [[36, 12, -6], [12, 104, -2], [-6, -2, 160001]]` with full `|Rel| = 14`,
   `u = (-1, -1, 1) ∈ U₃` (`α(u) = 3`), unique `argmin_{r ∈ Rel} ‖u - r‖` equal to
   `v_min = (1, -1, 1)` giving `α(u - v_min) = 4 > 3` (`u - v_min ∉ U₃`), while
   `v_gauge = (-1, 0, 0)` attains `α(u) = 3` and keeps `u - v_gauge ∈ U₃` with smaller norm.
3. `argmin_exit_witness_s4_k4`: Exact `s = 4, k = 4` Gram lattice
   `G₄ = [[272, 56, 12, -104], [56, 461, 185, -18], [12, 185, 674, 8], [-104, -18, 8, 10040]]`
   with full `|Rel| = 30`, `u = (2, 1, 1, 1) ∈ U₄° ⊆ U₄` (`‖u‖² = 12469`, `α(u) = 127/34`),
   unique `argmin_{r ∈ Rel} ‖u - r‖` equal to `v_min = (0, 1, 0, 1)` giving
   `u - v_min = (2, 0, 1, 0)`, `⟨v_min, (1,0,0,0)⟩ = -48`, `α(u - v_min) = 139/34 > 4`
   (`u - v_min ∉ U₄`), while `v_gauge = (1, 0, 0, 0)` attains `α(u) = 127/34` and gives
   `u - v_gauge = (1, 1, 1, 1)` with `‖u - v_gauge‖² = 11725 < 12469` and
   `α(u - v_gauge) = 1368/461 < 127/34` (`u - v_gauge ∈ U₄`).
-/

noncomputable section

namespace VoronoiGauge.Witnesses

open scoped InnerProductSpace Classical

/-! ### 1. `Rel_weak` Disjunctive-Formula Witness in `ℤ²` -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Standard orthonormal basis of `ℝ²`. -/
def stdBasis2 : Module.Basis (Fin 2) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

lemma inner_stdBasis2 (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma norm_sq_stdBasis2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stdBasis2]
  ring

/-- `ℤ²` counter-witness showing `Rel_weak` is not defined by `⟨v, w⟩ < ‖w‖² ∨ ‖v‖ ≤ ‖v - w‖`. -/
theorem relWeak_formula_witness_z2 :
    let v : E2 := WithLp.toLp 2 ![1, 1]
    let w : E2 := WithLp.toLp 2 ![1, 0]
    v ∈ RelWeak stdBasis2 ∧
    (2⁻¹ : ℝ) • v ∈ closedVoronoi stdBasis2 ∧
    v ∈ Uk stdBasis2 2 ∧
    ⟪v, w⟫_ℝ = 1 ∧
    ‖w‖ ^ 2 = 1 ∧
    ‖v - w‖ ^ 2 = 1 ∧
    ‖v‖ ^ 2 = 2 ∧
    ¬(⟪v, w⟫_ℝ < ‖w‖ ^ 2 ∨ ‖v‖ ≤ ‖v - w‖) ∧
    v ∉ Rel stdBasis2 := by
  intro v w
  have hv_lat : v ∈ lattice stdBasis2 := by
    rw [mem_lattice_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp [stdBasis2, v]⟩
    · exact ⟨1, by simp [stdBasis2, v]⟩
  have hw_lat : w ∈ lattice stdBasis2 := by
    rw [mem_lattice_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp [stdBasis2, w]⟩
    · exact ⟨0, by simp [stdBasis2, w]⟩
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (fun x : E2 => x 0) h
    simp [v] at this
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg (fun x : E2 => x 0) h
    simp [w] at this
  have hwv : w ≠ v := by
    intro h
    have := congrArg (fun x : E2 => x 1) h
    simp [v, w] at this
  have hv_relW : v ∈ RelWeak stdBasis2 := by
    refine ⟨hv_lat, hv0, fun z hz _ => ?_⟩
    obtain ⟨n0, hn0⟩ := (mem_lattice_iff stdBasis2).mp hz 0
    obtain ⟨n1, hn1⟩ := (mem_lattice_iff stdBasis2).mp hz 1
    have hz0 : z 0 = (n0 : ℝ) := by simpa [stdBasis2] using hn0
    have hz1 : z 1 = (n1 : ℝ) := by simpa [stdBasis2] using hn1
    rw [inner_stdBasis2, norm_sq_stdBasis2, hz0, hz1]
    simp only [v, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h0 : (n0 : ℤ) ≤ n0 ^ 2 := by nlinarith
    have h1 : (n1 : ℤ) ≤ n1 ^ 2 := by nlinarith
    have h0' : (n0 : ℝ) ≤ (n0 : ℝ) ^ 2 := by exact_mod_cast h0
    have h1' : (n1 : ℝ) ≤ (n1 : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  have hmem_u2 : v ∈ Uk stdBasis2 2 := ((mem_relWeak_iff_two_voronoi stdBasis2).mp hv_relW).1
  have hmem_half : (2⁻¹ : ℝ) • v ∈ closedVoronoi stdBasis2 :=
    (Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).mp hmem_u2.1
  have hip : ⟪v, w⟫_ℝ = 1 := by rw [inner_stdBasis2]; norm_num [v, w]
  have hnw : ‖w‖ ^ 2 = 1 := by rw [norm_sq_stdBasis2]; norm_num [w]
  have hnv : ‖v‖ ^ 2 = 2 := by rw [norm_sq_stdBasis2]; norm_num [v]
  have hnvw : ‖v - w‖ ^ 2 = 1 := by rw [norm_sq_stdBasis2]; norm_num [v, w]
  have hnot_disj : ¬(⟪v, w⟫_ℝ < ‖w‖ ^ 2 ∨ ‖v‖ ≤ ‖v - w‖) := by
    rw [disjunctive_rel_iff_strict v w hw0]
    linarith
  have hnot_rel : v ∉ Rel stdBasis2 := by
    intro h
    linarith [h.2.2 w hw_lat hw0 hwv]
  exact ⟨hv_relW, hmem_half, hmem_u2, hip, hnw, hnvw, hnv, hnot_disj, hnot_rel⟩

/-! ### 2. `s = 3, k = 3` `argmin`-Exit Counter-Witness -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Z3 := ℤ × ℤ × ℤ

/-- Integer Gram quadratic form for `G₃ = [[36, 12, -6], [12, 104, -2], [-6, -2, 160001]]`. -/
def ip3 (x y : Z3) : ℤ :=
  36 * x.1 * y.1 + 104 * x.2.1 * y.2.1 + 160001 * x.2.2 * y.2.2 +
  12 * (x.1 * y.2.1 + x.2.1 * y.1) -
  6 * (x.1 * y.2.2 + x.2.2 * y.1) -
  2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1)

def q3 (x : Z3) : ℤ := ip3 x x

lemma q3_decomp (x : Z3) :
    q3 x = (6 * x.1 + 2 * x.2.1 - x.2.2) ^ 2 + 100 * x.2.1 ^ 2 + 160000 * x.2.2 ^ 2 := by
  simp only [q3, ip3]; ring

def b3Vec : Fin 3 → E3
  | 0 => WithLp.toLp 2 ![6, 0, 0]
  | 1 => WithLp.toLp 2 ![2, 10, 0]
  | 2 => WithLp.toLp 2 ![-1, 0, 400]

lemma b3Vec_linearIndependent : LinearIndependent ℝ b3Vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : 6 * c 0 + 2 * c 1 - c 2 = 0 := by
    have := congrArg (fun x : E3 => x 0) hc
    simp [Fin.sum_univ_three, b3Vec] at this
    linarith
  have h1 : 10 * c 1 = 0 := by
    have := congrArg (fun x : E3 => x 1) hc
    simp [Fin.sum_univ_three, b3Vec] at this
    linarith
  have h2 : 400 * c 2 = 0 := by
    have := congrArg (fun x : E3 => x 2) hc
    simp [Fin.sum_univ_three, b3Vec] at this
    linarith
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- Full-rank basis for the `s = 3, k = 3` witness lattice. -/
def basis3 : Module.Basis (Fin 3) ℝ E3 :=
  basisOfLinearIndependentOfCardEqFinrank b3Vec_linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

lemma basis3_apply (i : Fin 3) : basis3 i = b3Vec i := by
  simp [basis3]

/-- Embed integer coordinates `z ∈ ℤ³` into `lattice basis3`. -/
def vec3 (z : Z3) : E3 :=
  (z.1 : ℝ) • basis3 0 + (z.2.1 : ℝ) • basis3 1 + (z.2.2 : ℝ) • basis3 2

lemma vec3_mem_lattice (z : Z3) : vec3 z ∈ lattice basis3 := by
  have h : vec3 z = z.1 • basis3 0 + z.2.1 • basis3 1 + z.2.2 • basis3 2 := by
    simp [vec3, Int.cast_smul_eq_zsmul ℝ]
  rw [h]
  exact (lattice basis3).add_mem
    ((lattice basis3).add_mem
      ((lattice basis3).smul_mem z.1 (Submodule.subset_span ⟨0, rfl⟩))
      ((lattice basis3).smul_mem z.2.1 (Submodule.subset_span ⟨1, rfl⟩)))
    ((lattice basis3).smul_mem z.2.2 (Submodule.subset_span ⟨2, rfl⟩))

lemma lattice3_surj {w : E3} (hw : w ∈ lattice basis3) : ∃ z : Z3, vec3 z = w := by
  refine ⟨(intCoord basis3 w 0, intCoord basis3 w 1, intCoord basis3 w 2), ?_⟩
  have := basis3.sum_repr w
  rw [Fin.sum_univ_three] at this
  simp only [vec3, intCoord_cast_eq basis3 hw]
  exact this

lemma inner_vec3 (x y : Z3) : ⟪vec3 x, vec3 y⟫_ℝ = (ip3 x y : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec3, basis3_apply, b3Vec, dotProduct, Fin.sum_univ_three, ip3]
  ring

lemma norm_sq_vec3 (x : Z3) : ‖vec3 x‖ ^ 2 = (q3 x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3, q3]

lemma vec3_sub (x y : Z3) : vec3 x - vec3 y = vec3 (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2) := by
  simp only [vec3, Int.cast_sub]; module

lemma vec3_neg (x : Z3) : -vec3 x = vec3 (-x.1, -x.2.1, -x.2.2) := by
  simp only [vec3, Int.cast_neg]; module

lemma vec3_eq_zero_iff (x : Z3) : vec3 x = 0 ↔ x = (0, 0, 0) := by
  constructor
  · intro h
    have hq : (q3 x : ℝ) = 0 := by rw [← norm_sq_vec3, h, norm_zero]; norm_num
    have hqz : q3 x = 0 := by exact_mod_cast hq
    rw [q3_decomp] at hqz
    have h2 : x.2.2 = 0 := by nlinarith
    have h1 : x.2.1 = 0 := by nlinarith
    have h0 : x.1 = 0 := by nlinarith
    rcases x with ⟨a, b, c⟩; simp_all
  · rintro rfl; simp [vec3]

/-- Gram matrix check for `G₃`. -/
theorem basis3_gram :
    ⟪basis3 0, basis3 0⟫_ℝ = 36 ∧ ⟪basis3 0, basis3 1⟫_ℝ = 12 ∧ ⟪basis3 0, basis3 2⟫_ℝ = -6 ∧
    ⟪basis3 1, basis3 1⟫_ℝ = 104 ∧ ⟪basis3 1, basis3 2⟫_ℝ = -2 ∧ ⟪basis3 2, basis3 2⟫_ℝ = 160001 := by
  have e0 : basis3 0 = vec3 (1, 0, 0) := by simp [vec3]
  have e1 : basis3 1 = vec3 (0, 1, 0) := by simp [vec3]
  have e2 : basis3 2 = vec3 (0, 0, 1) := by simp [vec3]
  simp only [e0, e1, e2, inner_vec3, ip3]
  norm_num

/-- Decidable finite-box verifier for membership in `Rel basis3`. -/
def boxCheck3 (v : Z3) : Bool :=
  ([-2, -1, 0, 1, 2] : List ℤ).all fun z0 =>
  ([-1, 0, 1] : List ℤ).all fun z1 =>
  ([-1, 0, 1] : List ℤ).all fun z2 =>
    if (z0 - v.1) % 2 == 0 && (z1 - v.2.1) % 2 == 0 && (z2 - v.2.2) % 2 == 0 &&
       q3 (z0, z1, z2) ≤ q3 v
    then (z0 == v.1 && z1 == v.2.1 && z2 == v.2.2) ||
         (z0 == -v.1 && z1 == -v.2.1 && z2 == -v.2.2)
    else true

lemma mem_rel3_of_boxCheck (v : Z3) (hv0 : v ≠ (0, 0, 0))
    (hbound : q3 v ≤ 160109) (heven : v.2.2 % 2 = 0 → q3 v ≤ 116)
    (hchk : boxCheck3 v = true) : vec3 v ∈ Rel basis3 := by
  rw [mem_rel_iff_unique_shortest]
  refine ⟨vec3_mem_lattice v, fun h => hv0 ((vec3_eq_zero_iff v).mp h), fun w hw hw0 hwv => ?_⟩
  obtain ⟨u, rfl⟩ := lattice3_surj hw
  have hsub_eq : vec3 v - (2 : ℝ) • vec3 u =
      vec3 (v.1 - 2 * u.1, v.2.1 - 2 * u.2.1, v.2.2 - 2 * u.2.2) := by
    simp only [vec3, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; module
  rw [hsub_eq, norm_sq_vec3, norm_sq_vec3]
  by_contra hle
  push Not at hle
  set z : Z3 := (v.1 - 2 * u.1, v.2.1 - 2 * u.2.1, v.2.2 - 2 * u.2.2)
  have hqz : q3 z ≤ q3 v := by exact_mod_cast hle
  have hzd := q3_decomp z
  have hz2_range : z.2.2 ∈ ([-1, 0, 1] : List ℤ) := by
    have hsq : z.2.2 ^ 2 ≤ 1 ^ 2 := by
      nlinarith only [hqz, hbound, hzd, sq_nonneg (6 * z.1 + 2 * z.2.1 - z.2.2), sq_nonneg z.2.1]
    have hb := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrem : (6 * z.1 + 2 * z.2.1 - z.2.2) ^ 2 + 100 * z.2.1 ^ 2 ≤ 116 := by
    by_cases hpar : z.2.2 = 0
    · have hv_even : v.2.2 % 2 = 0 := by dsimp [z] at hpar; omega
      have hb := heven hv_even
      have hz2sq : z.2.2 ^ 2 = 0 := by rw [hpar]; norm_num
      linarith
    · have hz2sq : z.2.2 ^ 2 = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2_range
        rcases hz2_range with h | h | h
        · rw [h]; norm_num
        · exact absurd h hpar
        · rw [h]; norm_num
      rw [hz2sq] at hzd; linarith
  have hz1_range : z.2.1 ∈ ([-1, 0, 1] : List ℤ) := by
    have hsq : z.2.1 ^ 2 ≤ 1 ^ 2 := by
      nlinarith only [hrem, sq_nonneg (6 * z.1 + 2 * z.2.1 - z.2.2)]
    have hb := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hz0_range : z.1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    have hsq : (6 * z.1 + 2 * z.2.1 - z.2.2) ^ 2 ≤ 11 ^ 2 := by
      nlinarith only [hrem, sq_nonneg z.2.1]
    have hlin := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    have hb1 : -1 ≤ z.2.1 ∧ z.2.1 ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1_range; omega
    have hb2 : -1 ≤ z.2.2 ∧ z.2.2 ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2_range; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  simp only [boxCheck3, List.all_eq_true] at hchk
  have hres := hchk z.1 hz0_range z.2.1 hz1_range z.2.2 hz2_range
  have hcond : (z.1 - v.1) % 2 = 0 ∧ (z.2.1 - v.2.1) % 2 = 0 ∧ (z.2.2 - v.2.2) % 2 = 0 ∧ q3 z ≤ q3 v :=
    ⟨by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [z]; omega, hqz⟩
  rw [if_pos (by simp [hcond])] at hres
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hres
  rcases hres with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
  · have hu0 : u = (0, 0, 0) := by
      rcases u with ⟨u0, u1, u2⟩; dsimp [z] at ha hb hc; simp_all
    exact hw0 ((vec3_eq_zero_iff u).mpr hu0)
  · have huv : u = v := by
      rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
      dsimp [z] at ha hb hc; simp_all; omega
    exact hwv (by rw [huv])

def rel3Pos : List Z3 :=
  [(-1, 0, -1), (-1, 0, 0), (-1, 1, -1), (-1, 1, 0), (0, -1, -1), (0, -1, 0), (0, 0, -1)]

def rel3Coords : List Z3 :=
  rel3Pos ++ rel3Pos.map fun v => (-v.1, -v.2.1, -v.2.2)

lemma rel3Pos_all_checked :
    rel3Pos.all (fun v =>
      (v != (0, 0, 0)) && (q3 v ≤ 160109) && (v.2.2 % 2 != 0 || q3 v ≤ 116) && boxCheck3 v) = true := by
  decide

lemma vec3_injective : Function.Injective vec3 := by
  intro x y hxy
  have hsub : vec3 (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2) = 0 := by
    rw [← vec3_sub, hxy, sub_self]
  have hz := (vec3_eq_zero_iff _).mp hsub
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  simp_all; omega

/-- Complete exact characterization of `Rel basis3` (all 14 vectors). -/
theorem rel3_exact : (rel_finite basis3).toFinset = (rel3Coords.map vec3).toFinset := by
  have hsub : (rel3Coords.map vec3).toFinset ⊆ (rel_finite basis3).toFinset := by
    intro x hx
    rw [(rel_finite basis3).mem_toFinset]
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv_mem, rfl⟩ := hx
    have hpos_mem : ∀ p ∈ rel3Pos, vec3 p ∈ Rel basis3 := by
      intro p hp
      have hc := (List.all_eq_true.mp rel3Pos_all_checked) p hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hp0, hpb⟩, hpe⟩, hchk⟩ := hc
      exact mem_rel3_of_boxCheck p hp0 hpb (fun he => hpe.resolve_left (by omega)) hchk
    simp only [rel3Coords, List.mem_append, List.mem_map] at hv_mem
    rcases hv_mem with hp | ⟨p, hp, rfl⟩
    · exact hpos_mem v hp
    · rw [← vec3_neg]; exact rel_neg_mem basis3 (hpos_mem p hp)
  have hnodup : rel3Coords.Nodup := by decide
  have hcard_rhs : (rel3Coords.map vec3).toFinset.card = 14 := by
    rw [List.toFinset_card_of_nodup (hnodup.map vec3_injective)]
    decide
  have hcard_lhs : (rel_finite basis3).toFinset.card ≤ 14 := by
    have := rel_card_le basis3
    norm_num at this
    exact this
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs]; exact hcard_lhs)).symm

/-- Exact `s = 3, k = 3` `argmin`-exit counter-witness. -/
theorem argmin_exit_witness_s3_k3 :
    let u : E3 := vec3 (-1, -1, 1)
    let vmin : E3 := vec3 (1, -1, 1)
    let vgauge : E3 := vec3 (-1, 0, 0)
    u ∈ Uk basis3 3 ∧
    ‖u‖ ^ 2 = 160181 ∧
    voronoiGauge basis3 (by norm_num) u = 3 ∧
    vmin ∈ Rel basis3 ∧
    ‖u - vmin‖ ^ 2 = 144 ∧
    (∀ r ∈ Rel basis3, r ≠ vmin → ‖u - vmin‖ ^ 2 < ‖u - r‖ ^ 2) ∧
    voronoiGauge basis3 (by norm_num) (u - vmin) = 4 ∧
    u - vmin ∉ Uk basis3 3 ∧
    vgauge ∈ Rel basis3 ∧
    2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = voronoiGauge basis3 (by norm_num) u ∧
    ‖u - vgauge‖ < ‖u‖ ∧
    u - vgauge ∈ Uk basis3 3 := by
  intro u vmin vgauge
  have hgauge_u : voronoiGauge basis3 (by norm_num) u = 3 := by
    refine le_antisymm ?_ ?_
    · rw [voronoiGauge_le_iff]
      intro r hr
      have hr' : r ∈ (rel3Coords.map vec3).toFinset := by
        rw [← rel3_exact]; exact (rel_finite basis3).mem_toFinset.mpr hr
      rw [List.mem_toFinset, List.mem_map] at hr'
      obtain ⟨c, hc, rfl⟩ := hr'
      dsimp only [u]; rw [inner_vec3, norm_sq_vec3]
      have hchk : rel3Coords.all (fun c => 2 * ip3 (-1, -1, 1) c ≤ 3 * q3 c) = true := by decide
      have := (List.all_eq_true.mp hchk) c hc
      exact_mod_cast (decide_eq_true_eq.mp this)
    · have hvg : vgauge ∈ Rel basis3 := by
        rw [← (rel_finite basis3).mem_toFinset, rel3_exact, List.mem_toFinset, List.mem_map]
        exact ⟨(-1, 0, 0), by decide, rfl⟩
      have hr := ratio_le_voronoiGauge basis3 (by norm_num) u hvg
      have hv : 2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = 3 := by
        dsimp only [u, vgauge]; rw [inner_vec3, norm_sq_vec3]; simp [ip3, q3]; norm_num
      linarith
  have hu_in : u ∈ Uk basis3 3 :=
    ⟨(mem_smul_closedVoronoi_iff_gauge basis3 (by norm_num) (by norm_num) u).mpr hgauge_u.le,
     vec3_mem_lattice (-1, -1, 1)⟩
  have hnu : ‖u‖ ^ 2 = 160181 := by dsimp [u]; rw [norm_sq_vec3]; simp [q3, ip3]
  have hvmin_rel : vmin ∈ Rel basis3 := by
    rw [← (rel_finite basis3).mem_toFinset, rel3_exact, List.mem_toFinset, List.mem_map]
    exact ⟨(1, -1, 1), by decide, rfl⟩
  have hvg_rel : vgauge ∈ Rel basis3 := by
    rw [← (rel_finite basis3).mem_toFinset, rel3_exact, List.mem_toFinset, List.mem_map]
    exact ⟨(-1, 0, 0), by decide, rfl⟩
  have hdmin_eq : u - vmin = vec3 (-2, 0, 0) := by dsimp [u, vmin]; rw [vec3_sub]; norm_num
  have hndmin : ‖u - vmin‖ ^ 2 = 144 := by rw [hdmin_eq, norm_sq_vec3]; simp [q3, ip3]
  have hargmin : ∀ r ∈ Rel basis3, r ≠ vmin → ‖u - vmin‖ ^ 2 < ‖u - r‖ ^ 2 := by
    intro r hr hrne
    have hr' : r ∈ (rel3Coords.map vec3).toFinset := by
      rw [← rel3_exact]; exact (rel_finite basis3).mem_toFinset.mpr hr
    rw [List.mem_toFinset, List.mem_map] at hr'
    obtain ⟨c, hc, rfl⟩ := hr'
    have hcne : c ≠ (1, -1, 1) := fun h => hrne (by rw [h])
    rw [hndmin]; dsimp [u]; rw [vec3_sub, norm_sq_vec3]
    have hchk : rel3Coords.all (fun c =>
      c == (1, -1, 1) || 144 < q3 (-1 - c.1, -1 - c.2.1, 1 - c.2.2)) = true := by decide
    have := (List.all_eq_true.mp hchk) c hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact_mod_cast (this.resolve_left hcne)
  have hgauge_dmin : voronoiGauge basis3 (by norm_num) (u - vmin) = 4 := by
    refine le_antisymm ?_ ?_
    · rw [voronoiGauge_le_iff]
      intro r hr
      have hr' : r ∈ (rel3Coords.map vec3).toFinset := by
        rw [← rel3_exact]; exact (rel_finite basis3).mem_toFinset.mpr hr
      rw [List.mem_toFinset, List.mem_map] at hr'
      obtain ⟨c, hc, rfl⟩ := hr'
      rw [hdmin_eq, inner_vec3, norm_sq_vec3]
      have hchk : rel3Coords.all (fun c => 2 * ip3 (-2, 0, 0) c ≤ 4 * q3 c) = true := by decide
      have := (List.all_eq_true.mp hchk) c hc
      exact_mod_cast (decide_eq_true_eq.mp this)
    · have hr := ratio_le_voronoiGauge basis3 (by norm_num) (u - vmin) hvg_rel
      have hv : 2 * ⟪u - vmin, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = 4 := by
        rw [hdmin_eq]; dsimp [vgauge]; rw [inner_vec3, norm_sq_vec3]; simp [ip3, q3]; norm_num
      linarith
  have hdmin_not_in : u - vmin ∉ Uk basis3 3 := by
    intro h
    have := (mem_smul_closedVoronoi_iff_gauge basis3 (by norm_num) (by norm_num) (u - vmin)).mp h.1
    linarith
  have hvg_max : 2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = voronoiGauge basis3 (by norm_num) u := by
    rw [hgauge_u]; dsimp [u, vgauge]; rw [inner_vec3, norm_sq_vec3]; simp [ip3, q3]; norm_num
  have hdesc := voronoi_gauge_descent basis3 (by norm_num) u (by linarith) hvg_rel hvg_max
  have hdg_in : u - vgauge ∈ Uk basis3 3 :=
    ⟨(mem_smul_closedVoronoi_iff_gauge basis3 (by norm_num) (by norm_num) (u - vgauge)).mpr
      (by linarith [hdesc.2.2.2, hgauge_u]),
     (lattice basis3).sub_mem hu_in.2 hvg_rel.1⟩
  exact ⟨hu_in, hnu, hgauge_u, hvmin_rel, hndmin, hargmin, hgauge_dmin, hdmin_not_in,
    hvg_rel, hvg_max, hdesc.2.2.1, hdg_in⟩

/-! ### 3. `s = 4, k = 4` `argmin`-Exit Counter-Witness -/

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Z4 := ℤ × ℤ × ℤ × ℤ

/-- Integer Gram quadratic form for
`G₄ = [[272, 56, 12, -104], [56, 461, 185, -18], [12, 185, 674, 8], [-104, -18, 8, 10040]]`. -/
def ip4 (x y : Z4) : ℤ :=
  272 * x.1 * y.1 + 461 * x.2.1 * y.2.1 + 674 * x.2.2.1 * y.2.2.1 + 10040 * x.2.2.2 * y.2.2.2 +
  56 * (x.1 * y.2.1 + x.2.1 * y.1) +
  12 * (x.1 * y.2.2.1 + x.2.2.1 * y.1) -
  104 * (x.1 * y.2.2.2 + x.2.2.2 * y.1) +
  185 * (x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1) -
  18 * (x.2.1 * y.2.2.2 + x.2.2.2 * y.2.1) +
  8 * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1)

def q4 (x : Z4) : ℤ := ip4 x x

lemma q4_decomp (x : Z4) :
    129897 * q4 x =
      7641 * (68 * x.1 + 14 * x.2.1 + 3 * x.2.2.1 - 26 * x.2.2.2) ^ 2 +
      (7641 * x.2.1 + 3103 * x.2.2.1 + 58 * x.2.2.2) ^ 2 +
      6800 * (107 * x.2.2.1 + 2 * x.2.2.2) ^ 2 +
      1298970000 * x.2.2.2 ^ 2 := by
  simp only [q4, ip4]; ring

private def s0 : ℝ := Real.sqrt 272
private def s1 : ℝ := Real.sqrt (7641 / 17)
private def s2 : ℝ := Real.sqrt (4579600 / 7641)

private lemma s0_sq : s0 ^ 2 = 272 := Real.sq_sqrt (by norm_num)
private lemma s1_sq : s1 ^ 2 = 7641 / 17 := Real.sq_sqrt (by norm_num)
private lemma s2_sq : s2 ^ 2 = 4579600 / 7641 := Real.sq_sqrt (by norm_num)
private lemma s0_pos : 0 < s0 := Real.sqrt_pos.mpr (by norm_num)
private lemma s1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num)
private lemma s2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)

def b4Vec : Fin 4 → E4
  | 0 => WithLp.toLp 2 ![s0, 0, 0, 0]
  | 1 => WithLp.toLp 2 ![7 / 34 * s0, s1, 0, 0]
  | 2 => WithLp.toLp 2 ![3 / 68 * s0, 3103 / 7641 * s1, s2, 0]
  | 3 => WithLp.toLp 2 ![-13 / 34 * s0, 58 / 7641 * s1, 2 / 107 * s2, 100]

lemma b4Vec_linearIndependent : LinearIndependent ℝ b4Vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h3 : 100 * c 3 = 0 := by
    have := congrArg (fun x : E4 => x 3) hc
    simp [Fin.sum_univ_four, b4Vec] at this
    linarith
  have hc3 : c 3 = 0 := by linarith
  have hc2 : c 2 = 0 := by
    have := congrArg (fun x : E4 => x 2) hc
    simp [Fin.sum_univ_four, b4Vec, hc3] at this
    exact this.resolve_right s2_pos.ne'
  have hc1 : c 1 = 0 := by
    have := congrArg (fun x : E4 => x 1) hc
    simp [Fin.sum_univ_four, b4Vec, hc2, hc3] at this
    exact this.resolve_right s1_pos.ne'
  have hc0 : c 0 = 0 := by
    have := congrArg (fun x : E4 => x 0) hc
    simp [Fin.sum_univ_four, b4Vec, hc1, hc2, hc3] at this
    exact this.resolve_right s0_pos.ne'
  intro i
  fin_cases i <;> assumption

/-- Full-rank basis for the `s = 4, k = 4` witness lattice. -/
def basis4 : Module.Basis (Fin 4) ℝ E4 :=
  basisOfLinearIndependentOfCardEqFinrank b4Vec_linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

lemma basis4_apply (i : Fin 4) : basis4 i = b4Vec i := by
  simp [basis4]

/-- Embed integer coordinates `z ∈ ℤ⁴` into `lattice basis4`. -/
def vec4 (z : Z4) : E4 :=
  (z.1 : ℝ) • basis4 0 + (z.2.1 : ℝ) • basis4 1 +
  (z.2.2.1 : ℝ) • basis4 2 + (z.2.2.2 : ℝ) • basis4 3

lemma vec4_mem_lattice (z : Z4) : vec4 z ∈ lattice basis4 := by
  have h : vec4 z = z.1 • basis4 0 + z.2.1 • basis4 1 + z.2.2.1 • basis4 2 + z.2.2.2 • basis4 3 := by
    simp [vec4, Int.cast_smul_eq_zsmul ℝ]
  rw [h]
  exact (lattice basis4).add_mem
    ((lattice basis4).add_mem
      ((lattice basis4).add_mem
        ((lattice basis4).smul_mem z.1 (Submodule.subset_span ⟨0, rfl⟩))
        ((lattice basis4).smul_mem z.2.1 (Submodule.subset_span ⟨1, rfl⟩)))
      ((lattice basis4).smul_mem z.2.2.1 (Submodule.subset_span ⟨2, rfl⟩)))
    ((lattice basis4).smul_mem z.2.2.2 (Submodule.subset_span ⟨3, rfl⟩))

lemma lattice4_surj {w : E4} (hw : w ∈ lattice basis4) : ∃ z : Z4, vec4 z = w := by
  refine ⟨(intCoord basis4 w 0, intCoord basis4 w 1, intCoord basis4 w 2, intCoord basis4 w 3), ?_⟩
  have := basis4.sum_repr w
  rw [Fin.sum_univ_four] at this
  simp only [vec4, intCoord_cast_eq basis4 hw]
  exact this

lemma inner_vec4 (x y : Z4) : ⟪vec4 x, vec4 y⟫_ℝ = (ip4 x y : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vec4, basis4_apply, b4Vec, dotProduct, Fin.sum_univ_four, ip4]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  have h0 : s0 * s0 = 272 := by rw [← sq]; exact s0_sq
  have h1 : s1 * s1 = 7641 / 17 := by rw [← sq]; exact s1_sq
  have h2 : s2 * s2 = 4579600 / 7641 := by rw [← sq]; exact s2_sq
  calc _ = (x.1 : ℝ) * y.1 * (s0 * s0)
        + (7 / 34 * ((x.1 : ℝ) * y.2.1 + x.2.1 * y.1) + 49 / 1156 * ((x.2.1 : ℝ) * y.2.1)) * (s0 * s0)
        + (x.2.1 : ℝ) * y.2.1 * (s1 * s1)
        + (3 / 68 * ((x.1 : ℝ) * y.2.2.1 + x.2.2.1 * y.1)
          + 21 / 2312 * ((x.2.1 : ℝ) * y.2.2.1 + x.2.2.1 * y.2.1)
          + 9 / 4624 * ((x.2.2.1 : ℝ) * y.2.2.1)) * (s0 * s0)
        + (3103 / 7641 * ((x.2.1 : ℝ) * y.2.2.1 + x.2.2.1 * y.2.1)
          + (3103 / 7641) ^ 2 * ((x.2.2.1 : ℝ) * y.2.2.1)) * (s1 * s1)
        + (x.2.2.1 : ℝ) * y.2.2.1 * (s2 * s2)
        + (-13 / 34 * ((x.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.1)
          + (-91 / 1156) * ((x.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.1)
          + (-39 / 2312) * ((x.2.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.2.1)
          + 169 / 1156 * ((x.2.2.2 : ℝ) * y.2.2.2)) * (s0 * s0)
        + (58 / 7641 * ((x.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.1)
          + (3103 * 58 / (7641 * 7641)) * ((x.2.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.2.1)
          + (58 / 7641) ^ 2 * ((x.2.2.2 : ℝ) * y.2.2.2)) * (s1 * s1)
        + (2 / 107 * ((x.2.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.2.1)
          + (2 / 107) ^ 2 * ((x.2.2.2 : ℝ) * y.2.2.2)) * (s2 * s2)
        + 10000 * ((x.2.2.2 : ℝ) * y.2.2.2) := by ring
    _ = _ := by rw [h0, h1, h2]; ring

lemma norm_sq_vec4 (x : Z4) : ‖vec4 x‖ ^ 2 = (q4 x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_vec4, q4]

lemma vec4_sub (x y : Z4) :
    vec4 x - vec4 y = vec4 (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2) := by
  simp only [vec4, Int.cast_sub]; module

lemma vec4_neg (x : Z4) : -vec4 x = vec4 (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2) := by
  simp only [vec4, Int.cast_neg]; module

lemma vec4_eq_zero_iff (x : Z4) : vec4 x = 0 ↔ x = (0, 0, 0, 0) := by
  constructor
  · intro h
    have hq : (q4 x : ℝ) = 0 := by rw [← norm_sq_vec4, h, norm_zero]; norm_num
    have hqz : q4 x = 0 := by exact_mod_cast hq
    have hd := q4_decomp x
    rw [hqz, mul_zero] at hd
    have hs0 : 0 ≤ (68 * x.1 + 14 * x.2.1 + 3 * x.2.2.1 - 26 * x.2.2.2) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (7641 * x.2.1 + 3103 * x.2.2.1 + 58 * x.2.2.2) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (107 * x.2.2.1 + 2 * x.2.2.2) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ x.2.2.2 ^ 2 := sq_nonneg _
    have h3 : x.2.2.2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h2 : x.2.2.1 = 0 := by
      have hsq : (107 * x.2.2.1 + 2 * x.2.2.2) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.mp hsq
      omega
    have h1 : x.2.1 = 0 := by
      have hsq : (7641 * x.2.1 + 3103 * x.2.2.1 + 58 * x.2.2.2) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.mp hsq
      omega
    have h0 : x.1 = 0 := by
      have hsq : (68 * x.1 + 14 * x.2.1 + 3 * x.2.2.1 - 26 * x.2.2.2) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.mp hsq
      omega
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  · rintro rfl; simp [vec4]

lemma vec4_injective : Function.Injective vec4 := by
  intro x y hxy
  have hsub : vec4 (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2) = 0 := by
    rw [← vec4_sub, hxy, sub_self]
  have hz := (vec4_eq_zero_iff _).mp hsub
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  simp only [Prod.mk.injEq] at hz ⊢
  omega

/-- Gram matrix check for `G₄`. -/
theorem basis4_gram :
    ⟪basis4 0, basis4 0⟫_ℝ = 272 ∧ ⟪basis4 0, basis4 1⟫_ℝ = 56 ∧
    ⟪basis4 0, basis4 2⟫_ℝ = 12 ∧ ⟪basis4 0, basis4 3⟫_ℝ = -104 ∧
    ⟪basis4 1, basis4 1⟫_ℝ = 461 ∧ ⟪basis4 1, basis4 2⟫_ℝ = 185 ∧
    ⟪basis4 1, basis4 3⟫_ℝ = -18 ∧ ⟪basis4 2, basis4 2⟫_ℝ = 674 ∧
    ⟪basis4 2, basis4 3⟫_ℝ = 8 ∧ ⟪basis4 3, basis4 3⟫_ℝ = 10040 := by
  have e0 : basis4 0 = vec4 (1, 0, 0, 0) := by simp [vec4]
  have e1 : basis4 1 = vec4 (0, 1, 0, 0) := by simp [vec4]
  have e2 : basis4 2 = vec4 (0, 0, 1, 0) := by simp [vec4]
  have e3 : basis4 3 = vec4 (0, 0, 0, 1) := by simp [vec4]
  simp only [e0, e1, e2, e3, inner_vec4, ip4]
  norm_num

/-- Decidable finite-box verifier for membership in `Rel basis4`. -/
def boxCheck4 (v : Z4) : Bool :=
  ([-2, -1, 0, 1, 2] : List ℤ).all fun z0 =>
  ([-1, 0, 1] : List ℤ).all fun z1 =>
  ([-1, 0, 1] : List ℤ).all fun z2 =>
  ([-1, 0, 1] : List ℤ).all fun z3 =>
    if (z0 - v.1) % 2 == 0 && (z1 - v.2.1) % 2 == 0 &&
       (z2 - v.2.2.1) % 2 == 0 && (z3 - v.2.2.2) % 2 == 0 &&
       q4 (z0, z1, z2, z3) ≤ q4 v
    then (z0 == v.1 && z1 == v.2.1 && z2 == v.2.2.1 && z3 == v.2.2.2) ||
         (z0 == -v.1 && z1 == -v.2.1 && z2 == -v.2.2.1 && z3 == -v.2.2.2)
    else true

lemma mem_rel4_of_boxCheck (v : Z4) (hv0 : v ≠ (0, 0, 0, 0))
    (hbound : q4 v ≤ 10833) (heven : v.2.2.2 % 2 = 0 → q4 v ≤ 949)
    (hchk : boxCheck4 v = true) : vec4 v ∈ Rel basis4 := by
  rw [mem_rel_iff_unique_shortest]
  refine ⟨vec4_mem_lattice v, fun h => hv0 ((vec4_eq_zero_iff v).mp h), fun w hw hw0 hwv => ?_⟩
  obtain ⟨u, rfl⟩ := lattice4_surj hw
  have hsub_eq : vec4 v - (2 : ℝ) • vec4 u =
      vec4 (v.1 - 2 * u.1, v.2.1 - 2 * u.2.1, v.2.2.1 - 2 * u.2.2.1, v.2.2.2 - 2 * u.2.2.2) := by
    simp only [vec4, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; module
  rw [hsub_eq, norm_sq_vec4, norm_sq_vec4]
  by_contra hle
  push Not at hle
  set z : Z4 := (v.1 - 2 * u.1, v.2.1 - 2 * u.2.1, v.2.2.1 - 2 * u.2.2.1, v.2.2.2 - 2 * u.2.2.2)
  have hqz : q4 z ≤ q4 v := by exact_mod_cast hle
  have hzd := q4_decomp z
  have hs0 : 0 ≤ (68 * z.1 + 14 * z.2.1 + 3 * z.2.2.1 - 26 * z.2.2.2) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ (7641 * z.2.1 + 3103 * z.2.2.1 + 58 * z.2.2.2) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (107 * z.2.2.1 + 2 * z.2.2.2) ^ 2 := sq_nonneg _
  have hz3_b : -1 ≤ z.2.2.2 ∧ z.2.2.2 ≤ 1 := by
    have hsq : z.2.2.2 ^ 2 ≤ 1 ^ 2 := by
      have h1 : 1298970000 * z.2.2.2 ^ 2 ≤ 129897 * 10833 := by linarith
      omega
    exact abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
  have hz3_range : z.2.2.2 ∈ ([-1, 0, 1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrem : 7641 * (68 * z.1 + 14 * z.2.1 + 3 * z.2.2.1 - 26 * z.2.2.2) ^ 2 +
      (7641 * z.2.1 + 3103 * z.2.2.1 + 58 * z.2.2.2) ^ 2 +
      6800 * (107 * z.2.2.1 + 2 * z.2.2.2) ^ 2 ≤ 129897 * 949 := by
    by_cases hpar : z.2.2.2 = 0
    · have hv_even : v.2.2.2 % 2 = 0 := by dsimp [z] at hpar; omega
      have hb := heven hv_even
      have hz3sq : z.2.2.2 ^ 2 = 0 := by rw [hpar]; norm_num
      linarith
    · have hz3sq : z.2.2.2 ^ 2 = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz3_range
        rcases hz3_range with h | h | h
        · rw [h]; norm_num
        · exact absurd h hpar
        · rw [h]; norm_num
      linarith
  have hz2_b : -1 ≤ z.2.2.1 ∧ z.2.2.1 ≤ 1 := by
    have hsq : (107 * z.2.2.1 + 2 * z.2.2.2) ^ 2 ≤ 135 ^ 2 := by
      have : 6800 * (107 * z.2.2.1 + 2 * z.2.2.2) ^ 2 ≤ 129897 * 949 := by linarith
      omega
    have h2' := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    omega
  have hz2_range : z.2.2.1 ∈ ([-1, 0, 1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hz1_b : -1 ≤ z.2.1 ∧ z.2.1 ≤ 1 := by
    have hsq : (7641 * z.2.1 + 3103 * z.2.2.1 + 58 * z.2.2.2) ^ 2 ≤ 11103 ^ 2 := by
      have : (7641 * z.2.1 + 3103 * z.2.2.1 + 58 * z.2.2.2) ^ 2 ≤ 129897 * 949 := by linarith
      omega
    have h1' := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    omega
  have hz1_range : z.2.1 ∈ ([-1, 0, 1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hz0_b : -2 ≤ z.1 ∧ z.1 ≤ 2 := by
    have hsq : (68 * z.1 + 14 * z.2.1 + 3 * z.2.2.1 - 26 * z.2.2.2) ^ 2 ≤ 128 ^ 2 := by
      have : 7641 * (68 * z.1 + 14 * z.2.1 + 3 * z.2.2.1 - 26 * z.2.2.2) ^ 2 ≤ 129897 * 949 := by
        linarith
      omega
    have h0' := abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))
    omega
  have hz0_range : z.1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  simp only [boxCheck4, List.all_eq_true] at hchk
  have hres := hchk z.1 hz0_range z.2.1 hz1_range z.2.2.1 hz2_range z.2.2.2 hz3_range
  have hcond : (z.1 - v.1) % 2 = 0 ∧ (z.2.1 - v.2.1) % 2 = 0 ∧
      (z.2.2.1 - v.2.2.1) % 2 = 0 ∧ (z.2.2.2 - v.2.2.2) % 2 = 0 ∧ q4 z ≤ q4 v :=
    ⟨by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [z]; omega, hqz⟩
  rw [if_pos (by simp [hcond])] at hres
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hres
  rcases hres with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ | ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  · have hu0 : u = (0, 0, 0, 0) := by
      rcases u with ⟨u0, u1, u2, u3⟩; dsimp [z] at ha hb hc hd; simp_all
    exact hw0 ((vec4_eq_zero_iff u).mpr hu0)
  · have huv : u = v := by
      rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩
      dsimp [z] at ha hb hc hd; simp_all; omega
    exact hwv (by rw [huv])

def rel4Pos : List Z4 :=
  [(-1, 0, 0, -1), (-1, 0, 0, 0), (-1, 0, 1, -1), (-1, 0, 1, 0), (-1, 1, -1, -1),
   (-1, 1, -1, 0), (-1, 1, 0, -1), (-1, 1, 0, 0), (0, -1, 0, -1), (0, -1, 0, 0),
   (0, -1, 1, -1), (0, -1, 1, 0), (0, 0, -1, 0), (0, 0, -1, 1), (0, 0, 0, -1)]

def rel4Coords : List Z4 :=
  rel4Pos ++ rel4Pos.map fun v => (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

lemma rel4Pos_all_checked :
    rel4Pos.all (fun v =>
      (v != (0, 0, 0, 0)) && (q4 v ≤ 10833) && (v.2.2.2 % 2 != 0 || q4 v ≤ 949) && boxCheck4 v) = true := by
  decide

/-- Complete exact characterization of `Rel basis4` (all 30 vectors). -/
theorem rel4_exact : (rel_finite basis4).toFinset = (rel4Coords.map vec4).toFinset := by
  have hsub : (rel4Coords.map vec4).toFinset ⊆ (rel_finite basis4).toFinset := by
    intro x hx
    rw [(rel_finite basis4).mem_toFinset]
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv_mem, rfl⟩ := hx
    have hpos_mem : ∀ p ∈ rel4Pos, vec4 p ∈ Rel basis4 := by
      intro p hp
      have hc := (List.all_eq_true.mp rel4Pos_all_checked) p hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hp0, hpb⟩, hpe⟩, hchk⟩ := hc
      exact mem_rel4_of_boxCheck p hp0 hpb (fun he => hpe.resolve_left (by omega)) hchk
    simp only [rel4Coords, List.mem_append, List.mem_map] at hv_mem
    rcases hv_mem with hp | ⟨p, hp, rfl⟩
    · exact hpos_mem v hp
    · rw [← vec4_neg]; exact rel_neg_mem basis4 (hpos_mem p hp)
  have hnodup : rel4Coords.Nodup := by decide
  have hcard_rhs : (rel4Coords.map vec4).toFinset.card = 30 := by
    rw [List.toFinset_card_of_nodup (hnodup.map vec4_injective)]
    decide
  have hcard_lhs : (rel_finite basis4).toFinset.card ≤ 30 := by
    have := rel_card_le basis4
    norm_num at this
    exact this
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs]; exact hcard_lhs)).symm

/-- Exact `s = 4, k = 4` `argmin`-exit counter-witness. -/
theorem argmin_exit_witness_s4_k4 :
    let u : E4 := vec4 (2, 1, 1, 1)
    let vmin : E4 := vec4 (0, 1, 0, 1)
    let vgauge : E4 := vec4 (1, 0, 0, 0)
    u ∈ Uk basis4 4 ∧
    u ∈ UkOpen basis4 4 ∧
    ‖u‖ ^ 2 = 12469 ∧
    voronoiGauge basis4 (by norm_num) u = 127 / 34 ∧
    vmin ∈ Rel basis4 ∧
    u - vmin = vec4 (2, 0, 1, 0) ∧
    ‖u - vmin‖ ^ 2 = 1810 ∧
    (∀ r ∈ Rel basis4, r ≠ vmin → ‖u - vmin‖ ^ 2 < ‖u - r‖ ^ 2) ∧
    ⟪vmin, vgauge⟫_ℝ = -48 ∧
    voronoiGauge basis4 (by norm_num) (u - vmin) = 139 / 34 ∧
    u - vmin ∉ Uk basis4 4 ∧
    vgauge ∈ Rel basis4 ∧
    2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = voronoiGauge basis4 (by norm_num) u ∧
    u - vgauge = vec4 (1, 1, 1, 1) ∧
    ‖u - vgauge‖ ^ 2 = 11725 ∧
    voronoiGauge basis4 (by norm_num) (u - vgauge) = 1368 / 461 ∧
    u - vgauge ∈ Uk basis4 4 := by
  intro u vmin vgauge
  have hvg_rel : vgauge ∈ Rel basis4 := by
    rw [← (rel_finite basis4).mem_toFinset, rel4_exact, List.mem_toFinset, List.mem_map]
    exact ⟨(1, 0, 0, 0), by decide, rfl⟩
  have hvmin_rel : vmin ∈ Rel basis4 := by
    rw [← (rel_finite basis4).mem_toFinset, rel4_exact, List.mem_toFinset, List.mem_map]
    exact ⟨(0, 1, 0, 1), by decide, rfl⟩
  have hgauge_u : voronoiGauge basis4 (by norm_num) u = 127 / 34 := by
    refine le_antisymm ?_ ?_
    · rw [voronoiGauge_le_iff]
      intro r hr
      have hr' : r ∈ (rel4Coords.map vec4).toFinset := by
        rw [← rel4_exact]; exact (rel_finite basis4).mem_toFinset.mpr hr
      rw [List.mem_toFinset, List.mem_map] at hr'
      obtain ⟨c, hc, rfl⟩ := hr'
      dsimp only [u]; rw [inner_vec4, norm_sq_vec4]
      have hchk : rel4Coords.all (fun c => 34 * (2 * ip4 (2, 1, 1, 1) c) ≤ 127 * q4 c) = true := by
        decide
      have hi : 34 * (2 * ip4 (2, 1, 1, 1) c) ≤ 127 * q4 c :=
        decide_eq_true_eq.mp ((List.all_eq_true.mp hchk) c hc)
      have hr_ineq : (34 : ℝ) * (2 * (ip4 (2, 1, 1, 1) c : ℝ)) ≤ 127 * (q4 c : ℝ) := by
        exact_mod_cast hi
      linarith
    · have hr := ratio_le_voronoiGauge basis4 (by norm_num) u hvg_rel
      have hv : 2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = 127 / 34 := by
        dsimp only [u, vgauge]; rw [inner_vec4, norm_sq_vec4]; simp [ip4, q4]; norm_num
      linarith
  have hu_open : u ∈ UkOpen basis4 4 :=
    ⟨(mem_smul_openVoronoi_iff_gauge basis4 (by norm_num) (by norm_num) u).mpr
      (by rw [hgauge_u]; norm_num),
     vec4_mem_lattice (2, 1, 1, 1)⟩
  have hu_in : u ∈ Uk basis4 4 :=
    ⟨(mem_smul_closedVoronoi_iff_gauge basis4 (by norm_num) (by norm_num) u).mpr
      (by rw [hgauge_u]; norm_num),
     vec4_mem_lattice (2, 1, 1, 1)⟩
  have hnu : ‖u‖ ^ 2 = 12469 := by dsimp [u]; rw [norm_sq_vec4]; simp [q4, ip4]
  have hdmin_eq : u - vmin = vec4 (2, 0, 1, 0) := by dsimp [u, vmin]; rw [vec4_sub]; norm_num
  have hndmin : ‖u - vmin‖ ^ 2 = 1810 := by rw [hdmin_eq, norm_sq_vec4]; simp [q4, ip4]
  have hargmin : ∀ r ∈ Rel basis4, r ≠ vmin → ‖u - vmin‖ ^ 2 < ‖u - r‖ ^ 2 := by
    intro r hr hrne
    have hr' : r ∈ (rel4Coords.map vec4).toFinset := by
      rw [← rel4_exact]; exact (rel_finite basis4).mem_toFinset.mpr hr
    rw [List.mem_toFinset, List.mem_map] at hr'
    obtain ⟨c, hc, rfl⟩ := hr'
    have hcne : c ≠ (0, 1, 0, 1) := fun h => hrne (by rw [h])
    rw [hndmin]; dsimp [u]; rw [vec4_sub, norm_sq_vec4]
    have hchk : rel4Coords.all (fun c =>
      c == (0, 1, 0, 1) || 1810 < q4 (2 - c.1, 1 - c.2.1, 1 - c.2.2.1, 1 - c.2.2.2)) = true := by
      decide
    have := (List.all_eq_true.mp hchk) c hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact_mod_cast (this.resolve_left hcne)
  have hip_vw : ⟪vmin, vgauge⟫_ℝ = -48 := by
    dsimp [vmin, vgauge]; rw [inner_vec4]; simp [ip4]
  have hgauge_dmin : voronoiGauge basis4 (by norm_num) (u - vmin) = 139 / 34 := by
    refine le_antisymm ?_ ?_
    · rw [voronoiGauge_le_iff]
      intro r hr
      have hr' : r ∈ (rel4Coords.map vec4).toFinset := by
        rw [← rel4_exact]; exact (rel_finite basis4).mem_toFinset.mpr hr
      rw [List.mem_toFinset, List.mem_map] at hr'
      obtain ⟨c, hc, rfl⟩ := hr'
      rw [hdmin_eq, inner_vec4, norm_sq_vec4]
      have hchk : rel4Coords.all (fun c => 34 * (2 * ip4 (2, 0, 1, 0) c) ≤ 139 * q4 c) = true := by
        decide
      have hi : 34 * (2 * ip4 (2, 0, 1, 0) c) ≤ 139 * q4 c :=
        decide_eq_true_eq.mp ((List.all_eq_true.mp hchk) c hc)
      have hr_ineq : (34 : ℝ) * (2 * (ip4 (2, 0, 1, 0) c : ℝ)) ≤ 139 * (q4 c : ℝ) := by
        exact_mod_cast hi
      linarith
    · have hr := ratio_le_voronoiGauge basis4 (by norm_num) (u - vmin) hvg_rel
      have hv : 2 * ⟪u - vmin, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = 139 / 34 := by
        rw [hdmin_eq]; dsimp [vgauge]; rw [inner_vec4, norm_sq_vec4]; simp [ip4, q4]; norm_num
      linarith
  have hdmin_not_in : u - vmin ∉ Uk basis4 4 := by
    intro h
    have := (mem_smul_closedVoronoi_iff_gauge basis4 (by norm_num) (by norm_num) (u - vmin)).mp h.1
    linarith
  have hvg_max : 2 * ⟪u, vgauge⟫_ℝ / ‖vgauge‖ ^ 2 = voronoiGauge basis4 (by norm_num) u := by
    rw [hgauge_u]; dsimp [u, vgauge]; rw [inner_vec4, norm_sq_vec4]; simp [ip4, q4]; norm_num
  have hdg_eq : u - vgauge = vec4 (1, 1, 1, 1) := by dsimp [u, vgauge]; rw [vec4_sub]; norm_num
  have hndg : ‖u - vgauge‖ ^ 2 = 11725 := by rw [hdg_eq, norm_sq_vec4]; simp [q4, ip4]
  have hgauge_dg : voronoiGauge basis4 (by norm_num) (u - vgauge) = 1368 / 461 := by
    refine le_antisymm ?_ ?_
    · rw [voronoiGauge_le_iff]
      intro r hr
      have hr' : r ∈ (rel4Coords.map vec4).toFinset := by
        rw [← rel4_exact]; exact (rel_finite basis4).mem_toFinset.mpr hr
      rw [List.mem_toFinset, List.mem_map] at hr'
      obtain ⟨c, hc, rfl⟩ := hr'
      rw [hdg_eq, inner_vec4, norm_sq_vec4]
      have hchk : rel4Coords.all (fun c => 461 * (2 * ip4 (1, 1, 1, 1) c) ≤ 1368 * q4 c) = true := by
        decide
      have hi : 461 * (2 * ip4 (1, 1, 1, 1) c) ≤ 1368 * q4 c :=
        decide_eq_true_eq.mp ((List.all_eq_true.mp hchk) c hc)
      have hr_ineq : (461 : ℝ) * (2 * (ip4 (1, 1, 1, 1) c : ℝ)) ≤ 1368 * (q4 c : ℝ) := by
        exact_mod_cast hi
      linarith
    · have hw : vec4 (0, 1, 0, 0) ∈ Rel basis4 := by
        rw [← (rel_finite basis4).mem_toFinset, rel4_exact, List.mem_toFinset, List.mem_map]
        exact ⟨(0, 1, 0, 0), by decide, rfl⟩
      have hr := ratio_le_voronoiGauge basis4 (by norm_num) (u - vgauge) hw
      have hv : 2 * ⟪u - vgauge, vec4 (0, 1, 0, 0)⟫_ℝ / ‖vec4 (0, 1, 0, 0)‖ ^ 2 = 1368 / 461 := by
        rw [hdg_eq, inner_vec4, norm_sq_vec4]; simp [ip4, q4]; norm_num
      linarith
  have hdg_in : u - vgauge ∈ Uk basis4 4 :=
    ⟨(mem_smul_closedVoronoi_iff_gauge basis4 (by norm_num) (by norm_num) (u - vgauge)).mpr
      (by rw [hgauge_dg]; norm_num),
     (lattice basis4).sub_mem hu_in.2 hvg_rel.1⟩
  exact ⟨hu_in, hu_open, hnu, hgauge_u, hvmin_rel, hdmin_eq, hndmin, hargmin,
    hip_vw, hgauge_dmin, hdmin_not_in, hvg_rel, hvg_max, hdg_eq, hndg, hgauge_dg, hdg_in⟩

end VoronoiGauge.Witnesses
