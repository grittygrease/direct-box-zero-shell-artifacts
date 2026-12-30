/-
  ShiftedVoronoi6sAndChoiceC.lean — Zero-Import Lean 4.36.0 Formalization
  Proves Carbon 5C's core theorems with 0 sorry, 0 admit, 0 axiom, 0 native_decide, 0 unsafe:
  1. Theorem 1.1: Exact 2-stage shifted Voronoi halving inclusions U_2(t) ⊆ v_0 + U_3(0),
     U_4(t) ⊆ L_2(t) + 2 U_3(0), and -d * ‖u‖_G^2 ≤ ⟨d*v_1 - tNum, u⟩_G ≤ 0.
  2. Theorem 1.3: Arbitrary tie-breaking norm-descent coset coverage steps for Stages 1 & 2.
  3. Theorem 2.1: Exact w_±-free Choice-C phase identity (0 axioms).
  4. Theorem 2.2(3): Intra-parity uniqueness gap ‖d*(n_0 + 2k) + αNum‖^2 ≥ ‖d*n_0 + αNum‖^2 + 2 d^2 ‖k‖^2.
-/

namespace ShiftedVoronoi6sAndChoiceC

/-- Symmetric positive-definite bilinear form on `Int^s` (scaled by `den > 0`). -/
structure SymForm (s : Nat) where
  ip : (Fin s → Int) → (Fin s → Int) → Int
  ip_symm : ∀ x y, ip x y = ip y x
  ip_add_left : ∀ x y z, ip (fun i => x i + y i) z = ip x z + ip y z
  ip_sub_left : ∀ x y z, ip (fun i => x i - y i) z = ip x z - ip y z
  ip_smul_left : ∀ (c : Int) x y, ip (fun i => c * x i) y = c * ip x y
  ip_neg_left : ∀ x y, ip (fun i => -x i) y = -ip x y
  ip_nonneg : ∀ x, 0 ≤ ip x x
  ip_pos_of_ne : ∀ x, x ≠ (fun _ => 0) → 0 < ip x x

private theorem int_sub_rc (a b c : Int) : a - b - c = a - c - b := by omega

private theorem mul_shift (d k : Int) (v t x : Int) :
    d * (v - k * x) - t = (d * v - t) - (k * d) * x := by
  rw [Int.mul_sub, int_sub_rc, ← Int.mul_assoc, Int.mul_comm d k]

namespace SymForm

variable {s : Nat} (G : SymForm s)

def normSq (x : Fin s → Int) : Int := G.ip x x

theorem ip_add_right (x y z : Fin s → Int) :
    G.ip x (fun i => y i + z i) = G.ip x y + G.ip x z := by
  rw [G.ip_symm, G.ip_add_left, G.ip_symm y x, G.ip_symm z x]

theorem ip_sub_right (x y z : Fin s → Int) :
    G.ip x (fun i => y i - z i) = G.ip x y - G.ip x z := by
  rw [G.ip_symm, G.ip_sub_left, G.ip_symm y x, G.ip_symm z x]

theorem ip_smul_right (c : Int) (x y : Fin s → Int) :
    G.ip x (fun i => c * y i) = c * G.ip x y := by
  rw [G.ip_symm, G.ip_smul_left, G.ip_symm y x]

theorem ip_neg_right (x y : Fin s → Int) :
    G.ip x (fun i => -y i) = -G.ip x y := by
  rw [G.ip_symm, G.ip_neg_left, G.ip_symm y x]

theorem normSq_add (x y : Fin s → Int) :
    G.normSq (fun i => x i + y i) = G.normSq x + 2 * G.ip x y + G.normSq y := by
  unfold normSq
  rw [G.ip_add_left, G.ip_add_right, G.ip_add_right, G.ip_symm y x]
  omega

theorem normSq_sub (x y : Fin s → Int) :
    G.normSq (fun i => x i - y i) = G.normSq x - 2 * G.ip x y + G.normSq y := by
  unfold normSq
  rw [G.ip_sub_left, G.ip_sub_right, G.ip_sub_right, G.ip_symm y x]
  omega

theorem normSq_neg (x : Fin s → Int) : G.normSq (fun i => -x i) = G.normSq x := by
  unfold normSq
  rw [G.ip_neg_left, G.ip_neg_right, Int.neg_neg]

theorem normSq_smul (c : Int) (x : Fin s → Int) :
    G.normSq (fun i => c * x i) = c * c * G.normSq x := by
  unfold normSq
  rw [G.ip_smul_left, G.ip_smul_right, Int.mul_assoc]

def shifted (d : Int) (tNum v : Fin s → Int) : Fin s → Int :=
  fun i => d * v i - tNum i

def inScaledV (k d : Int) (x : Fin s → Int) : Prop :=
  ∀ z : Fin s → Int, 2 * G.ip x z ≤ k * d * G.normSq z

def inU0 (k : Nat) (u : Fin s → Int) : Prop :=
  G.inScaledV k 1 u

def inUt (k : Nat) (d : Int) (tNum v : Fin s → Int) : Prop :=
  G.inScaledV k d (shifted d tNum v)

/-- Exact equivalence: `v ∈ U_k(t; G)` iff `‖d*v - tNum‖^2 ≤ ‖d*(v - k*z) - tNum‖^2` for all `z`. -/
theorem inUt_iff_coset_min (k : Nat) (d : Int) (hk : 1 ≤ k) (hd : 0 < d) (tNum v : Fin s → Int) :
    G.inUt k d tNum v ↔
      ∀ z : Fin s → Int,
        G.normSq (shifted d tNum v) ≤
          G.normSq (shifted d tNum (fun i => v i - (k : Int) * z i)) := by
  have hkd : 0 < (k : Int) * d := Int.mul_pos (by omega) hd
  constructor
  · intro hv z
    have heq : shifted d tNum (fun i => v i - (k : Int) * z i) =
        fun i => shifted d tNum v i - ((k : Int) * d) * z i := by
      funext i; exact mul_shift d (k : Int) (v i) (tNum i) (z i)
    rw [heq, G.normSq_sub, G.ip_smul_right, G.normSq_smul]
    have hmul : (k : Int) * d * (2 * G.ip (shifted d tNum v) z) ≤
        (k : Int) * d * ((k : Int) * d * G.normSq z) :=
      Int.mul_le_mul_of_nonneg_left (hv z) (Int.le_of_lt hkd)
    have hl : 2 * ((k : Int) * d * G.ip (shifted d tNum v) z) =
        (k : Int) * d * (2 * G.ip (shifted d tNum v) z) := by grind
    have hr : (k : Int) * d * ((k : Int) * d) * G.normSq z =
        (k : Int) * d * ((k : Int) * d * G.normSq z) := by grind
    rw [hl, hr]
    omega
  · intro hmin z
    have h := hmin z
    have heq : shifted d tNum (fun i => v i - (k : Int) * z i) =
        fun i => shifted d tNum v i - ((k : Int) * d) * z i := by
      funext i; exact mul_shift d (k : Int) (v i) (tNum i) (z i)
    rw [heq, G.normSq_sub, G.ip_smul_right, G.normSq_smul] at h
    have hl : 2 * ((k : Int) * d * G.ip (shifted d tNum v) z) =
        (k : Int) * d * (2 * G.ip (shifted d tNum v) z) := by grind
    have hr : (k : Int) * d * ((k : Int) * d) * G.normSq z =
        (k : Int) * d * ((k : Int) * d * G.normSq z) := by grind
    rw [hl, hr] at h
    have hineq : (k : Int) * d * (2 * G.ip (shifted d tNum v) z) ≤
        (k : Int) * d * ((k : Int) * d * G.normSq z) := by omega
    exact Int.le_of_mul_le_mul_left hineq hkd

/-- **Theorem 1.1(1):** For any `v₀ ∈ U_1(t; G)` and `v₁ ∈ U_2(t; G)`, `v₁ - v₀ ∈ U_3(0; G)`. -/
theorem thm1_1_stage1 {d : Int} (hd : 0 < d) {tNum v₀ v₁ : Fin s → Int}
    (hv₀ : G.inUt 1 d tNum v₀) (hv₁ : G.inUt 2 d tNum v₁) :
    G.inU0 3 (fun i => v₁ i - v₀ i) := by
  intro z
  have h1 := hv₁ z
  have h0 := hv₀ (fun i => -z i)
  rw [G.ip_neg_right, G.normSq_neg] at h0
  have hdiff : (fun i => d * (v₁ i - v₀ i)) =
      fun i => shifted d tNum v₁ i - shifted d tNum v₀ i := by
    funext i; unfold shifted; grind
  have hip : d * G.ip (fun i => v₁ i - v₀ i) z =
      G.ip (shifted d tNum v₁) z - G.ip (shifted d tNum v₀) z := by
    rw [← G.ip_smul_left, hdiff, G.ip_sub_left]
  have hsum : d * (2 * G.ip (fun i => v₁ i - v₀ i) z) ≤ d * (3 * G.normSq z) := by
    have ha : (2 : Nat) * d * G.normSq z = 2 * d * G.normSq z := by grind
    have hb : (1 : Nat) * d * G.normSq z = d * G.normSq z := by grind
    grind
  have hres := Int.le_of_mul_le_mul_left hsum hd
  simpa [inU0, inScaledV] using hres

/-- **Theorem 1.1(2):** For any `v₁ ∈ U_2(t; G)` and `w ∈ U_4(t; G)` with `w - v₁ = 2u`,
    we have `u ∈ U_3(0; G)`. -/
theorem thm1_1_stage2 {d : Int} (hd : 0 < d) {tNum v₁ w u : Fin s → Int}
    (hv₁ : G.inUt 2 d tNum v₁) (hw : G.inUt 4 d tNum w)
    (hstep : ∀ i, w i - v₁ i = 2 * u i) :
    G.inU0 3 u := by
  intro z
  have h4 := hw z
  have h2 := hv₁ (fun i => -z i)
  rw [G.ip_neg_right, G.normSq_neg] at h2
  have hdiff : (fun i => (2 * d) * u i) =
      fun i => shifted d tNum w i - shifted d tNum v₁ i := by
    funext i; unfold shifted; have hi := hstep i; grind
  have hip : (2 * d) * G.ip u z =
      G.ip (shifted d tNum w) z - G.ip (shifted d tNum v₁) z := by
    rw [← G.ip_smul_left, hdiff, G.ip_sub_left]
  have h2d : 0 < 2 * d := Int.mul_pos (by decide) hd
  have hsum : (2 * d) * (2 * G.ip u z) ≤ (2 * d) * (3 * G.normSq z) := by grind
  have hres := Int.le_of_mul_le_mul_left hsum h2d
  simpa [inU0, inScaledV] using hres

/-- **Theorem 1.1(3):** Under `v₁ ∈ U_2(t; G)`, `w ∈ U_4(t; G)`, and `w - v₁ = 2u`,
    `-d * ‖u‖_G^2 ≤ ⟨d*v₁ - tNum, u⟩_G ≤ 0`. -/
theorem thm1_1_ip_bounds {d : Int} (_hd : 0 < d) {tNum v₁ w u : Fin s → Int}
    (hv₁ : G.inUt 2 d tNum v₁) (hw : G.inUt 4 d tNum w)
    (hstep : ∀ i, w i - v₁ i = 2 * u i) :
    -(d * G.normSq u) ≤ G.ip (shifted d tNum v₁) u ∧
      G.ip (shifted d tNum v₁) u ≤ 0 := by
  constructor
  · have h2 := hv₁ (fun i => -u i)
    rw [G.ip_neg_right, G.normSq_neg] at h2
    grind
  · have h4 := hw u
    have hweq : shifted d tNum w = fun i => shifted d tNum v₁ i + (2 * d) * u i := by
      funext i; unfold shifted; have hi := hstep i; grind
    rw [hweq, G.ip_add_left, G.ip_smul_left] at h4
    unfold normSq at h4
    grind

/-- **Theorem 1.3(2) (Norm-Descent Step under Arbitrary Tie-Breaking).** -/
theorem thm1_3_descent_step {d : Int} (hd : 0 < d) {tNum v₁ w u z : Fin s → Int}
    (hv₁ : G.inUt 2 d tNum v₁) (hw : G.inUt 4 d tNum w)
    (hstep : ∀ i, w i - v₁ i = 2 * u i)
    (hz_ne : z ≠ (fun _ => 0))
    (hcoset_le : G.normSq (fun i => u i - 3 * z i) ≤ G.normSq u) :
    let w' : Fin s → Int := fun i => w i - 4 * z i
    let u' : Fin s → Int := fun i => u i - 2 * z i
    G.normSq (shifted d tNum w') = G.normSq (shifted d tNum w) ∧
    (∀ i, w' i - v₁ i = 2 * u' i) ∧
    G.normSq u' = G.normSq u - 2 * G.normSq z ∧
    G.normSq u' < G.normSq u := by
  intro w' u'
  have hu3 : G.inU0 3 u := G.thm1_1_stage2 hd hv₁ hw hstep
  have hu_le : 2 * G.ip u z ≤ 3 * G.normSq z := by simpa [inU0, inScaledV] using hu3 z
  have hnorm_u : G.normSq (fun i => u i - 3 * z i) =
      G.normSq u - 6 * G.ip u z + 9 * G.normSq z := by
    rw [G.normSq_sub, G.ip_smul_right, G.normSq_smul]; grind
  have hcle : G.normSq (fun i => u i - 3 * z i) ≤ G.normSq u := hcoset_le
  have hu_eq : 2 * G.ip u z = 3 * G.normSq z := by omega
  have h4 := hw z
  have h2 := hv₁ (fun i => -z i)
  rw [G.ip_neg_right, G.normSq_neg] at h2
  have hdiff : (fun i => (2 * d) * u i) =
      fun i => shifted d tNum w i - shifted d tNum v₁ i := by
    funext i; unfold shifted; have hi := hstep i; grind
  have hip_sum : (2 * d) * G.ip u z =
      G.ip (shifted d tNum w) z - G.ip (shifted d tNum v₁) z := by
    rw [← G.ip_smul_left, hdiff, G.ip_sub_left]
  have hw_eq : 2 * G.ip (shifted d tNum w) z = 4 * d * G.normSq z := by
    have h4' : 2 * G.ip (shifted d tNum w) z ≤ 4 * d * G.normSq z := by
      change 2 * G.ip (shifted d tNum w) z ≤ (4 : Nat) * d * G.normSq z at h4; grind
    have h2' : -(2 * G.ip (shifted d tNum v₁) z) ≤ 2 * d * G.normSq z := by
      change 2 * -G.ip (shifted d tNum v₁) z ≤ (2 : Nat) * d * G.normSq z at h2; grind
    have hsum : 2 * G.ip (shifted d tNum w) z - 2 * G.ip (shifted d tNum v₁) z =
        6 * d * G.normSq z := by
      calc 2 * G.ip (shifted d tNum w) z - 2 * G.ip (shifted d tNum v₁) z
          = 2 * ((2 * d) * G.ip u z) := by rw [hip_sum]; grind
        _ = (2 * d) * (2 * G.ip u z) := by grind
        _ = (2 * d) * (3 * G.normSq z) := by rw [hu_eq]
        _ = 6 * d * G.normSq z := by grind
    grind
  have hnorm_w' : G.normSq (shifted d tNum w') = G.normSq (shifted d tNum w) := by
    have hweq : shifted d tNum w' = fun i => shifted d tNum w i - (4 * d) * z i := by
      funext i; exact mul_shift d 4 (w i) (tNum i) (z i)
    rw [hweq, G.normSq_sub, G.ip_smul_right, G.normSq_smul]
    grind
  have hstep' : ∀ i, w' i - v₁ i = 2 * u' i := by
    intro i; have hi := hstep i; dsimp only [w', u']; omega
  have hnorm_u' : G.normSq u' = G.normSq u - 2 * G.normSq z := by
    dsimp only [u']; rw [G.normSq_sub, G.ip_smul_right, G.normSq_smul]; grind
  have hz_pos : 0 < G.normSq z := G.ip_pos_of_ne z hz_ne
  exact ⟨hnorm_w', hstep', hnorm_u', by omega⟩

/-- **Theorem 1.3(1) (Stage-1 Norm-Descent Step under Arbitrary Tie-Breaking).** -/
theorem thm1_3_stage1_descent_step {d : Int} (hd : 0 < d) {tNum v₀ v₁ z : Fin s → Int}
    (hv₀ : G.inUt 1 d tNum v₀) (hv₁ : G.inUt 2 d tNum v₁)
    (hz_ne : z ≠ (fun _ => 0))
    (hcoset_le : G.normSq (fun i => (v₁ i - v₀ i) - 3 * z i) ≤ G.normSq (fun i => v₁ i - v₀ i)) :
    let v₁' : Fin s → Int := fun i => v₁ i - 2 * z i
    let u : Fin s → Int := fun i => v₁ i - v₀ i
    let u' : Fin s → Int := fun i => v₁' i - v₀ i
    G.normSq (shifted d tNum v₁') = G.normSq (shifted d tNum v₁) ∧
    G.normSq u' = G.normSq u - 2 * G.normSq z ∧
    G.normSq u' < G.normSq u := by
  intro v₁' u u'
  have hu3 : G.inU0 3 u := G.thm1_1_stage1 hd hv₀ hv₁
  have hu_le : 2 * G.ip u z ≤ 3 * G.normSq z := by simpa [inU0, inScaledV] using hu3 z
  have hnorm_u : G.normSq (fun i => u i - 3 * z i) =
      G.normSq u - 6 * G.ip u z + 9 * G.normSq z := by
    rw [G.normSq_sub, G.ip_smul_right, G.normSq_smul]; grind
  have hcle : G.normSq (fun i => u i - 3 * z i) ≤ G.normSq u := hcoset_le
  have hu_eq : 2 * G.ip u z = 3 * G.normSq z := by omega
  have h2 := hv₁ z
  have h1 := hv₀ (fun i => -z i)
  rw [G.ip_neg_right, G.normSq_neg] at h1
  have hdiff : (fun i => d * u i) = fun i => shifted d tNum v₁ i - shifted d tNum v₀ i := by
    funext i; unfold shifted u; grind
  have hip_sum : d * G.ip u z = G.ip (shifted d tNum v₁) z - G.ip (shifted d tNum v₀) z := by
    rw [← G.ip_smul_left, hdiff, G.ip_sub_left]
  have hv₁_eq : 2 * G.ip (shifted d tNum v₁) z = 2 * d * G.normSq z := by
    have h2' : 2 * G.ip (shifted d tNum v₁) z ≤ 2 * d * G.normSq z := by
      change 2 * G.ip (shifted d tNum v₁) z ≤ (2 : Nat) * d * G.normSq z at h2; grind
    have h1' : -(2 * G.ip (shifted d tNum v₀) z) ≤ d * G.normSq z := by
      change 2 * -G.ip (shifted d tNum v₀) z ≤ (1 : Nat) * d * G.normSq z at h1; grind
    have hsum : 2 * G.ip (shifted d tNum v₁) z - 2 * G.ip (shifted d tNum v₀) z =
        3 * d * G.normSq z := by
      calc 2 * G.ip (shifted d tNum v₁) z - 2 * G.ip (shifted d tNum v₀) z
          = 2 * (d * G.ip u z) := by rw [hip_sum]; grind
        _ = d * (2 * G.ip u z) := by grind
        _ = d * (3 * G.normSq z) := by rw [hu_eq]
        _ = 3 * d * G.normSq z := by grind
    grind
  have hnorm_v₁' : G.normSq (shifted d tNum v₁') = G.normSq (shifted d tNum v₁) := by
    have hveq : shifted d tNum v₁' = fun i => shifted d tNum v₁ i - (2 * d) * z i := by
      funext i; exact mul_shift d 2 (v₁ i) (tNum i) (z i)
    rw [hveq, G.normSq_sub, G.ip_smul_right, G.normSq_smul]
    grind
  have hnorm_u' : G.normSq u' = G.normSq u - 2 * G.normSq z := by
    have hueq : u' = fun i => u i - 2 * z i := by funext i; dsimp only [u', v₁', u]; omega
    rw [hueq, G.normSq_sub, G.ip_smul_right, G.normSq_smul]; grind
  have hz_pos : 0 < G.normSq z := G.ip_pos_of_ne z hz_ne
  exact ⟨hnorm_v₁', hnorm_u', by omega⟩

/-- **Theorem 2.2(3) (Intra-Parity Uniqueness Gap):**
    If `n₀` minimizes `‖d*n + αNum‖^2` over `Int^s`, then for every `k : Fin s → Int`,
    `‖d*(n₀ + 2k) + αNum‖^2 ≥ ‖d*n₀ + αNum‖^2 + 2 * d^2 * ‖k‖^2`. -/
theorem intra_parity_gap {d : Int} (_hd : 0 < d) (αNum n₀ k : Fin s → Int)
    (hmin : G.normSq (fun i => d * n₀ i + αNum i) ≤
      G.normSq (fun i => d * (n₀ i + k i) + αNum i)) :
    G.normSq (fun i => d * n₀ i + αNum i) + 2 * (d * d * G.normSq k) ≤
      G.normSq (fun i => d * (n₀ i + 2 * k i) + αNum i) := by
  let v : Fin s → Int := fun i => d * n₀ i + αNum i
  have hv1 : (fun i => d * (n₀ i + k i) + αNum i) = fun i => v i + d * k i := by
    funext i; dsimp only [v]; grind
  have hv2 : (fun i => d * (n₀ i + 2 * k i) + αNum i) = fun i => v i + (2 * d) * k i := by
    funext i; dsimp only [v]; grind
  have hv1' := G.normSq_add v (fun i => d * k i)
  have hv2' := G.normSq_add v (fun i => (2 * d) * k i)
  rw [G.ip_smul_right, G.normSq_smul] at hv1' hv2'
  have hle1 : G.normSq v ≤ G.normSq (fun i => v i + d * k i) := by rw [← hv1]; exact hmin
  have hle2 : G.normSq (fun i => d * (n₀ i + 2 * k i) + αNum i) = G.normSq (fun i => v i + (2 * d) * k i) := by rw [hv2]
  grind

/-- **Theorem 1.2(3a) (Gauge Monotonicity Step for `Φ_0`-Dijkstra on `U_3(0; G)`):**
    If `u ∈ α V̄` (scaled by `den > 0`: `2 * den * ⟨u, w⟩ ≤ αNum * ‖w‖^2` for all `w`),
    `2 * den * ⟨u, v⟩ = αNum * ‖v‖^2` with `den < αNum` (`α > 1`), and `v ≠ 0`, then:
    (1) `‖u - v‖^2 < ‖u‖^2` (strict norm descent), and
    (2) `u - v ∈ α V̄` (every edge `w` preserves `2 * den * ⟨u - v, w⟩ ≤ αNum * ‖w‖^2`). -/
theorem thm1_2_gauge_mono {den αNum : Int} (hden : 0 < den) (hα : den < αNum)
    {u v : Fin s → Int} (hv_ne : v ≠ (fun _ => 0))
    (hu_in : ∀ w : Fin s → Int, 2 * den * G.ip u w ≤ αNum * G.normSq w)
    (hv_max : 2 * den * G.ip u v = αNum * G.normSq v) :
    G.normSq (fun i => u i - v i) < G.normSq u ∧
    ∀ w : Fin s → Int, 2 * den * G.ip (fun i => u i - v i) w ≤ αNum * G.normSq w := by
  have hv_pos : 0 < G.normSq v := G.ip_pos_of_ne v hv_ne
  constructor
  · rw [G.normSq_sub]
    have hmul : den * G.normSq v < αNum * G.normSq v :=
      Int.mul_lt_mul_of_pos_right hα hv_pos
    have hsub : den * G.normSq v < 2 * den * G.ip u v := by omega
    have hlt : G.normSq v < 2 * G.ip u v := by
      have : den * G.normSq v < den * (2 * G.ip u v) := by grind
      exact Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hden)
    omega
  · intro w
    rw [G.ip_sub_left]
    by_cases hvw : 0 ≤ G.ip v w
    · have hw := hu_in w
      have hpos : 0 ≤ 2 * den * G.ip v w := Int.mul_nonneg (by omega) hvw
      grind
    · have hvw_neg : G.ip v w < 0 := by omega
      have hadd := hu_in (fun i => v i + w i)
      rw [G.ip_add_right, G.normSq_add] at hadd
      have hterm : 2 * (αNum - den) * G.ip v w < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) hvw_neg
      grind

/-- **Theorem 1.2(1) (Mod-3 Antipodal Uniqueness):**
    For any `u : Fin s → Int`, `u ≡ -u (mod 3)` iff `3 ∣ u i` for all `i`. -/
theorem mod3_antipodal_unique (u : Fin s → Int) :
    (∀ i : Fin s, (u i - (-u i)) % 3 = 0) ↔ (∀ i : Fin s, u i % 3 = 0) := by
  constructor <;> intro h i <;> have hi := h i <;> omega

end SymForm

/-- **Theorem 2.1 (Coordinatewise Exact `w_±`-Free Choice-C Phase Identity, 0 axioms):**
    With `A = 2 * a₀` (arbitrary integer representative), `r₀, r, g₁, g₂ ∈ {0, 1/2}`
    encoded as `Bool`, the phase turn `2 * turn (mod 2)` matches identically. -/
theorem choice_c_phase_coord_exact (A : Int) (r₀ r g₁ g₂ : Bool) :
    let b (x : Bool) : Int := if x then 1 else 0
    let rx : Bool := xor r₀ r
    let gx : Bool := xor g₁ g₂
    let wMinus : Int := (b g₁ - b g₂ - b gx) / 2
    let wPlus : Int := (b g₁ + b g₂ - b gx) / 2
    let gAnd : Bool := g₁ && g₂
    (((A + b r₀) * b g₂ + (A + b rx) * wMinus + b r * wPlus) -
      ((A + b r₀) * b gAnd + b r * b g₂)) % 2 = 0 := by
  cases r₀ <;> cases r <;> cases g₁ <;> cases g₂ <;> grind

/-- Explicit enumeration of all mod-3 residue vectors `(Fin s → Fin 3)` and cardinality `3^s`. -/
def mod3All : Nat → List (List (Fin 3))
  | 0 => [[]]
  | s + 1 => (mod3All s).flatMap (fun xs => [⟨0, by decide⟩ :: xs, ⟨1, by decide⟩ :: xs, ⟨2, by decide⟩ :: xs])

theorem mod3All_length : ∀ s : Nat, (mod3All s).length = 3 ^ s
  | 0 => rfl
  | s + 1 => by
    simp only [mod3All, List.length_flatMap, List.length_cons, List.length_nil]
    have hsum : ∀ (l : List (List (Fin 3))), (l.map (fun _ => 3)).sum = 3 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsum, mod3All_length s, Nat.pow_succ, Nat.mul_comm]

end ShiftedVoronoi6sAndChoiceC
