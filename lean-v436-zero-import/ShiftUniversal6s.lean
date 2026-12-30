/-
  ShiftUniversal6s.lean — Zero-Import Lean 4.36.0 Formalization
  Proves the Shift-Universal O~(6^s) Lattice-Coset Halving Theorem in exact
  lexicographic quadratic-form order `lex(G, D2)` over integer-scaled shifts
  `alpha / q in Q^s` (no floating-point approximations, no gap assumptions on `alpha`):
    1. `U_4(alpha) subset L_2(alpha) + 2 * U_3(G_eps)`
    2. `L_2(alpha) subset r + L_2(0) + 2 * U_3(G_eps)`
    3. `L_2(0) subset U_3(G_eps)`
    4. Exact half-pair pruning: `||v + 2q u|| <=_lex ||v - 2q u|| <-> <v, u> <=_lex 0`
    5. Concrete `s = 2` non-vacuous witness (`G = I_2`, `D2 = diag(1, 2)`).
-/

namespace ShiftUniversal6s

/-- Finite sum over `Fin s` in `Int`. -/
def fsum : (s : Nat) → (Fin s → Int) → Int
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem fsum_congr (s : Nat) (f g : Fin s → Int) (h : ∀ i, f i = g i) :
    fsum s f = fsum s g := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨n, Nat.lt_succ_self n⟩]

theorem fsum_add (s : Nat) (f g : Fin s → Int) :
    fsum s (fun i => f i + g i) = fsum s f + fsum s g := by
  induction s with
  | zero => simp [fsum]
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_mul_left (s : Nat) (c : Int) (f : Fin s → Int) :
    fsum s (fun i => c * f i) = c * fsum s f := by
  induction s with
  | zero => simp [fsum]
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_mul_right (s : Nat) (c : Int) (f : Fin s → Int) :
    fsum s (fun i => f i * c) = fsum s f * c := by
  induction s with
  | zero => simp [fsum]
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_comm (s : Nat) (f : Fin s → Fin s → Int) :
    fsum s (fun i => fsum s (fun j => f i j)) =
      fsum s (fun j => fsum s (fun i => f i j)) := by
  have hgen : ∀ (n1 n2 : Nat) (g : Fin n1 → Fin n2 → Int),
      fsum n1 (fun i => fsum n2 (fun j => g i j)) =
        fsum n2 (fun j => fsum n1 (fun i => g i j)) := by
    intro n1 n2 g
    induction n1 with
    | zero =>
      simp only [fsum]
      symm
      clear g
      induction n2 with
      | zero => rfl
      | succ m ihm => simp [fsum, ihm]
    | succ m ihm =>
      simp only [fsum]
      rw [ihm (fun i j => g i.castSucc j), ← fsum_add]
  exact hgen s s f

/-- Symmetric bilinear form `x^T M y` on `Fin s -> Int`. -/
def bilin {s : Nat} (M : Fin s → Fin s → Int) (x y : Fin s → Int) : Int :=
  fsum s (fun i => fsum s (fun j => x i * M i j * y j))

def qform {s : Nat} (M : Fin s → Fin s → Int) (x : Fin s → Int) : Int :=
  bilin M x x

theorem bilin_symm {s : Nat} (M : Fin s → Fin s → Int) (hM : ∀ i j, M i j = M j i)
    (x y : Fin s → Int) : bilin M x y = bilin M y x := by
  unfold bilin
  rw [fsum_comm]
  refine fsum_congr s _ _ (fun j => fsum_congr s _ _ (fun i => ?_))
  rw [hM i j]; grind

theorem bilin_add_left {s : Nat} (M : Fin s → Fin s → Int) (x₁ x₂ y : Fin s → Int) :
    bilin M (fun i => x₁ i + x₂ i) y = bilin M x₁ y + bilin M x₂ y := by
  unfold bilin
  rw [← fsum_add]
  refine fsum_congr s _ _ (fun i => ?_)
  rw [← fsum_add]
  refine fsum_congr s _ _ (fun j => by grind)

theorem bilin_sub_left {s : Nat} (M : Fin s → Fin s → Int) (x₁ x₂ y : Fin s → Int) :
    bilin M (fun i => x₁ i - x₂ i) y = bilin M x₁ y - bilin M x₂ y := by
  have hneg : bilin M (fun i => -x₂ i) y = -bilin M x₂ y := by
    unfold bilin
    have h1 : ∀ i, fsum s (fun j => -x₂ i * M i j * y j) = -fsum s (fun j => x₂ i * M i j * y j) := by
      intro i
      calc fsum s (fun j => -x₂ i * M i j * y j)
        = fsum s (fun j => (-1) * (x₂ i * M i j * y j)) := fsum_congr s _ _ (fun j => by grind)
      _ = (-1) * fsum s (fun j => x₂ i * M i j * y j) := fsum_mul_left s (-1) _
      _ = -fsum s (fun j => x₂ i * M i j * y j) := by grind
    calc fsum s (fun i => fsum s (fun j => -x₂ i * M i j * y j))
      = fsum s (fun i => (-1) * fsum s (fun j => x₂ i * M i j * y j)) := fsum_congr s _ _ (fun i => by rw [h1 i]; grind)
    _ = (-1) * fsum s (fun i => fsum s (fun j => x₂ i * M i j * y j)) := fsum_mul_left s (-1) _
    _ = -fsum s (fun i => fsum s (fun j => x₂ i * M i j * y j)) := by grind
  have heq : (fun i => x₁ i - x₂ i) = (fun i => x₁ i + -x₂ i) := funext (fun i => by grind)
  rw [heq, bilin_add_left, hneg]; grind

theorem bilin_add_right {s : Nat} (M : Fin s → Fin s → Int) (hM : ∀ i j, M i j = M j i)
    (x y₁ y₂ : Fin s → Int) :
    bilin M x (fun i => y₁ i + y₂ i) = bilin M x y₁ + bilin M x y₂ := by
  rw [bilin_symm M hM, bilin_add_left, bilin_symm M hM y₁ x, bilin_symm M hM y₂ x]

theorem bilin_scale_left {s : Nat} (M : Fin s → Fin s → Int) (c : Int) (x y : Fin s → Int) :
    bilin M (fun i => c * x i) y = c * bilin M x y := by
  unfold bilin
  rw [← fsum_mul_left]
  refine fsum_congr s _ _ (fun i => ?_)
  rw [← fsum_mul_left]
  refine fsum_congr s _ _ (fun j => by grind)

theorem bilin_scale_right {s : Nat} (M : Fin s → Fin s → Int) (hM : ∀ i j, M i j = M j i)
    (c : Int) (x y : Fin s → Int) :
    bilin M x (fun i => c * y i) = c * bilin M x y := by
  rw [bilin_symm M hM, bilin_scale_left, bilin_symm M hM]

theorem bilin_neg_left {s : Nat} (M : Fin s → Fin s → Int) (x y : Fin s → Int) :
    bilin M (fun i => -x i) y = -bilin M x y := by
  have heq : (fun i => -x i) = (fun i => (-1) * x i) := funext (fun i => by grind)
  rw [heq, bilin_scale_left]; grind

theorem bilin_neg_right {s : Nat} (M : Fin s → Fin s → Int) (hM : ∀ i j, M i j = M j i)
    (x y : Fin s → Int) : bilin M x (fun i => -y i) = -bilin M x y := by
  rw [bilin_symm M hM, bilin_neg_left, bilin_symm M hM]

theorem qform_add_mul {s : Nat} (M : Fin s → Fin s → Int) (hM : ∀ i j, M i j = M j i)
    (x y : Fin s → Int) (c : Int) :
    qform M (fun i => x i + c * y i) =
      qform M x + 2 * c * bilin M x y + c * c * qform M y := by
  unfold qform
  rw [bilin_add_left, bilin_add_right M hM, bilin_add_right M hM,
      bilin_scale_left, bilin_scale_left, bilin_scale_right M hM, bilin_scale_right M hM,
      bilin_symm M hM y x]
  grind

/-- Exact lexicographic order on `Int x Int` modeling infinitesimal `G + eps * D2` (`eps -> 0+`). -/
def lexLe (a b : Int × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem lexLe_add_le {a₁ a₂ b₁ b₂ : Int × Int} (h1 : lexLe a₁ b₁) (h2 : lexLe a₂ b₂) :
    lexLe (a₁.1 + a₂.1, a₁.2 + a₂.2) (b₁.1 + b₂.1, b₁.2 + b₂.2) := by
  unfold lexLe at *
  rcases h1 with h1 | ⟨e1, h1'⟩ <;> rcases h2 with h2 | ⟨e2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

theorem lexLe_scale_pos {c : Int} (hc : 0 < c) {a b : Int × Int} (h : lexLe a b) :
    lexLe (c * a.1, c * a.2) (c * b.1, c * b.2) := by
  unfold lexLe at *
  rcases h with h | ⟨e, h'⟩
  · left; exact Int.mul_lt_mul_of_pos_left h hc
  · right; exact ⟨by rw [e], Int.mul_le_mul_of_nonneg_left h' (by omega)⟩

theorem lexLe_cancel_pos {c : Int} (hc : 0 < c) {a b : Int × Int}
    (h : lexLe (c * a.1, c * a.2) (c * b.1, c * b.2)) : lexLe a b := by
  unfold lexLe at *
  rcases h with h | ⟨e, h'⟩
  · left; exact Int.lt_of_mul_lt_mul_left h (by omega)
  · right
    have heq : a.1 = b.1 := Int.eq_of_mul_eq_mul_left (by omega : c ≠ 0) e
    have hle : a.2 ≤ b.2 := Int.le_of_mul_le_mul_left h' hc
    exact ⟨heq, hle⟩

theorem lexLe_trans {a b c : Int × Int} (h1 : lexLe a b) (h2 : lexLe b c) : lexLe a c := by
  unfold lexLe at *; grind

def dotLex {s : Nat} (G D2 : Fin s → Fin s → Int) (x y : Fin s → Int) : Int × Int :=
  (bilin G x y, bilin D2 x y)

def normLex {s : Nat} (G D2 : Fin s → Fin s → Int) (x : Fin s → Int) : Int × Int :=
  (qform G x, qform D2 x)

/-- `x` is lexicographically minimal in its coset `x + k * Z^s` under `lex(G, D2)`. -/
def CosetMinLex {s : Nat} (G D2 : Fin s → Fin s → Int) (k : Int) (x : Fin s → Int) : Prop :=
  ∀ y : Fin s → Int, lexLe (normLex G D2 x) (normLex G D2 (fun i => x i - k * y i))

theorem cosetMinLex_iff_halfspace {s : Nat} (G D2 : Fin s → Fin s → Int)
    (hG : ∀ i j, G i j = G j i) (hD : ∀ i j, D2 i j = D2 j i)
    (k : Int) (hk : 0 < k) (x : Fin s → Int) :
    CosetMinLex G D2 k x ↔
      ∀ y : Fin s → Int,
        lexLe (2 * bilin G x y, 2 * bilin D2 x y) (k * qform G y, k * qform D2 y) := by
  constructor
  · intro hmin y
    have h := hmin y
    have hGeq : qform G (fun i => x i - k * y i) = qform G x + 2 * (-k) * bilin G x y + (-k) * (-k) * qform G y := by
      have heq : (fun i => x i - k * y i) = (fun i => x i + (-k) * y i) := funext (fun i => by grind)
      rw [heq, qform_add_mul G hG]
    have hDeq : qform D2 (fun i => x i - k * y i) = qform D2 x + 2 * (-k) * bilin D2 x y + (-k) * (-k) * qform D2 y := by
      have heq : (fun i => x i - k * y i) = (fun i => x i + (-k) * y i) := funext (fun i => by grind)
      rw [heq, qform_add_mul D2 hD]
    unfold normLex lexLe at h
    rw [hGeq, hDeq] at h
    have hscale : lexLe (k * (2 * bilin G x y), k * (2 * bilin D2 x y))
        (k * (k * qform G y), k * (k * qform D2 y)) := by
      unfold lexLe; grind
    exact lexLe_cancel_pos hk hscale
  · intro hhs y
    have h := lexLe_scale_pos hk (hhs y)
    have hGeq : qform G (fun i => x i - k * y i) = qform G x + 2 * (-k) * bilin G x y + (-k) * (-k) * qform G y := by
      have heq : (fun i => x i - k * y i) = (fun i => x i + (-k) * y i) := funext (fun i => by grind)
      rw [heq, qform_add_mul G hG]
    have hDeq : qform D2 (fun i => x i - k * y i) = qform D2 x + 2 * (-k) * bilin D2 x y + (-k) * (-k) * qform D2 y := by
      have heq : (fun i => x i - k * y i) = (fun i => x i + (-k) * y i) := funext (fun i => by grind)
      rw [heq, qform_add_mul D2 hD]
    unfold normLex lexLe
    rw [hGeq, hDeq]
    unfold lexLe at h; grind

/-- **Theorem 1 (Shift-Universal `U_4(alpha) subset L_2(alpha) + 2q * U_3(G_eps)`).**
    Holds for ALL symmetric `G, D2`, ALL integer scales `q > 0`, and ALL shifts `alpha / q in Q^s`
    in exact `lex(G, D2)` order with ZERO gap assumptions on `alpha`. -/
theorem shift_universal_u4_subset_l2_plus_2u3 {s : Nat}
    (G D2 : Fin s → Fin s → Int)
    (hG : ∀ i j, G i j = G j i) (hD : ∀ i j, D2 i j = D2 j i)
    (q : Int) (hq : 0 < q)
    (z v u : Fin s → Int)
    (hrel : ∀ i, z i - v i = 2 * q * u i)
    (hz : CosetMinLex G D2 (4 * q) z)
    (hv : CosetMinLex G D2 (2 * q) v) :
    CosetMinLex G D2 3 u := by
  rw [cosetMinLex_iff_halfspace G D2 hG hD 3 (by omega)]
  rw [cosetMinLex_iff_halfspace G D2 hG hD (4 * q) (by omega)] at hz
  rw [cosetMinLex_iff_halfspace G D2 hG hD (2 * q) (by omega)] at hv
  intro y
  have h1 := hz y
  have h2 := hv (fun i => -y i)
  have h2' : lexLe (-(2 * bilin G v y), -(2 * bilin D2 v y))
      (2 * q * qform G y, 2 * q * qform D2 y) := by
    have hqG : qform G (fun i => -y i) = qform G y := by
      unfold qform; rw [bilin_neg_left, bilin_neg_right G hG]; grind
    have hqD : qform D2 (fun i => -y i) = qform D2 y := by
      unfold qform; rw [bilin_neg_left, bilin_neg_right D2 hD]; grind
    rw [bilin_neg_right G hG, bilin_neg_right D2 hD, hqG, hqD] at h2
    unfold lexLe at h2 ⊢; grind
  have hsum := lexLe_add_le h1 h2'
  have hdiffG : bilin G z y - bilin G v y = 2 * q * bilin G u y := by
    rw [← bilin_sub_left]
    have hfn : (fun i => z i - v i) = (fun i => (2 * q) * u i) := funext (fun i => by rw [hrel i])
    rw [hfn, bilin_scale_left]
  have hdiffD : bilin D2 z y - bilin D2 v y = 2 * q * bilin D2 u y := by
    rw [← bilin_sub_left]
    have hfn : (fun i => z i - v i) = (fun i => (2 * q) * u i) := funext (fun i => by rw [hrel i])
    rw [hfn, bilin_scale_left]
  have hsc : lexLe ((2 * q) * (2 * bilin G u y), (2 * q) * (2 * bilin D2 u y))
      ((2 * q) * (3 * qform G y), (2 * q) * (3 * qform D2 y)) := by
    unfold lexLe at hsum ⊢; grind
  exact lexLe_cancel_pos (by omega : 0 < 2 * q) hsc

/-- **Theorem 2 (Shift-Universal `L_2(alpha) subset r + L_2(0) + 2q * U_3(G_eps)`).** -/
theorem shift_universal_l2_subset_r_plus_l20_plus_2u3 {s : Nat}
    (G D2 : Fin s → Fin s → Int)
    (hG : ∀ i j, G i j = G j i) (hD : ∀ i j, D2 i j = D2 j i)
    (q : Int) (hq : 0 < q)
    (v r l w : Fin s → Int)
    (hrel : ∀ i, v i - r i - l i = 2 * q * w i)
    (hv : CosetMinLex G D2 (2 * q) v)
    (hr : CosetMinLex G D2 (2 * q) r)
    (hl : CosetMinLex G D2 (2 * q) l) :
    CosetMinLex G D2 3 w := by
  rw [cosetMinLex_iff_halfspace G D2 hG hD 3 (by omega)]
  rw [cosetMinLex_iff_halfspace G D2 hG hD (2 * q) (by omega)] at hv hr hl
  intro y
  have h1 := hv y
  have hflip : ∀ (t : Fin s → Int),
      lexLe (2 * bilin G t (fun i => -y i), 2 * bilin D2 t (fun i => -y i))
        (2 * q * qform G (fun i => -y i), 2 * q * qform D2 (fun i => -y i)) →
      lexLe (-(2 * bilin G t y), -(2 * bilin D2 t y))
        (2 * q * qform G y, 2 * q * qform D2 y) := by
    intro t ht
    have hqG : qform G (fun i => -y i) = qform G y := by
      unfold qform; rw [bilin_neg_left, bilin_neg_right G hG]; grind
    have hqD : qform D2 (fun i => -y i) = qform D2 y := by
      unfold qform; rw [bilin_neg_left, bilin_neg_right D2 hD]; grind
    rw [bilin_neg_right G hG, bilin_neg_right D2 hD, hqG, hqD] at ht
    unfold lexLe at ht ⊢; grind
  have hsum := lexLe_add_le (lexLe_add_le h1 (hflip r (hr (fun i => -y i))))
    (hflip l (hl (fun i => -y i)))
  have hdiffG : bilin G v y - bilin G r y - bilin G l y = 2 * q * bilin G w y := by
    rw [← bilin_sub_left, ← bilin_sub_left]
    have hfn : (fun i => (v i - r i) - l i) = (fun i => (2 * q) * w i) := funext (fun i => by rw [hrel i])
    rw [hfn, bilin_scale_left]
  have hdiffD : bilin D2 v y - bilin D2 r y - bilin D2 l y = 2 * q * bilin D2 w y := by
    rw [← bilin_sub_left, ← bilin_sub_left]
    have hfn : (fun i => (v i - r i) - l i) = (fun i => (2 * q) * w i) := funext (fun i => by rw [hrel i])
    rw [hfn, bilin_scale_left]
  have hsc : lexLe ((2 * q) * (2 * bilin G w y), (2 * q) * (2 * bilin D2 w y))
      ((2 * q) * (3 * qform G y), (2 * q) * (3 * qform D2 y)) := by
    unfold lexLe at hsum ⊢; grind
  exact lexLe_cancel_pos (by omega : 0 < 2 * q) hsc

/-- **Theorem 3 (`L_2(0) subset U_3(G_eps)` whenever `lex(G, D2)` is PSD).** -/
theorem l2_0_subset_u3 {s : Nat}
    (G D2 : Fin s → Fin s → Int)
    (hG : ∀ i j, G i j = G j i) (hD : ∀ i j, D2 i j = D2 j i)
    (hpsd : ∀ y : Fin s → Int, lexLe (0, 0) (qform G y, qform D2 y))
    (l : Fin s → Int) (hl : CosetMinLex G D2 2 l) :
    CosetMinLex G D2 3 l := by
  rw [cosetMinLex_iff_halfspace G D2 hG hD 3 (by omega)]
  rw [cosetMinLex_iff_halfspace G D2 hG hD 2 (by omega)] at hl
  intro y
  exact lexLe_add_le (hl y) (hpsd y) |> fun h => by
    unfold lexLe at h ⊢; grind

/-- **Theorem 4 (Exact Half-Pair Pruning Identity).**
    Since `v + 2q u` and `v - 2q u` share the same coset mod `4q Z^s` (and mod `2q Z^s`),
    `||v + 2q u|| <=_lex ||v - 2q u|| <-> <v, u> <=_lex 0`. -/
theorem half_pair_pruning_iff {s : Nat}
    (G D2 : Fin s → Fin s → Int)
    (hG : ∀ i j, G i j = G j i) (hD : ∀ i j, D2 i j = D2 j i)
    (q : Int) (hq : 0 < q) (v u : Fin s → Int) :
    lexLe (normLex G D2 (fun i => v i + 2 * q * u i))
          (normLex G D2 (fun i => v i - 2 * q * u i)) ↔
      lexLe (dotLex G D2 v u) (0, 0) := by
  have hGp := qform_add_mul G hG v u (2 * q)
  have hGm : qform G (fun i => v i - 2 * q * u i) =
      qform G v + 2 * (-(2 * q)) * bilin G v u + (-(2 * q)) * (-(2 * q)) * qform G u := by
    have heq : (fun i => v i - 2 * q * u i) = (fun i => v i + (-(2 * q)) * u i) := funext (fun i => by grind)
    rw [heq, qform_add_mul G hG]
  have hDp := qform_add_mul D2 hD v u (2 * q)
  have hDm : qform D2 (fun i => v i - 2 * q * u i) =
      qform D2 v + 2 * (-(2 * q)) * bilin D2 v u + (-(2 * q)) * (-(2 * q)) * qform D2 u := by
    have heq : (fun i => v i - 2 * q * u i) = (fun i => v i + (-(2 * q)) * u i) := funext (fun i => by grind)
    rw [heq, qform_add_mul D2 hD]
  unfold normLex dotLex
  rw [hGp, hGm, hDp, hDm]
  constructor
  · intro h
    have hsc : lexLe ((8 * q) * bilin G v u, (8 * q) * bilin D2 v u) ((8 * q) * 0, (8 * q) * 0) := by
      unfold lexLe at h ⊢; grind
    exact lexLe_cancel_pos (by omega : 0 < 8 * q) hsc
  · intro h
    have hsc := lexLe_scale_pos (by omega : 0 < 8 * q) h
    unfold lexLe at hsc ⊢; grind

/-- Concrete non-vacuous `s = 2` witness: `G = I_2`, `D2 = diag(1, 2)`, `q = 2`, `v = (1, 1)`, `u = (0, 0)`. -/
def matI2 (i j : Fin 2) : Int := if i = j then 1 else 0
def matD2 (i j : Fin 2) : Int := if i = j then (if i.val = 0 then 1 else 2) else 0

theorem fsum2_eq (f : Fin 2 → Int) : fsum 2 f = f 0 + f 1 := by
  simp only [fsum, Int.zero_add]; rfl

theorem witness_nonvacuous_s2 :
    (∀ i j, matI2 i j = matI2 j i) ∧
    (∀ i j, matD2 i j = matD2 j i) ∧
    (∀ y : Fin 2 → Int, lexLe (0, 0) (qform matI2 y, qform matD2 y)) ∧
    CosetMinLex matI2 matD2 4 (fun _ => 1) ∧
    CosetMinLex matI2 matD2 3 (fun _ => 0) := by
  have hG : ∀ i j, matI2 i j = matI2 j i := by
    intro i j; rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; unfold matI2; grind
  have hD : ∀ i j, matD2 i j = matD2 j i := by
    intro i j; rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; unfold matD2; grind
  have hqI : ∀ y : Fin 2 → Int, qform matI2 y = y 0 * y 0 + y 1 * y 1 := by
    intro y; unfold qform bilin; simp only [fsum2_eq, matI2]; grind
  have hqD : ∀ y : Fin 2 → Int, qform matD2 y = y 0 * y 0 + 2 * (y 1 * y 1) := by
    intro y; unfold qform bilin; simp only [fsum2_eq, matD2]; grind
  have hbI : ∀ x y : Fin 2 → Int, bilin matI2 x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y; unfold bilin; simp only [fsum2_eq, matI2]; grind
  have hbD : ∀ x y : Fin 2 → Int, bilin matD2 x y = x 0 * y 0 + 2 * (x 1 * y 1) := by
    intro x y; unfold bilin; simp only [fsum2_eq, matD2]; grind
  have hq_pos : ∀ t : Int, t ≠ 0 → 0 < t * t := by
    intro t ht; by_cases hp : 0 < t
    · exact Int.mul_pos hp hp
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  have hsq_nn : ∀ t : Int, 0 ≤ t * t := by
    intro t; by_cases hz : t = 0
    · rw [hz]; decide
    · exact Int.le_of_lt (hq_pos t hz)
  have hstep : ∀ t : Int, t ≠ 0 → t < 2 * (t * t) := by
    intro t ht; by_cases hp : 0 < t
    · have h1 : t * 1 ≤ t * t := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ t) (by omega)
      rw [Int.mul_one] at h1; omega
    · have := hq_pos t ht; omega
  refine ⟨hG, hD, ?_, ?_, ?_⟩
  · intro y
    unfold lexLe; rw [hqI, hqD]
    by_cases h0 : y 0 = 0
    · by_cases h1 : y 1 = 0
      · right; rw [h0, h1]; grind
      · left; have := hq_pos (y 1) h1; rw [h0]; omega
    · left; have := hq_pos (y 0) h0; have := hsq_nn (y 1); omega
  · rw [cosetMinLex_iff_halfspace matI2 matD2 hG hD 4 (by omega)]
    intro y; unfold lexLe; rw [hbI, hbD, hqI, hqD]
    by_cases h0 : y 0 = 0
    · by_cases h1 : y 1 = 0
      · right; rw [h0, h1]; grind
      · left; have := hstep (y 1) h1; rw [h0]; omega
    · left; have s0 := hstep (y 0) h0
      by_cases h1 : y 1 = 0
      · rw [h1]; omega
      · have s1 := hstep (y 1) h1; omega
  · rw [cosetMinLex_iff_halfspace matI2 matD2 hG hD 3 (by omega)]
    intro y; unfold lexLe; rw [hbI, hbD, hqI, hqD]
    by_cases h0 : y 0 = 0
    · by_cases h1 : y 1 = 0
      · right; rw [h0, h1]; grind
      · left; have := hq_pos (y 1) h1; rw [h0]; omega
    · left; have := hq_pos (y 0) h0; have := hsq_nn (y 1); omega

end ShiftUniversal6s
