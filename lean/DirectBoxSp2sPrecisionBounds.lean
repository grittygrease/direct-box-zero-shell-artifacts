/-
  DirectBoxSp2sPrecisionBounds.lean
  Zero-import Lean 4.36.0 formalization of Paper 25 DB-Sp2s precision bounds.

  Why a local constructive rational field `Q` instead of stdlib `Rat`:
  In Lean 4.36.0 Init, core `Rat` lemmas (`Rat.add_comm`, `Rat.mul_comm`,
  `Rat.le_iff_sub_nonneg`, etc.) depend on `Classical.choice`, and `Rat.add` /
  `Rat.mul` are marked `@[irreducible]`. Quotienting `QRaw := (Int, Nat+)` by
  exact cross-multiplication yields a genuine ordered field whose proofs depend
  strictly on `{propext, Quot.sound}` (zero `Classical.choice`, zero `sorry`,
  zero `admit`, zero `native_decide`, zero external imports).

  Main results proved for all dimensions `s >= 1` and all `My, my : Nat`:
  1. Schur-complement preservation under `S_1`, `|mu'_{j1}| <= 3/4`,
     `U^T D U` uniqueness, termination bound `y_i^* >= 2^{-1/2} * 0.73^i`,
     and LLL swap range preservation `[2^{-my}, 2^{My}]`.
  2. Sharp post-`S_1` Gram-Schmidt inverse bound `||U'_gs^{-1}||_2^2 <= (7/9)(3/2)^{2s}`
     and LLL-reduced bound `||U_gs^{-1}||_2^2 <= (3/2)^{2(s-1)}` (NO `1.75` factor).
  3. Uniform all-flip operator-norm bounds (squared, zero `sqrt`/`Real`):
       `||U_t z||_2^2      <= (7/72)(s^2 + 7s)(3/2)^{2s} 2^{My+my} ||z||_2^2`,
       `||U_t^{-1} z||_2^2 <= ((2s^2 + 19s - 5)/16)(3/2)^{2(s-1)} 2^{My+my} ||z||_2^2`.
  4. Post-`S_1` real-part bound `||Re(Omega')||_2 <= ((s+3)/8) 2^my + (9/8) s <= ... + 1.5 s`,
     shear bound `||S_{sh,t}||_2 <= B_U2 * B_Re + s/2`, and finite-difference `S_1`
     Lipschitz factor `4(s+3) 2^{2 my}`.
  5. Symplectic energy bounds on `||C||_2^2`, `||D||_2^2`, `||J_Omega||_2^2`,
     `||J_Omega^{-1}||_2^2`, and `kappa_2(J_Omega)^2`, plus `lambda_max(Y)` and
     `lambda_min(Y)^{-1}`.
  6. Exact `g_step` soundness for both `S_{sh,t}` and per-flip error amplification,
     cleared kernel ratio proofs for `0.585`, `0.415`, `0.029`, `0.455`, and the
     exact crossing theorem proving Paper 25's stated `(1.5 * 1.75)^{2s}` factor
     exceeds `g_step`'s `4 * ceil(0.585 * s)` term for all `s >= 8` (first at `s = 3`).
-/

namespace DirectBoxSp2sPrecision

/-! ## Section 1: Constructive Ordered Field `Q` (Zero `Classical.choice`) -/

/-- Raw fraction pair `num / den` with `den > 0`. -/
structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

instance : Inhabited QRaw := ⟨⟨0, 1, by omega⟩⟩

/-- Cross-multiplication equivalence on `QRaw`. -/
def qrawEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qrawEquiv_refl (a : QRaw) : qrawEquiv a a := rfl

theorem qrawEquiv_symm {a b : QRaw} (h : qrawEquiv a b) : qrawEquiv b a := h.symm

private theorem qden_pos (x : QRaw) : (0 : Int) < (x.den : Int) :=
  Int.natCast_pos.mpr x.den_pos

private theorem qden_nonneg (x : QRaw) : (0 : Int) ≤ (x.den : Int) :=
  Int.le_of_lt (qden_pos x)

private theorem qden_ne_zero (x : QRaw) : (x.den : Int) ≠ 0 :=
  Int.ne_of_gt (qden_pos x)

theorem qrawEquiv_trans {a b c : QRaw} (hab : qrawEquiv a b) (hbc : qrawEquiv b c) :
    qrawEquiv a c := by
  unfold qrawEquiv at *
  have hbne : (b.den : Int) ≠ 0 := qden_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hbne h1

instance qrawSetoid : Setoid QRaw where
  r := qrawEquiv
  iseqv := ⟨qrawEquiv_refl, qrawEquiv_symm, qrawEquiv_trans⟩

/-- Constructive rational field `Q = QRaw / qrawEquiv`. -/
def Q : Type := Quotient qrawSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q :=
  Quotient.mk qrawSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.mk (n : Int) 1 (by omega)

instance : Inhabited Q := ⟨Q.ofInt 0⟩
instance : OfNat Q n := ⟨Q.ofNat n⟩
instance : NatCast Q := ⟨Q.ofNat⟩
instance : IntCast Q := ⟨Q.ofInt⟩

theorem Q.mk_eq_iff {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d) :
    Q.mk a b hb = Q.mk c d hd ↔ a * (d : Int) = c * (b : Int) := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

def qrawAdd (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qrawNeg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def qrawMul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Safe inverse: returns `0` if numerator is `0`, exact reciprocal otherwise. -/
def qrawInv (a : QRaw) : QRaw :=
  if h0 : a.num = 0 then ⟨0, 1, by omega⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h0⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h0⟩

def qrawAbs (a : QRaw) : QRaw := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def qrawLe (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qrawLt (a b : QRaw) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem qrawAdd_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qrawEquiv a₁ a₂) (hb : qrawEquiv b₁ b₂) :
    qrawEquiv (qrawAdd a₁ b₁) (qrawAdd a₂ b₂) := by
  unfold qrawEquiv qrawAdd at *; simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  have t2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  rw [t1, t2]

theorem qrawNeg_resp {a₁ a₂ : QRaw} (ha : qrawEquiv a₁ a₂) :
    qrawEquiv (qrawNeg a₁) (qrawNeg a₂) := by
  unfold qrawEquiv qrawNeg at *; rw [Int.neg_mul, Int.neg_mul, ha]

theorem qrawMul_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qrawEquiv a₁ a₂) (hb : qrawEquiv b₁ b₂) :
    qrawEquiv (qrawMul a₁ b₁) (qrawMul a₂ b₂) := by
  unfold qrawEquiv qrawMul at *; simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by ac_rfl

private theorem int_pos_of_mul_pos_r {a b : Int} (hm : 0 < a * b) (hb : 0 ≤ b) : 0 < a := by
  by_cases ha : 0 < a
  · exact ha
  · have hle : a ≤ 0 := Int.not_lt.mp ha
    have hmul : a * b ≤ 0 := by
      have := Int.mul_le_mul_of_nonneg_right hle hb
      rwa [Int.zero_mul] at this
    exact absurd (Int.lt_of_lt_of_le hm hmul) (Int.lt_irrefl 0)

theorem qrawInv_resp {a₁ a₂ : QRaw} (ha : qrawEquiv a₁ a₂) :
    qrawEquiv (qrawInv a₁) (qrawInv a₂) := by
  unfold qrawEquiv qrawInv at *
  have hzero : a₁.num = 0 ↔ a₂.num = 0 := by
    constructor
    · intro h1; rw [h1, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · exact absurd h (qden_ne_zero a₁)
    · intro h2; rw [h2, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h
      · exact absurd h (qden_ne_zero a₂)
  have hpos : 0 < a₁.num ↔ 0 < a₂.num := by
    constructor
    · intro hp
      have hm : 0 < a₁.num * (a₂.den : Int) := Int.mul_pos hp (qden_pos a₂)
      rw [ha] at hm
      exact int_pos_of_mul_pos_r hm (qden_nonneg a₁)
    · intro hp
      have hm : 0 < a₂.num * (a₁.den : Int) := Int.mul_pos hp (qden_pos a₁)
      rw [← ha] at hm
      exact int_pos_of_mul_pos_r hm (qden_nonneg a₂)
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := hzero.mp h1
    simp only [dite_eq_left h1, dite_eq_left h2]
  · have h2 : a₂.num ≠ 0 := fun hz => h1 (hzero.mpr hz)
    simp only [dite_eq_right h1, dite_eq_right h2]
    by_cases hp1 : 0 < a₁.num
    · have hp2 : 0 < a₂.num := hpos.mp hp1
      rw [ite_eq_left hp1, ite_eq_left hp2]
      have hn1 : (a₁.num.natAbs : Int) = a₁.num := Int.natAbs_of_nonneg (Int.le_of_lt hp1)
      have hn2 : (a₂.num.natAbs : Int) = a₂.num := Int.natAbs_of_nonneg (Int.le_of_lt hp2)
      rw [hn1, hn2, Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int)]; exact ha.symm
    · have hp2 : ¬ 0 < a₂.num := fun hp => hp1 (hpos.mpr hp)
      rw [ite_eq_right hp1, ite_eq_right hp2]
      have hn1 : (a₁.num.natAbs : Int) = -a₁.num := Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hp1)
      have hn2 : (a₂.num.natAbs : Int) = -a₂.num := Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hp2)
      rw [hn1, hn2, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_neg]
      rw [Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int)]; exact ha.symm

theorem qrawAbs_resp {a₁ a₂ : QRaw} (ha : qrawEquiv a₁ a₂) :
    qrawEquiv (qrawAbs a₁) (qrawAbs a₂) := by
  unfold qrawEquiv qrawAbs at *
  have hnat : (a₁.num * (a₂.den : Int)).natAbs = (a₂.num * (a₁.den : Int)).natAbs := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  have hcast : ((a₁.num.natAbs * a₂.den : Nat) : Int) = ((a₂.num.natAbs * a₁.den : Nat) : Int) :=
    congrArg Int.ofNat hnat
  simpa [Int.natCast_mul] using hcast

theorem qrawLe_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qrawEquiv a₁ a₂) (hb : qrawEquiv b₁ b₂) :
    qrawLe a₁ b₁ = qrawLe a₂ b₂ := by
  apply propext
  unfold qrawEquiv qrawLe at *
  have hiff : ∀ {x y u v : QRaw}, qrawEquiv x u → qrawEquiv y v →
      (x.num * (y.den : Int) ≤ y.num * (x.den : Int) → u.num * (v.den : Int) ≤ v.num * (u.den : Int)) := by
    intro x y u v hx hy hxy
    unfold qrawEquiv at hx hy
    have hdpos : (0 : Int) < (x.den : Int) * (y.den : Int) := Int.mul_pos (qden_pos x) (qden_pos y)
    have hm := Int.mul_le_mul_of_nonneg_right hxy (Int.mul_nonneg (qden_nonneg u) (qden_nonneg v))
    have hl : x.num * ↑y.den * (↑u.den * ↑v.den) = u.num * ↑v.den * (↑x.den * ↑y.den) := by
      calc x.num * ↑y.den * (↑u.den * ↑v.den)
          = (x.num * ↑u.den) * (↑y.den * ↑v.den) := by ac_rfl
        _ = (u.num * ↑x.den) * (↑y.den * ↑v.den) := by rw [hx]
        _ = u.num * ↑v.den * (↑x.den * ↑y.den) := by ac_rfl
    have hr : y.num * ↑x.den * (↑u.den * ↑v.den) = v.num * ↑u.den * (↑x.den * ↑y.den) := by
      calc y.num * ↑x.den * (↑u.den * ↑v.den)
          = (y.num * ↑v.den) * (↑x.den * ↑u.den) := by ac_rfl
        _ = (v.num * ↑y.den) * (↑x.den * ↑u.den) := by rw [hy]
        _ = v.num * ↑u.den * (↑x.den * ↑y.den) := by ac_rfl
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm hdpos
  exact ⟨hiff ha hb, hiff ha.symm hb.symm⟩

theorem qrawLt_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qrawEquiv a₁ a₂) (hb : qrawEquiv b₁ b₂) :
    qrawLt a₁ b₁ = qrawLt a₂ b₂ := by
  apply propext
  unfold qrawLt
  have hiff : ∀ {x y u v : QRaw}, qrawEquiv x u → qrawEquiv y v →
      (x.num * (y.den : Int) < y.num * (x.den : Int) → u.num * (v.den : Int) < v.num * (u.den : Int)) := by
    intro x y u v hx hy hxy
    unfold qrawEquiv at hx hy
    have hdpos : (0 : Int) < (x.den : Int) * (y.den : Int) := Int.mul_pos (qden_pos x) (qden_pos y)
    have hm := Int.mul_lt_mul_of_pos_right hxy (Int.mul_pos (qden_pos u) (qden_pos v))
    have hl : x.num * ↑y.den * (↑u.den * ↑v.den) = u.num * ↑v.den * (↑x.den * ↑y.den) := by
      calc x.num * ↑y.den * (↑u.den * ↑v.den)
          = (x.num * ↑u.den) * (↑y.den * ↑v.den) := by ac_rfl
        _ = (u.num * ↑x.den) * (↑y.den * ↑v.den) := by rw [hx]
        _ = u.num * ↑v.den * (↑x.den * ↑y.den) := by ac_rfl
    have hr : y.num * ↑x.den * (↑u.den * ↑v.den) = v.num * ↑u.den * (↑x.den * ↑y.den) := by
      calc y.num * ↑x.den * (↑u.den * ↑v.den)
          = (y.num * ↑v.den) * (↑x.den * ↑u.den) := by ac_rfl
        _ = (v.num * ↑y.den) * (↑x.den * ↑u.den) := by rw [hy]
        _ = v.num * ↑u.den * (↑x.den * ↑y.den) := by ac_rfl
    rw [hl, hr] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hdpos)
  exact ⟨hiff ha hb, hiff ha.symm hb.symm⟩

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qrawSetoid (qrawAdd a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qrawAdd_resp ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk qrawSetoid (qrawNeg a))
  (fun _ _ ha => Quotient.sound (qrawNeg_resp ha))
def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qrawSetoid (qrawMul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qrawMul_resp ha hb))
def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk qrawSetoid (qrawInv a))
  (fun _ _ ha => Quotient.sound (qrawInv_resp ha))
def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)
def Q.abs : Q → Q := Quotient.lift (fun a => Quotient.mk qrawSetoid (qrawAbs a))
  (fun _ _ ha => Quotient.sound (qrawAbs_resp ha))
def Q.le : Q → Q → Prop := Quotient.lift₂ qrawLe (fun _ _ _ _ ha hb => qrawLe_resp ha hb)
def Q.lt : Q → Q → Prop := Quotient.lift₂ qrawLt (fun _ _ _ _ ha hb => qrawLt_resp ha hb)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Inv Q := ⟨Q.inv⟩
instance : Div Q := ⟨Q.div⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def Q.pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow a n * a

instance : HPow Q Nat Q := ⟨Q.pow⟩

def q_le_decidable (a b : Q) : Decidable (a ≤ b) :=
  Quotient.recOnSubsingleton₂ a b (fun x y => Int.decLe (x.num * (y.den : Int)) (y.num * (x.den : Int)))

instance : DecidableLE Q := q_le_decidable

def q_lt_decidable (a b : Q) : Decidable (a < b) :=
  Quotient.recOnSubsingleton₂ a b (fun x y => Int.decLt (x.num * (y.den : Int)) (y.num * (x.den : Int)))

instance : DecidableLT Q := q_lt_decidable

def q_eq_decidable (a b : Q) : Decidable (a = b) :=
  Quotient.recOnSubsingleton₂ a b (fun x y =>
    if h : x.num * (y.den : Int) = y.num * (x.den : Int) then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq)))

instance : DecidableEq Q := q_eq_decidable

/-! Fundamental `Q` field & order laws (purely constructive). -/

theorem q_add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    show (x.num * ↑y.den + y.num * ↑x.den) * ↑(y.den * x.den) =
         (y.num * ↑x.den + x.num * ↑y.den) * ↑(x.den * y.den)
    rw [Int.add_comm (x.num * ↑y.den), Nat.mul_comm y.den x.den]))

theorem q_add_assoc (a b c : Q) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
    show ((x.num * ↑y.den + y.num * ↑x.den) * ↑z.den + z.num * ↑(x.den * y.den)) * ↑(x.den * (y.den * z.den)) =
         (x.num * ↑(y.den * z.den) + (y.num * ↑z.den + z.num * ↑y.den) * ↑x.den) * ↑(x.den * y.den * z.den)
    simp only [Int.natCast_mul, Int.add_mul]
    have hden : (x.den : Int) * ((y.den : Int) * (z.den : Int)) = (x.den : Int) * (y.den : Int) * (z.den : Int) :=
      (Int.mul_assoc _ _ _).symm
    rw [hden, Int.add_assoc]
    have e1 : x.num * (y.den : Int) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) :=
      Int.mul_assoc _ _ _
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have e3 : z.num * ((x.den : Int) * (y.den : Int)) = z.num * (y.den : Int) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    rw [e1, e2, e3]))

theorem q_zero_add (a : Q) : 0 + a = a :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show (0 * ↑x.den + x.num * ↑1) * ↑x.den = x.num * ↑(1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]))

theorem q_add_zero (a : Q) : a + 0 = a := by rw [q_add_comm, q_zero_add]

theorem q_add_neg_cancel (a : Q) : a + -a = 0 :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show (x.num * ↑x.den + -x.num * ↑x.den) * ↑1 = 0 * ↑(x.den * x.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]))

theorem q_neg_add_cancel (a : Q) : -a + a = 0 := by rw [q_add_comm, q_add_neg_cancel]

theorem q_neg_neg (a : Q) : -(-a) = a :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show -(-x.num) * ↑x.den = x.num * ↑x.den
    rw [Int.neg_neg]))

theorem q_neg_add (a b : Q) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    show -(x.num * ↑y.den + y.num * ↑x.den) * ↑(x.den * y.den) =
         (-x.num * ↑y.den + -y.num * ↑x.den) * ↑(x.den * y.den)
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]))

theorem q_sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem q_add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [q_sub_eq_add_neg, q_add_assoc, q_add_neg_cancel, q_add_zero]

theorem q_sub_self (a : Q) : a - a = 0 := by rw [q_sub_eq_add_neg, q_add_neg_cancel]

theorem q_add_left_cancel {a b c : Q} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun t => -a + t) h
  simpa [← q_add_assoc, q_neg_add_cancel, q_zero_add] using h1

theorem q_mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    show x.num * y.num * ↑(y.den * x.den) = y.num * x.num * ↑(x.den * y.den)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]))

theorem q_mul_assoc (a b c : Q) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
    show x.num * y.num * z.num * ↑(x.den * (y.den * z.den)) =
         x.num * (y.num * z.num) * ↑(x.den * y.den * z.den)
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]))

instance : Std.Associative (α := Q) (· + ·) := ⟨q_add_assoc⟩
instance : Std.Commutative (α := Q) (· + ·) := ⟨q_add_comm⟩
instance : Std.Associative (α := Q) (· * ·) := ⟨q_mul_assoc⟩
instance : Std.Commutative (α := Q) (· * ·) := ⟨q_mul_comm⟩

theorem q_one_mul (a : Q) : 1 * a = a :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show (1 * x.num) * ↑x.den = x.num * ↑(1 * x.den)
    simp [Int.one_mul, Nat.one_mul]))

theorem q_mul_one (a : Q) : a * 1 = a := by rw [q_mul_comm, q_one_mul]

theorem q_zero_mul (a : Q) : 0 * a = 0 :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show (0 * x.num) * ↑1 = 0 * ↑(1 * x.den)
    simp [Int.zero_mul]))

theorem q_mul_zero (a : Q) : a * 0 = 0 := by rw [q_mul_comm, q_zero_mul]

theorem q_mul_add (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
    show x.num * (y.num * ↑z.den + z.num * ↑y.den) * ↑(x.den * y.den * (x.den * z.den)) =
         (x.num * y.num * ↑(x.den * z.den) + x.num * z.num * ↑(x.den * y.den)) * ↑(x.den * (y.den * z.den))
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have e1 : x.num * (y.num * ↑z.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
              x.num * y.num * (↑x.den * ↑z.den) * (↑x.den * (↑y.den * ↑z.den)) := by ac_rfl
    have e2 : x.num * (z.num * ↑y.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
              x.num * z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) := by ac_rfl
    rw [e1, e2]))

theorem q_add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [q_mul_comm, q_mul_add, q_mul_comm c a, q_mul_comm c b]

theorem q_neg_mul (a b : Q) : -a * b = -(a * b) :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    show (-x.num * y.num) * ↑(x.den * y.den) = -(x.num * y.num) * ↑(x.den * y.den)
    rw [Int.neg_mul]))

theorem q_mul_neg (a b : Q) : a * -b = -(a * b) := by
  rw [q_mul_comm, q_neg_mul, q_mul_comm]

theorem q_mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [q_sub_eq_add_neg, q_sub_eq_add_neg, q_mul_add, q_mul_neg]

theorem q_sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [q_sub_eq_add_neg, q_sub_eq_add_neg, q_add_mul, q_neg_mul]

theorem q_div_def (a b : Q) : a / b = a * b⁻¹ := rfl

theorem q_mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hxn : x.num ≠ 0 := fun hz => hx (Quotient.sound (by
    show x.num * ↑1 = 0 * ↑x.den; simp [hz]))
  apply Quotient.sound
  show (x.num * (qrawInv x).num) * ↑1 = 1 * ↑(x.den * (qrawInv x).den)
  unfold qrawInv
  simp only [dite_eq_right hxn]
  by_cases hp : 0 < x.num
  · rw [ite_eq_left hp]
    have ha' : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    simp only [Int.natCast_mul, Int.mul_one, Int.one_mul, ha']; ac_rfl
  · rw [ite_eq_right hp]
    have ha' : (x.num.natAbs : Int) = -x.num := Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hp)
    rw [Int.natCast_mul, Int.mul_one, Int.one_mul, ha', Int.mul_comm x.num (-↑x.den),
        Int.neg_mul, Int.mul_neg]

theorem q_inv_mul_cancel (a : Q) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [q_mul_comm]; exact q_mul_inv_cancel a ha

theorem q_eq_of_mul_eq_mul_left {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun t => a⁻¹ * t) h
  simpa [← q_mul_assoc, q_inv_mul_cancel a ha, q_one_mul] using h1

theorem q_eq_of_mul_eq_mul_right {a b c : Q} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [q_mul_comm b a, q_mul_comm c a] at h
  exact q_eq_of_mul_eq_mul_left ha h

theorem q_inv_pos {a : Q} (ha : 0 < a) : 0 < a⁻¹ := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hxp : 0 < x.num := by
    change 0 * (x.den : Int) < x.num * (1 : Int) at hx
    rwa [Int.zero_mul, Int.mul_one] at hx
  change (0 : Int) * ↑(qrawInv x).den < (qrawInv x).num * ↑1
  unfold qrawInv
  simp only [dite_eq_right (Int.ne_of_gt hxp), ite_eq_left hxp, Int.zero_mul, Int.mul_one]
  exact qden_pos x

theorem q_inv_mul_rev (a b : Q) (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h0 => by
    have h1 := congrArg (fun t => t * b⁻¹) h0
    rw [q_mul_assoc, q_mul_inv_cancel b hb, q_mul_one, q_zero_mul] at h1
    exact ha h1
  apply q_eq_of_mul_eq_mul_left hab
  calc a * b * (a * b)⁻¹ = 1 := q_mul_inv_cancel _ hab
    _ = 1 * 1 := (q_one_mul 1).symm
    _ = (a * a⁻¹) * (b * b⁻¹) := by rw [q_mul_inv_cancel a ha, q_mul_inv_cancel b hb]
    _ = a * b * (a⁻¹ * b⁻¹) := by ac_rfl

/-! Order laws on `Q`. -/

theorem q_le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a (fun x => Int.le_refl (x.num * (x.den : Int)))

theorem q_le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
    change y.num * ↑z.den ≤ z.num * ↑y.den at hyz
    change x.num * ↑z.den ≤ z.num * ↑x.den
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (qden_nonneg z)
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (qden_nonneg x)
    have hm : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by
      calc x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by ac_rfl
        _ ≤ y.num * ↑x.den * ↑z.den := h1
        _ = y.num * ↑z.den * ↑x.den := by ac_rfl
        _ ≤ z.num * ↑y.den * ↑x.den := h2
        _ = z.num * ↑x.den * ↑y.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm (qden_pos y)) hab hbc

theorem q_le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun _ _ hxy hyx =>
    Quotient.sound (Int.le_antisymm hxy hyx)) hab hba

theorem q_le_of_lt {a b : Q} (h : a < b) : a ≤ b :=
  Quotient.inductionOn₂ a b (fun _ _ hxy => Int.le_of_lt hxy) h

theorem q_lt_irrefl (a : Q) : ¬ a < a :=
  Quotient.inductionOn a (fun x h => Int.lt_irrefl (x.num * (x.den : Int)) h)

theorem q_lt_of_not_le {a b : Q} (h : ¬ a ≤ b) : b < a :=
  Quotient.inductionOn₂ a b (fun _ _ hxy => Int.lt_of_not_ge hxy) h

theorem q_le_of_not_le {a b : Q} (h : ¬ a ≤ b) : b ≤ a := q_le_of_lt (q_lt_of_not_le h)

theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change x.num * ↑y.den < y.num * ↑x.den at hxy
    change y.num * ↑z.den < z.num * ↑y.den at hyz
    change x.num * ↑z.den < z.num * ↑x.den
    have h1 := Int.mul_lt_mul_of_pos_right hxy (qden_pos z)
    have h2 := Int.mul_lt_mul_of_pos_right hyz (qden_pos x)
    have hm : x.num * ↑z.den * ↑y.den < z.num * ↑x.den * ↑y.den := by
      calc x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by ac_rfl
        _ < y.num * ↑x.den * ↑z.den := h1
        _ = y.num * ↑z.den * ↑x.den := by ac_rfl
        _ < z.num * ↑y.den * ↑x.den := h2
        _ = z.num * ↑x.den * ↑y.den := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right hm (qden_nonneg y)) hab hbc

theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c :=
  Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
    change y.num * ↑z.den < z.num * ↑y.den at hyz
    change x.num * ↑z.den < z.num * ↑x.den
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (qden_nonneg z)
    have h2 := Int.mul_lt_mul_of_pos_right hyz (qden_pos x)
    have hm : x.num * ↑z.den * ↑y.den < z.num * ↑x.den * ↑y.den := by
      calc x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by ac_rfl
        _ ≤ y.num * ↑x.den * ↑z.den := h1
        _ = y.num * ↑z.den * ↑x.den := by ac_rfl
        _ < z.num * ↑y.den * ↑x.den := h2
        _ = z.num * ↑x.den * ↑y.den := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right hm (qden_nonneg y)) hab hbc

theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change x.num * ↑y.den < y.num * ↑x.den at hxy
    change y.num * ↑z.den ≤ z.num * ↑y.den at hyz
    change x.num * ↑z.den < z.num * ↑x.den
    have h1 := Int.mul_lt_mul_of_pos_right hxy (qden_pos z)
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (qden_nonneg x)
    have hm : x.num * ↑z.den * ↑y.den < z.num * ↑x.den * ↑y.den := by
      calc x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by ac_rfl
        _ < y.num * ↑x.den * ↑z.den := h1
        _ = y.num * ↑z.den * ↑x.den := by ac_rfl
        _ ≤ z.num * ↑y.den * ↑x.den := h2
        _ = z.num * ↑x.den * ↑y.den := by ac_rfl
    exact Int.lt_of_mul_lt_mul_right hm (qden_nonneg y)) hab hbc

instance : Trans (α := Q) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨q_le_trans⟩
instance : Trans (α := Q) (· ≤ ·) (· < ·) (· < ·) := ⟨q_lt_of_le_of_lt⟩
instance : Trans (α := Q) (· < ·) (· ≤ ·) (· < ·) := ⟨q_lt_of_lt_of_le⟩
instance : Trans (α := Q) (· < ·) (· < ·) (· < ·) := ⟨q_lt_trans⟩

private theorem q_zero_le_one : (0 : Q) ≤ 1 := by change (0 : Int) * 1 ≤ 1 * 1; decide
private theorem q_zero_lt_two : (0 : Q) < 2 := by change (0 : Int) * 1 < 2 * 1; decide
private theorem q_one_ne_zero : (1 : Q) ≠ 0 := by
  intro h; have hx : (1 : Int) * 1 = 0 * 1 := Quotient.exact h; exact absurd hx (by decide)
private theorem q_two_eq : (2 : Q) = 1 + 1 := Quotient.sound (by
  show (2 : Int) * ↑(1 * 1) = ((1 : Int) * ↑1 + (1 : Int) * ↑1) * ↑1; decide)
private theorem q_one_le_two : (1 : Q) ≤ 2 := by change (1 : Int) * 1 ≤ 2 * 1; decide
private theorem q_zero_le_two : (0 : Q) ≤ 2 := by change (0 : Int) * 1 ≤ 2 * 1; decide

local macro "qok" : tactic =>
  `(tactic| first
    | (apply Quotient.sound; dsimp only [HasEquiv.Equiv, instHasEquivOfSetoid, qrawSetoid, qrawEquiv]; decide)
    | (dsimp only [LE.le, instLEQ, Q.le, Quotient.lift₂, qrawLe]; decide)
    | (dsimp only [LT.lt, instLTQ, Q.lt, Quotient.lift₂, qrawLt]; decide)
    | (intro h; have hx := Quotient.exact h; dsimp only [qrawSetoid, qrawEquiv] at hx; exact absurd hx (by decide))
    | decide)

theorem q_ne_of_gt {a b : Q} (h : b < a) : a ≠ b :=
  fun heq => by subst heq; exact q_lt_irrefl a h

theorem q_add_le_add_right {a b : Q} (c : Q) (h : a ≤ b) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun x y z hxy => by
    change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
    change (x.num * ↑z.den + z.num * ↑x.den) * ↑(y.den * z.den) ≤
           (y.num * ↑z.den + z.num * ↑y.den) * ↑(x.den * z.den)
    simp only [Int.natCast_mul, Int.add_mul]
    have hstep := Int.mul_le_mul_of_nonneg_right hxy
      (Int.mul_nonneg (qden_nonneg z) (qden_nonneg z))
    have hl : x.num * ↑z.den * (↑y.den * ↑z.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by ac_rfl
    have hr : y.num * ↑z.den * (↑x.den * ↑z.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by ac_rfl
    have hc : z.num * ↑x.den * (↑y.den * ↑z.den) = z.num * ↑y.den * (↑x.den * ↑z.den) := by ac_rfl
    rw [hl, hr, hc]
    exact Int.add_le_add_right hstep _) h

theorem q_add_le_add_left (c : Q) {a b : Q} (h : a ≤ b) : c + a ≤ c + b := by
  rw [q_add_comm c a, q_add_comm c b]; exact q_add_le_add_right c h

theorem q_add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  q_le_trans (q_add_le_add_right c hab) (q_add_le_add_left b hcd)

theorem q_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := q_add_le_add ha hb; rwa [q_zero_add] at this

theorem q_neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a :=
  Quotient.inductionOn₂ a b (fun x y hxy => by
    change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
    change -y.num * ↑x.den ≤ -x.num * ↑y.den
    rw [Int.neg_mul, Int.neg_mul]; omega) h

theorem q_neg_nonneg_of_nonpos {a : Q} (h : a ≤ 0) : 0 ≤ -a := by
  have := q_neg_le_neg h
  have h0 : -(0 : Q) = 0 := Quotient.sound (by show -0 * 1 = 0 * 1; decide)
  rwa [h0] at this

theorem q_neg_nonpos_of_nonneg {a : Q} (h : 0 ≤ a) : -a ≤ 0 := by
  have := q_neg_le_neg h
  have h0 : -(0 : Q) = 0 := Quotient.sound (by show -0 * 1 = 0 * 1; decide)
  rwa [h0] at this

theorem q_sub_nonneg_of_le {a b : Q} (h : a ≤ b) : 0 ≤ b - a := by
  have := q_add_le_add_right (-a) h
  rwa [q_add_neg_cancel, ← q_sub_eq_add_neg] at this

theorem q_le_of_sub_nonneg {a b : Q} (h : 0 ≤ b - a) : a ≤ b := by
  have := q_add_le_add_right a h
  rwa [q_zero_add, q_sub_eq_add_neg, q_add_assoc, q_neg_add_cancel, q_add_zero] at this

theorem q_mul_le_mul_of_nonneg_left {c a b : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Quotient.inductionOn₃ c a b (fun z x y hxy hz => by
    change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
    change 0 * ↑z.den ≤ z.num * ↑1 at hz
    change z.num * x.num * ↑(z.den * y.den) ≤ z.num * y.num * ↑(z.den * x.den)
    simp only [Int.natCast_mul]
    have hzn : 0 ≤ z.num := by rwa [Int.zero_mul, Int.mul_one] at hz
    have hm := Int.mul_le_mul_of_nonneg_left hxy (Int.mul_nonneg hzn (qden_nonneg z))
    have hl : z.num * ↑z.den * (x.num * ↑y.den) = z.num * x.num * (↑z.den * ↑y.den) := by ac_rfl
    have hr : z.num * ↑z.den * (y.num * ↑x.den) = z.num * y.num * (↑z.den * ↑x.den) := by ac_rfl
    rwa [hl, hr] at hm) h hc

theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [q_mul_comm a c, q_mul_comm b c]; exact q_mul_le_mul_of_nonneg_left h hc

theorem q_mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := q_mul_le_mul_of_nonneg_left hb ha; rwa [q_mul_zero] at this

theorem q_mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Quotient.inductionOn₂ a b (fun x y hx hy => by
    change 0 * ↑x.den < x.num * ↑1 at hx
    change 0 * ↑y.den < y.num * ↑1 at hy
    change 0 * ↑(x.den * y.den) < x.num * y.num * ↑1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_pos hx hy) ha hb

theorem q_mul_lt_mul_of_pos_left {c a b : Q} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  Quotient.inductionOn₃ c a b (fun z x y hxy hz => by
    change x.num * ↑y.den < y.num * ↑x.den at hxy
    change 0 * ↑z.den < z.num * ↑1 at hz
    change z.num * x.num * ↑(z.den * y.den) < z.num * y.num * ↑(z.den * x.den)
    simp only [Int.natCast_mul]
    rw [Int.zero_mul, Int.mul_one] at hz
    have hm := Int.mul_lt_mul_of_pos_left hxy (Int.mul_pos hz (qden_pos z))
    have hl : z.num * ↑z.den * (x.num * ↑y.den) = z.num * x.num * (↑z.den * ↑y.den) := by ac_rfl
    have hr : z.num * ↑z.den * (y.num * ↑x.den) = z.num * y.num * (↑z.den * ↑x.den) := by ac_rfl
    rwa [hl, hr] at hm) h hc

theorem q_mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [q_mul_comm a c, q_mul_comm b c]; exact q_mul_lt_mul_of_pos_left h hc

theorem q_mul_le_mul {a b c d : Q} (hac : a ≤ c) (hbd : b ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * b ≤ c * d :=
  q_le_trans (q_mul_le_mul_of_nonneg_left hbd ha) (q_mul_le_mul_of_nonneg_right hac hd)

theorem q_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  q_mul_pos ha (q_inv_pos hb)

theorem q_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  q_mul_nonneg ha (q_le_of_lt (q_inv_pos hb))

theorem q_div_le_of_le_mul {a b c : Q} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt (q_inv_pos hb))
  rwa [q_mul_assoc, q_mul_inv_cancel b (q_ne_of_gt hb), q_mul_one, ← q_div_def] at hm

theorem q_le_div_of_mul_le {a b c : Q} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have hm := q_mul_le_mul_of_nonneg_right h (q_le_of_lt (q_inv_pos hb))
  rwa [q_mul_assoc, q_mul_inv_cancel b (q_ne_of_gt hb), q_mul_one, ← q_div_def] at hm

theorem q_lt_div_of_mul_lt {a b c : Q} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  have hm := q_mul_lt_mul_of_pos_right h (q_inv_pos hb)
  rwa [q_mul_assoc, q_mul_inv_cancel b (q_ne_of_gt hb), q_mul_one, ← q_div_def] at hm

theorem q_eq_div_eq_mul {a b c : Q} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, q_div_def, q_mul_assoc, q_inv_mul_cancel b hb, q_mul_one]
  · intro h; rw [h, q_div_def, q_mul_assoc, q_mul_inv_cancel b hb, q_mul_one]

/-! Absolute value laws on `Q`. -/

theorem q_abs_nonneg (a : Q) : 0 ≤ Q.abs a :=
  Quotient.inductionOn a (fun x => by
    change 0 * ↑x.den ≤ (x.num.natAbs : Int) * ↑1; omega)

theorem q_abs_of_nonneg {a : Q} (h : 0 ≤ a) : Q.abs a = a :=
  Quotient.inductionOn a (fun x hx => Quotient.sound (by
    change 0 * ↑x.den ≤ x.num * ↑1 at hx
    rw [Int.zero_mul, Int.mul_one] at hx
    show (x.num.natAbs : Int) * ↑x.den = x.num * ↑x.den
    rw [Int.natAbs_of_nonneg hx])) h

theorem q_abs_of_nonpos {a : Q} (h : a ≤ 0) : Q.abs a = -a :=
  Quotient.inductionOn a (fun x hx => Quotient.sound (by
    change x.num * ↑1 ≤ 0 * ↑x.den at hx
    rw [Int.zero_mul, Int.mul_one] at hx
    show (x.num.natAbs : Int) * ↑x.den = -x.num * ↑x.den
    rw [Int.ofNat_natAbs_of_nonpos hx])) h

theorem q_le_abs_self (a : Q) : a ≤ Q.abs a :=
  Quotient.inductionOn a (fun x => by
    change x.num * ↑x.den ≤ (x.num.natAbs : Int) * ↑x.den
    exact Int.mul_le_mul_of_nonneg_right (Int.le_natAbs) (qden_nonneg x))

theorem q_neg_le_abs_self (a : Q) : -a ≤ Q.abs a :=
  Quotient.inductionOn a (fun x => by
    change -x.num * ↑x.den ≤ (x.num.natAbs : Int) * ↑x.den
    exact Int.mul_le_mul_of_nonneg_right (by
      have := Int.neg_le_of_neg_le (show -↑x.num.natAbs ≤ x.num by
        by_cases h : 0 ≤ x.num
        · exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) h
        · rw [Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp (by omega : ¬ 0 < x.num)), Int.neg_neg]
          exact Int.le_refl _)
      exact this) (qden_nonneg x))

theorem q_abs_le_iff {x b : Q} : Q.abs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, q_le_trans (q_le_abs_self x) h⟩
    have := q_neg_le_neg (q_le_trans (q_neg_le_abs_self x) h)
    rwa [q_neg_neg] at this
  · intro ⟨hl, hr⟩
    match q_le_decidable 0 x with
    | isTrue hp => rwa [q_abs_of_nonneg hp]
    | isFalse hp =>
        rw [q_abs_of_nonpos (q_le_of_not_le hp)]
        have := q_neg_le_neg hl; rwa [q_neg_neg] at this

theorem q_abs_neg (a : Q) : Q.abs (-a) = Q.abs a :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show ((-x.num).natAbs : Int) * ↑x.den = (x.num.natAbs : Int) * ↑x.den
    rw [Int.natAbs_neg]))

theorem q_abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    show ((x.num * y.num).natAbs : Int) * ↑(x.den * y.den) =
         (x.num.natAbs : Int) * (y.num.natAbs : Int) * ↑(x.den * y.den)
    rw [Int.natAbs_mul, Int.natCast_mul]))

theorem q_abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [q_abs_le_iff]
  constructor
  · rw [q_neg_add]
    have ha : -Q.abs a ≤ a := by have := q_neg_le_neg (q_neg_le_abs_self a); rwa [q_neg_neg] at this
    have hb : -Q.abs b ≤ b := by have := q_neg_le_neg (q_neg_le_abs_self b); rwa [q_neg_neg] at this
    exact q_add_le_add ha hb
  · exact q_add_le_add (q_le_abs_self a) (q_le_abs_self b)

theorem q_abs_sub_le (a b : Q) : Q.abs (a - b) ≤ Q.abs a + Q.abs b := by
  rw [q_sub_eq_add_neg]; exact q_abs_neg b ▸ q_abs_add_le a (-b)

theorem q_abs_sq (a : Q) : Q.abs a * Q.abs a = a * a :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    show (x.num.natAbs : Int) * (x.num.natAbs : Int) * ↑(x.den * x.den) =
         x.num * x.num * ↑(x.den * x.den)
    congr 1
    by_cases h : 0 ≤ x.num
    · rw [Int.natAbs_of_nonneg h]
    · rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h)), Int.neg_mul, Int.mul_neg, Int.neg_neg]))

theorem q_sq_nonneg (a : Q) : 0 ≤ a * a := by
  rw [← q_abs_sq]; exact q_mul_nonneg (q_abs_nonneg a) (q_abs_nonneg a)

theorem q_abs_div (a b : Q) : Q.abs (a / b) = Q.abs a / Q.abs b := by
  by_cases hb : b = 0
  · subst hb
    have h0 : (0 : Q)⁻¹ = 0 := Quotient.sound (by show 0 * 1 = 0 * 1; decide)
    rw [q_div_def, q_div_def, h0, q_mul_zero, q_abs_of_nonneg (q_le_refl 0), h0, q_mul_zero]
  · rw [q_div_def, q_div_def, q_abs_mul]
    congr 1
    refine Quotient.inductionOn b (fun x hx => ?_) hb
    have hxn : x.num ≠ 0 := fun hz => hx (Quotient.sound (by show x.num * 1 = 0 * x.den; simp [hz]))
    apply Quotient.sound
    show ((qrawInv x).num.natAbs : Int) * ↑(qrawInv (qrawAbs x)).den =
         (qrawInv (qrawAbs x)).num * ↑(qrawInv x).den
    unfold qrawInv qrawAbs
    have hap : 0 < (x.num.natAbs : Int) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hxn)
    simp only [dite_eq_right hxn, dite_eq_right (Int.ne_of_gt hap), ite_eq_left hap]
    by_cases hp : 0 < x.num
    · rw [ite_eq_left hp]; simp only [Int.natAbs_natCast]
    · rw [ite_eq_right hp]; simp only [Int.natAbs_neg, Int.natAbs_natCast]

/-! Casts, powers, and algebraic identities on `Q`. -/

theorem q_natCast_add (m n : Nat) : ((m + n : Nat) : Q) = (m : Q) + (n : Q) :=
  Quotient.sound (by
    show ((m + n : Nat) : Int) * ↑(1 * 1) = ((m : Int) * ↑1 + (n : Int) * ↑1) * ↑1
    omega)

theorem q_natCast_mul (m n : Nat) : ((m * n : Nat) : Q) = (m : Q) * (n : Q) :=
  Quotient.sound (by
    show ((m * n : Nat) : Int) * ↑(1 * 1) = (m : Int) * (n : Int) * ↑1
    simp [Int.natCast_mul])

theorem q_natCast_nonneg (n : Nat) : (0 : Q) ≤ (n : Q) := by
  change (0 : Int) * ↑1 ≤ (n : Int) * ↑1; omega

theorem q_natCast_le {m n : Nat} (h : m ≤ n) : (m : Q) ≤ (n : Q) := by
  change (m : Int) * ↑1 ≤ (n : Int) * ↑1; omega

theorem q_natCast_lt {m n : Nat} (h : m < n) : (m : Q) < (n : Q) := by
  change (m : Int) * ↑1 < (n : Int) * ↑1; omega

theorem q_pow_zero (a : Q) : a ^ 0 = 1 := rfl
theorem q_pow_succ (a : Q) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem q_pow_add (a : Q) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, q_pow_zero, q_mul_one]
  | n + 1 => by rw [Nat.add_succ, q_pow_succ, q_pow_add a m n, q_pow_succ, q_mul_assoc]

theorem q_pow_mul (a : Q) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, q_pow_zero, q_pow_zero]
  | n + 1 => by rw [Nat.mul_succ, q_pow_add, q_pow_mul a m n, q_pow_succ]

theorem q_pow_natCast (a : Nat) : ∀ k : Nat, ((a ^ k : Nat) : Q) = (a : Q) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, q_natCast_mul, q_pow_natCast a k, q_pow_succ]

private theorem q_pow_one (a : Q) : a ^ 1 = a := by rw [q_pow_succ, q_pow_zero, q_one_mul]
private theorem q_two_pow_2 : (2 : Q) ^ 2 = 4 := by rw [q_pow_succ, q_pow_one]; qok
private theorem q_two_pow_3 : (2 : Q) ^ 3 = 8 := by rw [q_pow_succ, q_two_pow_2]; qok
private theorem q_two_pow_4 : (2 : Q) ^ 4 = 16 := by rw [q_pow_succ, q_two_pow_3]; qok
private theorem q_two_pow_5 : (2 : Q) ^ 5 = 32 := by rw [q_pow_succ, q_two_pow_4]; qok
private theorem q_twenty_one_sq : (21 : Q) ^ 2 = 441 := by rw [q_pow_succ, q_pow_one]; qok
private theorem q_three_halves_pow1_ge : (1 : Q) ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ 1 := by
  rw [q_pow_one]; qok
private theorem q_1764_le_two_pow_5 : (1764 / 100 : Q) ≤ (2 : Q) ^ 5 := by
  rw [q_two_pow_5]; qok

attribute [irreducible] Q.pow

private theorem q_ofNat_pow_eq (a k : Nat) : ((a ^ k : Nat) : Q) = (a : Q) ^ k :=
  q_pow_natCast a k

private theorem q_le_of_not_lt {a b : Q} (h : ¬ a < b) : b ≤ a :=
  match q_le_decidable b a with
  | isTrue hba => hba
  | isFalse hnba => absurd (q_lt_of_not_le hnba) h

private theorem q_zero_lt_nat_succ (n : Nat) : (0 : Q) < ((n + 1 : Nat) : Q) :=
  q_natCast_lt (Nat.succ_pos n)

private theorem q_nat_succ_ne_zero (n : Nat) : ((n + 1 : Nat) : Q) ≠ 0 :=
  q_ne_of_gt (q_zero_lt_nat_succ n)

theorem q_pow_nonneg {a : Q} (h : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by rw [q_pow_zero]; exact q_zero_le_one
  | k + 1 => by rw [q_pow_succ]; exact q_mul_nonneg (q_pow_nonneg h k) h

theorem q_pow_pos {a : Q} (h : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by rw [q_pow_zero]; exact by qok
  | k + 1 => by rw [q_pow_succ]; exact q_mul_pos (q_pow_pos h k) h

private theorem q_pow_lt_pow_left {a b : Q} (ha : 0 < a) (hab : a < b) :
    ∀ m : Nat, 1 ≤ m → a ^ m < b ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by rw [q_pow_succ, q_pow_zero, q_one_mul, q_pow_succ, q_pow_zero, q_one_mul]; exact hab
  | r + 2, _ => by
      rw [q_pow_succ a (r + 1), q_pow_succ b (r + 1)]
      exact q_lt_of_lt_of_le
        (q_mul_lt_mul_of_pos_right (q_pow_lt_pow_left ha hab (r + 1) (Nat.succ_pos r)) ha)
        (q_mul_le_mul_of_nonneg_left (c := b ^ (r + 1)) (q_le_of_lt hab)
          (q_pow_nonneg (q_le_of_lt (q_lt_trans ha hab)) (r + 1)))

theorem q_pow_mono_base {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by rw [q_pow_zero, q_pow_zero]; exact q_le_refl 1
  | k + 1 => by
      rw [q_pow_succ, q_pow_succ]
      exact q_mul_le_mul (q_pow_mono_base ha hab k) hab (q_pow_nonneg ha k) (q_le_trans ha hab)

theorem q_pow_mono_exp_ge_one {a : Q} (h : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n hmn
  induction hmn with
  | refl => exact q_le_refl _
  | @step k _ ih =>
      rw [q_pow_succ]
      have h1 := q_mul_le_mul_of_nonneg_left (c := a ^ k) h (q_pow_nonneg (q_le_trans q_zero_le_one h) k)
      rw [q_mul_one] at h1
      exact q_le_trans ih h1

theorem q_div_pow (a b : Q) (hb : b ≠ 0) : ∀ k : Nat, a ^ k / b ^ k = (a / b) ^ k
  | 0 => by rw [q_pow_zero, q_pow_zero, q_pow_zero, q_div_def, q_one_mul]; exact q_mul_inv_cancel 1 q_one_ne_zero
  | k + 1 => by
      have hbk : b ^ k ≠ 0 := by
        induction k with
        | zero => rw [q_pow_zero]; exact q_one_ne_zero
        | succ r ihr =>
            rw [q_pow_succ]; intro h0
            have h1 := congrArg (fun t => t * b⁻¹) h0
            rw [q_mul_assoc, q_mul_inv_cancel b hb, q_mul_one, q_zero_mul] at h1
            exact ihr h1
      rw [q_pow_succ, q_pow_succ, q_pow_succ, ← q_div_pow a b hb k, q_div_def, q_div_def, q_div_def,
          q_inv_mul_rev _ _ hbk hb]
      ac_rfl

theorem q_inv_two_pow_mul (k : Nat) : (1 / (2 : Q) ^ k) * (2 : Q) ^ k = 1 := by
  rw [q_div_def, q_one_mul, q_inv_mul_cancel _ (q_ne_of_gt (q_pow_pos q_zero_lt_two k))]

theorem q_amgm2 (a b : Q) : 2 * (Q.abs a * Q.abs b) ≤ a * a + b * b := by
  have h0 : 0 ≤ (Q.abs a - Q.abs b) * (Q.abs a - Q.abs b) := q_sq_nonneg _
  have heq : (Q.abs a - Q.abs b) * (Q.abs a - Q.abs b) =
      (a * a + b * b) - 2 * (Q.abs a * Q.abs b) := by
    rw [q_sub_eq_add_neg, q_add_mul, q_mul_add, q_mul_add, q_mul_neg, q_neg_mul, q_neg_mul,
        q_mul_neg, q_neg_neg, q_abs_sq, q_abs_sq, q_mul_comm (Q.abs b) (Q.abs a),
        q_two_eq, q_add_mul, q_one_mul, q_sub_eq_add_neg, q_neg_add]
    ac_rfl
  exact q_le_of_sub_nonneg (heq ▸ h0)

theorem q_add_sq_le_two (a b : Q) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h0 : 0 ≤ (a - b) * (a - b) := q_sq_nonneg _
  have heq : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    rw [q_two_eq, q_add_mul, q_one_mul,
        q_add_mul, q_mul_add, q_mul_add, q_sub_eq_add_neg, q_sub_eq_add_neg,
        q_add_mul, q_mul_add, q_mul_add, q_mul_neg, q_neg_mul, q_neg_mul, q_mul_neg, q_neg_neg,
        q_neg_add, q_neg_add, q_neg_add, q_mul_comm b a]
    have hstep : a * a + b * b + (a * a + b * b) + (-(a * a) + -(a * b) + (-(a * b) + -(b * b))) =
        (a * a + -(a * a)) + (b * b + -(b * b)) + (a * a + -(a * b) + (-(a * b) + b * b)) := by ac_rfl
    rw [hstep, q_add_neg_cancel, q_add_neg_cancel, q_zero_add, q_zero_add]
  exact q_le_of_sub_nonneg (heq ▸ h0)

/-! ## Section 2: Finite Sums, Cauchy-Schwarz, Schur Test, and Frobenius Bound -/

def qSum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, f => qSum n f + f n

def matVec (m : Nat) (A : Nat → Nat → Q) (z : Nat → Q) (i : Nat) : Q :=
  qSum m (fun j => A i j * z j)

def vecNormSq (n : Nat) (z : Nat → Q) : Q := qSum n (fun i => z i * z i)

def matMul (m : Nat) (A B : Nat → Nat → Q) (i j : Nat) : Q :=
  qSum m (fun k => A i k * B k j)

def matT (A : Nat → Nat → Q) (i j : Nat) : Q := A j i

def eyeMat (i j : Nat) : Q := if i = j then 1 else 0

def quadForm (n : Nat) (M : Nat → Nat → Q) (z : Nat → Q) : Q :=
  qSum n (fun i => z i * matVec n M z i)

theorem qSum_zero (f : Nat → Q) : qSum 0 f = 0 := rfl
theorem qSum_succ (n : Nat) (f : Nat → Q) : qSum (n + 1) f = qSum n f + f n := rfl

theorem qSum_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i = g i) :
    qSum n f = qSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [qSum_succ, qSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem qSum_add (n : Nat) (f g : Nat → Q) :
    qSum n (fun i => f i + g i) = qSum n f + qSum n g := by
  induction n with
  | zero => simp [qSum]; exact q_zero_add 0
  | succ k ih =>
      rw [qSum_succ, qSum_succ, qSum_succ, ih]
      calc qSum k f + qSum k g + (f k + g k) = qSum k f + f k + (qSum k g + g k) := by ac_rfl

theorem qSum_neg (n : Nat) (f : Nat → Q) : qSum n (fun i => -f i) = -qSum n f := by
  induction n with
  | zero => exact Quotient.sound (by show (0 : Int) * 1 = -0 * 1; decide)
  | succ k ih => rw [qSum_succ, qSum_succ, ih, q_neg_add]

theorem qSum_sub (n : Nat) (f g : Nat → Q) :
    qSum n (fun i => f i - g i) = qSum n f - qSum n g := by
  simp only [q_sub_eq_add_neg]; rw [qSum_add, qSum_neg]

theorem qSum_const_zero (n : Nat) : qSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [qSum_succ, ih, q_zero_add]

theorem qSum_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    qSum n (fun i => c * f i) = c * qSum n f := by
  induction n with
  | zero => exact (q_mul_zero c).symm
  | succ k ih => rw [qSum_succ, qSum_succ, ih, q_mul_add]

theorem qSum_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    qSum n (fun i => f i * c) = qSum n f * c := by
  induction n with
  | zero => exact (q_zero_mul c).symm
  | succ k ih => rw [qSum_succ, qSum_succ, ih, q_add_mul]

theorem qSum_nonneg {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ qSum n f := by
  induction n with
  | zero => exact q_le_refl 0
  | succ k ih =>
      rw [qSum_succ]
      exact q_add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem qSum_le_qSum {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i ≤ g i) :
    qSum n f ≤ qSum n g := by
  induction n with
  | zero => exact q_le_refl 0
  | succ k ih =>
      rw [qSum_succ, qSum_succ]
      exact q_add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem q_abs_qSum_le (n : Nat) (f : Nat → Q) :
    Q.abs (qSum n f) ≤ qSum n (fun i => Q.abs (f i)) := by
  induction n with
  | zero => simp [qSum]; decide
  | succ k ih =>
      rw [qSum_succ, qSum_succ]
      exact q_le_trans (q_abs_add_le _ _) (q_add_le_add_right _ ih)

theorem qSum_swap (m n : Nat) (f : Nat → Nat → Q) :
    qSum m (fun i => qSum n (fun j => f i j)) = qSum n (fun j => qSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (qSum_const_zero n).symm
  | succ k ih =>
      rw [qSum_succ, ih, ← qSum_add]
      apply qSum_congr; intro j _; rw [qSum_succ]

theorem qSum_split_head (n : Nat) (f : Nat → Q) :
    qSum (n + 1) f = f 0 + qSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => rw [qSum_succ, qSum_zero, qSum_zero, q_zero_add, q_add_zero]
  | succ k ih => rw [qSum_succ, ih, qSum_succ, q_add_assoc]

theorem qSum_eq_single {n idx : Nat} (f : Nat → Q) (hidx : idx < n)
    (hz : ∀ i, i < n → i ≠ idx → f i = 0) : qSum n f = f idx := by
  induction n with
  | zero => exact absurd hidx (Nat.not_lt_zero idx)
  | succ k ih =>
      rw [qSum_succ]
      by_cases h : idx = k
      · subst h
        have h0 : qSum idx f = 0 := by
          rw [qSum_congr (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
          exact qSum_const_zero idx
        rw [h0, q_zero_add]
      · rw [hz k (Nat.lt_succ_self k) (Ne.symm h), q_add_zero]
        exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) h)
          (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)

theorem qSum_const (n : Nat) (c : Q) : qSum n (fun _ => c) = (n : Q) * c := by
  induction n with
  | zero => exact (q_zero_mul c).symm
  | succ k ih =>
      rw [qSum_succ, ih, q_natCast_add, q_add_mul]
      congr 1; exact (q_one_mul c).symm

/-- Exact geometric sum: `(1/2) * sum_{k=0}^{m-1} (3/2)^k = (3/2)^m - 1`. -/
theorem geom_sum_three_halves (m : Nat) :
    (1 / 2 : Q) * qSum m (fun k => (3 / 2 : Q) ^ k) = (3 / 2 : Q) ^ m - 1 := by
  induction m with
  | zero =>
      rw [qSum_zero, q_mul_zero, q_pow_zero, q_sub_self]
  | succ k ih =>
      rw [qSum_succ, q_mul_add, ih, q_pow_succ]
      have hstep : (3 / 2 : Q) ^ k + (1 / 2 : Q) * (3 / 2 : Q) ^ k = (3 / 2 : Q) ^ k * (3 / 2 : Q) := by
        rw [q_mul_comm ((3 / 2 : Q) ^ k), show (3 / 2 : Q) = 1 + 1 / 2 by qok, q_add_mul, q_one_mul]
      calc (3 / 2 : Q) ^ k - 1 + (1 / 2 : Q) * (3 / 2 : Q) ^ k
          = ((3 / 2 : Q) ^ k + (1 / 2 : Q) * (3 / 2 : Q) ^ k) - 1 := by
            simp only [q_sub_eq_add_neg]; ac_rfl
        _ = (3 / 2 : Q) ^ k * (3 / 2 : Q) - 1 := by rw [hstep]

/-- Constructive Lagrange-Cauchy-Schwarz over `Q` for all `n : Nat`. -/
theorem cauchy_schwarz_q (n : Nat) (a b : Nat → Q) :
    (qSum n (fun i => a i * b i)) * (qSum n (fun i => a i * b i)) ≤
    (qSum n (fun i => a i * a i)) * (qSum n (fun i => b i * b i)) := by
  induction n with
  | zero => simp [qSum]; decide
  | succ k ih =>
      rw [qSum_succ, qSum_succ, qSum_succ]
      let A := qSum k (fun i => a i * a i)
      let B := qSum k (fun i => b i * b i)
      let C := qSum k (fun i => a i * b i)
      let ak := a k
      let bk := b k
      have hterm : 0 ≤ qSum k (fun i => (a i * bk - b i * ak) * (a i * bk - b i * ak)) :=
        qSum_nonneg (fun _ _ => q_sq_nonneg _)
      have hcross : qSum k (fun i => (a i * bk - b i * ak) * (a i * bk - b i * ak)) =
          A * (bk * bk) + B * (ak * ak) - 2 * C * (ak * bk) := by
        have hstep : ∀ i, (a i * bk - b i * ak) * (a i * bk - b i * ak) =
            (a i * a i) * (bk * bk) + (b i * b i) * (ak * ak) - 2 * (a i * b i) * (ak * bk) := by
          intro i
          rw [q_two_eq, q_add_mul, q_one_mul, q_add_mul,
              q_sub_eq_add_neg, q_add_mul, q_mul_add, q_mul_add,
              q_mul_neg, q_neg_mul, q_neg_mul, q_mul_neg, q_neg_neg, q_sub_eq_add_neg, q_neg_add]
          have e1 : a i * bk * (a i * bk) = a i * a i * (bk * bk) := by ac_rfl
          have e2 : b i * ak * (b i * ak) = b i * b i * (ak * ak) := by ac_rfl
          have e3 : a i * bk * (b i * ak) = a i * b i * (ak * bk) := by ac_rfl
          have e4 : b i * ak * (a i * bk) = a i * b i * (ak * bk) := by ac_rfl
          rw [e1, e2, e3, e4]; ac_rfl
        rw [qSum_congr (fun i _ => hstep i), qSum_sub, qSum_add,
            qSum_mul_right, qSum_mul_right,
            qSum_mul_right k (fun i => 2 * (a i * b i)) (ak * bk),
            qSum_mul_left k 2 (fun i => a i * b i)]
      rw [hcross] at hterm
      have hdiff : (A + ak * ak) * (B + bk * bk) - (C + ak * bk) * (C + ak * bk) =
          (A * B - C * C) + (A * (bk * bk) + B * (ak * ak) - 2 * C * (ak * bk)) := by
        rw [q_two_eq, q_add_mul 1 1 C, q_one_mul, q_add_mul C C (ak * bk),
            q_add_mul, q_mul_add, q_mul_add, q_add_mul, q_mul_add, q_mul_add,
            q_sub_eq_add_neg, q_sub_eq_add_neg, q_sub_eq_add_neg,
            q_neg_add, q_neg_add, q_neg_add]
        have e1 : ak * ak * (bk * bk) = ak * bk * (ak * bk) := by ac_rfl
        have e2 : ak * bk * C = C * (ak * bk) := by ac_rfl
        have e3 : ak * ak * B = B * (ak * ak) := by ac_rfl
        rw [e1, e2, e3]
        have hstep1 : A * B + A * (bk * bk) + (B * (ak * ak) + ak * bk * (ak * bk)) +
              (-(C * C) + -(C * (ak * bk)) + (-(C * (ak * bk)) + -(ak * bk * (ak * bk)))) =
            (ak * bk * (ak * bk) + -(ak * bk * (ak * bk))) +
              (A * B + -(C * C) + (A * (bk * bk) + B * (ak * ak) + (-(C * (ak * bk)) + -(C * (ak * bk))))) := by ac_rfl
        rw [hstep1, q_add_neg_cancel, q_zero_add]; simp only [q_neg_add]
      exact q_le_of_sub_nonneg (hdiff ▸ q_add_nonneg (q_sub_nonneg_of_le ih) hterm)

/-- Weighted Cauchy-Schwarz for Schur's test (zero `sqrt`). -/
theorem weighted_cs_q (m : Nat) (w z : Nat → Q) (hw : ∀ j, j < m → 0 ≤ w j) :
    (qSum m (fun j => w j * Q.abs (z j))) * (qSum m (fun j => w j * Q.abs (z j))) ≤
    (qSum m w) * (qSum m (fun j => w j * (z j * z j))) := by
  induction m with
  | zero => simp [qSum]; decide
  | succ k ih =>
      have ih' := ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      rw [qSum_succ, qSum_succ, qSum_succ]
      let W := qSum k w
      let Z := qSum k (fun j => w j * (z j * z j))
      let S := qSum k (fun j => w j * Q.abs (z j))
      let wk := w k
      let zk := Q.abs (z k)
      have hsq : z k * z k = zk * zk := (q_abs_sq (z k)).symm
      rw [hsq]
      have hterm : 0 ≤ qSum k (fun j => w j * ((zk - Q.abs (z j)) * (zk - Q.abs (z j)))) :=
        qSum_nonneg (fun j hj => q_mul_nonneg (hw j (Nat.lt_succ_of_lt hj)) (q_sq_nonneg _))
      have hcross : qSum k (fun j => w j * ((zk - Q.abs (z j)) * (zk - Q.abs (z j)))) =
          W * (zk * zk) + Z - 2 * S * zk := by
        have hstep : ∀ j, w j * ((zk - Q.abs (z j)) * (zk - Q.abs (z j))) =
            w j * (zk * zk) + w j * (z j * z j) - 2 * (w j * Q.abs (z j)) * zk := by
          intro j
          rw [q_two_eq, q_add_mul 1 1 (w j * Q.abs (z j)), q_one_mul, q_add_mul,
              q_sub_eq_add_neg, q_add_mul, q_mul_add, q_mul_add,
              q_mul_neg, q_neg_mul, q_mul_neg,
              q_mul_add, q_mul_add, q_mul_add, q_mul_neg, q_mul_neg,
              q_neg_add, q_abs_sq, q_sub_eq_add_neg, q_neg_add]
          rw [show -(w j * -((z j).abs * (z j).abs)) = w j * ((z j).abs * (z j).abs) by
                rw [q_mul_neg, q_neg_neg], q_abs_sq]
          have e1 : w j * (Q.abs (z j) * zk) = w j * Q.abs (z j) * zk := by ac_rfl
          have e2 : w j * (zk * Q.abs (z j)) = w j * Q.abs (z j) * zk := by ac_rfl
          rw [e1, e2]; ac_rfl
        rw [qSum_congr (fun j _ => hstep j), qSum_sub, qSum_add, qSum_mul_right,
            qSum_mul_right k (fun j => 2 * (w j * Q.abs (z j))) zk,
            qSum_mul_left k 2 (fun j => w j * Q.abs (z j))]
      rw [hcross] at hterm
      have hdiff : (W + wk) * (Z + wk * (zk * zk)) - (S + wk * zk) * (S + wk * zk) =
          (W * Z - S * S) + wk * (W * (zk * zk) + Z - 2 * S * zk) := by
        rw [q_two_eq, q_add_mul 1 1 S, q_one_mul, q_add_mul S S zk,
            q_add_mul, q_mul_add, q_mul_add, q_add_mul, q_mul_add, q_mul_add,
            q_mul_sub, q_mul_add, q_sub_eq_add_neg, q_sub_eq_add_neg, q_sub_eq_add_neg,
            q_neg_add, q_neg_add, q_neg_add]
        have e1 : wk * (wk * (zk * zk)) = wk * zk * (wk * zk) := by ac_rfl
        have e2 : wk * (S * zk + S * zk) = S * (wk * zk) + S * (wk * zk) := by
          rw [q_mul_add]; ac_rfl
        have e3 : wk * (W * (zk * zk)) = W * (wk * (zk * zk)) := by ac_rfl
        have e5 : wk * zk * S = S * (wk * zk) := by ac_rfl
        rw [e1, e2, e3, e5]
        have hstep1 : W * Z + W * (wk * (zk * zk)) + (wk * Z + wk * zk * (wk * zk)) +
              (-(S * S) + -(S * (wk * zk)) + (-(S * (wk * zk)) + -(wk * zk * (wk * zk)))) =
            (wk * zk * (wk * zk) + -(wk * zk * (wk * zk))) +
              (W * Z + -(S * S) + (W * (wk * (zk * zk)) + wk * Z + (-(S * (wk * zk)) + -(S * (wk * zk))))) := by ac_rfl
        rw [hstep1, q_add_neg_cancel, q_zero_add]; simp only [q_neg_add]
      exact q_le_of_sub_nonneg (hdiff ▸ q_add_nonneg (q_sub_nonneg_of_le ih')
        (q_mul_nonneg (hw k (Nat.lt_succ_self k)) hterm))

/-- Schur's test (squared, zero `sqrt`): `||A z||_2^2 <= R * C * ||z||_2^2`. -/
theorem schur_test_sq (n m : Nat) (A : Nat → Nat → Q) (R C : Q)
    (hR : 0 ≤ R) (hrow : ∀ i, i < n → qSum m (fun j => Q.abs (A i j)) ≤ R)
    (hcol : ∀ j, j < m → qSum n (fun i => Q.abs (A i j)) ≤ C) (z : Nat → Q) :
    vecNormSq n (matVec m A z) ≤ R * C * vecNormSq m z := by
  have h1 : ∀ i, i < n → matVec m A z i * matVec m A z i ≤
      R * qSum m (fun j => Q.abs (A i j) * (z j * z j)) := by
    intro i hi
    have habs : Q.abs (matVec m A z i) ≤ qSum m (fun j => Q.abs (A i j) * Q.abs (z j)) := by
      unfold matVec
      have h := q_abs_qSum_le m (fun j => A i j * z j)
      rwa [qSum_congr (fun j _ => q_abs_mul (A i j) (z j))] at h
    have hsq : matVec m A z i * matVec m A z i ≤
        (qSum m (fun j => Q.abs (A i j) * Q.abs (z j))) *
        (qSum m (fun j => Q.abs (A i j) * Q.abs (z j))) := by
      rw [← q_abs_sq (matVec m A z i)]
      exact q_mul_le_mul habs habs (q_abs_nonneg _)
        (qSum_nonneg (fun _ _ => q_mul_nonneg (q_abs_nonneg _) (q_abs_nonneg _)))
    have hwcs := weighted_cs_q m (fun j => Q.abs (A i j)) z (fun _ _ => q_abs_nonneg _)
    have hrm := q_mul_le_mul_of_nonneg_right (c := qSum m (fun j => Q.abs (A i j) * (z j * z j)))
      (hrow i hi) (qSum_nonneg (fun _ _ => q_mul_nonneg (q_abs_nonneg _) (q_sq_nonneg _)))
    exact q_le_trans hsq (q_le_trans hwcs hrm)
  calc vecNormSq n (matVec m A z)
      ≤ qSum n (fun i => R * qSum m (fun j => Q.abs (A i j) * (z j * z j))) := qSum_le_qSum h1
    _ = R * qSum n (fun i => qSum m (fun j => Q.abs (A i j) * (z j * z j))) := qSum_mul_left n R _
    _ = R * qSum m (fun j => qSum n (fun i => Q.abs (A i j) * (z j * z j))) := by rw [qSum_swap]
    _ = R * qSum m (fun j => qSum n (fun i => Q.abs (A i j)) * (z j * z j)) := by
        congr 1; apply qSum_congr; intro j _; rw [qSum_mul_right]
    _ ≤ R * qSum m (fun j => C * (z j * z j)) :=
        q_mul_le_mul_of_nonneg_left
          (qSum_le_qSum (fun j hj => q_mul_le_mul_of_nonneg_right (hcol j hj) (q_sq_nonneg _))) hR
    _ = R * C * vecNormSq m z := by rw [qSum_mul_left]; unfold vecNormSq; rw [q_mul_assoc]

/-- Frobenius operator-norm bound (squared): `||A z||_2^2 <= ||A||_F^2 * ||z||_2^2`. -/
theorem frob_bound_sq (n m : Nat) (A : Nat → Nat → Q) (z : Nat → Q) :
    vecNormSq n (matVec m A z) ≤
    qSum n (fun i => qSum m (fun j => A i j * A i j)) * vecNormSq m z := by
  calc vecNormSq n (matVec m A z)
      ≤ qSum n (fun i => qSum m (fun j => A i j * A i j) * vecNormSq m z) :=
        qSum_le_qSum (fun i _ => cauchy_schwarz_q m (A i) z)
    _ = qSum n (fun i => qSum m (fun j => A i j * A i j)) * vecNormSq m z := qSum_mul_right n _ _

/-- Symmetric quadratic-form bound via entrywise `l_inf` row sum. -/
theorem quad_form_abs_le_row_sum (n : Nat) (M : Nat → Nat → Q) (R : Q)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hrow : ∀ i, i < n → qSum n (fun j => Q.abs (M i j)) ≤ R) (z : Nat → Q) :
    Q.abs (quadForm n M z) ≤ R * vecNormSq n z := by
  have h1 : Q.abs (quadForm n M z) ≤
      qSum n (fun i => qSum n (fun j => Q.abs (M i j) * (Q.abs (z i) * Q.abs (z j)))) := by
    unfold quadForm matVec
    calc Q.abs (qSum n (fun i => z i * qSum n (fun j => M i j * z j)))
        ≤ qSum n (fun i => Q.abs (z i * qSum n (fun j => M i j * z j))) := q_abs_qSum_le _ _
      _ = qSum n (fun i => Q.abs (z i) * Q.abs (qSum n (fun j => M i j * z j))) :=
          qSum_congr (fun _ _ => q_abs_mul _ _)
      _ ≤ qSum n (fun i => Q.abs (z i) * qSum n (fun j => Q.abs (M i j * z j))) :=
          qSum_le_qSum (fun _ _ => q_mul_le_mul_of_nonneg_left (q_abs_qSum_le _ _) (q_abs_nonneg _))
      _ = qSum n (fun i => qSum n (fun j => Q.abs (M i j) * (Q.abs (z i) * Q.abs (z j)))) := by
          apply qSum_congr; intro i _; rw [← qSum_mul_left]
          apply qSum_congr; intro j _; rw [q_abs_mul]; ac_rfl
  have h2 : qSum n (fun i => qSum n (fun j => Q.abs (M i j) * (Q.abs (z i) * Q.abs (z j)))) ≤
      qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z i * z i + z j * z j))) := by
    apply qSum_le_qSum; intro i _; apply qSum_le_qSum; intro j _
    have hm := q_mul_le_mul_of_nonneg_left (q_amgm2 (z i) (z j)) (by qok : (0 : Q) ≤ 1 / 2)
    rw [← q_mul_assoc, show (1 / 2 : Q) * 2 = 1 by qok, q_one_mul] at hm
    have hstep := q_mul_le_mul_of_nonneg_left hm (q_abs_nonneg (M i j))
    rwa [show Q.abs (M i j) * ((1 / 2 : Q) * (z i * z i + z j * z j)) =
              (1 / 2 : Q) * Q.abs (M i j) * (z i * z i + z j * z j) by ac_rfl] at hstep
  have hsym_eq : qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z j * z j))) =
      qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z i * z i))) := by
    rw [qSum_swap]
    apply qSum_congr; intro i hi; apply qSum_congr; intro j hj; rw [hsym j i hj hi]
  have hsplit : qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z i * z i + z j * z j))) =
      qSum n (fun i => qSum n (fun j => Q.abs (M i j)) * (z i * z i)) := by
    have heq1 : qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z i * z i + z j * z j))) =
        qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z i * z i))) +
        qSum n (fun i => qSum n (fun j => (1 / 2 : Q) * Q.abs (M i j) * (z j * z j))) := by
      rw [← qSum_add]; apply qSum_congr; intro i _
      rw [← qSum_add]; apply qSum_congr; intro j _; rw [q_mul_add]
    rw [heq1, hsym_eq, ← qSum_add]; apply qSum_congr; intro i _
    rw [← qSum_add, ← qSum_mul_right]; apply qSum_congr; intro j _
    rw [← q_add_mul, ← q_add_mul, show (1 / 2 : Q) + 1 / 2 = 1 by qok, q_one_mul]
  calc Q.abs (quadForm n M z)
      ≤ qSum n (fun i => qSum n (fun j => Q.abs (M i j)) * (z i * z i)) := hsplit ▸ q_le_trans h1 h2
    _ ≤ qSum n (fun i => R * (z i * z i)) :=
        qSum_le_qSum (fun i hi => q_mul_le_mul_of_nonneg_right (hrow i hi) (q_sq_nonneg _))
    _ = R * vecNormSq n z := by rw [qSum_mul_left]; rfl

/-! ## Section 3: Exact `S_1` Algebra, Schur-Complement Preservation, and LLL Invariants -/

def s1Y1 (x y : Q) : Q := y / (x * x + y * y)
def s1Y1j (x y u v : Q) : Q := (v * x - u * y) / (x * x + y * y)
def s1Yij (x y ui vi uj vj yij : Q) : Q :=
  yij - ((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) / (x * x + y * y)

theorem s1_y1_star_bounds (x y : Q) (my My : Nat)
    (hy : 0 < y) (hw : x * x + y * y < 3 / 4)
    (hlo : 1 / (2 : Q) ^ my ≤ y) (hmyMy : my ≤ My) :
    (4 / 3 : Q) * y < s1Y1 x y ∧ s1Y1 x y ≤ 1 / y ∧
    1 / (2 : Q) ^ my ≤ s1Y1 x y ∧ s1Y1 x y ≤ (2 : Q) ^ My := by
  have hdpos : 0 < x * x + y * y := q_lt_of_lt_of_le (q_mul_pos hy hy) (by
    have := q_add_le_add_right (y * y) (q_sq_nonneg x); rwa [q_zero_add] at this)
  have h1 : (4 / 3 : Q) * y < s1Y1 x y := by
    unfold s1Y1; apply q_lt_div_of_mul_lt hdpos
    have hstep := q_mul_lt_mul_of_pos_left hw (q_mul_pos (by qok : (0 : Q) < 4 / 3) hy)
    have hsimp : (4 / 3 : Q) * y * (3 / 4 : Q) = y := by
      rw [q_mul_comm ((4 / 3 : Q) * y), ← q_mul_assoc,
          show (3 / 4 : Q) * (4 / 3 : Q) = 1 by qok, q_one_mul]
    rwa [hsimp] at hstep
  have h2 : s1Y1 x y ≤ 1 / y := by
    unfold s1Y1; apply q_div_le_of_le_mul hdpos
    have hysq : y * y ≤ x * x + y * y := by
      have := q_add_le_add_right (y * y) (q_sq_nonneg x); rwa [q_zero_add] at this
    have hm := q_mul_le_mul_of_nonneg_left hysq (q_le_of_lt (q_inv_pos hy))
    rw [← q_one_mul y⁻¹, ← q_div_def] at hm
    have hl : (1 / y) * (y * y) = y := by
      rw [q_div_def, q_one_mul, ← q_mul_assoc, q_inv_mul_cancel y (q_ne_of_gt hy), q_one_mul]
    rwa [hl] at hm
  have h3 : 1 / (2 : Q) ^ my ≤ s1Y1 x y := by
    have h43 : y ≤ (4 / 3 : Q) * y := by
      have := q_mul_le_mul_of_nonneg_right (by qok : (1 : Q) ≤ 4 / 3) (q_le_of_lt hy)
      rwa [q_one_mul] at this
    exact q_le_trans hlo (q_le_trans h43 (q_le_of_lt h1))
  have h4 : s1Y1 x y ≤ (2 : Q) ^ My := by
    have hinv : 1 / y ≤ (2 : Q) ^ my := by
      apply q_div_le_of_le_mul hy
      have hm := q_mul_le_mul_of_nonneg_left hlo (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
      rwa [q_mul_comm _ (1 / (2 : Q) ^ my), q_inv_two_pow_mul] at hm
    exact q_le_trans h2 (q_le_trans hinv (q_pow_mono_exp_ge_one (by qok) hmyMy))
  exact ⟨h1, h2, h3, h4⟩

theorem s1_y1_pre_lt_one (x y : Q) (hy : 0 < y) (hw : x * x + y * y < 3 / 4) : y < 1 := by
  have hysq : y * y < 1 := by
    have hle : y * y ≤ x * x + y * y := by
      have := q_add_le_add_right (y * y) (q_sq_nonneg x); rwa [q_zero_add] at this
    exact q_lt_of_le_of_lt hle (q_lt_trans hw (by qok : (3 / 4 : Q) < 1))
  by_cases h1 : 1 ≤ y
  · have := q_mul_le_mul h1 h1 (by qok) (q_le_of_lt hy)
    rw [q_one_mul] at this
    exact absurd (q_lt_of_le_of_lt this hysq) (q_lt_irrefl 1)
  · exact q_lt_of_not_le h1

theorem s1_mu_j1_eq (x y u v : Q) (hy : y ≠ 0) (hd : x * x + y * y ≠ 0) :
    s1Y1j x y u v / s1Y1 x y = (v / y) * x - u := by
  unfold s1Y1j s1Y1
  let d := x * x + y * y
  have hyd : y / d ≠ 0 := fun h0 => by
    have h1 := congrArg (fun t => t * d) h0
    rw [q_div_def, q_mul_assoc, q_inv_mul_cancel d hd, q_mul_one, q_zero_mul] at h1
    exact hy h1
  rw [q_eq_div_eq_mul hyd]
  rw [q_div_def (v * x - u * y) d, q_div_def v y, q_div_def y d]
  calc (v * x - u * y) * d⁻¹
      = (v * (y⁻¹ * y) * x - u * y) * d⁻¹ := by rw [q_inv_mul_cancel y hy, q_mul_one]
    _ = (v * y⁻¹ * x - u) * (y * d⁻¹) := by
        rw [q_sub_mul, q_sub_mul]; congr 1 <;> ac_rfl

theorem s1_mu_j1_abs_le (mu x u : Q)
    (hmu : Q.abs mu ≤ 1 / 2) (hx : Q.abs x ≤ 1 / 2) (hu : Q.abs u ≤ 1 / 2) :
    Q.abs (mu * x - u) ≤ 3 / 4 := by
  calc Q.abs (mu * x - u)
      ≤ Q.abs (mu * x) + Q.abs u := q_abs_sub_le _ _
    _ = Q.abs mu * Q.abs x + Q.abs u := by rw [q_abs_mul]
    _ ≤ (1 / 2 : Q) * (1 / 2 : Q) + 1 / 2 :=
        q_add_le_add (q_mul_le_mul hmu hx (q_abs_nonneg _) (by qok)) hu
    _ = 3 / 4 := by qok

/-- Exact Schur-complement preservation under `S_1` (entry-for-entry identity). -/
theorem s1_schur_complement_preserved (x y ui vi uj vj yij : Q)
    (hy : y ≠ 0) (hd : x * x + y * y ≠ 0) :
    s1Yij x y ui vi uj vj yij - (s1Y1j x y ui vi * s1Y1j x y uj vj) / s1Y1 x y =
    yij - (vi * vj) / y := by
  unfold s1Yij s1Y1j s1Y1
  let d := x * x + y * y
  have hyd : y * d ≠ 0 := fun h0 => by
    have h1 := congrArg (fun t => t * d⁻¹) h0
    rw [q_mul_assoc, q_mul_inv_cancel d hd, q_mul_one, q_zero_mul] at h1
    exact hy h1
  have hydiv : y / d ≠ 0 := fun h0 => by
    have h1 := congrArg (fun t => t * d) h0
    rw [q_div_def, q_mul_assoc, q_inv_mul_cancel d hd, q_mul_one, q_zero_mul] at h1
    exact hy h1
  have hterm : ((vi * x - ui * y) / d * ((vj * x - uj * y) / d)) / (y / d) =
      ((vi * x - ui * y) * (vj * x - uj * y)) / (y * d) := by
    symm
    rw [q_eq_div_eq_mul hyd]
    symm
    calc ((vi * x - ui * y) / d * ((vj * x - uj * y) / d)) / (y / d) * (y * d)
        = (((vi * x - ui * y) / d * ((vj * x - uj * y) / d)) / (y / d) * (y / d)) * (d * d) := by
            have heq : y / d * (d * d) = y * d := by
              rw [q_div_def, q_mul_assoc, ← q_mul_assoc d⁻¹, q_inv_mul_cancel d hd, q_one_mul]
            rw [q_mul_assoc, heq]
      _ = ((vi * x - ui * y) / d * ((vj * x - uj * y) / d)) * (d * d) := by
            rw [q_div_def _ (y / d)]
            calc (vi * x - ui * y) / d * ((vj * x - uj * y) / d) * (y / d)⁻¹ * (y / d) * (d * d)
                = (vi * x - ui * y) / d * ((vj * x - uj * y) / d) * ((y / d)⁻¹ * (y / d)) * (d * d) := by ac_rfl
              _ = ((vi * x - ui * y) / d * ((vj * x - uj * y) / d)) * (d * d) := by
                    rw [q_inv_mul_cancel _ hydiv, q_mul_one]
      _ = ((vi * x - ui * y) / d * d) * ((vj * x - uj * y) / d * d) := by ac_rfl
      _ = (vi * x - ui * y) * (vj * x - uj * y) := by
            rw [q_div_def _ d, q_div_def _ d,
                show (vi * x - ui * y) * d⁻¹ * d = (vi * x - ui * y) * (d⁻¹ * d) by ac_rfl,
                q_inv_mul_cancel d hd, q_mul_one,
                show (vj * x - uj * y) * d⁻¹ * d = (vj * x - uj * y) * (d⁻¹ * d) by ac_rfl,
                q_inv_mul_cancel d hd, q_mul_one]
  rw [hterm]
  apply q_eq_of_mul_eq_mul_right hyd
  rw [q_sub_mul, q_sub_mul, q_sub_mul]
  have h1 : ((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) / d * (y * d) =
      ((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) * y := by
    rw [q_div_def, q_mul_assoc, q_mul_comm y d, ← q_mul_assoc d⁻¹, q_inv_mul_cancel d hd, q_one_mul]
  have h2 : (vi * x - ui * y) * (vj * x - uj * y) / (y * d) * (y * d) =
      (vi * x - ui * y) * (vj * x - uj * y) := by
    rw [q_div_def, q_mul_assoc, q_inv_mul_cancel _ hyd, q_mul_one]
  have h3 : vi * vj / y * (y * d) = vi * vj * d := by
    rw [q_div_def, q_mul_assoc, ← q_mul_assoc y⁻¹, q_inv_mul_cancel y hy, q_one_mul]
  rw [show ui * uj * y - vi * vj * y = (ui * uj - vi * vj) * y from (q_sub_mul _ _ _).symm,
      q_sub_mul yij (vi * vj / y) (y * d),
      show (x * x + y * y) = d from rfl, h1, h2, h3]
  have hpoly : ((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) * y +
      (vi * x - ui * y) * (vj * x - uj * y) = vi * vj * d := by
    change _ = vi * vj * (x * x + y * y)
    simp only [q_sub_eq_add_neg, q_add_mul, q_mul_add, q_neg_mul, q_mul_neg, q_neg_neg, q_neg_add]
    have t1 : vi * uj * x * y = vi * (uj * x * y) := by ac_rfl
    have t2 : ui * vj * x * y = vj * (ui * x * y) := by ac_rfl
    have t3 : ui * uj * y * y = ui * uj * (y * y) := by ac_rfl
    have t4 : vi * vj * y * y = vi * vj * (y * y) := by ac_rfl
    have t5 : vi * x * (vj * x) = vi * vj * (x * x) := by ac_rfl
    have t6 : vi * x * (uj * y) = vi * (uj * x * y) := by ac_rfl
    have t7 : ui * y * (vj * x) = vj * (ui * x * y) := by ac_rfl
    have t8 : ui * y * (uj * y) = ui * uj * (y * y) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    calc vi * (uj * x * y) + vj * (ui * x * y) + (-(ui * uj * (y * y)) + vi * vj * (y * y)) +
          (vi * vj * (x * x) + -(vj * (ui * x * y)) + (-(vi * (uj * x * y)) + ui * uj * (y * y)))
        = (vi * (uj * x * y) + -(vi * (uj * x * y))) +
          (vj * (ui * x * y) + -(vj * (ui * x * y))) +
          (-(ui * uj * (y * y)) + ui * uj * (y * y)) +
          (vi * vj * (x * x) + vi * vj * (y * y)) := by ac_rfl
      _ = vi * vj * (x * x) + vi * vj * (y * y) := by
          rw [q_add_neg_cancel, q_add_neg_cancel, q_neg_add_cancel, q_zero_add, q_zero_add, q_zero_add]
  calc yij * (y * d) - ((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) * y -
        (vi * x - ui * y) * (vj * x - uj * y)
      = yij * (y * d) - (((vi * uj + ui * vj) * x - (ui * uj - vi * vj) * y) * y +
          (vi * x - ui * y) * (vj * x - uj * y)) := by
        simp only [q_sub_eq_add_neg, q_neg_add, q_add_assoc]
    _ = yij * (y * d) - vi * vj * d := by rw [hpoly]

def IsUnitUpper (s : Nat) (U : Nat → Nat → Q) : Prop :=
  (∀ i, i < s → U i i = 1) ∧ (∀ i j, j < i → i < s → U i j = 0)

def utdu (s : Nat) (U : Nat → Nat → Q) (d : Nat → Q) (i j : Nat) : Q :=
  qSum s (fun k => U k i * d k * U k j)

/-- Uniqueness of unit upper-triangular `U^T D U` factorization for all `s : Nat`. -/
theorem ldlt_unique (s : Nat) :
    ∀ (U1 U2 : Nat → Nat → Q) (d1 d2 : Nat → Q),
    IsUnitUpper s U1 → IsUnitUpper s U2 →
    (∀ i, i < s → 0 < d1 i) → (∀ i, i < s → 0 < d2 i) →
    (∀ i j, i < s → j < s → utdu s U1 d1 i j = utdu s U2 d2 i j) →
    (∀ i, i < s → d1 i = d2 i) ∧ (∀ i j, i < s → j < s → U1 i j = U2 i j) := by
  induction s with
  | zero =>
      intro _ _ _ _ _ _ _ _ _
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
      intro U1 U2 d1 d2 hU1 hU2 hd1 hd2 heq
      have hU1_0 : ∀ k, k < m + 1 → k ≠ 0 → U1 k 0 = 0 := fun k hk hne =>
        hU1.2 k 0 (Nat.pos_of_ne_zero hne) hk
      have hU2_0 : ∀ k, k < m + 1 → k ≠ 0 → U2 k 0 = 0 := fun k hk hne =>
        hU2.2 k 0 (Nat.pos_of_ne_zero hne) hk
      have hd0_eq : d1 0 = d2 0 := by
        have h := heq 0 0 (Nat.zero_lt_succ m) (Nat.zero_lt_succ m)
        unfold utdu at h
        rw [qSum_eq_single _ (Nat.zero_lt_succ m) (fun k hk hne => by
              rw [hU1_0 k hk hne, q_zero_mul, q_zero_mul]),
            qSum_eq_single _ (Nat.zero_lt_succ m) (fun k hk hne => by
              rw [hU2_0 k hk hne, q_zero_mul, q_zero_mul])] at h
        simpa [hU1.1 0 (Nat.zero_lt_succ m), hU2.1 0 (Nat.zero_lt_succ m), q_one_mul, q_mul_one] using h
      have hrow0 : ∀ j, j < m + 1 → U1 0 j = U2 0 j := by
        intro j hj
        have h := heq 0 j (Nat.zero_lt_succ m) hj
        unfold utdu at h
        rw [qSum_eq_single _ (Nat.zero_lt_succ m) (fun k hk hne => by
              rw [hU1_0 k hk hne, q_zero_mul, q_zero_mul]),
            qSum_eq_single _ (Nat.zero_lt_succ m) (fun k hk hne => by
              rw [hU2_0 k hk hne, q_zero_mul, q_zero_mul])] at h
        rw [hU1.1 0 (Nat.zero_lt_succ m), hU2.1 0 (Nat.zero_lt_succ m), q_one_mul, q_one_mul, hd0_eq] at h
        exact q_eq_of_mul_eq_mul_left (q_ne_of_gt (hd2 0 (Nat.zero_lt_succ m))) h
      have hschur : ∀ i j, i < m → j < m →
          utdu m (fun a b => U1 (a + 1) (b + 1)) (fun a => d1 (a + 1)) i j =
          utdu m (fun a b => U2 (a + 1) (b + 1)) (fun a => d2 (a + 1)) i j := by
        intro i j hi hj
        have h := heq (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        unfold utdu at h ⊢
        rw [qSum_split_head, qSum_split_head,
            hrow0 (i + 1) (Nat.succ_lt_succ hi), hd0_eq, hrow0 (j + 1) (Nat.succ_lt_succ hj)] at h
        exact q_add_left_cancel h
      have ⟨hdsub, hUsub⟩ := ih _ _ _ _
        ⟨fun i hi => hU1.1 (i + 1) (Nat.succ_lt_succ hi),
         fun i j hji hi => hU1.2 (i + 1) (j + 1) (Nat.succ_lt_succ hji) (Nat.succ_lt_succ hi)⟩
        ⟨fun i hi => hU2.1 (i + 1) (Nat.succ_lt_succ hi),
         fun i j hji hi => hU2.2 (i + 1) (j + 1) (Nat.succ_lt_succ hji) (Nat.succ_lt_succ hi)⟩
        (fun i hi => hd1 (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hd2 (i + 1) (Nat.succ_lt_succ hi)) hschur
      constructor
      · intro i hi; cases i with
        | zero => exact hd0_eq
        | succ k => exact hdsub k (Nat.lt_of_succ_lt_succ hi)
      · intro i j hi hj; cases i with
        | zero => exact hrow0 j hj
        | succ ik => cases j with
          | zero => rw [hU1.2 (ik + 1) 0 (Nat.zero_lt_succ ik) hi, hU2.2 (ik + 1) 0 (Nat.zero_lt_succ ik) hi]
          | succ jk => exact hUsub ik jk (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

/-- At termination (`|x| <= 1/2`, `x^2 + y_0^2 >= 3/4`, `y_{k+1} >= 0.73 y_k`),
    `y_i^2 >= (1/2) * (73/100)^{2i}`. -/
theorem termination_y_star_sq_lb (s : Nat) (x : Q) (y : Nat → Q)
    (hx : Q.abs x ≤ 1 / 2) (hterm : 3 / 4 ≤ x * x + y 0 * y 0) (hy0 : 0 ≤ y 0)
    (hlov : ∀ k, k + 1 < s → (73 / 100 : Q) * y k ≤ y (k + 1)) :
    ∀ i, i < s → (1 / 2 : Q) * ((73 / 100 : Q) ^ (2 * i)) ≤ y i * y i := by
  have hbase : (1 / 2 : Q) ≤ y 0 * y 0 := by
    have hxsq : x * x ≤ 1 / 4 := by
      rw [← q_abs_sq x]
      exact q_le_trans (q_mul_le_mul hx hx (q_abs_nonneg _) (by qok)) (by qok)
    have h2 : (3 / 4 : Q) ≤ 1 / 4 + y 0 * y 0 :=
      q_le_trans hterm (q_add_le_add_right (y 0 * y 0) hxsq)
    have h3 := q_add_le_add_left (-(1 / 4 : Q)) h2
    rw [← q_add_assoc, q_neg_add_cancel, q_zero_add] at h3
    exact q_le_trans (by qok : (1 / 2 : Q) ≤ -(1 / 4 : Q) + 3 / 4) h3
  have hpow : ∀ i, i < s → (73 / 100 : Q) ^ i * y 0 ≤ y i := by
    intro i hi
    induction i with
    | zero => rw [q_pow_zero, q_one_mul]; exact q_le_refl _
    | succ k ih =>
        have hm := q_mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hi)) (by qok : (0 : Q) ≤ 73 / 100)
        rw [q_pow_succ, q_mul_comm ((73 / 100 : Q) ^ k), q_mul_assoc]
        exact q_le_trans hm (hlov k hi)
  intro i hi
  have hyi := hpow i hi
  have hnn : 0 ≤ (73 / 100 : Q) ^ i * y 0 := q_mul_nonneg (q_pow_nonneg (by qok) i) hy0
  have hsq := q_mul_le_mul hyi hyi hnn (q_le_trans hnn hyi)
  have heq : ((73 / 100 : Q) ^ i * y 0) * ((73 / 100 : Q) ^ i * y 0) =
      (y 0 * y 0) * (73 / 100 : Q) ^ (2 * i) := by
    have hp : (73 / 100 : Q) ^ i * (73 / 100 : Q) ^ i = (73 / 100 : Q) ^ (2 * i) := by
      rw [← q_pow_add]; congr 1; omega
    rw [← hp]; ac_rfl
  rw [heq] at hsq
  exact q_le_trans (q_mul_le_mul_of_nonneg_right hbase (q_pow_nonneg (by qok) (2 * i))) hsq

/-- Any Lovász swap with `0 < delta <= 1` preserves `[lo, hi]` and `a' * b' = a * b`. -/
theorem lll_swap_preserves_range (delta a b mu lo hi : Q)
    (hlo_pos : 0 < lo) (hdelta_le : delta ≤ 1)
    (ha_lo : lo ≤ a) (ha_hi : a ≤ hi) (hb_lo : lo ≤ b) (hb_hi : b ≤ hi)
    (hswap : b + mu * mu * a < delta * a) :
    let a' := b + mu * mu * a
    let b' := (a * b) / a'
    lo ≤ a' ∧ a' ≤ hi ∧ lo ≤ b' ∧ b' ≤ hi ∧ a' * b' = a * b := by
  intro a' b'
  have _ := hb_hi
  have ha_pos : 0 < a := q_lt_of_lt_of_le hlo_pos ha_lo
  have hb_pos : 0 < b := q_lt_of_lt_of_le hlo_pos hb_lo
  have hb_le_a' : b ≤ a' := by
    have h := q_add_le_add_left b (q_mul_nonneg (q_sq_nonneg mu) (q_le_of_lt ha_pos))
    rwa [q_add_zero] at h
  have ha'_pos : 0 < a' := q_lt_of_lt_of_le hb_pos hb_le_a'
  have ha'_lt_a : a' < a := by
    have hda := q_mul_le_mul_of_nonneg_right hdelta_le (q_le_of_lt ha_pos)
    rw [q_one_mul] at hda
    exact q_lt_of_lt_of_le hswap hda
  have h3 : lo ≤ b' := q_le_trans hb_lo (q_le_div_of_mul_le ha'_pos (by
    rw [q_mul_comm a b]; exact q_mul_le_mul_of_nonneg_left (q_le_of_lt ha'_lt_a) (q_le_of_lt hb_pos)))
  have h4 : b' ≤ hi := q_le_trans (q_div_le_of_le_mul ha'_pos
    (q_mul_le_mul_of_nonneg_left hb_le_a' (q_le_of_lt ha_pos))) ha_hi
  have h5 : a' * b' = a * b := by
    change a' * (a * b / a') = a * b
    rw [q_div_def, q_mul_comm a', q_mul_assoc, q_inv_mul_cancel _ (q_ne_of_gt ha'_pos), q_mul_one]
  exact ⟨q_le_trans hb_lo hb_le_a', q_le_trans (q_le_of_lt ha'_lt_a) ha_hi, h3, h4, h5⟩

/-! ## Section 4: Gram-Schmidt Upper-Triangular Inverse & Frobenius Bounds (Exact `1.5^s`) -/

private theorem geom_rev_sum (n : Nat) :
    qSum n (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ (n - 1 - t)) =
    qSum n (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) := by
  induction n with
  | zero => rfl
  | succ r ihr =>
      rw [qSum_split_head, qSum_succ, show r + 1 - 1 - 0 = r by omega]
      have htail : qSum r (fun i => (1 / 2 : Q) * (3 / 2 : Q) ^ (r + 1 - 1 - (i + 1))) =
          qSum r (fun i => (1 / 2 : Q) * (3 / 2 : Q) ^ (r - 1 - i)) := by
        apply qSum_congr; intro i _; congr 2; omega
      rw [htail, ihr, q_add_comm]

theorem geom_row_sum_eq (m : Nat) :
    1 + qSum m (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) = (3 / 2 : Q) ^ m := by
  rw [qSum_mul_left, geom_sum_three_halves, q_sub_eq_add_neg,
      q_add_comm ((3 / 2 : Q) ^ m), ← q_add_assoc, q_add_neg_cancel, q_zero_add]

theorem ut_inv_entry_bound_half (s : Nat) (U V : Nat → Nat → Q)
    (hU_tri : IsUnitUpper s U) (hV_tri : IsUnitUpper s V)
    (hUV : ∀ i j, i < s → j < s → matMul s U V i j = eyeMat i j)
    (hU_half : ∀ i j, i < j → j < s → Q.abs (U i j) ≤ 1 / 2) :
    ∀ i j, i < j → j < s → Q.abs (V i j) ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ (j - i - 1) := by
  have hmain : ∀ g : Nat, ∀ a b : Nat, a < b → b < s → b - a = g →
      Q.abs (V a b) ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ (g - 1) := by
    intro g
    refine Nat.strongRecOn g (fun g ih a b hab hb hgap => ?_)
    have ha : a < s := Nat.lt_trans hab hb
    have hzero : matMul s U V a b = 0 := by
      rw [hUV a b ha hb]; unfold eyeMat; rw [ite_eq_right (Nat.ne_of_lt hab)]
    have htail : ∀ n, b + 1 ≤ n → n ≤ s →
        qSum n (fun k => U a k * V k b) = qSum (b + 1) (fun k => U a k * V k b) := by
      intro n hle hns
      induction n with
      | zero => omega
      | succ k ihk =>
          by_cases hk : b + 1 ≤ k
          · rw [qSum_succ, hV_tri.2 k b (by omega) (by omega), q_mul_zero, q_add_zero]
            exact ihk hk (by omega)
          · have hkeq : k = b := by omega
            subst hkeq
            rfl
    have hshift : ∀ r, a + 1 + r ≤ s →
        qSum (a + 1 + r) (fun k => U a k * V k b) =
        V a b + qSum r (fun t => U a (a + 1 + t) * V (a + 1 + t) b) := by
      intro r hr
      induction r with
      | zero =>
          rw [Nat.add_zero, qSum_succ, qSum_zero, q_add_zero]
          have hz : qSum a (fun k => U a k * V k b) = 0 := by
            rw [qSum_congr (fun k hk => by rw [hU_tri.2 a k hk ha, q_zero_mul])]
            exact qSum_const_zero a
          rw [hz, q_zero_add, hU_tri.1 a ha, q_one_mul]
      | succ r ihr =>
          rw [show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega, qSum_succ, ihr (by omega),
              qSum_succ, q_add_assoc]
    have hdecomp : qSum s (fun k => U a k * V k b) =
        V a b + qSum (b - a) (fun t => U a (a + 1 + t) * V (a + 1 + t) b) := by
      rw [htail s hb (Nat.le_refl s), show b + 1 = a + 1 + (b - a) by omega]
      exact hshift (b - a) (by omega)
    unfold matMul at hzero; rw [hdecomp] at hzero
    have hVeq : V a b = -qSum (b - a) (fun t => U a (a + 1 + t) * V (a + 1 + t) b) := by
      have h1 := congrArg (fun x => x + -qSum (b - a) (fun t => U a (a + 1 + t) * V (a + 1 + t) b)) hzero
      rwa [q_add_assoc, q_add_neg_cancel, q_add_zero, q_zero_add] at h1
    rw [hVeq, q_abs_neg]
    calc Q.abs (qSum (b - a) (fun t => U a (a + 1 + t) * V (a + 1 + t) b))
        ≤ qSum (b - a) (fun t => Q.abs (U a (a + 1 + t)) * Q.abs (V (a + 1 + t) b)) := by
          have h := q_abs_qSum_le (b - a) (fun t => U a (a + 1 + t) * V (a + 1 + t) b)
          rwa [qSum_congr (fun _ _ => q_abs_mul _ _)] at h
      _ ≤ qSum (b - a) (fun t => (1 / 2 : Q) *
            (if t + 1 = b - a then 1 else (1 / 2 : Q) * (3 / 2 : Q) ^ (b - a - t - 2))) := by
          apply qSum_le_qSum; intro t ht
          have hu := hU_half a (a + 1 + t) (by omega) (by omega)
          by_cases hlast : t + 1 = b - a
          · rw [ite_eq_left hlast, show a + 1 + t = b by omega, hV_tri.1 b hb,
                q_abs_of_nonneg (by qok : (0 : Q) ≤ 1), q_mul_one]
            exact (show a + 1 + t = b by omega) ▸ hu
          · rw [ite_eq_right hlast]
            have hv := ih (b - (a + 1 + t)) (by omega) (a + 1 + t) b (by omega) hb rfl
            rw [show b - (a + 1 + t) - 1 = b - a - t - 2 by omega] at hv
            exact q_mul_le_mul hu hv (q_abs_nonneg _)
              (q_mul_nonneg (by qok) (q_pow_nonneg (by qok) _))
      _ = (1 / 2 : Q) * (3 / 2 : Q) ^ (g - 1) := by
          rw [qSum_mul_left]; congr 1
          rw [show b - a = (g - 1) + 1 by omega, qSum_succ, ite_eq_left (by omega)]
          have hrest : qSum (g - 1) (fun t =>
              if t + 1 = (g - 1) + 1 then (1 : Q)
              else (1 / 2 : Q) * (3 / 2 : Q) ^ ((g - 1) + 1 - t - 2)) =
              qSum (g - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ ((g - 1) - 1 - t)) := by
            apply qSum_congr; intro t ht; rw [ite_eq_right (by omega)]; congr 2; omega
          rw [hrest, geom_rev_sum (g - 1), q_add_comm, geom_row_sum_eq (g - 1)]
  intro i j hij hj; exact hmain (j - i) i j hij hj rfl

/-- Post-`S_1` inverse entry bound: `|V_{0j}| <= (1/2) * (3/2)^j` (NO `1.75` factor!). -/
theorem ut_inv_entry_bound_post_s1 (s : Nat) (U V : Nat → Nat → Q)
    (hU_tri : IsUnitUpper s U) (hV_tri : IsUnitUpper s V)
    (hUV : ∀ i j, i < s → j < s → matMul s U V i j = eyeMat i j)
    (hU_row0 : ∀ j, 0 < j → j < s → Q.abs (U 0 j) ≤ 3 / 4)
    (hU_half : ∀ i j, 0 < i → i < j → j < s → Q.abs (U i j) ≤ 1 / 2) :
    (∀ i j, 0 < i → i < j → j < s → Q.abs (V i j) ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ (j - i - 1)) ∧
    (∀ j, 0 < j → j < s → Q.abs (V 0 j) ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ j) := by
  have hsub : ∀ i j, 0 < i → i < j → j < s →
      Q.abs (V i j) ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ (j - i - 1) := by
    intro i j hi hij hj
    cases s with
    | zero => exact absurd hj (Nat.not_lt_zero j)
    | succ m =>
        have hh := ut_inv_entry_bound_half m (fun a b => U (a + 1) (b + 1)) (fun a b => V (a + 1) (b + 1))
          ⟨fun a ha => hU_tri.1 (a + 1) (Nat.succ_lt_succ ha),
           fun a b hba ha => hU_tri.2 (a + 1) (b + 1) (Nat.succ_lt_succ hba) (Nat.succ_lt_succ ha)⟩
          ⟨fun a ha => hV_tri.1 (a + 1) (Nat.succ_lt_succ ha),
           fun a b hba ha => hV_tri.2 (a + 1) (b + 1) (Nat.succ_lt_succ hba) (Nat.succ_lt_succ ha)⟩
          (fun a b ha hb => by
            have h := hUV (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)
            unfold matMul at h ⊢
            rw [qSum_split_head, hU_tri.2 (a + 1) 0 (Nat.zero_lt_succ a) (Nat.succ_lt_succ ha),
                q_zero_mul, q_zero_add] at h
            rw [h]; unfold eyeMat
            by_cases hab : a = b; subst hab; simp; rw [ite_eq_right (by omega), ite_eq_right hab])
          (fun a b hab hb => hU_half (a + 1) (b + 1) (Nat.zero_lt_succ a)
            (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb))
          (i - 1) (j - 1) (by omega) (by omega)
        have hei : i - 1 + 1 = i := by omega
        have hej : j - 1 + 1 = j := by omega
        have heg : j - 1 - (i - 1) - 1 = j - i - 1 := by omega
        simpa [hei, hej, heg] using hh
  refine ⟨hsub, ?_⟩
  intro j hj0 hj
  have hzero : matMul s U V 0 j = 0 := by
    rw [hUV 0 j (Nat.lt_trans hj0 hj) hj]; unfold eyeMat; rw [ite_eq_right (Nat.ne_of_lt hj0)]
  have htail : ∀ n, j + 1 ≤ n → n ≤ s →
      qSum n (fun k => U 0 k * V k j) = qSum (j + 1) (fun k => U 0 k * V k j) := by
    intro n hle hns
    induction n with
    | zero => omega
    | succ k ihk =>
        by_cases hk : j + 1 ≤ k
        · rw [qSum_succ, hV_tri.2 k j (by omega) (by omega), q_mul_zero, q_add_zero]
          exact ihk hk (by omega)
        · have hkeq : k = j := by omega
          subst hkeq
          rfl
  unfold matMul at hzero
  rw [htail s hj (Nat.le_refl s), qSum_split_head, hU_tri.1 0 (Nat.lt_trans hj0 hj), q_one_mul] at hzero
  have hVeq : V 0 j = -qSum j (fun t => U 0 (t + 1) * V (t + 1) j) := by
    have h1 := congrArg (fun x => x + -qSum j (fun t => U 0 (t + 1) * V (t + 1) j)) hzero
    rwa [q_add_assoc, q_add_neg_cancel, q_add_zero, q_zero_add] at h1
  rw [hVeq, q_abs_neg]
  calc Q.abs (qSum j (fun t => U 0 (t + 1) * V (t + 1) j))
      ≤ qSum j (fun t => Q.abs (U 0 (t + 1)) * Q.abs (V (t + 1) j)) := by
        have h := q_abs_qSum_le j (fun t => U 0 (t + 1) * V (t + 1) j)
        rwa [qSum_congr (fun _ _ => q_abs_mul _ _)] at h
    _ ≤ qSum j (fun t => (3 / 4 : Q) *
          (if t + 1 = j then 1 else (1 / 2 : Q) * (3 / 2 : Q) ^ (j - 1 - 1 - t))) := by
        apply qSum_le_qSum; intro t ht
        have hu := hU_row0 (t + 1) (Nat.zero_lt_succ t) (by omega)
        by_cases hlast : t + 1 = j
        · rw [ite_eq_left hlast, hlast, hV_tri.1 j hj, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1), q_mul_one]
          exact hlast ▸ hu
        · rw [ite_eq_right hlast]
          have hv := hsub (t + 1) j (Nat.zero_lt_succ t) (by omega) hj
          rw [show j - (t + 1) - 1 = j - 1 - 1 - t by omega] at hv
          exact q_mul_le_mul hu hv (q_abs_nonneg _)
            (q_mul_nonneg (by qok) (q_pow_nonneg (by qok) _))
    _ = (3 / 4 : Q) * (3 / 2 : Q) ^ (j - 1) := by
        rw [qSum_mul_left]; apply congrArg (fun t => (3 / 4 : Q) * t)
        have hj1 : j = (j - 1) + 1 := by omega
        conv => lhs; arg 1; rw [hj1]
        rw [qSum_succ, ite_eq_left (by omega)]
        have hrest : qSum (j - 1) (fun t =>
            if t + 1 = j then (1 : Q)
            else (1 / 2 : Q) * (3 / 2 : Q) ^ (j - 1 - 1 - t)) =
            qSum (j - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ ((j - 1) - 1 - t)) := by
          apply qSum_congr; intro t ht; rw [ite_eq_right (by omega)]
        rw [hrest, geom_rev_sum (j - 1), q_add_comm, geom_row_sum_eq (j - 1)]
    _ = (1 / 2 : Q) * (3 / 2 : Q) ^ j := by
        conv => rhs; rw [show j = (j - 1) + 1 by omega, q_pow_succ]
        rw [q_mul_comm ((3 / 2 : Q) ^ (j - 1)), ← q_mul_assoc,
            show (1 / 2 : Q) * (3 / 2 : Q) = 3 / 4 by qok]

theorem ut_inv_spectral_sq_half (s : Nat) (U V : Nat → Nat → Q)
    (hU_tri : IsUnitUpper s U) (hV_tri : IsUnitUpper s V)
    (hUV : ∀ i j, i < s → j < s → matMul s U V i j = eyeMat i j)
    (hU_half : ∀ i j, i < j → j < s → Q.abs (U i j) ≤ 1 / 2) (z : Nat → Q) :
    vecNormSq s (matVec s V z) ≤ ((3 / 2 : Q) ^ (2 * (s - 1))) * vecNormSq s z := by
  have hent := ut_inv_entry_bound_half s U V hU_tri hV_tri hUV hU_half
  have hrow : ∀ i, i < s → qSum s (fun j => Q.abs (V i j)) ≤ (3 / 2 : Q) ^ (s - 1) := by
    intro i hi
    have hsh : ∀ r, i + 1 + r ≤ s →
        qSum (i + 1 + r) (fun j => Q.abs (V i j)) =
        1 + qSum r (fun t => Q.abs (V i (i + 1 + t))) := by
      intro r hr
      induction r with
      | zero =>
          rw [Nat.add_zero, qSum_succ, qSum_zero, q_add_zero]
          have hz : qSum i (fun j => Q.abs (V i j)) = 0 := by
            rw [qSum_congr (fun j hj => by rw [hV_tri.2 i j hj hi, q_abs_of_nonneg (q_le_refl 0)])]
            exact qSum_const_zero i
          rw [hz, q_zero_add, hV_tri.1 i hi, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1)]
      | succ r ihr =>
          rw [show i + 1 + (r + 1) = (i + 1 + r) + 1 by omega, qSum_succ, ihr (by omega),
              qSum_succ, q_add_assoc]
    have hs_eq : s = i + 1 + (s - 1 - i) := by omega
    conv => lhs; arg 1; rw [hs_eq]
    rw [hsh (s - 1 - i) (by omega)]
    calc 1 + qSum (s - 1 - i) (fun t => Q.abs (V i (i + 1 + t)))
        ≤ 1 + qSum (s - 1 - i) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) :=
          q_add_le_add_left 1 (qSum_le_qSum (fun t ht => by
            have hh := hent i (i + 1 + t) (by omega) (by omega)
            rwa [show i + 1 + t - i - 1 = t by omega] at hh))
      _ = (3 / 2 : Q) ^ (s - 1 - i) := geom_row_sum_eq _
      _ ≤ (3 / 2 : Q) ^ (s - 1) := q_pow_mono_exp_ge_one (by qok) (by omega)
  have hcol : ∀ j, j < s → qSum s (fun i => Q.abs (V i j)) ≤ (3 / 2 : Q) ^ (s - 1) := by
    intro j hj
    have htail : ∀ n, j + 1 ≤ n → n ≤ s →
        qSum n (fun i => Q.abs (V i j)) = qSum (j + 1) (fun i => Q.abs (V i j)) := by
      intro n hle hns
      induction n with
      | zero => omega
      | succ k ihk =>
          by_cases hk : j + 1 ≤ k
          · rw [qSum_succ, hV_tri.2 k j (by omega) (by omega),
                show Q.abs 0 = 0 by qok, q_add_zero]; exact ihk hk (by omega)
          · have hkeq : k = j := by omega
            subst hkeq
            rfl
    rw [htail s hj (Nat.le_refl s), qSum_succ, hV_tri.1 j hj,
        q_abs_of_nonneg (by qok : (0 : Q) ≤ 1), q_add_comm]
    calc 1 + qSum j (fun i => Q.abs (V i j))
        ≤ 1 + qSum j (fun i => (1 / 2 : Q) * (3 / 2 : Q) ^ (j - 1 - i)) :=
          q_add_le_add_left 1 (qSum_le_qSum (fun i hi => by
            have hh := hent i j hi hj
            rwa [show j - i - 1 = j - 1 - i by omega] at hh))
      _ = 1 + qSum j (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) := by rw [geom_rev_sum j]
      _ = (3 / 2 : Q) ^ j := geom_row_sum_eq j
      _ ≤ (3 / 2 : Q) ^ (s - 1) := q_pow_mono_exp_ge_one (by qok) (by omega)
  have hst := schur_test_sq s s V ((3 / 2 : Q) ^ (s - 1)) ((3 / 2 : Q) ^ (s - 1))
    (q_pow_nonneg (by qok) _) hrow hcol z
  rwa [← q_pow_add, show s - 1 + (s - 1) = 2 * (s - 1) by omega] at hst

/-- Sharp post-`S_1` inverse spectral bound: `||U'_gs^{-1} z||_2^2 <= (7/9)(3/2)^{2s} ||z||_2^2`. -/
theorem ut_inv_spectral_sq_post_s1 (s : Nat) (U V : Nat → Nat → Q)
    (hs : 1 ≤ s) (hU_tri : IsUnitUpper s U) (hV_tri : IsUnitUpper s V)
    (hUV : ∀ i j, i < s → j < s → matMul s U V i j = eyeMat i j)
    (hU_row0 : ∀ j, 0 < j → j < s → Q.abs (U 0 j) ≤ 3 / 4)
    (hU_half : ∀ i j, 0 < i → i < j → j < s → Q.abs (U i j) ≤ 1 / 2) (z : Nat → Q) :
    vecNormSq s (matVec s V z) ≤ (7 / 9 : Q) * ((3 / 2 : Q) ^ (2 * s)) * vecNormSq s z := by
  have ⟨hsub, hrow0⟩ := ut_inv_entry_bound_post_s1 s U V hU_tri hV_tri hUV hU_row0 hU_half
  have hrow_inf : ∀ i, i < s → qSum s (fun j => Q.abs (V i j)) ≤ (3 / 2 : Q) ^ s := by
    intro i hi
    cases i with
    | zero =>
        have hs_eq : s = (s - 1) + 1 := by omega
        have hsum_eq : qSum s (fun j => Q.abs (V 0 j)) =
            1 + qSum (s - 1) (fun t => Q.abs (V 0 (t + 1))) := by
          conv => lhs; rw [hs_eq]
          rw [qSum_split_head, hV_tri.1 0 hi, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1)]
        have hgeom : 1 + qSum (s - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ (t + 1)) =
            (3 / 2 : Q) ^ s - 1 / 2 := by
          have hr : qSum (s - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ (t + 1)) =
              (3 / 2 : Q) * qSum (s - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) := by
            rw [← qSum_mul_left]; apply qSum_congr; intro t _; rw [q_pow_succ]; ac_rfl
          rw [hr, qSum_mul_left, geom_sum_three_halves]
          conv => rhs; rw [hs_eq, q_pow_succ]
          rw [q_mul_comm ((3 / 2 : Q) ^ (s - 1)), q_mul_sub, q_mul_one,
              q_sub_eq_add_neg, q_sub_eq_add_neg, q_add_comm 1, q_add_assoc]
          have hcn : -(3 / 2 : Q) + 1 = -(1 / 2 : Q) := by qok
          rw [hcn]
        rw [hsum_eq]
        calc 1 + qSum (s - 1) (fun t => Q.abs (V 0 (t + 1)))
            ≤ 1 + qSum (s - 1) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ (t + 1)) :=
              q_add_le_add_left 1 (qSum_le_qSum (fun t ht => hrow0 (t + 1) (Nat.zero_lt_succ t) (by omega)))
          _ = (3 / 2 : Q) ^ s - 1 / 2 := hgeom
          _ ≤ (3 / 2 : Q) ^ s := by
              rw [q_sub_eq_add_neg]
              have := q_add_le_add_left ((3 / 2 : Q) ^ s) (by qok : -(1 / 2 : Q) ≤ 0)
              rwa [q_add_zero] at this
    | succ ik =>
        have hsh : ∀ r, ik + 2 + r ≤ s →
            qSum (ik + 2 + r) (fun j => Q.abs (V (ik + 1) j)) =
            1 + qSum r (fun t => Q.abs (V (ik + 1) (ik + 2 + t))) := by
          intro r hr
          induction r with
          | zero =>
              rw [Nat.add_zero, qSum_succ, qSum_zero, q_add_zero]
              have hz : qSum (ik + 1) (fun j => Q.abs (V (ik + 1) j)) = 0 := by
                rw [qSum_congr (fun j hj => by rw [hV_tri.2 (ik + 1) j hj hi, q_abs_of_nonneg (q_le_refl 0)])]
                exact qSum_const_zero (ik + 1)
              rw [hz, q_zero_add, hV_tri.1 (ik + 1) hi, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1)]
          | succ r ihr =>
              rw [show ik + 2 + (r + 1) = (ik + 2 + r) + 1 by omega, qSum_succ, ihr (by omega),
                  qSum_succ, q_add_assoc]
        have hs_eq2 : s = ik + 2 + (s - 1 - (ik + 1)) := by omega
        conv => lhs; arg 1; rw [hs_eq2]
        rw [hsh (s - 1 - (ik + 1)) (by omega)]
        calc 1 + qSum (s - 1 - (ik + 1)) (fun t => Q.abs (V (ik + 1) (ik + 2 + t)))
            ≤ 1 + qSum (s - 1 - (ik + 1)) (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) :=
              q_add_le_add_left 1 (qSum_le_qSum (fun t ht => by
                have hh := hsub (ik + 1) (ik + 2 + t) (Nat.zero_lt_succ ik) (by omega) (by omega)
                rwa [show ik + 2 + t - (ik + 1) - 1 = t by omega] at hh))
          _ = (3 / 2 : Q) ^ (s - 1 - (ik + 1)) := geom_row_sum_eq _
          _ ≤ (3 / 2 : Q) ^ s := q_pow_mono_exp_ge_one (by qok) (by omega)
  have hcol_one : ∀ j, j < s → qSum s (fun i => Q.abs (V i j)) ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ s := by
    intro j hj
    cases j with
    | zero =>
        have h1 : qSum s (fun i => Q.abs (V i 0)) = 1 := by
          rw [qSum_eq_single _ hj (fun i hi hne => by
            rw [hV_tri.2 i 0 (Nat.pos_of_ne_zero hne) hi]; decide)]
          rw [hV_tri.1 0 hj, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1)]
        rw [h1]
        exact q_le_trans q_three_halves_pow1_ge
          (q_mul_le_mul_of_nonneg_left (q_pow_mono_exp_ge_one (by qok) hs) (by qok))
    | succ jk =>
        have htail : ∀ n, jk + 2 ≤ n → n ≤ s →
            qSum n (fun i => Q.abs (V i (jk + 1))) = qSum (jk + 2) (fun i => Q.abs (V i (jk + 1))) := by
          intro n hle hns
          induction n with
          | zero => omega
          | succ k ihk =>
              by_cases hk : jk + 2 ≤ k
              · rw [qSum_succ, hV_tri.2 k (jk + 1) (by omega) (by omega),
                    show Q.abs 0 = 0 by qok, q_add_zero]; exact ihk hk (by omega)
              · have hkeq : k = jk + 1 := by omega
                subst hkeq
                rfl
        rw [htail s (by omega) (Nat.le_refl s), qSum_succ, qSum_split_head,
            hV_tri.1 (jk + 1) hj, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1)]
        have hsub_le : 1 + qSum jk (fun t => Q.abs (V (t + 1) (jk + 1))) ≤ (3 / 2 : Q) ^ jk := by
          calc 1 + qSum jk (fun t => Q.abs (V (t + 1) (jk + 1)))
              ≤ 1 + qSum jk (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ (jk - 1 - t)) :=
                q_add_le_add_left 1 (qSum_le_qSum (fun t ht => by
                  have hh := hsub (t + 1) (jk + 1) (Nat.zero_lt_succ t) (by omega) hj
                  rwa [show jk + 1 - (t + 1) - 1 = jk - 1 - t by omega] at hh))
            _ = 1 + qSum jk (fun t => (1 / 2 : Q) * (3 / 2 : Q) ^ t) := by rw [geom_rev_sum jk]
            _ = (3 / 2 : Q) ^ jk := geom_row_sum_eq jk
        calc Q.abs (V 0 (jk + 1)) + qSum jk (fun t => Q.abs (V (t + 1) (jk + 1))) + 1
            = Q.abs (V 0 (jk + 1)) + (1 + qSum jk (fun t => Q.abs (V (t + 1) (jk + 1)))) := by ac_rfl
          _ ≤ (1 / 2 : Q) * (3 / 2 : Q) ^ (jk + 1) + (3 / 2 : Q) ^ jk :=
              q_add_le_add (hrow0 (jk + 1) (Nat.zero_lt_succ jk) hj) hsub_le
          _ = (7 / 9 : Q) * (3 / 2 : Q) ^ (jk + 2) := by
              have hjk : jk + 2 = (jk + 1) + 1 := by omega
              rw [hjk, q_pow_succ (3 / 2 : Q) (jk + 1), q_pow_succ (3 / 2 : Q) jk]
              have hc : (1 / 2 : Q) * (3 / 2 : Q) + 1 = (7 / 9 : Q) * ((3 / 2 : Q) * (3 / 2 : Q)) := by qok
              calc (1 / 2 : Q) * ((3 / 2 : Q) ^ jk * (3 / 2 : Q)) + (3 / 2 : Q) ^ jk
                  = ((1 / 2 : Q) * (3 / 2 : Q) + 1) * (3 / 2 : Q) ^ jk := by rw [q_add_mul, q_one_mul]; ac_rfl
                _ = (7 / 9 : Q) * ((3 / 2 : Q) * (3 / 2 : Q)) * (3 / 2 : Q) ^ jk := by rw [hc]
                _ = (7 / 9 : Q) * ((3 / 2 : Q) ^ jk * (3 / 2 : Q) * (3 / 2 : Q)) := by ac_rfl
          _ ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ s :=
              q_mul_le_mul_of_nonneg_left (q_pow_mono_exp_ge_one (by qok) (by omega)) (by qok)
  have hst := schur_test_sq s s V ((3 / 2 : Q) ^ s) ((7 / 9 : Q) * (3 / 2 : Q) ^ s)
    (q_pow_nonneg (by qok) _) hrow_inf hcol_one z
  have hpow : (3 / 2 : Q) ^ s * ((7 / 9 : Q) * (3 / 2 : Q) ^ s) = (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) := by
    have he : (3 / 2 : Q) ^ s * (3 / 2 : Q) ^ s = (3 / 2 : Q) ^ (2 * s) := by
      rw [← q_pow_add]; congr 1; omega
    rw [← he]; ac_rfl
  rwa [hpow] at hst

theorem two_mul_tri_pred (s : Nat) : 2 * qSum s (fun i => (i : Q)) = (s : Q) * ((s : Q) - 1) := by
  induction s with
  | zero => simp [qSum]; decide
  | succ k ih =>
      rw [qSum_succ, q_mul_add, ih, q_natCast_add, show ((1 : Nat) : Q) = 1 from rfl]
      simp only [q_sub_eq_add_neg, q_add_mul, q_mul_add, q_mul_neg, q_mul_one, q_one_mul, q_neg_add]
      rw [q_two_eq, q_add_mul 1 1, q_one_mul]
      calc (k : Q) * (k : Q) + -(k : Q) + ((k : Q) + (k : Q))
          = (k : Q) * (k : Q) + (k : Q) + ((k : Q) + -(k : Q)) := by ac_rfl
        _ = (k : Q) * (k : Q) + (k : Q) := by rw [q_add_neg_cancel, q_add_zero]
        _ = (k : Q) * (k : Q) + (k : Q) + (1 + -1) + ((k : Q) + -(k : Q)) := by
              rw [q_add_neg_cancel, q_add_neg_cancel, q_add_zero, q_add_zero]
        _ = (k : Q) * (k : Q) + (k : Q) + ((k : Q) + 1) + (-(k : Q) + -1) := by ac_rfl

theorem ut_frob_sq_half (s : Nat) (U : Nat → Nat → Q)
    (hU_tri : IsUnitUpper s U) (hU_half : ∀ i j, i < j → j < s → Q.abs (U i j) ≤ 1 / 2) :
    qSum s (fun i => qSum s (fun j => U i j * U i j)) ≤
    ((s : Q) * (s : Q) + 7 * (s : Q)) / 8 := by
  have hcol : ∀ j, j < s → qSum s (fun i => U i j * U i j) ≤ 1 + (j : Q) / 4 := by
    intro j hj
    have htail : ∀ n, j + 1 ≤ n → n ≤ s →
        qSum n (fun i => U i j * U i j) = qSum (j + 1) (fun i => U i j * U i j) := by
      intro n hle hns
      induction n with
      | zero => omega
      | succ k ihk =>
          by_cases hk : j + 1 ≤ k
          · rw [qSum_succ, hU_tri.2 k j (by omega) (by omega), q_zero_mul, q_add_zero]
            exact ihk hk (by omega)
          · have hkeq : k = j := by omega
            subst hkeq
            rfl
    rw [htail s hj (Nat.le_refl s), qSum_succ, hU_tri.1 j hj, q_one_mul, q_add_comm]
    apply q_add_le_add_left 1
    calc qSum j (fun i => U i j * U i j)
        ≤ qSum j (fun _ => (1 / 4 : Q)) :=
          qSum_le_qSum (fun i hi => by
            rw [← q_abs_sq (U i j)]
            exact q_le_trans (q_mul_le_mul (hU_half i j hi hj) (hU_half i j hi hj)
              (q_abs_nonneg _) (by qok)) (by qok))
      _ = (j : Q) * (1 / 4 : Q) := qSum_const j (1 / 4)
      _ = (j : Q) / 4 := by rw [q_div_def, q_div_def, q_one_mul]
  calc qSum s (fun i => qSum s (fun j => U i j * U i j))
      = qSum s (fun j => qSum s (fun i => U i j * U i j)) := qSum_swap _ _ _
    _ ≤ qSum s (fun j => 1 + (j : Q) / 4) := qSum_le_qSum hcol
    _ = (s : Q) + qSum s (fun j => (j : Q)) * (1 / 4 : Q) := by
        rw [qSum_add, qSum_const, q_mul_one, ← qSum_mul_right]
        apply congrArg (fun t => (s : Q) + t)
        apply qSum_congr; intro j _; rw [q_div_def (j : Q) 4, q_div_def 1 4, q_one_mul]
    _ = ((s : Q) * (s : Q) + 7 * (s : Q)) / 8 := by
        symm
        rw [q_eq_div_eq_mul (by qok : (8 : Q) ≠ 0), q_add_mul]
        have htri := two_mul_tri_pred s
        have h8 : qSum s (fun j => (j : Q)) * (1 / 4 : Q) * 8 = 2 * qSum s (fun j => (j : Q)) := by
          rw [q_mul_assoc, show (1 / 4 : Q) * 8 = 2 by qok, q_mul_comm]
        rw [h8, htri, q_sub_eq_add_neg, q_mul_add, q_mul_neg, q_mul_one,
            show (8 : Q) = 7 + 1 by qok, q_mul_add (s : Q) 7 1, q_mul_one, q_mul_comm (s : Q) 7]
        calc (s : Q) * (s : Q) + 7 * (s : Q)
            = (s : Q) * (s : Q) + 7 * (s : Q) + ((s : Q) + -(s : Q)) := by
                rw [q_add_neg_cancel, q_add_zero]
          _ = 7 * (s : Q) + (s : Q) + ((s : Q) * (s : Q) + -(s : Q)) := by ac_rfl

theorem ut_frob_sq_post_s1 (s : Nat) (U : Nat → Nat → Q) (hs : 1 ≤ s)
    (hU_tri : IsUnitUpper s U)
    (hU_row0 : ∀ j, 0 < j → j < s → Q.abs (U 0 j) ≤ 3 / 4)
    (hU_half : ∀ i j, 0 < i → i < j → j < s → Q.abs (U i j) ≤ 1 / 2) :
    qSum s (fun i => qSum s (fun j => U i j * U i j)) ≤
    (2 * (s : Q) * (s : Q) + 19 * (s : Q) - 5) / 16 := by
  have hs_eq : s = (s - 1) + 1 := by omega
  have hs1 : ((s - 1 : Nat) : Q) = (s : Q) - 1 := by
    have : (s : Q) = ((s - 1 : Nat) : Q) + 1 := by
      have hnat : (s : Q) = (((s - 1) + 1 : Nat) : Q) := congrArg (fun n : Nat => (n : Q)) hs_eq
      rw [hnat, q_natCast_add]; rfl
    rw [this, q_add_sub_cancel]
  have hrow0 : qSum s (fun j => U 0 j * U 0 j) ≤ 1 + (9 / 16 : Q) * ((s : Q) - 1) := by
    conv => lhs; rw [hs_eq]
    rw [qSum_split_head, hU_tri.1 0 (by omega), q_one_mul]
    apply q_add_le_add_left 1
    calc qSum (s - 1) (fun t => U 0 (t + 1) * U 0 (t + 1))
        ≤ qSum (s - 1) (fun _ => (9 / 16 : Q)) :=
          qSum_le_qSum (fun t ht => by
            rw [← q_abs_sq (U 0 (t + 1))]
            exact q_le_trans (q_mul_le_mul (hU_row0 (t + 1) (Nat.zero_lt_succ t) (by omega))
              (hU_row0 (t + 1) (Nat.zero_lt_succ t) (by omega)) (q_abs_nonneg _) (by qok)) (by qok))
      _ = ((s - 1 : Nat) : Q) * (9 / 16 : Q) := qSum_const _ _
      _ = (9 / 16 : Q) * ((s : Q) - 1) := by rw [q_mul_comm, hs1]
  have htail : qSum (s - 1) (fun t => qSum s (fun j => U (t + 1) j * U (t + 1) j)) ≤
      (((s - 1 : Nat) : Q) * ((s - 1 : Nat) : Q) + 7 * ((s - 1 : Nat) : Q)) / 8 := by
    have heq : qSum (s - 1) (fun t => qSum s (fun j => U (t + 1) j * U (t + 1) j)) =
        qSum (s - 1) (fun a => qSum (s - 1) (fun b => U (a + 1) (b + 1) * U (a + 1) (b + 1))) := by
      apply qSum_congr; intro t ht; conv => lhs; rw [hs_eq]
      rw [qSum_split_head, hU_tri.2 (t + 1) 0 (Nat.zero_lt_succ t) (by omega), q_zero_mul, q_zero_add]
    rw [heq]
    exact ut_frob_sq_half (s - 1) (fun a b => U (a + 1) (b + 1))
      ⟨fun a ha => hU_tri.1 (a + 1) (by omega),
       fun a b hba ha => hU_tri.2 (a + 1) (b + 1) (Nat.succ_lt_succ hba) (by omega)⟩
      (fun a b hab hb => hU_half (a + 1) (b + 1) (Nat.zero_lt_succ a) (Nat.succ_lt_succ hab) (by omega))
  conv => lhs; arg 1; rw [hs_eq]
  rw [qSum_split_head]
  calc (qSum s (fun j => U 0 j * U 0 j) +
        qSum (s - 1) (fun t => qSum s (fun j => U (t + 1) j * U (t + 1) j)))
      ≤ (1 + (9 / 16 : Q) * ((s : Q) - 1)) +
          ((((s - 1 : Nat) : Q) * ((s - 1 : Nat) : Q) + 7 * ((s - 1 : Nat) : Q)) / 8) :=
        q_add_le_add hrow0 htail
    _ = (2 * (s : Q) * (s : Q) + 19 * (s : Q) - 5) / 16 := by
        symm
        rw [hs1, q_eq_div_eq_mul (by qok : (16 : Q) ≠ 0), q_add_mul, q_add_mul, q_one_mul]
        have h9 : (9 / 16 : Q) * ((s : Q) - 1) * 16 = 9 * ((s : Q) - 1) := by
          rw [q_mul_comm (9 / 16 : Q), q_mul_assoc, show (9 / 16 : Q) * 16 = 9 by qok, q_mul_comm]
        have h8 : (((s : Q) - 1) * ((s : Q) - 1) + 7 * ((s : Q) - 1)) / 8 * 16 =
            2 * (((s : Q) - 1) * ((s : Q) - 1) + 7 * ((s : Q) - 1)) := by
          rw [q_div_def, q_mul_assoc, show (8 : Q)⁻¹ * 16 = 2 by qok, q_mul_comm]
        rw [h9, h8]
        let t : Q := s
        have h16 : (16 : Q) + 9 * (t - 1) + 2 * ((t - 1) * (t - 1) + 7 * (t - 1)) =
            2 * t * t + 19 * t - 5 := by
          have ht : (t - 1) * (t - 1) + 7 * (t - 1) = t * t + 5 * t - 6 := by
            simp only [q_sub_eq_add_neg, q_add_mul, q_mul_add, q_neg_mul, q_mul_neg,
                       q_mul_one, q_one_mul]
            rw [show (5 : Q) = 7 + -1 + -1 by qok, q_add_mul, q_add_mul,
                show (-6 : Q) = 1 + -7 by qok,
                show -(t + -1) = -t + 1 by rw [q_neg_add, q_neg_neg],
                show (-1 : Q) * t = -t by rw [q_neg_mul, q_one_mul]]
            ac_rfl
          rw [ht]
          simp only [q_sub_eq_add_neg, q_mul_add, q_mul_neg, q_mul_one]
          rw [show (19 : Q) = 9 + 2 * 5 by qok, q_add_mul,
              show (2 : Q) * (t * t) = 2 * t * t by ac_rfl,
              show (2 : Q) * (5 * t) = 2 * 5 * t by ac_rfl,
              show (-5 : Q) = 16 + -9 + -(2 * 6) by qok]; ac_rfl
        exact h16.symm

/-! ## Section 5: Uniform All-Flip `||U_t||_2^2` and `||U_t^{-1}||_2^2` Bounds -/

theorem quad_form_utdu (s : Nat) (U : Nat → Nat → Q) (d : Nat → Q) (z : Nat → Q) :
    quadForm s (utdu s U d) z = qSum s (fun k => d k * (matVec s U z k * matVec s U z k)) := by
  unfold quadForm matVec utdu
  calc qSum s (fun i => z i * qSum s (fun j => qSum s (fun k => U k i * d k * U k j) * z j))
      = qSum s (fun i => qSum s (fun j => qSum s (fun k => d k * (U k i * z i) * (U k j * z j)))) := by
        apply qSum_congr; intro i _; rw [← qSum_mul_left]
        apply qSum_congr; intro j _; rw [← qSum_mul_right, ← qSum_mul_left]
        apply qSum_congr; intro k _; ac_rfl
    _ = qSum s (fun i => qSum s (fun k => qSum s (fun j => d k * (U k i * z i) * (U k j * z j)))) := by
        apply qSum_congr; intro i _; exact qSum_swap _ _ _
    _ = qSum s (fun k => qSum s (fun i => qSum s (fun j => d k * (U k i * z i) * (U k j * z j)))) :=
        qSum_swap _ _ _
    _ = qSum s (fun k => d k * (qSum s (fun i => U k i * z i) * qSum s (fun j => U k j * z j))) := by
        apply qSum_congr; intro k _
        have h1 : qSum s (fun i => qSum s (fun j => d k * (U k i * z i) * (U k j * z j))) =
            qSum s (fun i => d k * (U k i * z i) * qSum s (fun j => U k j * z j)) := by
          apply qSum_congr; intro i _; rw [qSum_mul_left]
        rw [h1, ← qSum_mul_right, ← qSum_mul_left]
        apply qSum_congr; intro i _; rw [q_mul_assoc]

theorem quad_form_congruence (s : Nat) (U Y : Nat → Nat → Q) (z : Nat → Q) :
    quadForm s (matMul s (matT U) (matMul s Y U)) z = quadForm s Y (matVec s U z) := by
  unfold quadForm matVec matMul matT
  calc qSum s (fun i => z i * qSum s (fun j => qSum s (fun a => U a i * qSum s (fun b => Y a b * U b j)) * z j))
      = qSum s (fun i => qSum s (fun j => qSum s (fun a => qSum s (fun b => (U a i * z i) * Y a b * (U b j * z j))))) := by
        apply qSum_congr; intro i _; rw [← qSum_mul_left]
        apply qSum_congr; intro j _; rw [← qSum_mul_right, ← qSum_mul_left]
        apply qSum_congr; intro a _; rw [← qSum_mul_left, ← qSum_mul_right, ← qSum_mul_left]
        apply qSum_congr; intro b _; ac_rfl
    _ = qSum s (fun i => qSum s (fun a => qSum s (fun j => qSum s (fun b => (U a i * z i) * Y a b * (U b j * z j))))) := by
        apply qSum_congr; intro i _; exact qSum_swap _ _ _
    _ = qSum s (fun a => qSum s (fun i => qSum s (fun j => qSum s (fun b => (U a i * z i) * Y a b * (U b j * z j))))) :=
        qSum_swap _ _ _
    _ = qSum s (fun a => qSum s (fun i => (U a i * z i) * qSum s (fun b => Y a b * qSum s (fun j => U b j * z j)))) := by
        apply qSum_congr; intro a _; apply qSum_congr; intro i _
        rw [qSum_swap, ← qSum_mul_left]; apply qSum_congr; intro b _
        rw [← qSum_mul_left, ← qSum_mul_left]; apply qSum_congr; intro j _; ac_rfl
    _ = qSum s (fun a => qSum s (fun i => U a i * z i) * qSum s (fun b => Y a b * qSum s (fun j => U b j * z j))) := by
        apply qSum_congr; intro a _; exact qSum_mul_right _ _ _

theorem matVec_assoc (s : Nat) (A B : Nat → Nat → Q) (z : Nat → Q) (i : Nat) :
    matVec s A (matVec s B z) i = matVec s (matMul s A B) z i := by
  unfold matVec matMul
  calc qSum s (fun k => A i k * qSum s (fun j => B k j * z j))
      = qSum s (fun k => qSum s (fun j => A i k * B k j * z j)) := by
        apply qSum_congr; intro k _; rw [← qSum_mul_left]
        apply qSum_congr; intro j _; ac_rfl
    _ = qSum s (fun j => qSum s (fun k => A i k * B k j * z j)) := qSum_swap _ _ _
    _ = qSum s (fun j => qSum s (fun k => A i k * B k j) * z j) := by
        apply qSum_congr; intro j _; exact qSum_mul_right _ _ _

theorem matVec_eye (s : Nat) (z : Nat → Q) {i : Nat} (hi : i < s) :
    matVec s eyeMat z i = z i := by
  unfold matVec eyeMat
  rw [qSum_eq_single _ hi (fun j _ hne => by rw [ite_eq_right (Ne.symm hne), q_zero_mul])]
  rw [ite_eq_left rfl, q_one_mul]

/-- Closed-form uniform all-flip bound on `||U_t||_2^2` (NO `1.75` factor!). -/
def boundUtSq (s My my : Nat) : Q :=
  (7 / 72 : Q) * ((s : Q) * (s : Q) + 7 * (s : Q)) * ((3 / 2 : Q) ^ (2 * s)) * ((2 : Q) ^ (My + my))

/-- Closed-form uniform all-flip bound on `||U_t^{-1}||_2^2`. -/
def boundUtInvSq (s My my : Nat) : Q :=
  ((2 * (s : Q) * (s : Q) + 19 * (s : Q) - 5) / 16) * ((3 / 2 : Q) ^ (2 * (s - 1))) * ((2 : Q) ^ (My + my))

/-- THEOREM: Uniform all-flip `||U_t||_2^2` bound (zero `sqrt`, zero `Real`, zero `1.75`). -/
theorem ut_sq_bound_all_flips (s My my : Nat) (hs : 1 ≤ s)
    (U' V' U_new U_t : Nat → Nat → Q) (d' d_new : Nat → Q)
    (hU'_tri : IsUnitUpper s U') (hV'_tri : IsUnitUpper s V')
    (hU'V' : ∀ i j, i < s → j < s → matMul s U' V' i j = eyeMat i j)
    (hV'U' : ∀ i j, i < s → j < s → matMul s V' U' i j = eyeMat i j)
    (hU'_row0 : ∀ j, 0 < j → j < s → Q.abs (U' 0 j) ≤ 3 / 4)
    (hU'_half : ∀ i j, 0 < i → i < j → j < s → Q.abs (U' i j) ≤ 1 / 2)
    (hUn_tri : IsUnitUpper s U_new)
    (hUn_half : ∀ i j, i < j → j < s → Q.abs (U_new i j) ≤ 1 / 2)
    (hd'_lo : ∀ i, i < s → 1 / (2 : Q) ^ my ≤ d' i)
    (hdn_hi : ∀ i, i < s → d_new i ≤ (2 : Q) ^ My)
    (hrel : ∀ i j, i < s → j < s →
      matMul s (matT U_t) (matMul s (utdu s U' d') U_t) i j = utdu s U_new d_new i j)
    (z : Nat → Q) :
    vecNormSq s (matVec s U_t z) ≤ boundUtSq s My my * vecNormSq s z := by
  let w : Nat → Q := matVec s U' (matVec s U_t z)
  have h1 : vecNormSq s (matVec s U_t z) ≤
      (7 / 9 : Q) * ((3 / 2 : Q) ^ (2 * s)) * vecNormSq s w := by
    have hv_eq : vecNormSq s (matVec s U_t z) = vecNormSq s (matVec s V' w) := by
      unfold vecNormSq; apply qSum_congr; intro i hi
      have hVw : matVec s V' w i = matVec s U_t z i := by
        change matVec s V' (matVec s U' (matVec s U_t z)) i = _
        rw [matVec_assoc]
        have he : matVec s (matMul s V' U') (matVec s U_t z) i =
            matVec s eyeMat (matVec s U_t z) i := by
          unfold matVec; apply qSum_congr; intro j hj; rw [hV'U' i j hi hj]
        rw [he, matVec_eye s _ hi]
      rw [hVw]
    rw [hv_eq]
    exact ut_inv_spectral_sq_post_s1 s U' V' hs hU'_tri hV'_tri hU'V' hU'_row0 hU'_half w
  have hquad_eq : qSum s (fun k => d' k * (w k * w k)) =
      qSum s (fun k => d_new k * (matVec s U_new z k * matVec s U_new z k)) := by
    rw [← quad_form_utdu s U' d' (matVec s U_t z), ← quad_form_congruence s U_t (utdu s U' d') z]
    have hl : quadForm s (matMul s (matT U_t) (matMul s (utdu s U' d') U_t)) z =
        quadForm s (utdu s U_new d_new) z := by
      unfold quadForm matVec; apply qSum_congr; intro i hi; congr 1
      apply qSum_congr; intro j hj; rw [hrel i j hi hj]
    rw [hl, quad_form_utdu]
  have h2 : vecNormSq s w ≤ (2 : Q) ^ (My + my) * vecNormSq s (matVec s U_new z) := by
    have hlo : (1 / (2 : Q) ^ my) * vecNormSq s w ≤ qSum s (fun k => d' k * (w k * w k)) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hd'_lo k hk) (q_sq_nonneg _))
    have hhi : qSum s (fun k => d_new k * (matVec s U_new z k * matVec s U_new z k)) ≤
        (2 : Q) ^ My * vecNormSq s (matVec s U_new z) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hdn_hi k hk) (q_sq_nonneg _))
    have hm := q_mul_le_mul_of_nonneg_left (q_le_trans hlo (hquad_eq ▸ hhi))
      (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
    rw [← q_mul_assoc, q_mul_comm ((2 : Q) ^ my), q_inv_two_pow_mul, q_one_mul,
        ← q_mul_assoc, ← q_pow_add, Nat.add_comm my My] at hm
    exact hm
  have h3 : vecNormSq s (matVec s U_new z) ≤
      (((s : Q) * (s : Q) + 7 * (s : Q)) / 8) * vecNormSq s z :=
    q_le_trans (frob_bound_sq s s U_new z)
      (q_mul_le_mul_of_nonneg_right (ut_frob_sq_half s U_new hUn_tri hUn_half)
        (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
  have hc1 : 0 ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) := q_mul_nonneg (by qok) (q_pow_nonneg (by qok) _)
  have hc2 : 0 ≤ (2 : Q) ^ (My + my) := q_pow_nonneg (by qok) _
  calc vecNormSq s (matVec s U_t z)
      ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) * vecNormSq s w := h1
    _ ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) * ((2 : Q) ^ (My + my) * vecNormSq s (matVec s U_new z)) :=
        q_mul_le_mul_of_nonneg_left h2 hc1
    _ ≤ (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) *
          ((2 : Q) ^ (My + my) * ((((s : Q) * (s : Q) + 7 * (s : Q)) / 8) * vecNormSq s z)) :=
        q_mul_le_mul_of_nonneg_left (q_mul_le_mul_of_nonneg_left h3 hc2) hc1
    _ = boundUtSq s My my * vecNormSq s z := by
        unfold boundUtSq; rw [q_div_def ((s : Q) * (s : Q) + 7 * (s : Q)) 8]
        calc (7 / 9 : Q) * (3 / 2 : Q) ^ (2 * s) *
              ((2 : Q) ^ (My + my) * (((s : Q) * (s : Q) + 7 * (s : Q)) * (8 : Q)⁻¹ * vecNormSq s z))
            = ((7 / 9 : Q) * (8 : Q)⁻¹) * ((s : Q) * (s : Q) + 7 * (s : Q)) *
              (3 / 2 : Q) ^ (2 * s) * (2 : Q) ^ (My + my) * vecNormSq s z := by ac_rfl
          _ = _ := by rw [show (7 / 9 : Q) * (8 : Q)⁻¹ = 7 / 72 by qok]

/-- THEOREM: Uniform all-flip `||U_t^{-1}||_2^2` bound (zero `sqrt`, zero `Real`). -/
theorem ut_inv_sq_bound_all_flips (s My my : Nat) (hs : 1 ≤ s)
    (U' U_new V_new U_ti : Nat → Nat → Q) (d' d_new : Nat → Q)
    (hU'_tri : IsUnitUpper s U')
    (hU'_row0 : ∀ j, 0 < j → j < s → Q.abs (U' 0 j) ≤ 3 / 4)
    (hU'_half : ∀ i j, 0 < i → i < j → j < s → Q.abs (U' i j) ≤ 1 / 2)
    (hUn_tri : IsUnitUpper s U_new) (hVn_tri : IsUnitUpper s V_new)
    (hUnVn : ∀ i j, i < s → j < s → matMul s U_new V_new i j = eyeMat i j)
    (hVnUn : ∀ i j, i < s → j < s → matMul s V_new U_new i j = eyeMat i j)
    (hUn_half : ∀ i j, i < j → j < s → Q.abs (U_new i j) ≤ 1 / 2)
    (hd'_hi : ∀ i, i < s → d' i ≤ (2 : Q) ^ My)
    (hdn_lo : ∀ i, i < s → 1 / (2 : Q) ^ my ≤ d_new i)
    (hrel : ∀ i j, i < s → j < s →
      matMul s (matT U_ti) (matMul s (utdu s U_new d_new) U_ti) i j = utdu s U' d' i j)
    (z : Nat → Q) :
    vecNormSq s (matVec s U_ti z) ≤ boundUtInvSq s My my * vecNormSq s z := by
  let w : Nat → Q := matVec s U_new (matVec s U_ti z)
  have h1 : vecNormSq s (matVec s U_ti z) ≤ (3 / 2 : Q) ^ (2 * (s - 1)) * vecNormSq s w := by
    have hv_eq : vecNormSq s (matVec s U_ti z) = vecNormSq s (matVec s V_new w) := by
      unfold vecNormSq; apply qSum_congr; intro i hi
      have hVw : matVec s V_new w i = matVec s U_ti z i := by
        change matVec s V_new (matVec s U_new (matVec s U_ti z)) i = _
        rw [matVec_assoc]
        have he : matVec s (matMul s V_new U_new) (matVec s U_ti z) i =
            matVec s eyeMat (matVec s U_ti z) i := by
          unfold matVec; apply qSum_congr; intro j hj; rw [hVnUn i j hi hj]
        rw [he, matVec_eye s _ hi]
      rw [hVw]
    rw [hv_eq]
    exact ut_inv_spectral_sq_half s U_new V_new hUn_tri hVn_tri hUnVn hUn_half w
  have hquad_eq : qSum s (fun k => d_new k * (w k * w k)) =
      qSum s (fun k => d' k * (matVec s U' z k * matVec s U' z k)) := by
    rw [← quad_form_utdu s U_new d_new (matVec s U_ti z),
        ← quad_form_congruence s U_ti (utdu s U_new d_new) z]
    have hl : quadForm s (matMul s (matT U_ti) (matMul s (utdu s U_new d_new) U_ti)) z =
        quadForm s (utdu s U' d') z := by
      unfold quadForm matVec; apply qSum_congr; intro i hi; congr 1
      apply qSum_congr; intro j hj; rw [hrel i j hi hj]
    rw [hl, quad_form_utdu]
  have h2 : vecNormSq s w ≤ (2 : Q) ^ (My + my) * vecNormSq s (matVec s U' z) := by
    have hlo : (1 / (2 : Q) ^ my) * vecNormSq s w ≤ qSum s (fun k => d_new k * (w k * w k)) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hdn_lo k hk) (q_sq_nonneg _))
    have hhi : qSum s (fun k => d' k * (matVec s U' z k * matVec s U' z k)) ≤
        (2 : Q) ^ My * vecNormSq s (matVec s U' z) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hd'_hi k hk) (q_sq_nonneg _))
    have hm := q_mul_le_mul_of_nonneg_left (q_le_trans hlo (hquad_eq ▸ hhi))
      (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
    rw [← q_mul_assoc, q_mul_comm ((2 : Q) ^ my), q_inv_two_pow_mul, q_one_mul,
        ← q_mul_assoc, ← q_pow_add, Nat.add_comm my My] at hm
    exact hm
  have h3 : vecNormSq s (matVec s U' z) ≤
      ((2 * (s : Q) * (s : Q) + 19 * (s : Q) - 5) / 16) * vecNormSq s z :=
    q_le_trans (frob_bound_sq s s U' z)
      (q_mul_le_mul_of_nonneg_right (ut_frob_sq_post_s1 s U' hs hU'_tri hU'_row0 hU'_half)
        (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
  have hc1 : 0 ≤ (3 / 2 : Q) ^ (2 * (s - 1)) := q_pow_nonneg (by qok) _
  have hc2 : 0 ≤ (2 : Q) ^ (My + my) := q_pow_nonneg (by qok) _
  calc vecNormSq s (matVec s U_ti z)
      ≤ (3 / 2 : Q) ^ (2 * (s - 1)) * vecNormSq s w := h1
    _ ≤ (3 / 2 : Q) ^ (2 * (s - 1)) * ((2 : Q) ^ (My + my) * vecNormSq s (matVec s U' z)) :=
        q_mul_le_mul_of_nonneg_left h2 hc1
    _ ≤ (3 / 2 : Q) ^ (2 * (s - 1)) *
          ((2 : Q) ^ (My + my) * (((2 * (s : Q) * (s : Q) + 19 * (s : Q) - 5) / 16) * vecNormSq s z)) :=
        q_mul_le_mul_of_nonneg_left (q_mul_le_mul_of_nonneg_left h3 hc2) hc1
    _ = boundUtInvSq s My my * vecNormSq s z := by unfold boundUtInvSq; ac_rfl

/-- Paper 25's stated `O(s^2 (1.5 * 1.75)^{2s} 2^{My+my})` is strictly looser than `boundUtSq`. -/
theorem boundUtSq_le_paper_crude (s My my : Nat) (hs : 1 ≤ s) :
    boundUtSq s My my ≤ ((s : Q) * (s : Q)) * ((21 / 8 : Q) ^ (2 * s)) * ((2 : Q) ^ (My + my)) := by
  unfold boundUtSq
  have hs1 : (1 : Q) ≤ (s : Q) := q_natCast_le hs
  have hpoly : (7 / 72 : Q) * ((s : Q) * (s : Q) + 7 * (s : Q)) ≤ (s : Q) * (s : Q) := by
    have h7s : 7 * (s : Q) ≤ 7 * ((s : Q) * (s : Q)) := q_mul_le_mul_of_nonneg_left
      (by have := q_mul_le_mul_of_nonneg_left hs1 (q_natCast_nonneg s); rwa [q_mul_one] at this) (by qok)
    have hadd : (s : Q) * (s : Q) + 7 * (s : Q) ≤ 8 * ((s : Q) * (s : Q)) := by
      calc _ ≤ (s : Q) * (s : Q) + 7 * ((s : Q) * (s : Q)) := q_add_le_add_left _ h7s
        _ = 8 * ((s : Q) * (s : Q)) := by
            conv => lhs; arg 1; rw [← q_one_mul ((s : Q) * (s : Q))]
            rw [← q_add_mul, show (1 : Q) + 7 = 8 by qok]
    calc _ ≤ (7 / 72 : Q) * (8 * ((s : Q) * (s : Q))) := q_mul_le_mul_of_nonneg_left hadd (by qok)
      _ = (7 / 9 : Q) * ((s : Q) * (s : Q)) := by rw [← q_mul_assoc, show (7 / 72 : Q) * 8 = 7 / 9 by qok]
      _ ≤ 1 * ((s : Q) * (s : Q)) := q_mul_le_mul_of_nonneg_right (by qok) (q_sq_nonneg _)
      _ = _ := q_one_mul _
  have h1 := q_mul_le_mul hpoly
    (q_pow_mono_base (a := (3 / 2 : Q)) (b := (21 / 8 : Q)) (by qok) (by qok) (2 * s))
    (q_mul_nonneg (by qok) (q_add_nonneg (q_sq_nonneg _) (q_mul_nonneg (by qok) (q_natCast_nonneg s))))
    (q_pow_nonneg (by qok) _)
  exact q_mul_le_mul_of_nonneg_right h1 (q_pow_nonneg (by qok) _)

/-! ## Section 6: Post-Flip `||Re(Omega')||_2`, `||S_{sh,t}||_2`, and `S_1` Lipschitz Bound -/

def boundRe (s my : Nat) : Q :=
  (((s : Q) + 3) / 8) * (2 : Q) ^ my + (9 / 8 : Q) * (s : Q)

theorem s1_re_rank1_bound (s my : Nat) (x y alpha beta nsq : Q)
    (hy_lo : 1 / (2 : Q) ^ my ≤ y) (hy_hi : y ≤ 1) (hnsq : 0 ≤ nsq)
    (ha_sq : alpha * alpha ≤ (((s : Q) + 3) / 4) * nsq)
    (hb_sq : beta * beta ≤ (((s : Q) - 1) / 4) * nsq) :
    Q.abs (((alpha * alpha - (y * beta) * (y * beta)) * x + 2 * alpha * (y * beta) * y) /
          (x * x + y * y)) ≤
    ((((s : Q) + 3) / 8) * (2 : Q) ^ my + (5 * (s : Q) + 3) / 8) * nsq := by
  have _ := hnsq
  have hy_pos : 0 < y := q_lt_of_lt_of_le (q_div_pos (by qok) (q_pow_pos (by qok) my)) hy_lo
  have hd_pos : 0 < x * x + y * y := q_lt_of_lt_of_le (q_mul_pos hy_pos hy_pos) (by
    have := q_add_le_add_right (y * y) (q_sq_nonneg x); rwa [q_zero_add] at this)
  have hx_two_pow : Q.abs x / (x * x + y * y) ≤ (1 / 2 : Q) * (2 : Q) ^ my := by
    have hx_div : Q.abs x / (x * x + y * y) ≤ 1 / (2 * y) := by
      apply q_div_le_of_le_mul hd_pos
      have ham := q_amgm2 x y; rw [q_abs_of_nonneg (q_le_of_lt hy_pos)] at ham
      have hm := q_mul_le_mul_of_nonneg_left ham (q_le_of_lt (q_inv_pos (q_mul_pos (by qok : (0 : Q) < 2) hy_pos)))
      rw [← q_one_mul (2 * y)⁻¹, ← q_div_def] at hm
      have hl : 1 / (2 * y) * (2 * (Q.abs x * y)) = Q.abs x := by
        rw [q_div_def, q_one_mul,
            show (2 * y)⁻¹ * (2 * (Q.abs x * y)) = ((2 * y)⁻¹ * (2 * y)) * Q.abs x by ac_rfl,
            q_inv_mul_cancel _ (q_ne_of_gt (q_mul_pos (by qok : (0 : Q) < 2) hy_pos)), q_one_mul]
      exact hl ▸ hm
    have hy_inv : 1 / y ≤ (2 : Q) ^ my := by
      apply q_div_le_of_le_mul hy_pos
      have hm := q_mul_le_mul_of_nonneg_left hy_lo (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
      rwa [q_mul_comm _ (1 / (2 : Q) ^ my), q_inv_two_pow_mul] at hm
    have h2 : 1 / (2 * y) = (1 / 2 : Q) * (1 / y) := by
      rw [q_div_def, q_div_def, q_div_def, q_one_mul, q_one_mul, q_one_mul,
          q_inv_mul_rev 2 y (by qok) (q_ne_of_gt hy_pos)]
    exact q_le_trans hx_div (h2 ▸ q_mul_le_mul_of_nonneg_left hy_inv (by qok))
  have hy2_div : (y * y) / (x * x + y * y) ≤ 1 := by
    apply q_div_le_of_le_mul hd_pos; rw [q_one_mul]
    have := q_add_le_add_right (y * y) (q_sq_nonneg x); rwa [q_zero_add] at this
  have ht1 : Q.abs ((alpha * alpha * x) / (x * x + y * y)) ≤
      (((s : Q) + 3) / 8) * (2 : Q) ^ my * nsq := by
    rw [q_abs_div, q_abs_of_nonneg (q_le_of_lt hd_pos), q_abs_mul, q_abs_of_nonneg (q_sq_nonneg alpha),
        q_div_def, q_mul_assoc, ← q_div_def]
    calc alpha * alpha * (Q.abs x / (x * x + y * y))
        ≤ (((s : Q) + 3) / 4 * nsq) * ((1 / 2 : Q) * (2 : Q) ^ my) :=
          q_mul_le_mul ha_sq hx_two_pow (q_sq_nonneg _) (q_mul_nonneg (by qok) (q_pow_nonneg (by qok) _))
      _ = (((s : Q) + 3) / 8) * (2 : Q) ^ my * nsq := by
          have hc : (((s : Q) + 3) / 4) * (1 / 2 : Q) = ((s : Q) + 3) / 8 := by
            rw [q_div_def, q_div_def, q_div_def, q_one_mul, q_mul_assoc]
            exact congrArg (fun t => ((s : Q) + 3) * t) (by qok : (4 : Q)⁻¹ * (2 : Q)⁻¹ = (8 : Q)⁻¹)
          calc _ = ((((s : Q) + 3) / 4) * (1 / 2 : Q)) * (2 : Q) ^ my * nsq := by ac_rfl
            _ = _ := by rw [hc]
  have ht2 : Q.abs (((y * beta) * (y * beta) * x) / (x * x + y * y)) ≤ (((s : Q) - 1) / 8) * nsq := by
    have hxy : (y * y * Q.abs x) / (x * x + y * y) ≤ 1 / 2 := by
      have h1 : (y * Q.abs x) / (x * x + y * y) ≤ 1 / 2 := by
        apply q_div_le_of_le_mul hd_pos
        have ham := q_amgm2 x y; rw [q_abs_of_nonneg (q_le_of_lt hy_pos)] at ham
        have hm := q_mul_le_mul_of_nonneg_left ham (by qok : (0 : Q) ≤ 1 / 2)
        rwa [← q_mul_assoc, show (1 / 2 : Q) * 2 = 1 by qok, q_one_mul, q_mul_comm (Q.abs x) y] at hm
      calc _ = y * ((y * Q.abs x) / (x * x + y * y)) := by rw [q_div_def, q_div_def]; ac_rfl
        _ ≤ 1 * (1 / 2 : Q) := q_mul_le_mul hy_hi h1 (q_le_of_lt hy_pos) (by qok)
        _ = 1 / 2 := q_one_mul _
    rw [q_abs_div, q_abs_of_nonneg (q_le_of_lt hd_pos), q_abs_mul,
        q_abs_of_nonneg (q_sq_nonneg (y * beta)),
        show (y * beta) * (y * beta) * Q.abs x / (x * x + y * y) =
             beta * beta * ((y * y * Q.abs x) / (x * x + y * y)) by rw [q_div_def, q_div_def]; ac_rfl]
    calc beta * beta * ((y * y * Q.abs x) / (x * x + y * y))
        ≤ (((s : Q) - 1) / 4 * nsq) * (1 / 2 : Q) :=
          q_mul_le_mul hb_sq hxy (q_sq_nonneg _) (by qok)
      _ = (((s : Q) - 1) / 8) * nsq := by
          rw [q_div_def, q_div_def, q_div_def, q_one_mul]
          calc _ = ((s : Q) - 1) * ((4 : Q)⁻¹ * (2 : Q)⁻¹) * nsq := by ac_rfl
            _ = _ := by rw [show (4 : Q)⁻¹ * (2 : Q)⁻¹ = (8 : Q)⁻¹ by qok]
  have ht3 : Q.abs ((2 * alpha * (y * beta) * y) / (x * x + y * y)) ≤ (((s : Q) + 1) / 2) * nsq := by
    rw [q_abs_div, q_abs_of_nonneg (q_le_of_lt hd_pos),
        show Q.abs (2 * alpha * (y * beta) * y) = (2 * (Q.abs alpha * Q.abs beta)) * (y * y) by
          rw [q_abs_mul, q_abs_mul, q_abs_mul, q_abs_mul,
              q_abs_of_nonneg (by qok : (0 : Q) ≤ 2), q_abs_of_nonneg (q_le_of_lt hy_pos)]; ac_rfl,
        q_div_def, q_mul_assoc, ← q_div_def]
    have hsum : alpha * alpha + beta * beta ≤ (((s : Q) + 1) / 2) * nsq := by
      calc alpha * alpha + beta * beta
          ≤ (((s : Q) + 3) / 4) * nsq + (((s : Q) - 1) / 4) * nsq := q_add_le_add ha_sq hb_sq
        _ = ((((s : Q) + 3) / 4) + (((s : Q) - 1) / 4)) * nsq := (q_add_mul _ _ _).symm
        _ = (((s : Q) + 1) / 2) * nsq := by
            congr 1
            symm
            rw [q_eq_div_eq_mul (by qok : (2 : Q) ≠ 0), q_add_mul,
                show ((s : Q) + 3) / 4 * 2 = ((s : Q) + 3) / 2 by
                  rw [q_div_def, q_div_def, q_mul_assoc, show (4 : Q)⁻¹ * 2 = (2 : Q)⁻¹ by qok],
                show ((s : Q) - 1) / 4 * 2 = ((s : Q) - 1) / 2 by
                  rw [q_div_def, q_div_def, q_mul_assoc, show (4 : Q)⁻¹ * 2 = (2 : Q)⁻¹ by qok],
                q_div_def, q_div_def, ← q_add_mul, q_sub_eq_add_neg]
            rw [show (s : Q) + 3 + ((s : Q) + -1) = ((s : Q) + 1) * 2 by
                  rw [show (2 : Q) = 1 + 1 by qok, q_mul_add ((s : Q) + 1) 1 1, q_mul_one,
                      show (3 : Q) = 1 + (1 + 1) by qok]
                  calc (s : Q) + (1 + (1 + 1)) + ((s : Q) + -1)
                      = (1 + -1) + ((s : Q) + 1 + ((s : Q) + 1)) := by ac_rfl
                    _ = (s : Q) + 1 + ((s : Q) + 1) := by rw [q_add_neg_cancel, q_zero_add],
                q_mul_assoc, show (2 : Q) * (2 : Q)⁻¹ = 1 by qok, q_mul_one]
    calc _ ≤ (alpha * alpha + beta * beta) * 1 :=
          q_mul_le_mul (q_amgm2 alpha beta) hy2_div
            (q_mul_nonneg (by qok) (q_mul_nonneg (q_abs_nonneg _) (q_abs_nonneg _))) (by qok)
      _ = alpha * alpha + beta * beta := q_mul_one _
      _ ≤ _ := hsum
  have hsplit : ((alpha * alpha - (y * beta) * (y * beta)) * x + 2 * alpha * (y * beta) * y) / (x * x + y * y) =
      ((alpha * alpha * x) / (x * x + y * y) - ((y * beta) * (y * beta) * x) / (x * x + y * y)) +
      (2 * alpha * (y * beta) * y) / (x * x + y * y) := by
    simp only [q_div_def, q_sub_eq_add_neg, q_add_mul, q_neg_mul]
  rw [hsplit]
  calc _ ≤ (Q.abs ((alpha * alpha * x) / (x * x + y * y)) +
            Q.abs (((y * beta) * (y * beta) * x) / (x * x + y * y))) +
           Q.abs ((2 * alpha * (y * beta) * y) / (x * x + y * y)) :=
          q_le_trans (q_abs_add_le _ _) (q_add_le_add_right _ (q_abs_sub_le _ _))
    _ ≤ ((((s : Q) + 3) / 8) * (2 : Q) ^ my * nsq + (((s : Q) - 1) / 8) * nsq) +
        (((s : Q) + 1) / 2) * nsq := q_add_le_add (q_add_le_add ht1 ht2) ht3
    _ = ((((s : Q) + 3) / 8) * (2 : Q) ^ my + (5 * (s : Q) + 3) / 8) * nsq := by
        have hc : ((s : Q) - 1) / 8 + ((s : Q) + 1) / 2 = (5 * (s : Q) + 3) / 8 := by
          symm
          rw [q_eq_div_eq_mul (by qok : (8 : Q) ≠ 0), q_add_mul,
              q_div_def, q_mul_assoc, q_inv_mul_cancel 8 (by qok), q_mul_one,
              q_div_def, q_mul_assoc, show (2 : Q)⁻¹ * 8 = 4 by qok,
              q_sub_eq_add_neg, q_add_mul (s : Q) 1 4, q_one_mul,
              show (5 : Q) = 1 + 4 by qok, q_add_mul 1 4 (s : Q), q_one_mul,
              q_mul_comm (s : Q) 4, show (3 : Q) = -1 + 4 by qok]
          ac_rfl
        rw [q_add_assoc, ← q_add_mul (((s : Q) - 1) / 8), hc, ← q_add_mul]

/-- Full post-`S_1` real-part bound:
    `|z^T Re(Omega') z| <= (((s+3)/8)*2^my + (9/8)*s) * ||z||_2^2 <= ... + (3/2)*s * ||z||_2^2`. -/
theorem s1_re_quad_form_bound (s my : Nat) (hs : 1 ≤ s) (x y : Q)
    (u mu : Nat → Q) (Xtilde : Nat → Nat → Q) (z : Nat → Q)
    (hy_lo : 1 / (2 : Q) ^ my ≤ y) (hy_hi : y ≤ 1)
    (hu : ∀ j, 0 < j → j < s → Q.abs (u j) ≤ 1 / 2)
    (hmu : ∀ j, 0 < j → j < s → Q.abs (mu j) ≤ 1 / 2)
    (hXt_sym : ∀ i j, i < s → j < s → Xtilde i j = Xtilde j i)
    (hXt_row0 : ∀ j, j < s → Xtilde 0 j = 0)
    (hXt_bound : ∀ i j, i < s → j < s → Q.abs (Xtilde i j) ≤ 1 / 2) :
    let alpha := -z 0 + qSum (s - 1) (fun t => u (t + 1) * z (t + 1))
    let beta := qSum (s - 1) (fun t => mu (t + 1) * z (t + 1))
    let rank1 := ((alpha * alpha - (y * beta) * (y * beta)) * x + 2 * alpha * (y * beta) * y) /
      (x * x + y * y)
    Q.abs (quadForm s Xtilde z - rank1) ≤ boundRe s my * vecNormSq s z ∧
    boundRe s my ≤ (((s : Q) + 3) / 8) * (2 : Q) ^ my + (3 / 2 : Q) * (s : Q) := by
  intro alpha beta rank1
  have hs_eq : s = (s - 1) + 1 := by omega
  have hs1 : ((s - 1 : Nat) : Q) = (s : Q) - 1 := by
    have : (s : Q) = ((s - 1 : Nat) : Q) + 1 := by
      have hnat : (s : Q) = (((s - 1) + 1 : Nat) : Q) := congrArg (fun n : Nat => (n : Q)) hs_eq
      rw [hnat, q_natCast_add]; rfl
    rw [this, q_add_sub_cancel]
  have hnsq_split : vecNormSq s z = z 0 * z 0 + vecNormSq (s - 1) (fun t => z (t + 1)) := by
    unfold vecNormSq; conv => lhs; rw [hs_eq]; rw [qSum_split_head]
  have ha_sq : alpha * alpha ≤ (((s : Q) + 3) / 4) * vecNormSq s z := by
    have hcoeff : qSum s (fun j => (if j = 0 then (-1 : Q) else u j) * (if j = 0 then (-1 : Q) else u j)) ≤
        ((s : Q) + 3) / 4 := by
      conv => lhs; rw [hs_eq]
      rw [qSum_split_head, ite_eq_left rfl, show (-1 : Q) * (-1 : Q) = 1 by qok]
      have htail : qSum (s - 1) (fun t => (if t + 1 = 0 then (-1 : Q) else u (t + 1)) *
          (if t + 1 = 0 then (-1 : Q) else u (t + 1))) ≤ ((s - 1 : Nat) : Q) * (1 / 4 : Q) := by
        calc _ ≤ qSum (s - 1) (fun _ => (1 / 4 : Q)) := qSum_le_qSum (fun t ht => by
              rw [ite_eq_right (Nat.succ_ne_zero t), ← q_abs_sq (u (t + 1))]
              exact q_le_trans (q_mul_le_mul (hu (t + 1) (Nat.zero_lt_succ t) (by omega))
                (hu (t + 1) (Nat.zero_lt_succ t) (by omega)) (q_abs_nonneg _) (by qok)) (by qok))
          _ = _ := qSum_const _ _
      have heq_rhs : 1 + ((s - 1 : Nat) : Q) * (1 / 4 : Q) = ((s : Q) + 3) / 4 := by
        symm
        rw [hs1, q_eq_div_eq_mul (by qok : (4 : Q) ≠ 0), q_add_mul, q_one_mul, q_mul_assoc,
            show (1 / 4 : Q) * 4 = 1 by qok, q_mul_one, q_sub_eq_add_neg,
            show (4 : Q) + ((s : Q) + -1) = (s : Q) + (4 + -1) by ac_rfl,
            show (4 : Q) + -1 = 3 by qok]
      exact q_le_trans (q_add_le_add_left 1 htail) (heq_rhs ▸ q_le_refl _)
    have ha_eq : alpha = qSum s (fun j => (if j = 0 then (-1 : Q) else u j) * z j) := by
      change -z 0 + _ = _
      conv => rhs; rw [hs_eq]
      rw [qSum_split_head, ite_eq_left rfl, q_neg_mul, q_one_mul]
      apply congrArg (fun t => -z 0 + t)
      apply qSum_congr; intro t _; rw [ite_eq_right (Nat.succ_ne_zero t)]
    rw [ha_eq]
    exact q_le_trans (cauchy_schwarz_q s _ z)
      (q_mul_le_mul_of_nonneg_right hcoeff (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
  have hb_sq : beta * beta ≤ (((s : Q) - 1) / 4) * vecNormSq s z := by
    have hcoeff : qSum (s - 1) (fun t => mu (t + 1) * mu (t + 1)) ≤ ((s : Q) - 1) / 4 := by
      calc _ ≤ qSum (s - 1) (fun _ => (1 / 4 : Q)) := qSum_le_qSum (fun t ht => by
            rw [← q_abs_sq (mu (t + 1))]
            exact q_le_trans (q_mul_le_mul (hmu (t + 1) (Nat.zero_lt_succ t) (by omega))
              (hmu (t + 1) (Nat.zero_lt_succ t) (by omega)) (q_abs_nonneg _) (by qok)) (by qok))
        _ = ((s - 1 : Nat) : Q) * (1 / 4 : Q) := qSum_const _ _
        _ = ((s : Q) - 1) / 4 := by rw [hs1, q_div_def, q_div_def, q_one_mul]
    have hnsq_le : vecNormSq (s - 1) (fun t => z (t + 1)) ≤ vecNormSq s z := by
      rw [hnsq_split]
      have := q_add_le_add_right (vecNormSq (s - 1) (fun t => z (t + 1))) (q_sq_nonneg (z 0))
      rwa [q_zero_add] at this
    exact q_le_trans (cauchy_schwarz_q (s - 1) (fun t => mu (t + 1)) (fun t => z (t + 1)))
      (q_le_trans (q_mul_le_mul_of_nonneg_right hcoeff (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
        (q_mul_le_mul_of_nonneg_left hnsq_le (q_div_nonneg (q_sub_nonneg_of_le (q_natCast_le hs)) (by qok))))
  have hxt_row : ∀ i, i < s → qSum s (fun j => Q.abs (Xtilde i j)) ≤ ((s : Q) - 1) / 2 := by
    intro i hi; conv => lhs; rw [hs_eq]
    rw [qSum_split_head, hXt_sym i 0 hi (by omega), hXt_row0 i hi,
        show Q.abs 0 = 0 by qok, q_zero_add]
    calc _ ≤ qSum (s - 1) (fun _ => (1 / 2 : Q)) :=
          qSum_le_qSum (fun t ht => hXt_bound i (t + 1) hi (by omega))
      _ = ((s - 1 : Nat) : Q) * (1 / 2 : Q) := qSum_const _ _
      _ = ((s : Q) - 1) / 2 := by rw [hs1, q_div_def, q_div_def, q_one_mul]
  have hxt := quad_form_abs_le_row_sum s Xtilde (((s : Q) - 1) / 2) hXt_sym hxt_row z
  have hr1 := s1_re_rank1_bound s my x y alpha beta (vecNormSq s z) hy_lo hy_hi
    (qSum_nonneg (fun _ _ => q_sq_nonneg _)) ha_sq hb_sq
  constructor
  · calc Q.abs (quadForm s Xtilde z - rank1)
        ≤ Q.abs (quadForm s Xtilde z) + Q.abs rank1 := q_abs_sub_le _ _
      _ ≤ (((s : Q) - 1) / 2) * vecNormSq s z +
          ((((s : Q) + 3) / 8) * (2 : Q) ^ my + (5 * (s : Q) + 3) / 8) * vecNormSq s z :=
          q_add_le_add hxt hr1
      _ ≤ boundRe s my * vecNormSq s z := by
          rw [← q_add_mul]
          apply q_mul_le_mul_of_nonneg_right _ (qSum_nonneg (fun _ _ => q_sq_nonneg _))
          unfold boundRe
          rw [q_add_comm (((s : Q) - 1) / 2), q_add_assoc]; apply q_add_le_add_left
          have hsum_le : (5 * (s : Q) + 3) / 8 + ((s : Q) - 1) / 2 ≤ (9 / 8 : Q) * (s : Q) := by
            have hm : ((5 * (s : Q) + 3) / 8 + ((s : Q) - 1) / 2) * 8 ≤ ((9 / 8 : Q) * (s : Q)) * 8 := by
              rw [q_add_mul, q_div_def, q_mul_assoc, q_inv_mul_cancel 8 (by qok), q_mul_one,
                  q_div_def, q_mul_assoc, show (2 : Q)⁻¹ * 8 = 4 by qok,
                  q_mul_comm (9 / 8 : Q), q_mul_assoc, show (9 / 8 : Q) * 8 = 9 by qok, q_mul_comm,
                  q_sub_eq_add_neg, q_add_mul (s : Q) (-1) 4, q_neg_mul, q_one_mul,
                  show (9 : Q) = 5 + 4 by qok, q_mul_add (s : Q) 5 4,
                  q_mul_comm (s : Q) 5, q_mul_comm (s : Q) 4]
              calc 5 * (s : Q) + 3 + (4 * (s : Q) + -4)
                  = 5 * (s : Q) + 4 * (s : Q) + -1 := by
                    rw [show (-1 : Q) = 3 + -4 by qok]; ac_rfl
                _ ≤ 5 * (s : Q) + 4 * (s : Q) := by
                    have := q_add_le_add_left (5 * (s : Q) + 4 * (s : Q)) (by qok : (-1 : Q) ≤ 0)
                    rwa [q_add_zero] at this
            have hinv := q_mul_le_mul_of_nonneg_right hm (by qok : (0 : Q) ≤ (8 : Q)⁻¹)
            rwa [q_mul_assoc, q_mul_inv_cancel 8 (by qok), q_mul_one,
                 q_mul_assoc, q_mul_inv_cancel 8 (by qok), q_mul_one] at hinv
          exact hsum_le
  · unfold boundRe; apply q_add_le_add_left
    exact q_mul_le_mul_of_nonneg_right (by qok : (9 / 8 : Q) ≤ 3 / 2) (q_natCast_nonneg s)

theorem ssh_quad_form_bound (s My my : Nat) (U_t X' E : Nat → Nat → Q) (z : Nat → Q)
    (hUt : vecNormSq s (matVec s U_t z) ≤ boundUtSq s My my * vecNormSq s z)
    (hX' : Q.abs (quadForm s X' (matVec s U_t z)) ≤ boundRe s my * vecNormSq s (matVec s U_t z))
    (hE_sym : ∀ i j, i < s → j < s → E i j = E j i)
    (hE_half : ∀ i j, i < s → j < s → Q.abs (E i j) ≤ 1 / 2) :
    Q.abs (quadForm s (fun i j => -matMul s (matT U_t) (matMul s X' U_t) i j + E i j) z) ≤
    (boundUtSq s My my * boundRe s my + (s : Q) / 2) * vecNormSq s z := by
  have hsplit : quadForm s (fun i j => -matMul s (matT U_t) (matMul s X' U_t) i j + E i j) z =
      -quadForm s X' (matVec s U_t z) + quadForm s E z := by
    rw [← quad_form_congruence s U_t X' z]; unfold quadForm matVec
    rw [← qSum_neg, ← qSum_add]; apply qSum_congr; intro i _
    rw [← q_mul_neg, ← q_mul_add]; congr 1
    rw [← qSum_neg, ← qSum_add]; apply qSum_congr; intro j _
    rw [q_add_mul, q_neg_mul]
  have hE_row : ∀ i, i < s → qSum s (fun j => Q.abs (E i j)) ≤ (s : Q) / 2 := by
    intro i hi
    calc _ ≤ qSum s (fun _ => (1 / 2 : Q)) := qSum_le_qSum (fun j hj => hE_half i j hi hj)
      _ = (s : Q) * (1 / 2 : Q) := qSum_const s (1 / 2)
      _ = (s : Q) / 2 := by rw [q_div_def, q_div_def, q_one_mul]
  have hE := quad_form_abs_le_row_sum s E ((s : Q) / 2) hE_sym hE_row z
  have hRe_nn : 0 ≤ boundRe s my := q_add_nonneg
    (q_mul_nonneg (q_div_nonneg (q_add_nonneg (q_natCast_nonneg s) (by qok)) (by qok))
      (q_pow_nonneg (by qok) _))
    (q_mul_nonneg (by qok) (q_natCast_nonneg s))
  rw [hsplit]
  calc _ ≤ Q.abs (quadForm s X' (matVec s U_t z)) + Q.abs (quadForm s E z) := by
          have h := q_abs_add_le (-quadForm s X' (matVec s U_t z)) (quadForm s E z)
          rwa [q_abs_neg] at h
    _ ≤ boundRe s my * vecNormSq s (matVec s U_t z) + (s : Q) / 2 * vecNormSq s z := q_add_le_add hX' hE
    _ ≤ boundRe s my * (boundUtSq s My my * vecNormSq s z) + (s : Q) / 2 * vecNormSq s z :=
        q_add_le_add_right _ (q_mul_le_mul_of_nonneg_left hUt hRe_nn)
    _ = (boundUtSq s My my * boundRe s my + (s : Q) / 2) * vecNormSq s z := by rw [q_add_mul]; ac_rfl

/-- Exact `S_1` finite-difference Lipschitz factor: `2 * (1 + r)^2 <= 4(s + 3) * 2^{2 my}`. -/
theorem s1_lipschitz_factor_bound (s my : Nat) (hs : 1 ≤ s) (r : Q)
    (hrsq : r * r ≤ (((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my)) :
    2 * ((1 + r) * (1 + r)) ≤ 4 * ((s : Q) + 3) * (2 : Q) ^ (2 * my) := by
  have h1 : (1 + r) * (1 + r) ≤ 2 * (1 + r * r) := by
    have := q_add_sq_le_two 1 r; rwa [q_one_mul] at this
  have h1_le : (1 : Q) ≤ (((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my) := by
    have hs4 : (1 : Q) ≤ ((s : Q) + 3) / 2 := q_le_div_of_mul_le (by qok)
      (q_le_trans (by qok : (1 : Q) * 2 ≤ 1 + 3) (q_add_le_add_right 3 (q_natCast_le hs)))
    have hp : (1 : Q) ≤ (2 : Q) ^ (2 * my) := by
      rw [← q_pow_zero 2]; exact q_pow_mono_exp_ge_one (a := (2 : Q)) (by qok) (Nat.zero_le _)
    calc (1 : Q) = 1 * 1 := by qok
      _ ≤ _ := q_mul_le_mul hs4 hp (by qok) (q_pow_nonneg (by qok) _)
  calc 2 * ((1 + r) * (1 + r))
      ≤ 2 * (2 * (1 + r * r)) := q_mul_le_mul_of_nonneg_left h1 (by qok)
    _ ≤ 2 * (2 * ((((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my) + (((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my))) :=
        q_mul_le_mul_of_nonneg_left (q_mul_le_mul_of_nonneg_left (q_add_le_add h1_le hrsq) (by qok)) (by qok)
    _ = 4 * ((s : Q) + 3) * (2 : Q) ^ (2 * my) := by
        have hsum : (((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my) +
            (((s : Q) + 3) / 2) * (2 : Q) ^ (2 * my) = ((s : Q) + 3) * (2 : Q) ^ (2 * my) := by
          rw [← q_add_mul]; apply congrArg (fun t => t * (2 : Q) ^ (2 * my))
          rw [q_div_def, ← q_mul_add, show (2 : Q)⁻¹ + (2 : Q)⁻¹ = 1 by qok, q_mul_one]
        rw [hsum, show (2 : Q) * (2 * (((s : Q) + 3) * (2 : Q) ^ (2 * my))) =
              ((2 : Q) * 2) * ((s : Q) + 3) * (2 : Q) ^ (2 * my) by ac_rfl,
            show (2 : Q) * 2 = 4 by qok]

/-! ## Section 7: Symplectic Energy Identity & `C, D, J_Omega, lambda(Y)` Bounds -/

theorem symplectic_energy_psd_diag (s : Nat) (X0 C D : Nat → Nat → Q) (y0 z : Nat → Q) :
    let CXpD := fun i j => matMul s C X0 i j + D i j
    qSum s (fun k => (1 / y0 k) * (matVec s (matT CXpD) z k * matVec s (matT CXpD) z k)) +
    qSum s (fun k => y0 k * (matVec s (matT C) z k * matVec s (matT C) z k)) =
    quadForm s (utdu s (matT CXpD) (fun k => 1 / y0 k)) z +
    quadForm s (utdu s (matT C) y0) z := by
  intro CXpD; rw [quad_form_utdu, quad_form_utdu]

theorem c_d_bounds_from_symplectic_energy (s My my : Nat)
    (X0 C D : Nat → Nat → Q) (y0 : Nat → Q) (lamInv : Q) (z : Nat → Q)
    (hmyMy : my ≤ My) (hlam_nn : 0 ≤ lamInv)
    (hy0_lo : ∀ k, k < s → 1 / (2 : Q) ^ my ≤ y0 k)
    (hy0_hi : ∀ k, k < s → y0 k ≤ (2 : Q) ^ My)
    (hX0_half : ∀ i j, i < s → j < s → Q.abs (X0 i j) ≤ 1 / 2)
    (henergy :
      qSum s (fun k => (1 / y0 k) *
        (matVec s (matT (fun i j => matMul s C X0 i j + D i j)) z k *
         matVec s (matT (fun i j => matMul s C X0 i j + D i j)) z k)) +
      qSum s (fun k => y0 k * (matVec s (matT C) z k * matVec s (matT C) z k)) ≤
      lamInv * vecNormSq s z) :
    vecNormSq s (matVec s (matT C) z) ≤ (2 : Q) ^ my * lamInv * vecNormSq s z ∧
    vecNormSq s (matVec s (matT D) z) ≤
      (2 + ((s : Q) * (s : Q)) / 2) * (2 : Q) ^ My * lamInv * vecNormSq s z := by
  let CXpD : Nat → Nat → Q := fun i j => matMul s C X0 i j + D i j
  have h1_nn : 0 ≤ qSum s (fun k => (1 / y0 k) * (matVec s (matT CXpD) z k * matVec s (matT CXpD) z k)) :=
    qSum_nonneg (fun k hk => q_mul_nonneg (q_div_nonneg (by qok)
      (q_lt_of_lt_of_le (q_div_pos (by qok) (q_pow_pos (by qok) my)) (hy0_lo k hk))) (q_sq_nonneg _))
  have h2_nn : 0 ≤ qSum s (fun k => y0 k * (matVec s (matT C) z k * matVec s (matT C) z k)) :=
    qSum_nonneg (fun k hk => q_mul_nonneg
      (q_le_trans (q_div_nonneg (by qok) (q_pow_pos (by qok) my)) (hy0_lo k hk)) (q_sq_nonneg _))
  have hC : vecNormSq s (matVec s (matT C) z) ≤ (2 : Q) ^ my * lamInv * vecNormSq s z := by
    have hlo : (1 / (2 : Q) ^ my) * vecNormSq s (matVec s (matT C) z) ≤
        qSum s (fun k => y0 k * (matVec s (matT C) z k * matVec s (matT C) z k)) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hy0_lo k hk) (q_sq_nonneg _))
    have htot := q_le_trans hlo (q_le_trans (by
      have := q_add_le_add_right (qSum s (fun k => y0 k * (matVec s (matT C) z k * matVec s (matT C) z k))) h1_nn
      rwa [q_zero_add] at this) henergy)
    have hm := q_mul_le_mul_of_nonneg_left htot (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
    rwa [← q_mul_assoc, q_mul_comm ((2 : Q) ^ my), q_inv_two_pow_mul, q_one_mul, ← q_mul_assoc] at hm
  have hCXpD : vecNormSq s (matVec s (matT CXpD) z) ≤ (2 : Q) ^ My * lamInv * vecNormSq s z := by
    have hlo : (1 / (2 : Q) ^ My) * vecNormSq s (matVec s (matT CXpD) z) ≤
        qSum s (fun k => (1 / y0 k) * (matVec s (matT CXpD) z k * matVec s (matT CXpD) z k)) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (by
        have hyp : 0 < y0 k := q_lt_of_lt_of_le (q_div_pos (by qok) (q_pow_pos (by qok) my)) (hy0_lo k hk)
        apply q_div_le_of_le_mul (q_pow_pos (by qok) My)
        have hm := q_mul_le_mul_of_nonneg_left (hy0_hi k hk) (q_le_of_lt (q_inv_pos hyp))
        rwa [q_inv_mul_cancel _ (q_ne_of_gt hyp), ← q_one_mul (y0 k)⁻¹, ← q_div_def] at hm) (q_sq_nonneg _))
    have htot := q_le_trans hlo (q_le_trans (by
      have := q_add_le_add_left (qSum s (fun k => (1 / y0 k) * (matVec s (matT CXpD) z k * matVec s (matT CXpD) z k))) h2_nn
      rwa [q_add_zero] at this) henergy)
    have hm := q_mul_le_mul_of_nonneg_left htot (q_pow_nonneg (by qok : (0 : Q) ≤ 2) My)
    rwa [← q_mul_assoc, q_mul_comm ((2 : Q) ^ My), q_inv_two_pow_mul, q_one_mul, ← q_mul_assoc] at hm
  have hD : vecNormSq s (matVec s (matT D) z) ≤
      (2 + ((s : Q) * (s : Q)) / 2) * (2 : Q) ^ My * lamInv * vecNormSq s z := by
    have hD_eq : ∀ k, matVec s (matT D) z k =
        matVec s (matT CXpD) z k - matVec s (matT X0) (matVec s (matT C) z) k := by
      intro k
      have h1 : matVec s (matT CXpD) z k =
          matVec s (matT X0) (matVec s (matT C) z) k + matVec s (matT D) z k := by
        unfold matVec matT CXpD
        have hs' : qSum s (fun i => (matMul s C X0 i k + D i k) * z i) =
            qSum s (fun i => matMul s C X0 i k * z i) + qSum s (fun i => D i k * z i) := by
          rw [← qSum_add]; apply qSum_congr; intro i _; exact q_add_mul _ _ _
        rw [hs']; congr 1; unfold matMul
        calc qSum s (fun i => qSum s (fun j => C i j * X0 j k) * z i)
            = qSum s (fun i => qSum s (fun j => X0 j k * (C i j * z i))) := by
              apply qSum_congr; intro i _; rw [← qSum_mul_right]
              apply qSum_congr; intro j _; ac_rfl
          _ = qSum s (fun j => qSum s (fun i => X0 j k * (C i j * z i))) := qSum_swap _ _ _
          _ = qSum s (fun j => X0 j k * qSum s (fun i => C i j * z i)) := by
              apply qSum_congr; intro j _; exact qSum_mul_left _ _ _
      rw [h1, q_add_comm, q_add_sub_cancel]
    have htri : vecNormSq s (matVec s (matT D) z) ≤
        2 * (vecNormSq s (matVec s (matT CXpD) z) +
             vecNormSq s (matVec s (matT X0) (matVec s (matT C) z))) := by
      unfold vecNormSq; rw [← qSum_add, ← qSum_mul_left]
      apply qSum_le_qSum; intro k _
      rw [hD_eq k, q_sub_eq_add_neg]
      have h := q_add_sq_le_two (matVec s (matT CXpD) z k) (-matVec s (matT X0) (matVec s (matT C) z) k)
      rwa [q_neg_mul, q_mul_neg, q_neg_neg] at h
    have hX0 : vecNormSq s (matVec s (matT X0) (matVec s (matT C) z)) ≤
        (((s : Q) * (s : Q)) / 4) * vecNormSq s (matVec s (matT C) z) := by
      have hfb : qSum s (fun i => qSum s (fun j => X0 j i * X0 j i)) ≤ ((s : Q) * (s : Q)) / 4 := by
        calc _ ≤ qSum s (fun _ => qSum s (fun _ => (1 / 4 : Q))) :=
              qSum_le_qSum (fun i hi => qSum_le_qSum (fun j hj => by
                rw [← q_abs_sq (X0 j i)]
                exact q_le_trans (q_mul_le_mul (hX0_half j i hj hi) (hX0_half j i hj hi)
                  (q_abs_nonneg _) (by qok)) (by qok)))
          _ = (s : Q) * ((s : Q) * (1 / 4 : Q)) := by rw [qSum_const, qSum_const]
          _ = ((s : Q) * (s : Q)) / 4 := by rw [q_div_def, q_div_def, q_one_mul, q_mul_assoc]
      exact q_le_trans (frob_bound_sq s s (matT X0) (matVec s (matT C) z))
        (q_mul_le_mul_of_nonneg_right hfb (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
    have hC_My : vecNormSq s (matVec s (matT C) z) ≤ (2 : Q) ^ My * lamInv * vecNormSq s z :=
      q_le_trans hC (q_mul_le_mul_of_nonneg_right
        (q_mul_le_mul_of_nonneg_right (q_pow_mono_exp_ge_one (by qok) hmyMy) hlam_nn)
        (qSum_nonneg (fun _ _ => q_sq_nonneg _)))
    calc _ ≤ 2 * ((2 : Q) ^ My * lamInv * vecNormSq s z +
                  (((s : Q) * (s : Q)) / 4) * ((2 : Q) ^ My * lamInv * vecNormSq s z)) :=
            q_le_trans htri (q_mul_le_mul_of_nonneg_left
              (q_add_le_add hCXpD (q_le_trans hX0 (q_mul_le_mul_of_nonneg_left hC_My
                (q_div_nonneg (q_sq_nonneg _) (by qok))))) (by qok))
      _ = (2 + ((s : Q) * (s : Q)) / 2) * (2 : Q) ^ My * lamInv * vecNormSq s z := by
            rw [q_mul_add,
                show (2 : Q) * (((s : Q) * (s : Q)) / 4 * ((2 : Q) ^ My * lamInv * vecNormSq s z)) =
                     (2 * (((s : Q) * (s : Q)) / 4)) * ((2 : Q) ^ My * lamInv * vecNormSq s z) by ac_rfl,
                show (2 : Q) * (((s : Q) * (s : Q)) / 4) = ((s : Q) * (s : Q)) / 2 by
                  rw [q_div_def, q_div_def, q_mul_comm 2, q_mul_assoc,
                      show (4 : Q)⁻¹ * 2 = (2 : Q)⁻¹ by qok]]
            rw [← q_add_mul]
            ac_rfl
  exact ⟨hC, hD⟩

theorem lambda_max_and_min_inv_Y (s My my : Nat)
    (U V : Nat → Nat → Q) (d z : Nat → Q)
    (hU_tri : IsUnitUpper s U) (hV_tri : IsUnitUpper s V)
    (hUV : ∀ i j, i < s → j < s → matMul s U V i j = eyeMat i j)
    (hVU : ∀ i j, i < s → j < s → matMul s V U i j = eyeMat i j)
    (hU_half : ∀ i j, i < j → j < s → Q.abs (U i j) ≤ 1 / 2)
    (hd_lo : ∀ i, i < s → 1 / (2 : Q) ^ my ≤ d i)
    (hd_hi : ∀ i, i < s → d i ≤ (2 : Q) ^ My) :
    quadForm s (utdu s U d) z ≤
      (((s : Q) * (s : Q) + 7 * (s : Q)) / 8) * (2 : Q) ^ My * vecNormSq s z ∧
    vecNormSq s z ≤
      ((3 / 2 : Q) ^ (2 * (s - 1))) * (2 : Q) ^ my * quadForm s (utdu s U d) z := by
  constructor
  · rw [quad_form_utdu]
    calc _ ≤ (2 : Q) ^ My * vecNormSq s (matVec s U z) := by
            unfold vecNormSq; rw [← qSum_mul_left]
            exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hd_hi k hk) (q_sq_nonneg _))
      _ ≤ (2 : Q) ^ My * ((((s : Q) * (s : Q) + 7 * (s : Q)) / 8) * vecNormSq s z) :=
            q_mul_le_mul_of_nonneg_left
              (q_le_trans (frob_bound_sq s s U z)
                (q_mul_le_mul_of_nonneg_right (ut_frob_sq_half s U hU_tri hU_half)
                  (qSum_nonneg (fun _ _ => q_sq_nonneg _))))
              (q_pow_nonneg (by qok) _)
      _ = _ := by ac_rfl
  · rw [quad_form_utdu]
    have hz_eq : vecNormSq s z = vecNormSq s (matVec s V (matVec s U z)) := by
      unfold vecNormSq; apply qSum_congr; intro i hi; rw [matVec_assoc]
      have he : matVec s (matMul s V U) z i = matVec s eyeMat z i := by
        unfold matVec; apply qSum_congr; intro j hj; rw [hVU i j hi hj]
      rw [he, matVec_eye s z hi]
    have hlo : (1 / (2 : Q) ^ my) * vecNormSq s (matVec s U z) ≤
        qSum s (fun k => d k * (matVec s U z k * matVec s U z k)) := by
      unfold vecNormSq; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hd_lo k hk) (q_sq_nonneg _))
    have hmid := q_mul_le_mul_of_nonneg_left hlo (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
    rw [← q_mul_assoc, q_mul_comm ((2 : Q) ^ my), q_inv_two_pow_mul, q_one_mul] at hmid
    calc vecNormSq s z
        = vecNormSq s (matVec s V (matVec s U z)) := hz_eq
      _ ≤ (3 / 2 : Q) ^ (2 * (s - 1)) * vecNormSq s (matVec s U z) :=
          ut_inv_spectral_sq_half s U V hU_tri hV_tri hUV hU_half _
      _ ≤ (3 / 2 : Q) ^ (2 * (s - 1)) * ((2 : Q) ^ my * qSum s (fun k => d k * (matVec s U z k * matVec s U z k))) :=
          q_mul_le_mul_of_nonneg_left hmid (q_pow_nonneg (by qok) _)
      _ = _ := by ac_rfl

/-- `J_Omega` norm and condition-number bounds (squared, zero `sqrt`) from `Y = J Y_0 J^*`. -/
theorem j_omega_norm_and_cond_sq (s My my : Nat)
    (Jr Ji Kr Ki : Nat → Nat → Q) (y0 : Nat → Q)
    (lamMaxY lamInvY : Q) (zr zi : Nat → Q)
    (hy0_lo : ∀ k, k < s → 1 / (2 : Q) ^ my ≤ y0 k)
    (hy0_hi : ∀ k, k < s → y0 k ≤ (2 : Q) ^ My)
    (hJ_energy :
      qSum s (fun k => y0 k *
        ((matVec s (matT Jr) zr k - matVec s (matT Ji) zi k) ^ 2 +
         (matVec s (matT Jr) zi k + matVec s (matT Ji) zr k) ^ 2)) ≤
      lamMaxY * (vecNormSq s zr + vecNormSq s zi))
    (hJi_energy :
      qSum s (fun k => (1 / y0 k) *
        ((matVec s (matT Kr) zr k - matVec s (matT Ki) zi k) ^ 2 +
         (matVec s (matT Kr) zi k + matVec s (matT Ki) zr k) ^ 2)) ≤
      lamInvY * (vecNormSq s zr + vecNormSq s zi)) :
    let jNormSq := qSum s (fun k =>
      (matVec s (matT Jr) zr k - matVec s (matT Ji) zi k) ^ 2 +
      (matVec s (matT Jr) zi k + matVec s (matT Ji) zr k) ^ 2)
    let jiNormSq := qSum s (fun k =>
      (matVec s (matT Kr) zr k - matVec s (matT Ki) zi k) ^ 2 +
      (matVec s (matT Kr) zi k + matVec s (matT Ki) zr k) ^ 2)
    jNormSq ≤ (2 : Q) ^ my * lamMaxY * (vecNormSq s zr + vecNormSq s zi) ∧
    jiNormSq ≤ (2 : Q) ^ My * lamInvY * (vecNormSq s zr + vecNormSq s zi) ∧
    ((2 : Q) ^ my * lamMaxY) * ((2 : Q) ^ My * lamInvY) =
      (2 : Q) ^ (My + my) * (lamMaxY * lamInvY) := by
  intro jNormSq jiNormSq
  have hsq_nn : ∀ a : Q, 0 ≤ a ^ 2 := fun a => by
    rw [show a ^ 2 = a * a by rw [q_pow_succ, q_pow_succ, q_pow_zero, q_one_mul]]
    exact q_sq_nonneg a
  have hj : jNormSq ≤ (2 : Q) ^ my * lamMaxY * (vecNormSq s zr + vecNormSq s zi) := by
    have hlo : (1 / (2 : Q) ^ my) * jNormSq ≤
        qSum s (fun k => y0 k *
          ((matVec s (matT Jr) zr k - matVec s (matT Ji) zi k) ^ 2 +
           (matVec s (matT Jr) zi k + matVec s (matT Ji) zr k) ^ 2)) := by
      change (1 / (2 : Q) ^ my) * qSum s _ ≤ _; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (hy0_lo k hk) (q_add_nonneg (hsq_nn _) (hsq_nn _)))
    have hm := q_mul_le_mul_of_nonneg_left (q_le_trans hlo hJ_energy) (q_pow_nonneg (by qok : (0 : Q) ≤ 2) my)
    rwa [← q_mul_assoc, q_mul_comm ((2 : Q) ^ my), q_inv_two_pow_mul, q_one_mul, ← q_mul_assoc] at hm
  have hji : jiNormSq ≤ (2 : Q) ^ My * lamInvY * (vecNormSq s zr + vecNormSq s zi) := by
    have hlo : (1 / (2 : Q) ^ My) * jiNormSq ≤
        qSum s (fun k => (1 / y0 k) *
          ((matVec s (matT Kr) zr k - matVec s (matT Ki) zi k) ^ 2 +
           (matVec s (matT Kr) zi k + matVec s (matT Ki) zr k) ^ 2)) := by
      change (1 / (2 : Q) ^ My) * qSum s _ ≤ _; rw [← qSum_mul_left]
      exact qSum_le_qSum (fun k hk => q_mul_le_mul_of_nonneg_right (by
        have hyp : 0 < y0 k := q_lt_of_lt_of_le (q_div_pos (by qok) (q_pow_pos (by qok) my)) (hy0_lo k hk)
        apply q_div_le_of_le_mul (q_pow_pos (by qok) My)
        have hm := q_mul_le_mul_of_nonneg_left (hy0_hi k hk) (q_le_of_lt (q_inv_pos hyp))
        rwa [q_inv_mul_cancel _ (q_ne_of_gt hyp), ← q_one_mul (y0 k)⁻¹, ← q_div_def] at hm)
        (q_add_nonneg (hsq_nn _) (hsq_nn _)))
    have hm := q_mul_le_mul_of_nonneg_left (q_le_trans hlo hJi_energy) (q_pow_nonneg (by qok : (0 : Q) ≤ 2) My)
    rwa [← q_mul_assoc, q_mul_comm ((2 : Q) ^ My), q_inv_two_pow_mul, q_one_mul, ← q_mul_assoc] at hm
  have hprod : ((2 : Q) ^ my * lamMaxY) * ((2 : Q) ^ My * lamInvY) =
      (2 : Q) ^ (My + my) * (lamMaxY * lamInvY) := by
    rw [show (2 : Q) ^ (My + my) = (2 : Q) ^ my * (2 : Q) ^ My by rw [← q_pow_add, Nat.add_comm]]; ac_rfl
  exact ⟨hj, hji, hprod⟩

/-! ## Section 8: Exact `g_step` Soundness & Crude `(1.5 * 1.75)^{2s}` Crossing Theorems -/

def natBitLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      natBitLen ((n + 1) / 2) + 1

theorem nat_le_two_pow_bitLen (n : Nat) : n + 1 ≤ 2 ^ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => unfold natBitLen; omega
      | succ m =>
          have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by omega))
          have hbl : natBitLen (m + 1) = natBitLen ((m + 1) / 2) + 1 := by
            rw [natBitLen]
          rw [hbl, Nat.pow_succ]; omega

/-- Exact `g_step` from Paper 25 (`main.tex:664`, `verify_paper25_direct_box.py:5126`). -/
def gStep (s My my : Nat) : Nat :=
  4 * natBitLen s + 4 * ((585 * s + 999) / 1000) + 3 * (My + my) + 3 * my + 64

private theorem nat_up_step {x y a b e1 e2 sh c : Nat}
    (hx : x < a * 10 ^ e1) (hy : y < b * 10 ^ e2) (hc : a * b < c * 10 ^ sh) :
    x * y < c * 10 ^ (e1 + e2 + sh) := by
  have h1 : x * y < (a * 10 ^ e1) * (b * 10 ^ e2) := Nat.mul_lt_mul_of_lt_of_lt hx hy
  have h2 : (a * 10 ^ e1) * (b * 10 ^ e2) = (a * b) * 10 ^ (e1 + e2) := by
    rw [Nat.pow_add]; ac_rfl
  have h3 : (a * b) * 10 ^ (e1 + e2) < (c * 10 ^ sh) * 10 ^ (e1 + e2) :=
    Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega))
  have h4 : (c * 10 ^ sh) * 10 ^ (e1 + e2) = c * 10 ^ (e1 + e2 + sh) := by
    rw [Nat.pow_add 10 (e1 + e2) sh]; ac_rfl
  exact Nat.lt_trans h1 (h2 ▸ h4 ▸ h3)

private theorem nat_lo_step {x y a b e1 e2 sh c : Nat}
    (hx : a * 10 ^ e1 ≤ x) (hy : b * 10 ^ e2 ≤ y) (hc : c * 10 ^ sh < a * b) :
    c * 10 ^ (e1 + e2 + sh) < x * y := by
  have h1 : (a * 10 ^ e1) * (b * 10 ^ e2) ≤ x * y := Nat.mul_le_mul hx hy
  have h2 : (a * 10 ^ e1) * (b * 10 ^ e2) = (a * b) * 10 ^ (e1 + e2) := by
    rw [Nat.pow_add]; ac_rfl
  have h3 : (c * 10 ^ sh) * 10 ^ (e1 + e2) < (a * b) * 10 ^ (e1 + e2) :=
    Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega))
  have h4 : (c * 10 ^ sh) * 10 ^ (e1 + e2) = c * 10 ^ (e1 + e2 + sh) := by
    rw [Nat.pow_add 10 (e1 + e2) sh]; ac_rfl
  exact Nat.lt_of_lt_of_le (h4 ▸ h2 ▸ h3) h1

private theorem nat_mul_pow10_lt {a b e : Nat} (h : a < b) : a * 10 ^ e < b * 10 ^ e :=
  Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega))

private theorem nat_pow_eq_mul_add (a m n k : Nat) (h : m + n = k) : a ^ k = a ^ m * a ^ n :=
  h ▸ Nat.pow_add a m n

private theorem nat_four_pow (n : Nat) : (4 : Nat) ^ n = 2 ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ r ih =>
      rw [Nat.pow_succ, ih, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add,
          show 2 * (r + 1) = 2 * r + 2 from rfl]

/-- Cleared kernel bound `3^200 < 2^317` (validates both `0.585` and `0.415`!). -/
theorem three_pow_200_lt_two_pow_317 : 3 ^ 200 < 2 ^ 317 := by
  have hs1 : 3 ^ 25 < 847289 * 10 ^ 6 := by decide
  have h50 : 3 ^ 50 < 717899 * 10 ^ 18 := by
    rw [show (50 : Nat) = 25 + 25 by omega, Nat.pow_add]
    exact nat_up_step hs1 hs1 (by decide : 847289 * 847289 < 717899 * 10 ^ 6)
  have h100 : 3 ^ 100 < 515379 * 10 ^ 42 := by
    rw [show (100 : Nat) = 50 + 50 by omega, Nat.pow_add]
    exact nat_up_step h50 h50 (by decide : 717899 * 717899 < 515379 * 10 ^ 6)
  have h200 : 3 ^ 200 < 265616 * 10 ^ 90 := by
    rw [show (200 : Nat) = 100 + 100 by omega, Nat.pow_add]
    exact nat_up_step h100 h100 (by decide : 515379 * 515379 < 265616 * 10 ^ 6)
  have b39 : 549755 * 10 ^ 6 ≤ 2 ^ 39 := by decide
  have b78 : 302230 * 10 ^ 18 ≤ 2 ^ 78 := Nat.le_of_lt (by
    rw [show (78 : Nat) = 39 + 39 by omega, Nat.pow_add]
    exact nat_lo_step b39 b39 (by decide : 302230 * 10 ^ 6 < 549755 * 549755))
  have b156 : 91342 * 10 ^ 42 ≤ 2 ^ 156 := Nat.le_of_lt (by
    rw [show (156 : Nat) = 78 + 78 by omega, Nat.pow_add]
    exact nat_lo_step b78 b78 (by decide : 91342 * 10 ^ 6 < 302230 * 302230))
  have b312 : 8343 * 10 ^ 90 < 2 ^ 312 := by
    rw [nat_pow_eq_mul_add 2 156 156 312 rfl]
    exact nat_lo_step b156 b156 (by decide : 8343 * 10 ^ 6 < 91342 * 91342)
  have b317 : 265616 * 10 ^ 90 < 2 ^ 317 := by
    rw [nat_pow_eq_mul_add 2 312 5 317 rfl, show (2 ^ 5 : Nat) = 32 by decide]
    have hm := Nat.mul_lt_mul_of_pos_right b312 (by omega : 0 < 32)
    have hmul_eq : 8343 * 10 ^ 90 * 32 = 266976 * 10 ^ 90 := by
      rw [Nat.mul_assoc, Nat.mul_comm (10 ^ 90) 32, ← Nat.mul_assoc]
    rw [hmul_eq] at hm
    exact Nat.lt_trans (nat_mul_pow10_lt (by decide : 265616 < 266976)) hm
  exact Nat.lt_trans h200 b317

theorem t_max_ratio_sound : (2 : Q) ^ 83 < (4 / 3 : Q) ^ 200 := by
  have h3_lt_2 : (3 : Q) ^ 200 < (2 : Q) ^ 317 := by
    have hn := q_natCast_lt three_pow_200_lt_two_pow_317
    have hl : ((3 ^ 200 : Nat) : Q) = (3 : Q) ^ 200 := q_ofNat_pow_eq 3 200
    have hr : ((2 ^ 317 : Nat) : Q) = (2 : Q) ^ 317 := q_ofNat_pow_eq 2 317
    exact hl ▸ hr ▸ hn
  have hq : (2 : Q) ^ 83 * (3 : Q) ^ 200 < (4 : Q) ^ 200 := by
    have h4 : (4 : Q) ^ 200 = (2 : Q) ^ 83 * (2 : Q) ^ 317 := by
      rw [show (4 : Q) = (2 : Q) ^ 2 from q_two_pow_2.symm, ← q_pow_mul,
          show 2 * 200 = 83 + 317 by decide, q_pow_add]
    rw [h4]
    exact q_mul_lt_mul_of_pos_left h3_lt_2 (q_pow_pos q_zero_lt_two 83)
  have h3p : (0 : Q) < (3 : Q) ^ 200 := q_pow_pos (by qok) 200
  have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h3p)
  rwa [q_mul_assoc, q_mul_inv_cancel _ (q_ne_of_gt h3p), q_mul_one,
       ← q_div_def, q_div_pow 4 3 (by qok) 200] at hd

theorem three_halves_pow_le_two_pow_585 (s : Nat) :
    (3 / 2 : Q) ^ s ≤ (2 : Q) ^ ((585 * s + 999) / 1000) := by
  let k := (585 * s + 999) / 1000
  have hnat : 3 ^ (200 * s) ≤ 2 ^ (200 * (s + k)) := by
    calc 3 ^ (200 * s) = (3 ^ 200) ^ s := Nat.pow_mul 3 200 s
      _ ≤ (2 ^ 317) ^ s := Nat.pow_le_pow_left (Nat.le_of_lt three_pow_200_lt_two_pow_317) s
      _ = 2 ^ (317 * s) := (Nat.pow_mul 2 317 s).symm
      _ ≤ 2 ^ (200 * (s + k)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq : (3 / 2 : Q) ^ (200 * s) ≤ (2 : Q) ^ (200 * k) := by
    have hr : (3 : Q) ^ (200 * s) ≤ (2 : Q) ^ (200 * s) * (2 : Q) ^ (200 * k) := by
      rw [← q_pow_add, show 200 * s + 200 * k = 200 * (s + k) by omega]
      have hn : ((3 ^ (200 * s) : Nat) : Q) ≤ ((2 ^ (200 * (s + k)) : Nat) : Q) := q_natCast_le hnat
      rwa [q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
    have h2p : (0 : Q) < (2 : Q) ^ (200 * s) := q_pow_pos q_zero_lt_two (200 * s)
    have hm := q_mul_le_mul_of_nonneg_right hr (q_le_of_lt (q_inv_pos h2p))
    rwa [q_mul_comm ((2 : Q) ^ (200 * s)), q_mul_assoc,
         q_mul_inv_cancel _ (q_ne_of_gt h2p), q_mul_one,
         ← q_div_def, q_div_pow 3 2 (by qok) (200 * s)] at hm
  exact match q_le_decidable ((3 / 2 : Q) ^ s) ((2 : Q) ^ k) with
  | isTrue hle => hle
  | isFalse hle => by
      have hlt := q_lt_of_not_le hle
      have hc := q_pow_lt_pow_left (q_pow_pos q_zero_lt_two k) hlt 200 (by omega)
      rw [← q_pow_mul, ← q_pow_mul, Nat.mul_comm k 200, Nat.mul_comm s 200] at hc
      exact absurd (q_lt_of_le_of_lt hq hc) (q_lt_irrefl _)

theorem swap_potential_ratio_sound : (2 : Q) ^ 3 < (50 / 49 : Q) ^ 103 := by
  have hnat : 8 * 49 ^ 103 < 50 ^ 103 := by
    have u6 : 49 ^ 6 < 1384129 * 10 ^ 4 := by decide
    have u7 : 49 ^ 7 < 6782233 * 10 ^ 5 := by decide
    have u12 : 49 ^ 12 < 1915814 * 10 ^ 14 := by
      rw [show (12 : Nat) = 6 + 6 by omega, Nat.pow_add]
      exact nat_up_step u6 u6 (by decide : 1384129 * 1384129 < 1915814 * 10 ^ 6)
    have u24 : 49 ^ 24 < 3670344 * 10 ^ 34 := by
      rw [show (24 : Nat) = 12 + 12 by omega, Nat.pow_add]
      exact nat_up_step u12 u12 (by decide : 1915814 * 1915814 < 3670344 * 10 ^ 6)
    have u48 : 49 ^ 48 < 1347143 * 10 ^ 75 := by
      rw [show (48 : Nat) = 24 + 24 by omega, Nat.pow_add]
      exact nat_up_step u24 u24 (by decide : 3670344 * 3670344 < 1347143 * 10 ^ 7)
    have u96 : 49 ^ 96 < 1814795 * 10 ^ 156 := by
      rw [show (96 : Nat) = 48 + 48 by omega, Nat.pow_add]
      exact nat_up_step u48 u48 (by decide : 1347143 * 1347143 < 1814795 * 10 ^ 6)
    have u103 : 49 ^ 103 < 1230837 * 10 ^ 168 := by
      rw [show (103 : Nat) = 96 + 7 by omega, Nat.pow_add]
      exact nat_up_step u96 u7 (by decide : 1814795 * 6782233 < 1230837 * 10 ^ 7)
    have hlhs : 8 * 49 ^ 103 < 9846696 * 10 ^ 168 := by
      have hm := Nat.mul_lt_mul_of_pos_left u103 (by omega : 0 < 8)
      rwa [show 8 * (1230837 * 10 ^ 168) = 9846696 * 10 ^ 168 by rw [← Nat.mul_assoc]] at hm
    have l6 : 1562500 * 10 ^ 4 ≤ 50 ^ 6 := by decide
    have l7 : 7812500 * 10 ^ 5 ≤ 50 ^ 7 := by decide
    have l12 : 2441406 * 10 ^ 14 ≤ 50 ^ 12 := Nat.le_of_lt (by
      rw [show (12 : Nat) = 6 + 6 by omega, Nat.pow_add]
      exact nat_lo_step l6 l6 (by decide : 2441406 * 10 ^ 6 < 1562500 * 1562500))
    have l24 : 5960463 * 10 ^ 34 ≤ 50 ^ 24 := Nat.le_of_lt (by
      rw [show (24 : Nat) = 12 + 12 by omega, Nat.pow_add]
      exact nat_lo_step l12 l12 (by decide : 5960463 * 10 ^ 6 < 2441406 * 2441406))
    have l48 : 3552711 * 10 ^ 75 ≤ 50 ^ 48 := Nat.le_of_lt (by
      rw [show (48 : Nat) = 24 + 24 by omega, Nat.pow_add]
      exact nat_lo_step l24 l24 (by decide : 3552711 * 10 ^ 7 < 5960463 * 5960463))
    have l96 : 1262175 * 10 ^ 157 ≤ 50 ^ 96 := Nat.le_of_lt (by
      rw [show (96 : Nat) = 48 + 48 by omega, Nat.pow_add]
      exact nat_lo_step l48 l48 (by decide : 1262175 * 10 ^ 7 < 3552711 * 3552711))
    have l103 : 9860742 * 10 ^ 168 < 50 ^ 103 := by
      rw [show (103 : Nat) = 96 + 7 by omega, Nat.pow_add]
      exact nat_lo_step l96 l7 (by decide : 9860742 * 10 ^ 6 < 1262175 * 7812500)
    exact Nat.lt_trans hlhs (Nat.lt_trans (nat_mul_pow10_lt (by decide : 9846696 < 9860742)) l103)
  have hq : (8 : Q) * (49 : Q) ^ 103 < (50 : Q) ^ 103 := by
    have hn : ((8 * 49 ^ 103 : Nat) : Q) < ((50 ^ 103 : Nat) : Q) := q_natCast_lt hnat
    rwa [q_natCast_mul, q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
  have h49p : (0 : Q) < (49 : Q) ^ 103 := q_pow_pos (by qok) 103
  have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h49p)
  rw [q_mul_assoc, q_mul_inv_cancel _ (q_ne_of_gt h49p), q_mul_one,
      ← q_div_def, q_div_pow 50 49 (by qok) 103] at hd
  rwa [q_two_pow_3]

theorem lam_min_ratio_sound : (100 / 73 : Q) ^ 11 < (2 : Q) ^ 5 := by
  have hnat : 100 ^ 11 < 32 * 73 ^ 11 := by
    have v5 : 2073071 * 10 ^ 3 ≤ 73 ^ 5 := by decide
    have v6 : 1513342 * 10 ^ 5 ≤ 73 ^ 6 := by decide
    have v11 : 3137265 * 10 ^ 14 < 73 ^ 11 := by
      rw [show (11 : Nat) = 5 + 6 by omega, Nat.pow_add]
      exact nat_lo_step v5 v6 (by decide : 3137265 * 10 ^ 6 < 2073071 * 1513342)
    have hm := Nat.mul_lt_mul_of_pos_left v11 (by omega : 0 < 32)
    rw [show 32 * (3137265 * 10 ^ 14) = 100392480 * 10 ^ 14 by rw [← Nat.mul_assoc]] at hm
    have h100 : (100 : Nat) ^ 11 = 10 ^ 8 * 10 ^ 14 := by
      rw [show (100 : Nat) = 10 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    rw [h100]
    exact Nat.lt_trans (nat_mul_pow10_lt (by decide : 10 ^ 8 < 100392480)) hm
  have hq : (100 : Q) ^ 11 < (32 : Q) * (73 : Q) ^ 11 := by
    have hn : ((100 ^ 11 : Nat) : Q) < ((32 * 73 ^ 11 : Nat) : Q) := q_natCast_lt hnat
    rwa [q_natCast_mul, q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
  have h73p : (0 : Q) < (73 : Q) ^ 11 := q_pow_pos (by qok) 11
  have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h73p)
  rw [q_mul_assoc, q_mul_inv_cancel _ (q_ne_of_gt h73p), q_mul_one,
      ← q_div_def, q_div_pow 100 73 (by qok) 11] at hd
  rwa [q_two_pow_5]

theorem boundUt_poly_le (s : Nat) :
    (7 / 72 : Q) * ((s : Q) * (s : Q) + 7 * (s : Q)) ≤ ((s : Q) + 1) * ((s : Q) + 1) := by
  have h1 : (s : Q) * (s : Q) + 7 * (s : Q) ≤ 8 * (((s : Q) + 1) * ((s : Q) + 1)) := by
    have hsq : ((s : Q) + 1) * ((s : Q) + 1) = (s : Q) * (s : Q) + 2 * (s : Q) + 1 := by
      rw [q_add_mul, q_mul_add, q_mul_add, q_mul_one, q_one_mul, q_mul_one,
          show (2 : Q) = 1 + 1 by qok, q_add_mul 1 1 (s : Q), q_one_mul]
      ac_rfl
    rw [hsq, q_mul_add, q_mul_add, q_mul_one]
    have h2s : 7 * (s : Q) ≤ 8 * (2 * (s : Q)) := by
      rw [← q_mul_assoc]; exact q_mul_le_mul_of_nonneg_right (by qok : (7 : Q) ≤ 8 * 2) (q_natCast_nonneg s)
    have h1s : (s : Q) * (s : Q) ≤ 8 * ((s : Q) * (s : Q)) := by
      have := q_mul_le_mul_of_nonneg_right (by qok : (1 : Q) ≤ 8) (q_sq_nonneg (s : Q))
      rwa [q_one_mul] at this
    exact q_le_trans (q_add_le_add h1s h2s) (by
      have := q_add_le_add_left (8 * ((s : Q) * (s : Q)) + 8 * (2 * (s : Q))) (by qok : (0 : Q) ≤ 8)
      rwa [q_add_zero] at this)
  calc _ ≤ (7 / 72 : Q) * (8 * (((s : Q) + 1) * ((s : Q) + 1))) := q_mul_le_mul_of_nonneg_left h1 (by qok)
    _ = (7 / 9 : Q) * (((s : Q) + 1) * ((s : Q) + 1)) := by rw [← q_mul_assoc, show (7 / 72 : Q) * 8 = 7 / 9 by qok]
    _ ≤ 1 * (((s : Q) + 1) * ((s : Q) + 1)) := q_mul_le_mul_of_nonneg_right (by qok) (q_sq_nonneg _)
    _ = _ := q_one_mul _

/-- GENERAL `g_step` SOUNDNESS #1: `B_U2 * B_Re + s/2 <= 2^{gStep s My my}` for ALL `s, My, my`. -/
theorem gStep_bounds_tight_Ssh (s My my : Nat) :
    boundUtSq s My my * boundRe s my + (s : Q) / 2 ≤ (2 : Q) ^ gStep s My my := by
  have hbl : (s : Q) + 1 ≤ (2 : Q) ^ natBitLen s := by
    have hn : ((s + 1 : Nat) : Q) ≤ ((2 ^ natBitLen s : Nat) : Q) := q_natCast_le (nat_le_two_pow_bitLen s)
    rwa [q_natCast_add, q_ofNat_pow_eq] at hn
  have h2my_ge1 : (1 : Q) ≤ (2 : Q) ^ my := by
    rw [← q_pow_zero 2]; exact q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (Nat.zero_le my)
  have h32 : (3 / 2 : Q) ^ (2 * s) ≤ (2 : Q) ^ (2 * ((585 * s + 999) / 1000)) := by
    have h := three_halves_pow_le_two_pow_585 s
    have hsq := q_mul_le_mul h h (q_pow_nonneg (by qok) _) (q_pow_nonneg (by qok) _)
    rwa [← q_pow_add, ← q_pow_add, show s + s = 2 * s by omega,
         show (585 * s + 999) / 1000 + (585 * s + 999) / 1000 = 2 * ((585 * s + 999) / 1000) by omega] at hsq
  have hU2 : boundUtSq s My my ≤ (2 : Q) ^ (2 * natBitLen s + 2 * ((585 * s + 999) / 1000) + (My + my)) := by
    unfold boundUtSq
    have hsq_bl : ((s : Q) + 1) * ((s : Q) + 1) ≤ (2 : Q) ^ (2 * natBitLen s) := by
      have hm := q_mul_le_mul hbl hbl (q_add_nonneg (q_natCast_nonneg s) (by qok)) (q_pow_nonneg (by qok) _)
      rwa [← q_pow_add, show natBitLen s + natBitLen s = 2 * natBitLen s by omega] at hm
    calc _ ≤ (2 : Q) ^ (2 * natBitLen s) * (2 : Q) ^ (2 * ((585 * s + 999) / 1000)) * (2 : Q) ^ (My + my) :=
            q_mul_le_mul_of_nonneg_right
              (q_mul_le_mul (q_le_trans (boundUt_poly_le s) hsq_bl) h32
                (q_mul_nonneg (by qok) (q_add_nonneg (q_sq_nonneg _) (q_mul_nonneg (by qok) (q_natCast_nonneg s))))
                (q_pow_nonneg (by qok) _))
              (q_pow_nonneg (by qok) _)
      _ = _ := by rw [← q_pow_add, ← q_pow_add]
  have hRe : boundRe s my ≤ 4 * (2 : Q) ^ (natBitLen s + my) := by
    unfold boundRe
    have h1 : (((s : Q) + 3) / 8) * (2 : Q) ^ my ≤ (2 : Q) ^ (natBitLen s + my) := by
      rw [q_pow_add]; apply q_mul_le_mul_of_nonneg_right _ (q_pow_nonneg (by qok) _)
      have : ((s : Q) + 3) / 8 ≤ (s : Q) + 1 := q_div_le_of_le_mul (by qok) (by
        rw [q_add_mul, q_one_mul]
        exact q_add_le_add (by
          have := q_mul_le_mul_of_nonneg_left (by qok : (1 : Q) ≤ 8) (q_natCast_nonneg s)
          rwa [q_mul_one] at this) (by qok))
      exact q_le_trans this hbl
    have h2 : (9 / 8 : Q) * (s : Q) ≤ 2 * (2 : Q) ^ (natBitLen s + my) := by
      have hs_le : (s : Q) ≤ (2 : Q) ^ (natBitLen s + my) := by
        have h0 : (s : Q) ≤ (s : Q) + 1 := by
          have := q_add_le_add_left (s : Q) (by qok : (0 : Q) ≤ 1); rwa [q_add_zero] at this
        rw [q_pow_add]
        exact q_le_trans h0 (q_le_trans hbl (by
          have hm := q_mul_le_mul_of_nonneg_left h2my_ge1 (q_pow_nonneg (by qok : (0 : Q) ≤ 2) (natBitLen s))
          rwa [q_mul_one] at hm))
      exact q_mul_le_mul (by qok : (9 / 8 : Q) ≤ 2) hs_le (by qok : (0 : Q) ≤ 9 / 8) (q_pow_nonneg (by qok) _)
    calc _ ≤ (2 : Q) ^ (natBitLen s + my) + 2 * (2 : Q) ^ (natBitLen s + my) := q_add_le_add h1 h2
      _ = 3 * (2 : Q) ^ (natBitLen s + my) := by
          conv => lhs; arg 1; rw [← q_one_mul ((2 : Q) ^ (natBitLen s + my))]
          rw [← q_add_mul, show (1 : Q) + 2 = 3 by qok]
      _ ≤ 4 * (2 : Q) ^ (natBitLen s + my) := q_mul_le_mul_of_nonneg_right (by qok) (q_pow_nonneg (by qok) _)
  have hs_half : (s : Q) / 2 ≤ (2 : Q) ^ natBitLen s :=
    q_le_trans (q_div_le_of_le_mul (by qok) (by
      rw [q_add_mul, q_one_mul]
      exact q_le_trans (by
        have := q_mul_le_mul_of_nonneg_left (by qok : (1 : Q) ≤ 2) (q_natCast_nonneg s)
        rwa [q_mul_one] at this) (by
        have := q_add_le_add_left ((s : Q) * 2) (by qok : (0 : Q) ≤ 2); rwa [q_add_zero] at this))) hbl
  let E := 3 * natBitLen s + 2 * ((585 * s + 999) / 1000) + (My + my) + my + 3
  have hprod : boundUtSq s My my * boundRe s my ≤ (2 : Q) ^ (E - 1) := by
    have hU_nn : 0 ≤ boundUtSq s My my := q_mul_nonneg (q_mul_nonneg (q_mul_nonneg (by qok)
      (q_add_nonneg (q_sq_nonneg _) (q_mul_nonneg (by qok) (q_natCast_nonneg s))))
      (q_pow_nonneg (by qok) _)) (q_pow_nonneg (by qok) _)
    calc _ ≤ (2 : Q) ^ (2 * natBitLen s + 2 * ((585 * s + 999) / 1000) + (My + my)) *
             (4 * (2 : Q) ^ (natBitLen s + my)) :=
            q_mul_le_mul hU2 hRe hU_nn (q_mul_nonneg (by qok) (q_pow_nonneg (by qok) _))
      _ = (2 : Q) ^ (E - 1) := by
          rw [← q_two_pow_2, ← q_pow_add, ← q_pow_add]
          exact congrArg (fun n => (2 : Q) ^ n) (by omega)
  have htot : boundUtSq s My my * boundRe s my + (s : Q) / 2 ≤ (2 : Q) ^ E := by
    calc _ ≤ (2 : Q) ^ (E - 1) + (2 : Q) ^ (E - 1) :=
            q_add_le_add hprod (q_le_trans hs_half (q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega)))
      _ = (2 : Q) ^ (E - 1) * 2 := by
          rw [show (2 : Q) ^ (E - 1) * 2 = (2 : Q) ^ (E - 1) * (1 + 1) by rw [← q_two_eq],
              q_mul_add ((2 : Q) ^ (E - 1)) 1 1, q_mul_one]
      _ = (2 : Q) ^ E := by
          have hE : E = (E - 1) + 1 := by omega
          conv => rhs; rw [hE, q_pow_succ]
  exact q_le_trans htot (q_pow_mono_exp_ge_one (by qok) (by unfold gStep; omega))

/-- GENERAL `g_step` SOUNDNESS #2: absolute fixed-point error amplification per flip
    `4(s + 3) * 2^{2 my} * B_U2(s, My, my) <= 2^{gStep s My my}` for ALL `s >= 1, My, my`. -/
theorem gStep_bounds_abs_amp (s My my : Nat) (hs : 1 ≤ s) :
    4 * ((s : Q) + 3) * (2 : Q) ^ (2 * my) * boundUtSq s My my ≤ (2 : Q) ^ gStep s My my := by
  have hbl : (s : Q) + 1 ≤ (2 : Q) ^ natBitLen s := by
    have hn : ((s + 1 : Nat) : Q) ≤ ((2 ^ natBitLen s : Nat) : Q) := q_natCast_le (nat_le_two_pow_bitLen s)
    rwa [q_natCast_add, q_ofNat_pow_eq] at hn
  have h32 : (3 / 2 : Q) ^ (2 * s) ≤ (2 : Q) ^ (2 * ((585 * s + 999) / 1000)) := by
    have h := three_halves_pow_le_two_pow_585 s
    have hsq := q_mul_le_mul h h (q_pow_nonneg (by qok) _) (q_pow_nonneg (by qok) _)
    rwa [← q_pow_add, ← q_pow_add, show s + s = 2 * s by omega,
         show (585 * s + 999) / 1000 + (585 * s + 999) / 1000 = 2 * ((585 * s + 999) / 1000) by omega] at hsq
  have hs3 : (s : Q) + 3 ≤ 2 * ((s : Q) + 1) := by
    rw [show (2 : Q) = 1 + 1 by qok, q_add_mul 1 1 ((s : Q) + 1), q_one_mul]
    calc (s : Q) + 3 = (s : Q) + (1 + 1 + 1) := congrArg (fun t => (s : Q) + t) (by qok : (3 : Q) = 1 + 1 + 1)
      _ ≤ (s : Q) + ((s : Q) + 1 + 1) :=
          q_add_le_add_left _ (q_add_le_add_right 1 (q_add_le_add_right 1 (q_natCast_le hs)))
      _ = (s : Q) + 1 + ((s : Q) + 1) := by ac_rfl
  have hprod_bl : ((s : Q) + 1) * (((s : Q) + 1) * ((s : Q) + 1)) ≤ (2 : Q) ^ (3 * natBitLen s) := by
    have hsq := q_mul_le_mul hbl hbl (q_add_nonneg (q_natCast_nonneg s) (by qok)) (q_pow_nonneg (by qok) _)
    have hcb := q_mul_le_mul hbl hsq (q_add_nonneg (q_natCast_nonneg s) (by qok))
      (q_mul_nonneg (q_pow_nonneg (by qok) _) (q_pow_nonneg (by qok) _))
    rwa [← q_pow_add, ← q_pow_add, show natBitLen s + (natBitLen s + natBitLen s) = 3 * natBitLen s by omega] at hcb
  have h2 : 4 * ((s : Q) + 3) * ((7 / 72 : Q) * ((s : Q) * (s : Q) + 7 * (s : Q))) ≤
      (2 : Q) ^ (3 + 3 * natBitLen s) := by
    have hm := q_mul_le_mul (q_mul_le_mul_of_nonneg_left hs3 (by qok : (0 : Q) ≤ 4))
      (boundUt_poly_le s)
      (q_mul_nonneg (by qok) (q_add_nonneg (q_natCast_nonneg s) (by qok))) (q_sq_nonneg _)
    rw [show (4 : Q) * (2 * ((s : Q) + 1)) = 8 * ((s : Q) + 1) by
          rw [← q_mul_assoc, show (4 : Q) * 2 = 8 by qok], q_mul_assoc] at hm
    rw [← q_mul_assoc 4, q_mul_assoc 8] at hm
    rw [q_pow_add, q_two_pow_3]
    have h8 : 8 * (((s : Q) + 1) * (((s : Q) + 1) * ((s : Q) + 1))) ≤ 8 * (2 : Q) ^ (3 * natBitLen s) :=
      q_mul_le_mul_of_nonneg_left hprod_bl (by qok : (0 : Q) ≤ 8)
    exact q_le_trans hm h8
  have hstep : 4 * ((s : Q) + 3) * (2 : Q) ^ (2 * my) * boundUtSq s My my ≤
      (2 : Q) ^ (3 + 3 * natBitLen s + 2 * ((585 * s + 999) / 1000) + (My + my) + 2 * my) := by
    unfold boundUtSq
    calc _ = (4 * ((s : Q) + 3) * ((7 / 72 : Q) * ((s : Q) * (s : Q) + 7 * (s : Q)))) *
             (3 / 2 : Q) ^ (2 * s) * (2 : Q) ^ (My + my) * (2 : Q) ^ (2 * my) := by ac_rfl
      _ ≤ (2 : Q) ^ (3 + 3 * natBitLen s) * (2 : Q) ^ (2 * ((585 * s + 999) / 1000)) *
          (2 : Q) ^ (My + my) * (2 : Q) ^ (2 * my) :=
          q_mul_le_mul_of_nonneg_right
            (q_mul_le_mul_of_nonneg_right
              (q_mul_le_mul h2 h32
                (q_mul_nonneg (q_mul_nonneg (by qok) (q_add_nonneg (q_natCast_nonneg s) (by qok)))
                  (q_mul_nonneg (by qok) (q_add_nonneg (q_sq_nonneg _) (q_mul_nonneg (by qok) (q_natCast_nonneg s)))))
                (q_pow_nonneg (by qok) _))
              (q_pow_nonneg (by qok) _))
            (q_pow_nonneg (by qok) _)
      _ = _ := by rw [← q_pow_add, ← q_pow_add, ← q_pow_add]
  exact q_le_trans hstep (q_pow_mono_exp_ge_one (by qok) (by unfold gStep; omega))

/-- Cleared kernel bound `441^23 > 2^202`, proving `(21/8)^46 > 2^64` (`2*log2(1.5*1.75) > 2.7826`). -/
theorem crude_15_175_base_lower : (2 : Q) ^ 64 < (21 / 8 : Q) ^ 46 := by
  have hnat : 2 ^ 202 < 441 ^ 23 := by
    have p5 : 1667988 * 10 ^ 7 ≤ 441 ^ 5 := by decide
    have p6 : 7355827 * 10 ^ 9 ≤ 441 ^ 6 := by decide
    have p11 : 1226943 * 10 ^ 23 ≤ 441 ^ 11 := Nat.le_of_lt (by
      rw [show (11 : Nat) = 6 + 5 by omega, Nat.pow_add]
      exact nat_lo_step p6 p5 (by decide : 1226943 * 10 ^ 7 < 7355827 * 1667988))
    have p12 : 5410819 * 10 ^ 25 ≤ 441 ^ 12 := Nat.le_of_lt (by
      rw [show (12 : Nat) = 6 + 6 by omega, Nat.pow_add]
      exact nat_lo_step p6 p6 (by decide : 5410819 * 10 ^ 7 < 7355827 * 7355827))
    have p23 : 6638766 * 10 ^ 54 < 441 ^ 23 := by
      rw [show (23 : Nat) = 12 + 11 by omega, Nat.pow_add]
      exact nat_lo_step p12 p11 (by decide : 6638766 * 10 ^ 6 < 5410819 * 1226943)
    have b50 : 2 ^ 50 < 1125900 * 10 ^ 9 := by decide
    have b100 : 2 ^ 100 < 1267651 * 10 ^ 24 := by
      rw [show (100 : Nat) = 50 + 50 by omega, Nat.pow_add]
      exact nat_up_step b50 b50 (by decide : 1125900 * 1125900 < 1267651 * 10 ^ 6)
    have b200 : 2 ^ 200 < 1606940 * 10 ^ 54 := by
      rw [show (200 : Nat) = 100 + 100 by omega, Nat.pow_add]
      exact nat_up_step b100 b100 (by decide : 1267651 * 1267651 < 1606940 * 10 ^ 6)
    have b202 : 2 ^ 202 < 6638766 * 10 ^ 54 := by
      rw [show (202 : Nat) = 200 + 2 by omega, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide]
      have hm := Nat.mul_lt_mul_of_pos_right b200 (by omega : 0 < 4)
      rw [show 1606940 * 10 ^ 54 * 4 = 6427760 * 10 ^ 54 by
            rw [Nat.mul_assoc, Nat.mul_comm (10 ^ 54) 4, ← Nat.mul_assoc]] at hm
      exact Nat.lt_trans hm (nat_mul_pow10_lt (by decide : 6427760 < 6638766))
    exact Nat.lt_trans b202 p23
  have hq : (2 : Q) ^ 202 < (441 : Q) ^ 23 := by
    have hn : ((2 ^ 202 : Nat) : Q) < ((441 ^ 23 : Nat) : Q) := q_natCast_lt hnat
    rwa [q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
  have h2138p : (0 : Q) < (2 : Q) ^ 138 := q_pow_pos q_zero_lt_two 138
  have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h2138p)
  have hl : (2 : Q) ^ 202 * ((2 : Q) ^ 138)⁻¹ = (2 : Q) ^ 64 := by
    rw [show (202 : Nat) = 64 + 138 by omega, q_pow_add, q_mul_assoc,
        q_mul_inv_cancel _ (q_ne_of_gt h2138p), q_mul_one]
  have hr : (441 : Q) ^ 23 * ((2 : Q) ^ 138)⁻¹ = (21 / 8 : Q) ^ 46 := by
    have h8 : (2 : Q) ^ 138 = (8 : Q) ^ 46 := by rw [← q_two_pow_3, ← q_pow_mul]
    have h441 : (441 : Q) ^ 23 = (21 : Q) ^ 46 := by rw [← q_twenty_one_sq, ← q_pow_mul]
    rw [h8, h441, ← q_div_def, q_div_pow 21 8 (by qok) 46]
  rwa [hl, hr] at hd

private theorem two_pow_lt_crude_of_nat (k s : Nat) (hnat : 2 ^ k * 8 ^ (2 * s) < 21 ^ (2 * s)) :
    (2 : Q) ^ k < (21 / 8 : Q) ^ (2 * s) := by
  have hq : (2 : Q) ^ k * (8 : Q) ^ (2 * s) < (21 : Q) ^ (2 * s) := by
    have hn : ((2 ^ k * 8 ^ (2 * s) : Nat) : Q) < ((21 ^ (2 * s) : Nat) : Q) := q_natCast_lt hnat
    rwa [q_natCast_mul, q_ofNat_pow_eq, q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
  have h8p : (0 : Q) < (8 : Q) ^ (2 * s) := q_pow_pos (by qok) (2 * s)
  have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h8p)
  rwa [q_mul_assoc, q_mul_inv_cancel _ (q_ne_of_gt h8p), q_mul_one,
       ← q_div_def, q_div_pow 21 8 (by qok) (2 * s)] at hd

private theorem q_add_lt_add_l (c : Q) {a b : Q} (h : a < b) : c + a < c + b :=
  Quotient.inductionOn₃ c a b (fun z x y hxy => by
    change x.num * ↑y.den < y.num * ↑x.den at hxy
    change (z.num * ↑x.den + x.num * ↑z.den) * ↑(z.den * y.den) <
           (z.num * ↑y.den + y.num * ↑z.den) * ↑(z.den * x.den)
    simp only [Int.natCast_mul, Int.add_mul]
    have hl : x.num * ↑z.den * (↑z.den * ↑y.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by ac_rfl
    have hr : y.num * ↑z.den * (↑z.den * ↑x.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by ac_rfl
    have hc : z.num * ↑x.den * (↑z.den * ↑y.den) = z.num * ↑y.den * (↑z.den * ↑x.den) := by ac_rfl
    rw [hl, hr, hc]
    exact Int.add_lt_add_left (Int.mul_lt_mul_of_pos_right hxy (Int.mul_pos (qden_pos z) (qden_pos z))) _) h

/-- EXACT CROSSING THEOREM: Paper 25's stated crude `(1.5 * 1.75)^{2s}` bound strictly exceeds
    `g_step`'s `4 * ceil(0.585 * s)` term for ALL `s >= 8` (and first crosses at `s = 3`,
    while `s = 7` is the largest dimension where `4 * ceil(0.585 * s)` still dominates). -/
theorem crude_15_175_exceeds_gstep_sterm_ge8 (s : Nat) (hs : 8 ≤ s) :
    (2 : Q) ^ (4 * ((585 * s + 999) / 1000)) < (21 / 8 : Q) ^ (2 * s) := by
  have hge10 : ∀ t : Nat, 10 ≤ t → (2 : Q) ^ (4 * ((585 * t + 999) / 1000)) < (21 / 8 : Q) ^ (2 * t) := by
    intro t ht
    let k := 4 * ((585 * t + 999) / 1000)
    have hpow2_lt : ∀ a b : Nat, a < b → (2 : Q) ^ a < (2 : Q) ^ b := by
      intro a b hab
      induction hab with
      | refl =>
          rw [q_pow_succ (2 : Q) a, show (2 : Q) ^ a * 2 = (2 : Q) ^ a * (1 + 1) by rw [← q_two_eq],
              q_mul_add ((2 : Q) ^ a) 1 1, q_mul_one]
          have h := q_add_lt_add_l ((2 : Q) ^ a) (q_pow_pos q_zero_lt_two a)
          rwa [q_add_zero] at h
      | @step m _ ih =>
          rw [q_pow_succ (2 : Q) m, show (2 : Q) ^ m * 2 = (2 : Q) ^ m * (1 + 1) by rw [← q_two_eq],
              q_mul_add ((2 : Q) ^ m) 1 1, q_mul_one]
          have h := q_add_lt_add_l ((2 : Q) ^ m) (q_pow_pos q_zero_lt_two m)
          rw [q_add_zero] at h
          exact q_lt_trans ih h
    have h1 : (2 : Q) ^ (23 * k) < (2 : Q) ^ (64 * t) := hpow2_lt (23 * k) (64 * t) (by omega)
    have h2 : (2 : Q) ^ (64 * t) < (21 / 8 : Q) ^ (46 * t) := by
      have hc := q_pow_lt_pow_left (q_pow_pos q_zero_lt_two 64) crude_15_175_base_lower t (by omega)
      rwa [← q_pow_mul, ← q_pow_mul] at hc
    have htot : (2 : Q) ^ (23 * k) < (21 / 8 : Q) ^ (23 * (2 * t)) := by
      rw [show 23 * (2 * t) = 46 * t by omega]; exact q_lt_trans h1 h2
    exact match q_lt_decidable ((2 : Q) ^ k) ((21 / 8 : Q) ^ (2 * t)) with
    | isTrue hlt => hlt
    | isFalse hlt => by
        have hpm := q_pow_mono_base (q_pow_nonneg (by qok : (0 : Q) ≤ 21 / 8) (2 * t))
          (q_le_of_not_lt hlt) 23
        rw [← q_pow_mul, ← q_pow_mul, Nat.mul_comm (2 * t) 23, Nat.mul_comm k 23] at hpm
        exact absurd (q_lt_of_le_of_lt hpm htot) (q_lt_irrefl _)
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
  | 8 => exact two_pow_lt_crude_of_nat 20 8 (by decide)
  | 9 => exact two_pow_lt_crude_of_nat 24 9 (by decide)
  | t + 10 => exact hge10 (t + 10) (by omega)

/-- Exact first crossing `s = 3` and last passing `s = 7` for `4 * ceil(0.585 * s)` vs `(21/8)^{2s}`. -/
theorem crude_15_175_sterm_sharp_crossing :
    (2 : Q) ^ (4 * ((585 * 3 + 999) / 1000)) < (21 / 8 : Q) ^ (2 * 3) ∧
    (21 / 8 : Q) ^ (2 * 7) < (2 : Q) ^ (4 * ((585 * 7 + 999) / 1000)) := by
  constructor
  · exact two_pow_lt_crude_of_nat 8 3 (by decide)
  · have hq : (21 : Q) ^ 14 < (2 : Q) ^ 20 * (8 : Q) ^ 14 := by
      have hn : ((21 ^ 14 : Nat) : Q) < ((2 ^ 20 * 8 ^ 14 : Nat) : Q) :=
        q_natCast_lt (by decide : 21 ^ 14 < 2 ^ 20 * 8 ^ 14)
      rwa [q_natCast_mul, q_ofNat_pow_eq, q_ofNat_pow_eq, q_ofNat_pow_eq] at hn
    have h8p : (0 : Q) < (8 : Q) ^ 14 := q_pow_pos (by qok) 14
    have hd := q_mul_lt_mul_of_pos_right hq (q_inv_pos h8p)
    rwa [q_mul_assoc, q_mul_inv_cancel _ (q_ne_of_gt h8p), q_mul_one,
         ← q_div_def, q_div_pow 21 8 (by qok) 14] at hd

/-- Verified 2x2 core of an explicit counterexample to the earlier
    claim `log2(||S_{sh,t}||_2) <= 131.0` at NIST P-256 (`s = 16, m_y = 107, M_y = 123`):
    exact `S_1` output of `Y = diag(2^{-107}, 2^{-107})`, `X = [[2^{-107}, -2^{-106}], [-2^{-106}, 1/2]]`
    is `Y' = [[2^{106}, 1], [1, 3*2^{-107}]]`, `X' = [[-2^{106}, -1], [-1, 1/2 - 2^{-106}]]`.
    `U_t = [[0, 1], [1, -k]]` with `3*k = 2^107 + 1` gives `|mu| = 1/3 <= 1/2`,
    `y2^* >= (98/100) y_new,11`, and `2^209 + 1 < (U_t^T X' U_t)_{22} < 2^211`
    (zero giant `decide` literals; pure algebraic bounds from `3*k = 2^107 + 1`). -/
theorem p256_slice2_ssh_counterexample_gt_131 (k : Nat) (hk_eq : 3 * k = 2 ^ 107 + 1) :
    let m : Nat := 107
    let y00p : Q := (2 : Q) ^ (m - 1)
    let y01p : Q := 1
    let y11p : Q := 3 / (2 : Q) ^ m
    let x00p : Q := -((2 : Q) ^ (m - 1))
    let x01p : Q := -1
    let x11p : Q := (1 / 2 : Q) - 1 / (2 : Q) ^ (m - 1)
    let yn00 : Q := y11p
    let yn01 : Q := y01p - (k : Q) * y11p
    let mu : Q := yn01 / yn00
    let y2star : Q := (y00p * y11p - y01p * y01p) / yn00
    Q.abs mu ≤ 1 / 2 ∧
    (98 / 100 : Q) * yn00 ≤ y2star ∧
    (2 : Q) ^ 209 + 1 < x00p - 2 * (k : Q) * x01p + ((k : Q) * (k : Q)) * x11p ∧
    x00p - 2 * (k : Q) * x01p + ((k : Q) * (k : Q)) * x11p < (2 : Q) ^ 211 := by
  let m : Nat := 107
  let y00p : Q := (2 : Q) ^ (m - 1)
  let y01p : Q := 1
  let y11p : Q := 3 / (2 : Q) ^ m
  let x00p : Q := -((2 : Q) ^ (m - 1))
  let x01p : Q := -1
  let x11p : Q := (1 / 2 : Q) - 1 / (2 : Q) ^ (m - 1)
  let yn00 : Q := y11p
  let yn01 : Q := y01p - (k : Q) * y11p
  let mu : Q := yn01 / yn00
  let y2star : Q := (y00p * y11p - y01p * y01p) / yn00
  have h2m_pos : (0 : Q) < (2 : Q) ^ m := q_pow_pos q_zero_lt_two m
  have h2m1_pos : (0 : Q) < (2 : Q) ^ (m - 1) := q_pow_pos q_zero_lt_two (m - 1)
  have hyn00_pos : (0 : Q) < yn00 := q_div_pos (by qok) h2m_pos
  have h3k_q : 3 * (k : Q) = (2 : Q) ^ m + 1 := by
    have hn : ((3 * k : Nat) : Q) = ((2 ^ 107 + 1 : Nat) : Q) := congrArg (fun n : Nat => (n : Q)) hk_eq
    rwa [q_natCast_mul, q_natCast_add, q_ofNat_pow_eq] at hn
  have hyn01_eq : yn01 = -(1 / (2 : Q) ^ m) := by
    change 1 - (k : Q) * (3 / (2 : Q) ^ m) = -(1 / (2 : Q) ^ m)
    rw [q_div_def 3, q_div_def 1, q_one_mul, ← q_mul_assoc, q_mul_comm (k : Q) 3, h3k_q, q_add_mul,
        q_mul_inv_cancel _ (q_ne_of_gt h2m_pos), q_one_mul,
        q_sub_eq_add_neg, q_neg_add, ← q_add_assoc, q_add_neg_cancel, q_zero_add]
  have hmu_eq : mu = -(1 / 3 : Q) := by
    change yn01 / yn00 = -(1 / 3 : Q)
    rw [hyn01_eq, q_eq_div_eq_mul (q_ne_of_gt hyn00_pos), q_neg_mul]
    change -(1 / (2 : Q) ^ m) = -((1 / 3 : Q) * (3 / (2 : Q) ^ m))
    rw [q_div_def 1 ((2 : Q) ^ m), q_one_mul, q_div_def 3 ((2 : Q) ^ m), ← q_mul_assoc,
        show (1 / 3 : Q) * 3 = 1 by qok, q_one_mul]
  have hmu_le : Q.abs mu ≤ 1 / 2 := by
    rw [hmu_eq, q_abs_neg, q_abs_of_nonneg (by qok : (0 : Q) ≤ 1 / 3)]; qok
  have hy2_eq : y2star = (2 : Q) ^ m / 6 := by
    change ((2 : Q) ^ (m - 1) * (3 / (2 : Q) ^ m) - 1 * 1) / (3 / (2 : Q) ^ m) = (2 : Q) ^ m / 6
    rw [q_eq_div_eq_mul (q_ne_of_gt hyn00_pos), q_mul_one]
    have hnum : (2 : Q) ^ (m - 1) * (3 / (2 : Q) ^ m) = 3 / 2 := by
      have hm1 : (2 : Q) ^ m = (2 : Q) ^ (m - 1) * 2 := by
        change (2 : Q) ^ (106 + 1) = (2 : Q) ^ 106 * 2
        rw [q_pow_succ]
      have hsub_pos : (2 : Q) ^ (m - 1) ≠ 0 := q_ne_of_gt (q_pow_pos q_zero_lt_two (m - 1))
      rw [q_div_def 3, hm1, q_inv_mul_rev ((2 : Q) ^ (m - 1)) 2 hsub_pos (by qok),
          show (2 : Q) ^ (m - 1) * (3 * (((2 : Q) ^ (m - 1))⁻¹ * (2 : Q)⁻¹)) =
               ((2 : Q) ^ (m - 1) * ((2 : Q) ^ (m - 1))⁻¹) * (3 * (2 : Q)⁻¹) by ac_rfl,
          q_mul_inv_cancel _ hsub_pos, q_one_mul, ← q_div_def]
    rw [hnum, show (3 / 2 : Q) - 1 = 1 / 2 by qok, q_div_def ((2 : Q) ^ m) 6]
    change (1 / 2 : Q) = (2 : Q) ^ m * (6 : Q)⁻¹ * (3 / (2 : Q) ^ m)
    rw [q_div_def 3 ((2 : Q) ^ m),
        show (2 : Q) ^ m * (6 : Q)⁻¹ * (3 * ((2 : Q) ^ m)⁻¹) =
             ((2 : Q) ^ m * ((2 : Q) ^ m)⁻¹) * ((6 : Q)⁻¹ * 3) by ac_rfl,
        q_mul_inv_cancel _ (q_ne_of_gt h2m_pos), q_one_mul]; qok
  have hlov : (98 / 100 : Q) * yn00 ≤ y2star := by
    rw [hy2_eq]; change (98 / 100 : Q) * (3 / (2 : Q) ^ m) ≤ (2 : Q) ^ m / 6
    apply q_le_div_of_mul_le (by qok : (0 : Q) < 6)
    have h18 : (1764 / 100 : Q) ≤ (2 : Q) ^ (m + m) :=
      q_le_trans q_1764_le_two_pow_5 (q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega))
    have hmul : (98 / 100 : Q) * (3 / (2 : Q) ^ m) * 6 * (2 : Q) ^ m ≤ (2 : Q) ^ m * (2 : Q) ^ m := by
      rw [q_div_def 3,
          show (98 / 100 : Q) * (3 * ((2 : Q) ^ m)⁻¹) * 6 * (2 : Q) ^ m =
               ((98 / 100 : Q) * (3 * 6)) * (((2 : Q) ^ m)⁻¹ * (2 : Q) ^ m) by ac_rfl,
          q_inv_mul_cancel _ (q_ne_of_gt h2m_pos), q_mul_one,
          show (98 / 100 : Q) * (3 * 6) = 1764 / 100 by qok, ← q_pow_add]
      exact h18
    have hd := q_mul_le_mul_of_nonneg_right hmul (q_le_of_lt (q_inv_pos h2m_pos))
    rw [q_mul_assoc _ ((2 : Q) ^ m), q_mul_inv_cancel _ (q_ne_of_gt h2m_pos), q_mul_one,
        q_mul_assoc _ ((2 : Q) ^ m), q_mul_inv_cancel _ (q_ne_of_gt h2m_pos), q_mul_one] at hd
    exact hd
  have h3k_107 : 3 * (k : Q) = (2 : Q) ^ 107 + 1 := h3k_q
  have hk_sq_lo : (2 : Q) ^ 214 < 9 * ((k : Q) * (k : Q)) := by
    have hnat : 2 ^ 214 < (2 ^ 107 + 1) * (2 ^ 107 + 1) := by
      have hsq : (2 ^ 107 + 1) * (2 ^ 107 + 1) = 2 ^ 107 * 2 ^ 107 + (2 ^ 107 + 2 ^ 107 + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      rw [hsq, ← Nat.pow_add]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hq : (2 : Q) ^ 214 < (3 * (k : Q)) * (3 * (k : Q)) := by
      have hn : ((2 ^ 214 : Nat) : Q) < (((2 ^ 107 + 1) * (2 ^ 107 + 1) : Nat) : Q) := q_natCast_lt hnat
      rw [q_ofNat_pow_eq, q_natCast_mul, q_natCast_add, q_ofNat_pow_eq] at hn
      change (2 : Q) ^ 214 < ((2 : Q) ^ 107 + 1) * ((2 : Q) ^ 107 + 1) at hn
      rwa [← h3k_107] at hn
    rwa [show (3 * (k : Q)) * (3 * (k : Q)) = 9 * ((k : Q) * (k : Q)) by
      rw [show (9 : Q) = 3 * 3 by qok]; ac_rfl] at hq
  have hk_sq_hi : 9 * ((k : Q) * (k : Q)) ≤ (1089 / 1024 : Q) * (2 : Q) ^ 214 := by
    have h1 : 32 * (2 ^ 107 + 1) ≤ 33 * 2 ^ 107 := by
      have h32 : 32 ≤ 2 ^ 107 := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_add, Nat.mul_one, show 33 * 2 ^ 107 = 32 * 2 ^ 107 + 2 ^ 107 by
        rw [show (33 : Nat) = 32 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
      exact Nat.add_le_add_left h32 _
    have hnat : 1024 * ((2 ^ 107 + 1) * (2 ^ 107 + 1)) ≤ 1089 * 2 ^ 214 := by
      calc 1024 * ((2 ^ 107 + 1) * (2 ^ 107 + 1))
          = (32 * (2 ^ 107 + 1)) * (32 * (2 ^ 107 + 1)) := by
            rw [show (1024 : Nat) = 32 * 32 by decide]
        _ ≤ (33 * 2 ^ 107) * (33 * 2 ^ 107) := Nat.mul_le_mul h1 h1
        _ = 1089 * (2 ^ 107 * 2 ^ 107) := by
            rw [show (1089 : Nat) = 33 * 33 by decide]
        _ = 1089 * 2 ^ 214 := by rw [← Nat.pow_add]
    have hq : (1024 : Q) * ((3 * (k : Q)) * (3 * (k : Q))) ≤ (1089 : Q) * (2 : Q) ^ 214 := by
      have hn : ((1024 * ((2 ^ 107 + 1) * (2 ^ 107 + 1)) : Nat) : Q) ≤ ((1089 * 2 ^ 214 : Nat) : Q) :=
        q_natCast_le hnat
      rw [q_natCast_mul, q_natCast_mul, q_natCast_add, q_ofNat_pow_eq,
          q_natCast_mul, q_ofNat_pow_eq] at hn
      change (1024 : Q) * (((2 : Q) ^ 107 + 1) * ((2 : Q) ^ 107 + 1)) ≤ (1089 : Q) * (2 : Q) ^ 214 at hn
      rwa [← h3k_107] at hn
    have hm := q_mul_le_mul_of_nonneg_left hq (by qok : (0 : Q) ≤ (1024 : Q)⁻¹)
    rw [← q_mul_assoc, show (1024 : Q)⁻¹ * 1024 = 1 by qok, q_one_mul,
        ← q_mul_assoc (1024 : Q)⁻¹ 1089 ((2 : Q) ^ 214), q_mul_comm (1024 : Q)⁻¹ 1089, ← q_div_def,
        show (3 * (k : Q)) * (3 * (k : Q)) = 9 * ((k : Q) * (k : Q)) by
          rw [show (9 : Q) = 3 * 3 by qok]; ac_rfl] at hm
    exact hm
  have hx11_lo : (1 / 4 : Q) ≤ x11p := by
    change (1 / 4 : Q) ≤ (1 / 2 : Q) - 1 / (2 : Q) ^ (m - 1)
    have hsmall : 1 / (2 : Q) ^ (m - 1) ≤ 1 / 4 := by
      apply q_div_le_of_le_mul h2m1_pos
      have h4 : (4 : Q) ≤ (2 : Q) ^ (m - 1) := by
        rw [← q_two_pow_2]; exact q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega)
      have hm := q_mul_le_mul_of_nonneg_left h4 (by qok : (0 : Q) ≤ 1 / 4)
      rwa [show (1 / 4 : Q) * 4 = 1 by qok] at hm
    have h := q_add_le_add_left (1 / 2 : Q) (q_neg_le_neg hsmall)
    exact q_le_trans (by qok : (1 / 4 : Q) ≤ (1 / 2 : Q) + -(1 / 4 : Q)) h
  have hx11_hi : x11p ≤ 1 / 2 := by
    change (1 / 2 : Q) - 1 / (2 : Q) ^ (m - 1) ≤ 1 / 2
    rw [q_sub_eq_add_neg]
    have := q_add_le_add_left (1 / 2 : Q) (q_neg_nonpos_of_nonneg (q_div_nonneg (by qok : (0 : Q) ≤ 1) h2m1_pos))
    rwa [q_add_zero] at this
  have hmid_eq : x00p - 2 * (k : Q) * x01p + ((k : Q) * (k : Q)) * x11p =
      -((2 : Q) ^ 106) + 2 * (k : Q) + ((k : Q) * (k : Q)) * x11p := by
    change -((2 : Q) ^ 106) - 2 * (k : Q) * (-1) + ((k : Q) * (k : Q)) * x11p = _
    rw [q_sub_eq_add_neg, q_mul_neg, q_mul_one, q_neg_neg]
  have hmid_gt : (2 : Q) ^ 209 + 1 < x00p - 2 * (k : Q) * x01p + ((k : Q) * (k : Q)) * x11p := by
    rw [hmid_eq]
    have h716 : (7 / 16 : Q) ≤ x11p := by
      change (7 / 16 : Q) ≤ (1 / 2 : Q) - 1 / (2 : Q) ^ (m - 1)
      have hs : 1 / (2 : Q) ^ (m - 1) ≤ 1 / 16 := by
        apply q_div_le_of_le_mul h2m1_pos
        have h16 : (16 : Q) ≤ (2 : Q) ^ (m - 1) := by
          rw [← q_two_pow_4]; exact q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega)
        have hm := q_mul_le_mul_of_nonneg_left h16 (by qok : (0 : Q) ≤ 1 / 16)
        rwa [show (1 / 16 : Q) * 16 = 1 by qok] at hm
      exact q_le_trans (by qok : (7 / 16 : Q) ≤ (1 / 2 : Q) + -(1 / 16 : Q))
        (q_add_le_add_left (1 / 2 : Q) (q_neg_le_neg hs))
    have hprod : (7 / 144 : Q) * (2 : Q) ^ 214 < ((k : Q) * (k : Q)) * x11p := by
      have hk_lo : (1 / 9 : Q) * (2 : Q) ^ 214 < (k : Q) * (k : Q) := by
        have hm := q_mul_lt_mul_of_pos_left hk_sq_lo (by qok : (0 : Q) < 1 / 9)
        rwa [← q_mul_assoc, show (1 / 9 : Q) * 9 = 1 by qok, q_one_mul] at hm
      calc (7 / 144 : Q) * (2 : Q) ^ 214
          = ((1 / 9 : Q) * (2 : Q) ^ 214) * (7 / 16 : Q) := by
            rw [q_mul_comm ((1 / 9 : Q) * (2 : Q) ^ 214), ← q_mul_assoc,
                show (7 / 16 : Q) * (1 / 9 : Q) = 7 / 144 by qok]
        _ < ((k : Q) * (k : Q)) * (7 / 16 : Q) := q_mul_lt_mul_of_pos_right hk_lo (by qok)
        _ ≤ ((k : Q) * (k : Q)) * x11p := q_mul_le_mul_of_nonneg_left h716 (q_sq_nonneg _)
    have hbig : (2 : Q) ^ 209 + 1 + (2 : Q) ^ 106 ≤ (7 / 144 : Q) * (2 : Q) ^ 214 := by
      have he : (7 / 144 : Q) * (2 : Q) ^ 214 = (14 / 9 : Q) * (2 : Q) ^ 209 := by
        rw [show (214 : Nat) = 209 + 5 from rfl, q_pow_add, q_two_pow_5,
            show (7 / 144 : Q) * ((2 : Q) ^ 209 * 32) = ((7 / 144 : Q) * 32) * (2 : Q) ^ 209 by ac_rfl,
            show (7 / 144 : Q) * 32 = 14 / 9 by qok]
      rw [he]
      have hsmall : (1 : Q) + (2 : Q) ^ 106 ≤ (5 / 9 : Q) * (2 : Q) ^ 209 := by
        have h1_le : (1 : Q) ≤ (2 : Q) ^ 106 := by
          rw [← q_pow_zero 2]; exact q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (Nat.zero_le _)
        have h2_le : (2 : Q) * (2 : Q) ^ 106 ≤ (5 / 9 : Q) * (2 : Q) ^ 209 := by
          rw [show (209 : Nat) = 106 + 103 from rfl, q_pow_add,
              q_mul_comm ((2 : Q) ^ 106), ← q_mul_assoc]
          apply q_mul_le_mul_of_nonneg_right _ (q_pow_nonneg (by qok) _)
          exact q_le_trans (by rw [q_two_pow_2]; qok : (2 : Q) ≤ (5 / 9 : Q) * (2 : Q) ^ 2)
            (q_mul_le_mul_of_nonneg_left (q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega)) (by qok))
        exact q_le_trans (by
          rw [show (2 : Q) * (2 : Q) ^ 106 = (1 + 1) * (2 : Q) ^ 106 by rw [← q_two_eq],
              q_add_mul 1 1 ((2 : Q) ^ 106), q_one_mul]
          exact q_add_le_add_right ((2 : Q) ^ 106) h1_le) h2_le
      have hsplit : (14 / 9 : Q) * (2 : Q) ^ 209 = (2 : Q) ^ 209 + (5 / 9 : Q) * (2 : Q) ^ 209 := by
        conv => rhs; arg 1; rw [← q_one_mul ((2 : Q) ^ 209)]
        rw [← q_add_mul, show (1 : Q) + 5 / 9 = 14 / 9 by qok]
      rw [hsplit, q_add_assoc]; exact q_add_le_add_left _ hsmall
    have hlt1 := q_lt_of_le_of_lt hbig hprod
    have hlt2 := q_add_lt_add_l (-((2 : Q) ^ 106)) hlt1
    rw [show -((2 : Q) ^ 106) + ((2 : Q) ^ 209 + 1 + (2 : Q) ^ 106) = (2 : Q) ^ 209 + 1 by
          rw [q_add_comm ((2 : Q) ^ 209 + 1), ← q_add_assoc, q_neg_add_cancel, q_zero_add]] at hlt2
    exact q_lt_of_lt_of_le hlt2 (by
      have hk_nn : (0 : Q) ≤ 2 * (k : Q) := q_mul_nonneg (by qok) (q_natCast_nonneg k)
      have := q_add_le_add_right (((k : Q) * (k : Q)) * x11p) (q_add_le_add_left (-((2 : Q) ^ 106)) hk_nn)
      rwa [q_add_zero] at this)
  have hmid_lt : x00p - 2 * (k : Q) * x01p + ((k : Q) * (k : Q)) * x11p < (2 : Q) ^ 211 := by
    rw [hmid_eq]
    have h2k_hi : -((2 : Q) ^ 106) + 2 * (k : Q) < (2 : Q) ^ 106 := by
      have hk_lt : 2 * (k : Q) < (2 : Q) ^ 107 := by
        have hnat : 3 * (2 * k) < 3 * 2 ^ 107 := by
          rw [show 3 * (2 * k) = 2 * (3 * k) by ac_rfl, hk_eq,
              Nat.mul_add, Nat.mul_one,
              show 3 * 2 ^ 107 = 2 * 2 ^ 107 + 2 ^ 107 by
                rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
          have h2lt : 2 < 2 ^ 107 := Nat.lt_of_lt_of_le (by decide : 2 < 4)
            (Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
          exact Nat.add_lt_add_left h2lt _
        have hq : (3 : Q) * (2 * (k : Q)) < (3 : Q) * (2 : Q) ^ 107 := by
          have hn : ((3 * (2 * k) : Nat) : Q) < ((3 * 2 ^ 107 : Nat) : Q) := q_natCast_lt hnat
          rwa [q_natCast_mul, q_natCast_mul, q_natCast_mul, q_ofNat_pow_eq] at hn
        have hm := q_mul_lt_mul_of_pos_left hq (by qok : (0 : Q) < 1 / 3)
        rw [← q_mul_assoc (1 / 3 : Q) 3, ← q_mul_assoc (1 / 3 : Q) 3,
            show (1 / 3 : Q) * 3 = 1 by qok, q_one_mul, q_one_mul] at hm
        exact hm
      have h107 : (2 : Q) ^ 107 = (2 : Q) ^ 106 + (2 : Q) ^ 106 := by
        rw [show (107 : Nat) = 106 + 1 from rfl, q_pow_succ, show (2 : Q) = 1 + 1 by qok, q_mul_add, q_mul_one]
      have hs := q_add_lt_add_l (-((2 : Q) ^ 106)) hk_lt
      rwa [h107, ← q_add_assoc, q_neg_add_cancel, q_zero_add] at hs
    have hmul_hi : ((k : Q) * (k : Q)) * x11p ≤ (2 : Q) ^ 210 := by
      have hk_le : (k : Q) * (k : Q) ≤ (121 / 1024 : Q) * (2 : Q) ^ 214 := by
        have hm := q_mul_le_mul_of_nonneg_left hk_sq_hi (by qok : (0 : Q) ≤ 1 / 9)
        rw [← q_mul_assoc (1 / 9 : Q) 9, ← q_mul_assoc (1 / 9 : Q) (1089 / 1024 : Q),
            show (1 / 9 : Q) * 9 = 1 by qok, q_one_mul,
            show (1 / 9 : Q) * (1089 / 1024 : Q) = 121 / 1024 by qok] at hm
        exact hm
      calc ((k : Q) * (k : Q)) * x11p
          ≤ ((121 / 1024 : Q) * (2 : Q) ^ 214) * (1 / 2 : Q) := q_mul_le_mul hk_le hx11_hi (q_sq_nonneg _) (by qok)
        _ = (121 / 128 : Q) * (2 : Q) ^ 210 := by
            rw [show (214 : Nat) = 210 + 4 from rfl, q_pow_add, q_two_pow_4,
                show ((121 / 1024 : Q) * ((2 : Q) ^ 210 * 16)) * (1 / 2 : Q) =
                     ((121 / 1024 : Q) * 16 * (1 / 2 : Q)) * (2 : Q) ^ 210 by ac_rfl,
                show (121 / 1024 : Q) * 16 * (1 / 2 : Q) = 121 / 128 by qok]
        _ ≤ 1 * (2 : Q) ^ 210 := q_mul_le_mul_of_nonneg_right (by qok) (q_pow_nonneg (by qok) _)
        _ = (2 : Q) ^ 210 := q_one_mul _
    calc -((2 : Q) ^ 106) + 2 * (k : Q) + ((k : Q) * (k : Q)) * x11p
        = ((k : Q) * (k : Q)) * x11p + (-((2 : Q) ^ 106) + 2 * (k : Q)) := by ac_rfl
      _ < ((k : Q) * (k : Q)) * x11p + (2 : Q) ^ 106 :=
          q_add_lt_add_l (((k : Q) * (k : Q)) * x11p) h2k_hi
      _ ≤ (2 : Q) ^ 210 + (2 : Q) ^ 106 := q_add_le_add_right ((2 : Q) ^ 106) hmul_hi
      _ ≤ (2 : Q) ^ 210 + (2 : Q) ^ 210 :=
          q_add_le_add_left ((2 : Q) ^ 210) (q_pow_mono_exp_ge_one (a := (2 : Q)) q_one_le_two (by omega : 106 ≤ 210))
      _ = (2 : Q) ^ 211 := by
          rw [show (211 : Nat) = 210 + 1 from rfl, q_pow_succ (2 : Q) 210,
              show (2 : Q) ^ 210 * 2 = (2 : Q) ^ 210 * (1 + 1) by rw [← q_two_eq],
              q_mul_add ((2 : Q) ^ 210) 1 1, q_mul_one]
  exact ⟨hmu_le, hlov, hmid_gt, hmid_lt⟩

/-- Witness that `k_red = (2^107 + 1)/3` is an exact positive integer (`2^107 ≡ 2 (mod 3)`). -/
theorem p256_slice2_k_exists : ∃ k : Nat, 3 * k = 2 ^ 107 + 1 := by
  have hmod : ∀ n : Nat, 2 ^ (2 * n + 1) % 3 = 2 := by
    intro n
    induction n with
    | zero => decide
    | succ r ih =>
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from rfl, Nat.pow_add, Nat.mul_mod, ih]
  have h107 : 2 ^ 107 % 3 = 2 := hmod 53
  refine ⟨(2 ^ 107 + 1) / 3, ?_⟩
  have hdiv := Nat.div_add_mod (2 ^ 107 + 1) 3
  have hrem : (2 ^ 107 + 1) % 3 = 0 := by rw [Nat.add_mod, h107]
  rw [hrem, Nat.add_zero] at hdiv

#print axioms qden_pos
#print axioms qden_nonneg
#print axioms qden_ne_zero
#print axioms int_pos_of_mul_pos_r
#print axioms q_zero_le_one
#print axioms q_zero_lt_two
#print axioms q_one_ne_zero
#print axioms q_two_eq
#print axioms q_one_le_two
#print axioms q_zero_le_two
#print axioms q_pow_one
#print axioms q_two_pow_2
#print axioms q_two_pow_3
#print axioms q_two_pow_4
#print axioms q_two_pow_5
#print axioms q_twenty_one_sq
#print axioms q_three_halves_pow1_ge
#print axioms q_1764_le_two_pow_5
#print axioms q_ofNat_pow_eq
#print axioms q_le_of_not_lt
#print axioms q_zero_lt_nat_succ
#print axioms q_nat_succ_ne_zero
#print axioms q_pow_lt_pow_left
#print axioms geom_rev_sum
#print axioms nat_up_step
#print axioms nat_lo_step
#print axioms nat_mul_pow10_lt
#print axioms nat_pow_eq_mul_add
#print axioms nat_four_pow
#print axioms two_pow_lt_crude_of_nat
#print axioms q_add_lt_add_l

end DirectBoxSp2sPrecision

#print axioms DirectBoxSp2sPrecision.qrawEquiv_refl
#print axioms DirectBoxSp2sPrecision.qrawEquiv_symm
#print axioms DirectBoxSp2sPrecision.qrawEquiv_trans
#print axioms DirectBoxSp2sPrecision.Q.mk_eq_iff
#print axioms DirectBoxSp2sPrecision.qrawAdd_resp
#print axioms DirectBoxSp2sPrecision.qrawNeg_resp
#print axioms DirectBoxSp2sPrecision.qrawMul_resp
#print axioms DirectBoxSp2sPrecision.qrawInv_resp
#print axioms DirectBoxSp2sPrecision.qrawAbs_resp
#print axioms DirectBoxSp2sPrecision.qrawLe_resp
#print axioms DirectBoxSp2sPrecision.qrawLt_resp
#print axioms DirectBoxSp2sPrecision.q_le_decidable
#print axioms DirectBoxSp2sPrecision.q_lt_decidable
#print axioms DirectBoxSp2sPrecision.q_eq_decidable
#print axioms DirectBoxSp2sPrecision.q_add_comm
#print axioms DirectBoxSp2sPrecision.q_add_assoc
#print axioms DirectBoxSp2sPrecision.q_zero_add
#print axioms DirectBoxSp2sPrecision.q_add_zero
#print axioms DirectBoxSp2sPrecision.q_add_neg_cancel
#print axioms DirectBoxSp2sPrecision.q_neg_add_cancel
#print axioms DirectBoxSp2sPrecision.q_neg_neg
#print axioms DirectBoxSp2sPrecision.q_neg_add
#print axioms DirectBoxSp2sPrecision.q_sub_eq_add_neg
#print axioms DirectBoxSp2sPrecision.q_add_sub_cancel
#print axioms DirectBoxSp2sPrecision.q_sub_self
#print axioms DirectBoxSp2sPrecision.q_add_left_cancel
#print axioms DirectBoxSp2sPrecision.q_mul_comm
#print axioms DirectBoxSp2sPrecision.q_mul_assoc
#print axioms DirectBoxSp2sPrecision.q_one_mul
#print axioms DirectBoxSp2sPrecision.q_mul_one
#print axioms DirectBoxSp2sPrecision.q_zero_mul
#print axioms DirectBoxSp2sPrecision.q_mul_zero
#print axioms DirectBoxSp2sPrecision.q_mul_add
#print axioms DirectBoxSp2sPrecision.q_add_mul
#print axioms DirectBoxSp2sPrecision.q_neg_mul
#print axioms DirectBoxSp2sPrecision.q_mul_neg
#print axioms DirectBoxSp2sPrecision.q_mul_sub
#print axioms DirectBoxSp2sPrecision.q_sub_mul
#print axioms DirectBoxSp2sPrecision.q_div_def
#print axioms DirectBoxSp2sPrecision.q_mul_inv_cancel
#print axioms DirectBoxSp2sPrecision.q_inv_mul_cancel
#print axioms DirectBoxSp2sPrecision.q_eq_of_mul_eq_mul_left
#print axioms DirectBoxSp2sPrecision.q_eq_of_mul_eq_mul_right
#print axioms DirectBoxSp2sPrecision.q_inv_pos
#print axioms DirectBoxSp2sPrecision.q_inv_mul_rev
#print axioms DirectBoxSp2sPrecision.q_le_refl
#print axioms DirectBoxSp2sPrecision.q_le_trans
#print axioms DirectBoxSp2sPrecision.q_le_antisymm
#print axioms DirectBoxSp2sPrecision.q_le_of_lt
#print axioms DirectBoxSp2sPrecision.q_lt_irrefl
#print axioms DirectBoxSp2sPrecision.q_lt_of_not_le
#print axioms DirectBoxSp2sPrecision.q_le_of_not_le
#print axioms DirectBoxSp2sPrecision.q_lt_trans
#print axioms DirectBoxSp2sPrecision.q_lt_of_le_of_lt
#print axioms DirectBoxSp2sPrecision.q_lt_of_lt_of_le
#print axioms DirectBoxSp2sPrecision.q_ne_of_gt
#print axioms DirectBoxSp2sPrecision.q_add_le_add_right
#print axioms DirectBoxSp2sPrecision.q_add_le_add_left
#print axioms DirectBoxSp2sPrecision.q_add_le_add
#print axioms DirectBoxSp2sPrecision.q_add_nonneg
#print axioms DirectBoxSp2sPrecision.q_neg_le_neg
#print axioms DirectBoxSp2sPrecision.q_neg_nonneg_of_nonpos
#print axioms DirectBoxSp2sPrecision.q_neg_nonpos_of_nonneg
#print axioms DirectBoxSp2sPrecision.q_sub_nonneg_of_le
#print axioms DirectBoxSp2sPrecision.q_le_of_sub_nonneg
#print axioms DirectBoxSp2sPrecision.q_mul_le_mul_of_nonneg_left
#print axioms DirectBoxSp2sPrecision.q_mul_le_mul_of_nonneg_right
#print axioms DirectBoxSp2sPrecision.q_mul_nonneg
#print axioms DirectBoxSp2sPrecision.q_mul_pos
#print axioms DirectBoxSp2sPrecision.q_mul_lt_mul_of_pos_left
#print axioms DirectBoxSp2sPrecision.q_mul_lt_mul_of_pos_right
#print axioms DirectBoxSp2sPrecision.q_mul_le_mul
#print axioms DirectBoxSp2sPrecision.q_div_pos
#print axioms DirectBoxSp2sPrecision.q_div_nonneg
#print axioms DirectBoxSp2sPrecision.q_div_le_of_le_mul
#print axioms DirectBoxSp2sPrecision.q_le_div_of_mul_le
#print axioms DirectBoxSp2sPrecision.q_lt_div_of_mul_lt
#print axioms DirectBoxSp2sPrecision.q_eq_div_eq_mul
#print axioms DirectBoxSp2sPrecision.q_abs_nonneg
#print axioms DirectBoxSp2sPrecision.q_abs_of_nonneg
#print axioms DirectBoxSp2sPrecision.q_abs_of_nonpos
#print axioms DirectBoxSp2sPrecision.q_le_abs_self
#print axioms DirectBoxSp2sPrecision.q_neg_le_abs_self
#print axioms DirectBoxSp2sPrecision.q_abs_le_iff
#print axioms DirectBoxSp2sPrecision.q_abs_neg
#print axioms DirectBoxSp2sPrecision.q_abs_mul
#print axioms DirectBoxSp2sPrecision.q_abs_add_le
#print axioms DirectBoxSp2sPrecision.q_abs_sub_le
#print axioms DirectBoxSp2sPrecision.q_abs_sq
#print axioms DirectBoxSp2sPrecision.q_sq_nonneg
#print axioms DirectBoxSp2sPrecision.q_abs_div
#print axioms DirectBoxSp2sPrecision.q_natCast_add
#print axioms DirectBoxSp2sPrecision.q_natCast_mul
#print axioms DirectBoxSp2sPrecision.q_natCast_nonneg
#print axioms DirectBoxSp2sPrecision.q_natCast_le
#print axioms DirectBoxSp2sPrecision.q_natCast_lt
#print axioms DirectBoxSp2sPrecision.q_pow_zero
#print axioms DirectBoxSp2sPrecision.q_pow_succ
#print axioms DirectBoxSp2sPrecision.q_pow_add
#print axioms DirectBoxSp2sPrecision.q_pow_mul
#print axioms DirectBoxSp2sPrecision.q_pow_natCast
#print axioms DirectBoxSp2sPrecision.q_pow_nonneg
#print axioms DirectBoxSp2sPrecision.q_pow_pos
#print axioms DirectBoxSp2sPrecision.q_pow_mono_base
#print axioms DirectBoxSp2sPrecision.q_pow_mono_exp_ge_one
#print axioms DirectBoxSp2sPrecision.q_div_pow
#print axioms DirectBoxSp2sPrecision.q_inv_two_pow_mul
#print axioms DirectBoxSp2sPrecision.q_amgm2
#print axioms DirectBoxSp2sPrecision.q_add_sq_le_two
#print axioms DirectBoxSp2sPrecision.qSum_zero
#print axioms DirectBoxSp2sPrecision.qSum_succ
#print axioms DirectBoxSp2sPrecision.qSum_congr
#print axioms DirectBoxSp2sPrecision.qSum_add
#print axioms DirectBoxSp2sPrecision.qSum_neg
#print axioms DirectBoxSp2sPrecision.qSum_sub
#print axioms DirectBoxSp2sPrecision.qSum_const_zero
#print axioms DirectBoxSp2sPrecision.qSum_mul_left
#print axioms DirectBoxSp2sPrecision.qSum_mul_right
#print axioms DirectBoxSp2sPrecision.qSum_nonneg
#print axioms DirectBoxSp2sPrecision.qSum_le_qSum
#print axioms DirectBoxSp2sPrecision.q_abs_qSum_le
#print axioms DirectBoxSp2sPrecision.qSum_swap
#print axioms DirectBoxSp2sPrecision.qSum_split_head
#print axioms DirectBoxSp2sPrecision.qSum_eq_single
#print axioms DirectBoxSp2sPrecision.qSum_const
#print axioms DirectBoxSp2sPrecision.geom_sum_three_halves
#print axioms DirectBoxSp2sPrecision.cauchy_schwarz_q
#print axioms DirectBoxSp2sPrecision.weighted_cs_q
#print axioms DirectBoxSp2sPrecision.schur_test_sq
#print axioms DirectBoxSp2sPrecision.frob_bound_sq
#print axioms DirectBoxSp2sPrecision.quad_form_abs_le_row_sum
#print axioms DirectBoxSp2sPrecision.s1_y1_star_bounds
#print axioms DirectBoxSp2sPrecision.s1_y1_pre_lt_one
#print axioms DirectBoxSp2sPrecision.s1_mu_j1_eq
#print axioms DirectBoxSp2sPrecision.s1_mu_j1_abs_le
#print axioms DirectBoxSp2sPrecision.s1_schur_complement_preserved
#print axioms DirectBoxSp2sPrecision.ldlt_unique
#print axioms DirectBoxSp2sPrecision.termination_y_star_sq_lb
#print axioms DirectBoxSp2sPrecision.lll_swap_preserves_range
#print axioms DirectBoxSp2sPrecision.geom_row_sum_eq
#print axioms DirectBoxSp2sPrecision.ut_inv_entry_bound_half
#print axioms DirectBoxSp2sPrecision.ut_inv_entry_bound_post_s1
#print axioms DirectBoxSp2sPrecision.ut_inv_spectral_sq_half
#print axioms DirectBoxSp2sPrecision.ut_inv_spectral_sq_post_s1
#print axioms DirectBoxSp2sPrecision.two_mul_tri_pred
#print axioms DirectBoxSp2sPrecision.ut_frob_sq_half
#print axioms DirectBoxSp2sPrecision.ut_frob_sq_post_s1
#print axioms DirectBoxSp2sPrecision.quad_form_utdu
#print axioms DirectBoxSp2sPrecision.quad_form_congruence
#print axioms DirectBoxSp2sPrecision.matVec_assoc
#print axioms DirectBoxSp2sPrecision.matVec_eye
#print axioms DirectBoxSp2sPrecision.ut_sq_bound_all_flips
#print axioms DirectBoxSp2sPrecision.ut_inv_sq_bound_all_flips
#print axioms DirectBoxSp2sPrecision.boundUtSq_le_paper_crude
#print axioms DirectBoxSp2sPrecision.s1_re_rank1_bound
#print axioms DirectBoxSp2sPrecision.s1_re_quad_form_bound
#print axioms DirectBoxSp2sPrecision.ssh_quad_form_bound
#print axioms DirectBoxSp2sPrecision.s1_lipschitz_factor_bound
#print axioms DirectBoxSp2sPrecision.symplectic_energy_psd_diag
#print axioms DirectBoxSp2sPrecision.c_d_bounds_from_symplectic_energy
#print axioms DirectBoxSp2sPrecision.lambda_max_and_min_inv_Y
#print axioms DirectBoxSp2sPrecision.j_omega_norm_and_cond_sq
#print axioms DirectBoxSp2sPrecision.nat_le_two_pow_bitLen
#print axioms DirectBoxSp2sPrecision.three_pow_200_lt_two_pow_317
#print axioms DirectBoxSp2sPrecision.t_max_ratio_sound
#print axioms DirectBoxSp2sPrecision.three_halves_pow_le_two_pow_585
#print axioms DirectBoxSp2sPrecision.swap_potential_ratio_sound
#print axioms DirectBoxSp2sPrecision.lam_min_ratio_sound
#print axioms DirectBoxSp2sPrecision.boundUt_poly_le
#print axioms DirectBoxSp2sPrecision.gStep_bounds_tight_Ssh
#print axioms DirectBoxSp2sPrecision.gStep_bounds_abs_amp
#print axioms DirectBoxSp2sPrecision.crude_15_175_base_lower
#print axioms DirectBoxSp2sPrecision.crude_15_175_exceeds_gstep_sterm_ge8
#print axioms DirectBoxSp2sPrecision.crude_15_175_sterm_sharp_crossing
#print axioms DirectBoxSp2sPrecision.p256_slice2_ssh_counterexample_gt_131
#print axioms DirectBoxSp2sPrecision.p256_slice2_k_exists
