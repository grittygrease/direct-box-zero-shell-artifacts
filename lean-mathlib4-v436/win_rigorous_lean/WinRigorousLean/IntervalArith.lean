import Mathlib
import WinRigorousLean.Piece1And3Schedule

/-!
# Kernel-Verified Fixed-Point Interval Arithmetic (`Int` Scaled by `S : Nat`)

Provides sound, pure-kernel (`decide` / `norm_num`, zero `native_decide`) fixed-point
interval arithmetic for real enclosures of `π`, `exp`, `sin`, `cos`, and finite
weighted sums (used to certify `CertifiedLamWeightsExact` unconditionally).
-/

namespace WinRigorousLean.IntervalArith

open Real Set
open WinRigorousLean.Piece1And3Schedule

/-- Closed fixed-point interval `[lo / S, hi / S]`. -/
structure Ivl where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Membership predicate `x ∈ [I.lo / S, I.hi / S]`. -/
def Ivl.Mem (S : Nat) (I : Ivl) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

/-- Rounded-down division `⌊a / d⌋` (for `d > 0`). -/
def fdivDown (a : Int) (d : Nat) : Int := a.ediv d

/-- Rounded-up division `⌈a / d⌉` (for `d > 0`). -/
def fdivUp (a : Int) (d : Nat) : Int := -((-a).ediv d)

lemma fdivDown_le {a : Int} {d : Nat} (hd : 0 < d) :
    (fdivDown a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h : a.ediv (d : Int) * (d : Int) ≤ a := Int.ediv_mul_le a (by exact_mod_cast hd.ne')
  dsimp [fdivDown]; exact_mod_cast h

lemma le_fdivUp {a : Int} {d : Nat} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (fdivUp a d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h := fdivDown_le (a := -a) hd
  dsimp [fdivUp, fdivDown] at h ⊢
  push_cast at h ⊢; rw [neg_div] at h; linarith

lemma fdivDown_scale_le {a : Int} {S d : Nat} (hS : 0 < S) (hd : 0 < d) :
    (fdivDown a d : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) / (d : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [div_div, mul_comm (S : ℝ) (d : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (fdivDown_le hd) hSR.le

lemma le_fdivUp_scale {a : Int} {S d : Nat} (hS : 0 < S) (hd : 0 < d) :
    ((a : ℝ) / (S : ℝ)) / (d : ℝ) ≤ (fdivUp a d : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [div_div, mul_comm (S : ℝ) (d : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (le_fdivUp hd) hSR.le

def Ivl.point (n : Int) (S : Nat) : Ivl := ⟨n * S, n * S⟩

def Ivl.ofRat (S : Nat) (p : Int) (q : Nat) : Ivl :=
  ⟨fdivDown (p * S) q, fdivUp (p * S) q⟩

def Ivl.add (a b : Ivl) : Ivl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ivl.sub (a b : Ivl) : Ivl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Ivl.neg (a : Ivl) : Ivl := ⟨-a.hi, -a.lo⟩

def Ivl.abs (a : Ivl) : Ivl :=
  if 0 ≤ a.lo then a
  else if a.hi ≤ 0 then ⟨-a.hi, -a.lo⟩
  else ⟨0, max (-a.lo) a.hi⟩

def Ivl.mul (S : Nat) (a b : Ivl) : Ivl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  ⟨fdivDown lo S, fdivUp hi S⟩

def Ivl.divNat (a : Ivl) (d : Nat) : Ivl :=
  ⟨fdivDown a.lo d, fdivUp a.hi d⟩

def Ivl.mulInt (a : Ivl) (k : Int) : Ivl :=
  if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

def Ivl.sq (S : Nat) (a : Ivl) : Ivl :=
  if 0 ≤ a.lo then ⟨fdivDown (a.lo * a.lo) S, fdivUp (a.hi * a.hi) S⟩
  else if a.hi ≤ 0 then ⟨fdivDown (a.hi * a.hi) S, fdivUp (a.lo * a.lo) S⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, fdivUp (m * m) S⟩

def Ivl.hull (a b : Ivl) : Ivl := ⟨min a.lo b.lo, max a.hi b.hi⟩

def Ivl.widen (a : Ivl) (e : Int) : Ivl := ⟨a.lo - e, a.hi + e⟩

def Ivl.pow (S : Nat) (a : Ivl) : Nat → Ivl
  | 0 => ⟨S, S⟩
  | n + 1 => Ivl.mul S a (Ivl.pow S a n)

def Ivl.sqIter (S : Nat) : Nat → Ivl → Ivl
  | 0, a => a
  | m + 1, a => Ivl.sqIter S m (Ivl.sq S a)

/-! ### Soundness Lemmas -/

lemma Ivl.mem_point {S : Nat} (hS : 0 < S) (n : Int) : (Ivl.point n S).Mem S (n : ℝ) := by
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp [Ivl.Mem, Ivl.point, mul_div_cancel_right₀ _ hSR]

lemma Ivl.mem_ofRat {S q : Nat} (hS : 0 < S) (hq : 0 < q) (p : Int) :
    (Ivl.ofRat S p q).Mem S ((p : ℝ) / (q : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heq : (((p * (S : Int) : Int) : ℝ) / (S : ℝ)) / (q : ℝ) = (p : ℝ) / (q : ℝ) := by
    push_cast; field_simp [ne_of_gt hSR, ne_of_gt hqR]
  exact ⟨(fdivDown_scale_le hS hq).trans_eq heq, heq ▸ le_fdivUp_scale hS hq⟩

lemma Ivl.mem_add {S : Nat} {a b : Ivl} {x y : ℝ}
    (ha : a.Mem S x) (hb : b.Mem S y) : (a.add b).Mem S (x + y) := by
  unfold Ivl.Mem Ivl.add at *; push_cast; rw [add_div, add_div]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma Ivl.mem_sub {S : Nat} {a b : Ivl} {x y : ℝ}
    (ha : a.Mem S x) (hb : b.Mem S y) : (a.sub b).Mem S (x - y) := by
  unfold Ivl.Mem Ivl.sub at *; push_cast; rw [sub_div, sub_div]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

lemma Ivl.mem_neg {S : Nat} {a : Ivl} {x : ℝ} (ha : a.Mem S x) : a.neg.Mem S (-x) := by
  unfold Ivl.Mem Ivl.neg at *; push_cast; rw [neg_div, neg_div]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

lemma Ivl.mem_abs {S : Nat} (hS : 0 < S) {a : Ivl} {x : ℝ} (ha : a.Mem S x) :
    a.abs.Mem S |x| := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold Ivl.abs
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hSR.le) ha.1
    simpa [abs_of_nonneg hx0] using ha
  · have hx0 : x ≤ 0 := le_trans ha.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hSR.le)
    rw [abs_of_nonpos hx0]; exact Ivl.mem_neg ha
  · refine ⟨by simp, ?_⟩
    rw [abs_le]
    have hl : -(max (-a.lo) a.hi : Int) ≤ a.lo := by omega
    have hr : a.hi ≤ max (-a.lo) a.hi := le_max_right _ _
    constructor
    · change -(((max (-a.lo) a.hi : Int) : ℝ) / (S : ℝ)) ≤ x
      calc -(((max (-a.lo) a.hi : Int) : ℝ) / (S : ℝ)) = ((-(max (-a.lo) a.hi) : Int) : ℝ) / (S : ℝ) := by push_cast; ring
        _ ≤ (a.lo : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hl) hSR.le
        _ ≤ x := ha.1
    · exact ha.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hr) hSR.le)

lemma Ivl.mem_mul {S : Nat} (hS : 0 < S) {a b : Ivl} {x y : ℝ}
    (ha : a.Mem S x) (hb : b.Mem S y) : (Ivl.mul S a b).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos hSR hSR
  have hprod : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤
      (x * (S : ℝ)) * (y * (S : ℝ)) ∧
      (x * (S : ℝ)) * (y * (S : ℝ)) ≤
      ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
    have hxa : (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) :=
      ⟨(div_le_iff₀ hSR).mp ha.1, (le_div_iff₀ hSR).mp ha.2⟩
    have hyb : (b.lo : ℝ) ≤ y * S ∧ y * S ≤ (b.hi : ℝ) :=
      ⟨(div_le_iff₀ hSR).mp hb.1, (le_div_iff₀ hSR).mp hb.2⟩
    push_cast
    set u := x * S; set v := y * S
    have hlo_u : ∀ w : ℝ, (b.lo : ℝ) ≤ w → w ≤ (b.hi : ℝ) →
        min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)) ≤ (a.lo : ℝ) * w ∧
        min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)) ≤ (a.hi : ℝ) * w := by
      intro w hw1 hw2
      constructor
      · rcases le_or_gt (0 : ℝ) a.lo with h | h
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hw1 h)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hw2 h.le)
      · rcases le_or_gt (0 : ℝ) a.hi with h | h
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hw1 h)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hw2 h.le)
    have hhi_u : ∀ w : ℝ, (b.lo : ℝ) ≤ w → w ≤ (b.hi : ℝ) →
        (a.lo : ℝ) * w ≤ max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)) ∧
        (a.hi : ℝ) * w ≤ max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)) := by
      intro w hw1 hw2
      constructor
      · rcases le_or_gt (0 : ℝ) a.lo with h | h
        · exact (mul_le_mul_of_nonneg_left hw2 h).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hw1 h.le).trans (le_max_left _ _)
      · rcases le_or_gt (0 : ℝ) a.hi with h | h
        · exact (mul_le_mul_of_nonneg_left hw2 h).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hw1 h.le).trans (le_max_left _ _)
    constructor
    · rcases le_or_gt (0 : ℝ) v with hv | hv
      · exact (min_le_left _ _).trans ((hlo_u v hyb.1 hyb.2).1.trans (mul_le_mul_of_nonneg_right hxa.1 hv))
      · exact (min_le_right _ _).trans ((hlo_u v hyb.1 hyb.2).2.trans (mul_le_mul_of_nonpos_right hxa.2 hv.le))
    · rcases le_or_gt (0 : ℝ) v with hv | hv
      · exact (mul_le_mul_of_nonneg_right hxa.2 hv).trans ((hhi_u v hyb.1 hyb.2).2.trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_right hxa.1 hv.le).trans ((hhi_u v hyb.1 hyb.2).1.trans (le_max_left _ _))
  unfold Ivl.Mem Ivl.mul
  have heq : (x * (S : ℝ)) * (y * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) = x * y := by
    field_simp [ne_of_gt hSR]
  constructor
  · exact (fdivDown_scale_le hS hS).trans (by
      rw [div_div, ← heq]; exact div_le_div_of_nonneg_right hprod.1 hS2.le)
  · have hup : (x * (S : ℝ)) * (y * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) ≤
        ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) :=
      div_le_div_of_nonneg_right hprod.2 hS2.le
    rw [heq] at hup
    exact hup.trans (by rw [← div_div]; exact le_fdivUp_scale hS hS)

lemma Ivl.mem_divNat {S d : Nat} (hS : 0 < S) (hd : 0 < d) {a : Ivl} {x : ℝ}
    (ha : a.Mem S x) : (a.divNat d).Mem S (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact ⟨(fdivDown_scale_le hS hd).trans (div_le_div_of_nonneg_right ha.1 hdR.le),
    (div_le_div_of_nonneg_right ha.2 hdR.le).trans (le_fdivUp_scale hS hd)⟩

lemma Ivl.mem_mulInt {S : Nat} {a : Ivl} {x : ℝ} (ha : a.Mem S x) (k : Int) :
    (a.mulInt k).Mem S ((k : ℝ) * x) := by
  unfold Ivl.mulInt Ivl.Mem
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    exact ⟨by rw [mul_comm (k : ℝ) x, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right ha.1 hkR,
      by rw [mul_comm (k : ℝ) x, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right ha.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    push_cast
    exact ⟨by rw [mul_comm (k : ℝ) x, mul_div_right_comm]; exact mul_le_mul_of_nonpos_right ha.2 hkR,
      by rw [mul_comm (k : ℝ) x, mul_div_right_comm]; exact mul_le_mul_of_nonpos_right ha.1 hkR⟩

lemma Ivl.mem_sq {S : Nat} (hS : 0 < S) {a : Ivl} {x : ℝ} (ha : a.Mem S x) :
    (Ivl.sq S a).Mem S (x ^ 2) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos hSR hSR
  have hxa : (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp ha.1, (le_div_iff₀ hSR).mp ha.2⟩
  have heq : (x * (S : ℝ)) * (x * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) = x ^ 2 := by
    field_simp [ne_of_gt hSR]
  unfold Ivl.sq Ivl.Mem
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ a.lo := by exact_mod_cast h1
    constructor
    · exact (fdivDown_scale_le hS hS).trans (by
        rw [div_div, ← heq]; refine div_le_div_of_nonneg_right ?_ hS2.le
        push_cast; nlinarith)
    · rw [← heq]
      exact (div_le_div_of_nonneg_right (by push_cast; nlinarith : (x * S) * (x * S) ≤ ((a.hi * a.hi : Int) : ℝ)) hS2.le).trans
        (by rw [← div_div]; exact le_fdivUp_scale hS hS)
  · have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · exact (fdivDown_scale_le hS hS).trans (by
        rw [div_div, ← heq]; refine div_le_div_of_nonneg_right ?_ hS2.le
        push_cast; nlinarith)
    · rw [← heq]
      exact (div_le_div_of_nonneg_right (by push_cast; nlinarith : (x * S) * (x * S) ≤ ((a.lo * a.lo : Int) : ℝ)) hS2.le).trans
        (by rw [← div_div]; exact le_fdivUp_scale hS hS)
  · constructor
    · simp; positivity
    · rw [← heq]
      have hm : |x * (S : ℝ)| ≤ ((max (-a.lo) a.hi : Int) : ℝ) := by
        rw [abs_le]; push_cast
        exact ⟨by linarith [le_max_left (-a.lo : ℝ) (a.hi : ℝ)], hxa.2.trans (le_max_right _ _)⟩
      have hsq_le : (x * (S : ℝ)) * (x * (S : ℝ)) ≤ ((max (-a.lo) a.hi * max (-a.lo) a.hi : Int) : ℝ) := by
        push_cast
        have hm' : -(max (-↑a.lo) ↑a.hi : ℝ) ≤ x * ↑S ∧ x * ↑S ≤ max (-↑a.lo) ↑a.hi := by
          simpa using abs_le.mp hm
        have h1' : 0 ≤ max (-↑a.lo) ↑a.hi - x * ↑S := sub_nonneg.mpr hm'.2
        have h2' : 0 ≤ max (-↑a.lo) ↑a.hi + x * ↑S := by linarith [hm'.1]
        nlinarith [mul_nonneg h1' h2']
      exact (div_le_div_of_nonneg_right hsq_le hS2.le).trans
        (by rw [← div_div]; exact le_fdivUp_scale hS hS)

lemma Ivl.mem_hull_left {S : Nat} {a b : Ivl} {x : ℝ} (ha : a.Mem S x) : (a.hull b).Mem S x := by
  have hSR : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.lo b.lo) hSR).trans ha.1,
    ha.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.hi b.hi) hSR)⟩

lemma Ivl.mem_hull_right {S : Nat} {a b : Ivl} {x : ℝ} (hb : b.Mem S x) : (a.hull b).Mem S x := by
  have hSR : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_right a.lo b.lo) hSR).trans hb.1,
    hb.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a.hi b.hi) hSR)⟩

lemma Ivl.mem_widen {S : Nat} {a : Ivl} {x e : ℝ} {E : Int}
    (ha : a.Mem S x) (he : |e| ≤ (E : ℝ) / (S : ℝ)) : (a.widen E).Mem S (x + e) := by
  unfold Ivl.Mem Ivl.widen; push_cast
  have hb := abs_le.mp he
  rw [sub_div, add_div]
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

lemma Ivl.mem_widen_zero {S : Nat} {a : Ivl} {x : ℝ} {E : Int}
    (ha : a.Mem S x) (hE : 0 ≤ E) : (a.widen E).Mem S x := by
  simpa using Ivl.mem_widen ha (e := 0) (by simp; exact div_nonneg (by exact_mod_cast hE) (Nat.cast_nonneg S))

lemma Ivl.mem_pow {S : Nat} (hS : 0 < S) {a : Ivl} {x : ℝ} (ha : a.Mem S x) :
    ∀ n : Nat, (Ivl.pow S a n).Mem S (x ^ n)
  | 0 => by
    have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    simp [Ivl.pow, Ivl.Mem, div_self hSR]
  | n + 1 => by
    rw [pow_succ']
    exact Ivl.mem_mul hS ha (Ivl.mem_pow hS ha n)

lemma Ivl.mem_sqIter {S : Nat} (hS : 0 < S) :
    ∀ m : Nat, ∀ {a : Ivl} {x : ℝ}, a.Mem S x → (Ivl.sqIter S m a).Mem S (x ^ (2 ^ m))
  | 0, _, _, ha => by simpa [Ivl.sqIter] using ha
  | m + 1, a, x, ha => by
    simp only [Ivl.sqIter]
    have h := Ivl.mem_sqIter hS m (Ivl.mem_sq hS ha)
    rwa [← pow_mul, ← pow_succ'] at h

/-! ### Verified `exp`, `sin`, `cos` Interval Evaluators -/

/-- Taylor partial sum `∑_{k=0}^{n-1} x^k / k!` evaluated in interval arithmetic via Horner/step. -/
def expTaylorAux (S : Nat) (x : Ivl) : Nat → Ivl → Ivl → Ivl
  | 0, _, acc => acc
  | k + 1, term, acc =>
    let nextTerm := (Ivl.mul S term x).divNat (k + 1)
    expTaylorAux S x k nextTerm (acc.add nextTerm)

/-- Forward-loop Taylor sum `∑_{k=0}^n x^k / k!` (using ascending divisor `1, 2, ..., n`). -/
def expTaylorLoop (S : Nat) (x : Ivl) (n : Nat) : Nat → Ivl → Ivl → Ivl
  | 0, _, acc => acc
  | rem + 1, term, acc =>
    let j := n - rem
    let nextTerm := (Ivl.mul S term x).divNat j
    expTaylorLoop S x n rem nextTerm (acc.add nextTerm)

lemma expTaylorLoop_sound {S : Nat} (hS : 0 < S) {xI : Ivl} {x : ℝ} (hx : xI.Mem S x) (n : Nat) :
    ∀ rem : Nat, rem ≤ n → ∀ {termI accI : Ivl},
      termI.Mem S (x ^ (n - rem) / ((n - rem).factorial : ℝ)) →
      accI.Mem S (∑ k ∈ Finset.range (n - rem + 1), x ^ k / (k.factorial : ℝ)) →
      (expTaylorLoop S xI n rem termI accI).Mem S (∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hacc; simpa [expTaylorLoop] using hacc
  | succ rem ih =>
    intro hle termI accI ht ha
    simp only [expTaylorLoop]
    set j := n - (rem + 1)
    have hj_succ : n - rem = j + 1 := by omega
    have hdiv_pos : 0 < n - rem := by omega
    have hnext_t : ((Ivl.mul S termI xI).divNat (n - rem)).Mem S
        (x ^ (n - rem) / ((n - rem).factorial : ℝ)) := by
      have hm := Ivl.mem_divNat hS hdiv_pos (Ivl.mem_mul hS ht hx)
      convert hm using 1
      rw [hj_succ, pow_succ, Nat.factorial_succ]; push_cast; field_simp
    have hnext_a : (accI.add ((Ivl.mul S termI xI).divNat (n - rem))).Mem S
        (∑ k ∈ Finset.range (n - rem + 1), x ^ k / (k.factorial : ℝ)) := by
      have h1 := Ivl.mem_add ha hnext_t
      have hsum : ∑ k ∈ Finset.range (n - rem + 1), x ^ k / (k.factorial : ℝ) =
          ∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) + x ^ (n - rem) / ((n - rem).factorial : ℝ) := by
        rw [hj_succ, Finset.sum_range_succ]
      rw [hsum]
      exact h1
    exact ih (Nat.le_of_succ_le hle) hnext_t hnext_a

/-- Evaluate `exp(x)` for `x ∈ [0, 2^m]` by halving `m` times and applying degree-`n` Taylor
(requires `2 * x / 2^m ≤ n + 1`, so `x / 2^m ≤ 1` and `n = 18` always works!). -/
def ivlExpPos (S : Nat) (m n : Nat) (x : Ivl) : Ivl :=
  let u := x.divNat (2 ^ m)
  let tsum := expTaylorLoop S u n n ⟨S, S⟩ ⟨S, S⟩
  -- Remainder pad for |u| ≤ 1: 2 * u^{n+1} / (n+1)!
  let pad := (Ivl.divNat (Ivl.pow S u (n + 1)) ((n + 1).factorial)).mulInt 2
  let base : Ivl := ⟨tsum.lo, tsum.hi + max 0 pad.hi⟩
  Ivl.sqIter S m base

/-- Soundness of `ivlExpPos`: valid whenever `0 ≤ x` and `2 * (x / 2^m) ≤ n + 1`. -/
lemma ivlExpPos_sound {S : Nat} (hS : 0 < S) {m n : Nat} {xI : Ivl} {x : ℝ}
    (hx : xI.Mem S x) (hx0 : 0 ≤ x) (hsmall : 2 * (x / (2 ^ m : ℝ)) ≤ (n + 1 : ℝ)) :
    (ivlExpPos S m n xI).Mem S (Real.exp x) := by
  have h2m_pos : 0 < 2 ^ m := by positivity
  set u := x / (2 ^ m : ℝ)
  have hu0 : 0 ≤ u := div_nonneg hx0 (by positivity)
  have huI : (xI.divNat (2 ^ m)).Mem S u := by
    simpa [Nat.cast_pow] using Ivl.mem_divNat hS h2m_pos hx
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by
    simp [Ivl.Mem, div_self hSR.ne']
  have hts : (expTaylorLoop S (xI.divNat (2 ^ m)) n n ⟨S, S⟩ ⟨S, S⟩).Mem S
      (∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)) :=
    expTaylorLoop_sound hS huI n n le_rfl (by simpa using h1) (by simpa using h1)
  have hlo : (∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)) ≤ Real.exp u :=
    taylor_sum_le_exp hu0 (n + 1)
  have hhi : Real.exp u ≤ (∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)) +
      2 * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    have := exp_le_taylor_pad hu0 (n + 1) (by push_cast; linarith)
    linarith
  have hpadI : ((Ivl.divNat (Ivl.pow S (xI.divNat (2 ^ m)) (n + 1)) ((n + 1).factorial)).mulInt 2).Mem S
      (2 * (u ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    Ivl.mem_mulInt (Ivl.mem_divNat hS (Nat.factorial_pos _) (Ivl.mem_pow hS huI (n + 1))) 2
  have hbase : (⟨(expTaylorLoop S (xI.divNat (2 ^ m)) n n ⟨S, S⟩ ⟨S, S⟩).lo,
      (expTaylorLoop S (xI.divNat (2 ^ m)) n n ⟨S, S⟩ ⟨S, S⟩).hi +
        max 0 ((Ivl.divNat (Ivl.pow S (xI.divNat (2 ^ m)) (n + 1)) ((n + 1).factorial)).mulInt 2).hi⟩ : Ivl).Mem S
      (Real.exp u) := by
    refine ⟨hts.1.trans hlo, hhi.trans ?_⟩
    push_cast; rw [add_div]
    refine add_le_add hts.2 (hpadI.2.trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) hSR.le
  have hsq := Ivl.mem_sqIter hS m hbase
  have hexp_pow : (Real.exp u) ^ (2 ^ m) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; push_cast
    field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  rwa [hexp_pow] at hsq

/-- Evaluate `exp(-x)` for `x ≥ 0` via alternating Taylor on `u = x / 2^m` (`2n + 1` odd LB, `2n` even UB),
then square `2^m` times! -/
def ivlExpNeg (S : Nat) (m n : Nat) (x : Ivl) : Ivl :=
  let u := x.divNat (2 ^ m)
  let sLo := (expTaylorLoop S u.neg (2 * n + 1) (2 * n + 1) ⟨S, S⟩ ⟨S, S⟩).lo
  let sHi := (expTaylorLoop S u.neg (2 * n) (2 * n) ⟨S, S⟩ ⟨S, S⟩).hi
  let base : Ivl := ⟨max 0 sLo, sHi⟩
  Ivl.sqIter S m base

lemma ivlExpNeg_sound {S : Nat} (hS : 0 < S) {m n : Nat} {xI : Ivl} {x : ℝ}
    (hx : xI.Mem S x) (hx0 : 0 ≤ x) :
    (ivlExpNeg S m n xI).Mem S (Real.exp (-x)) := by
  have h2m_pos : 0 < 2 ^ m := by positivity
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set u := x / (2 ^ m : ℝ)
  have hu0 : 0 ≤ u := div_nonneg hx0 (by positivity)
  have huI : (xI.divNat (2 ^ m)).Mem S u := by
    simpa [Nat.cast_pow] using Ivl.mem_divNat hS h2m_pos hx
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have hLo := expTaylorLoop_sound hS (Ivl.mem_neg huI) (2 * n + 1) (2 * n + 1) le_rfl
    (by simpa using h1) (by simpa using h1)
  have hHi := expTaylorLoop_sound hS (Ivl.mem_neg huI) (2 * n) (2 * n) le_rfl
    (by simpa using h1) (by simpa using h1)
  have hodd : ∑ k ∈ Finset.range (2 * n + 1 + 1), (-u) ^ k / (k.factorial : ℝ) ≤ Real.exp (-u) :=
    exp_neg_ge_odd_taylor hu0 (n + 1)
  have heven : Real.exp (-u) ≤ ∑ k ∈ Finset.range (2 * n + 1), (-u) ^ k / (k.factorial : ℝ) :=
    exp_neg_le_even_taylor hu0 n
  have hbase : (⟨max 0 (expTaylorLoop S (xI.divNat (2 ^ m)).neg (2 * n + 1) (2 * n + 1) ⟨S, S⟩ ⟨S, S⟩).lo,
      (expTaylorLoop S (xI.divNat (2 ^ m)).neg (2 * n) (2 * n) ⟨S, S⟩ ⟨S, S⟩).hi⟩ : Ivl).Mem S
      (Real.exp (-u)) := by
    refine ⟨?_, heven.trans hHi.2⟩
    simp only [Int.cast_max, Int.cast_zero]
    rw [div_le_iff₀ hSR]
    exact max_le (by positivity) ((div_le_iff₀ hSR).mp (hLo.1.trans hodd))
  have hsq := Ivl.mem_sqIter hS m hbase
  have hexp_pow : (Real.exp (-u)) ^ (2 ^ m) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; push_cast
    field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  rwa [hexp_pow] at hsq

/-- General Taylor remainder bounds for `sin` and `cos` by induction on `n` via FTC. -/
lemma abs_sin_sub_taylor_le (u : ℝ) :
    ∀ n : ℕ, |Real.sin u - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      |u| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ∧
    |Real.cos u - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      |u| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have hint_pow_pos : ∀ (m : ℕ) {t : ℝ}, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, |s| ^ m / (m.factorial : ℝ) = |t| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro m t ht
    have hcongr : ∫ s in (0 : ℝ)..t, |s| ^ m / (m.factorial : ℝ) =
        ∫ s in (0 : ℝ)..t, s ^ m / (m.factorial : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1]
    rw [hcongr, intervalIntegral.integral_div, integral_pow, abs_of_nonneg ht, zero_pow (Nat.succ_ne_zero m),
      sub_zero, Nat.factorial_succ]; push_cast; field_simp
  have hint_pow_neg : ∀ (m : ℕ) {t : ℝ}, t < 0 →
      ∫ s in t..(0 : ℝ), |s| ^ m / (m.factorial : ℝ) = |t| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro m t ht
    have hcongr : ∫ s in t..(0 : ℝ), |s| ^ m / (m.factorial : ℝ) =
        ∫ s in t..(0 : ℝ), (-s) ^ m / (m.factorial : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.le] at hs; rw [abs_of_nonpos hs.2]
    rw [hcongr, intervalIntegral.integral_div]
    have hd : ∀ s ∈ uIcc t (0 : ℝ),
        HasDerivAt (fun v : ℝ => -((-v) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) ((-s) ^ m) s := fun s _ => by
      have h1 := ((hasDerivAt_neg s).pow (m + 1)).neg.div_const ((m + 1 : ℕ) : ℝ)
      refine h1.congr_deriv ?_; simp only [Nat.add_sub_cancel]; push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _),
      abs_of_neg ht, neg_zero, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_div, zero_sub,
      Nat.factorial_succ]; push_cast; field_simp
  have hcos_from_sin : ∀ (n : ℕ),
      (∀ s : ℝ, |Real.sin s - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
        |s| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) →
      ∀ v : ℝ, |Real.cos v - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * v ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        |v| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
    intro n hsin v
    have hftc : Real.cos v - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * v ^ (2 * k) / ((2 * k).factorial : ℝ) =
        -∫ s in (0 : ℝ)..v, (Real.sin s - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      have hd : ∀ s ∈ uIcc (0 : ℝ) v,
          HasDerivAt (fun w : ℝ => -(Real.cos w) -
            ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * w ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
            (Real.sin s - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) s := by
        intro s _
        have h1 : HasDerivAt (fun w : ℝ => -Real.cos w) (Real.sin s) s :=
          (Real.hasDerivAt_cos s).neg.congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ => ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k * w ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
            (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) s := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hp := ((hasDerivAt_pow (2 * k + 2) s).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 2).factorial : ℝ)
          refine hp.congr_deriv ?_
          rw [Nat.factorial_succ (2 * k + 1)]; push_cast; field_simp; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Real.cos_zero, zero_pow (by omega : 2 * _ + 2 ≠ 0), mul_zero, zero_div,
        Finset.sum_const_zero, sub_zero]
      have hsum_eq : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * v ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) =
          -∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * v ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]; ring
      rw [hsum_eq]; ring
    rw [hftc, abs_neg]
    rcases le_or_gt 0 v with hv | hv
    · calc |∫ s in (0 : ℝ)..v, _|
          ≤ ∫ s in (0 : ℝ)..v, |Real.sin s - ∑ k ∈ Finset.range n, _| :=
            intervalIntegral.abs_integral_le_integral_abs hv
        _ ≤ ∫ s in (0 : ℝ)..v, |s| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
            intervalIntegral.integral_mono_on hv
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => hsin s
        _ = |v| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
            rw [hint_pow_pos (2 * n + 1) hv, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ s in v..(0 : ℝ), _|
          ≤ ∫ s in v..(0 : ℝ), |Real.sin s - ∑ k ∈ Finset.range n, _| :=
            intervalIntegral.abs_integral_le_integral_abs hv.le
        _ ≤ ∫ s in v..(0 : ℝ), |s| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
            intervalIntegral.integral_mono_on hv.le
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => hsin s
        _ = |v| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
            rw [hint_pow_neg (2 * n + 1) hv, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  have hall : ∀ n : ℕ, ∀ v : ℝ,
      |Real.sin v - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * v ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
        |v| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ∧
      |Real.cos v - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * v ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        |v| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro v
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add, pow_one,
        Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero]
      exact ⟨Real.abs_sin_le_abs, Real.abs_cos_le_one v⟩
    | succ n ih =>
      have hcos_all := hcos_from_sin n (fun s => (ih s).1)
      intro v
      refine ⟨?_, hcos_all v⟩
      have hftc : Real.sin v - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * v ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
          ∫ s in (0 : ℝ)..v, (Real.cos s - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) v,
            HasDerivAt (fun w : ℝ => Real.sin w -
              ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
              (Real.cos s - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ)) s := by
          intro s _
          refine (Real.hasDerivAt_sin s).sub (HasDerivAt.fun_sum fun k _ => ?_)
          have hp := ((hasDerivAt_pow (2 * k + 1) s).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)
          refine hp.congr_deriv ?_
          rw [Nat.factorial_succ (2 * k)]; push_cast; field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [Real.sin_zero, zero_pow (by omega : 2 * _ + 1 ≠ 0), mul_zero, zero_div,
          Finset.sum_const_zero, sub_zero]
      rw [hftc]
      rcases le_or_gt 0 v with hv | hv
      · calc |∫ s in (0 : ℝ)..v, _|
            ≤ ∫ s in (0 : ℝ)..v, |Real.cos s - ∑ k ∈ Finset.range (n + 1), _| :=
              intervalIntegral.abs_integral_le_integral_abs hv
          _ ≤ ∫ s in (0 : ℝ)..v, |s| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) :=
              intervalIntegral.integral_mono_on hv
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => hcos_all s
          _ = |v| ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := hint_pow_pos (2 * (n + 1)) hv
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ s in v..(0 : ℝ), _|
            ≤ ∫ s in v..(0 : ℝ), |Real.cos s - ∑ k ∈ Finset.range (n + 1), _| :=
              intervalIntegral.abs_integral_le_integral_abs hv.le
          _ ≤ ∫ s in v..(0 : ℝ), |s| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) :=
              intervalIntegral.integral_mono_on hv.le
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => hcos_all s
          _ = |v| ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := hint_pow_neg (2 * (n + 1)) hv
  exact fun n => hall n u

/-- Ascending loop for `(sin u, cos u)` Taylor sums of order `n` (degree `2n-1` / `2n-2`). -/
def sinTaylorLoop (S : Nat) (u u2 : Ivl) (n : Nat) : Nat → Ivl → Ivl → Ivl
  | 0, _, acc => acc
  | rem + 1, term, acc =>
    let k := n - rem
    let nextTerm := ((Ivl.mul S term u2).neg).divNat ((2 * k) * (2 * k + 1))
    sinTaylorLoop S u u2 n rem nextTerm (acc.add nextTerm)

def cosTaylorLoop (S : Nat) (u2 : Ivl) (n : Nat) : Nat → Ivl → Ivl → Ivl
  | 0, _, acc => acc
  | rem + 1, term, acc =>
    let k := n - rem
    let nextTerm := ((Ivl.mul S term u2).neg).divNat ((2 * k - 1) * (2 * k))
    cosTaylorLoop S u2 n rem nextTerm (acc.add nextTerm)

lemma sinTaylorLoop_sound {S : Nat} (hS : 0 < S) {uI u2I : Ivl} {u : ℝ}
    (_hu : uI.Mem S u) (hu2 : u2I.Mem S (u ^ 2)) (n : Nat) :
    ∀ rem : Nat, rem ≤ n → ∀ {termI accI : Ivl},
      termI.Mem S ((-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem) + 1) / ((2 * (n - rem) + 1).factorial : ℝ)) →
      accI.Mem S (∑ k ∈ Finset.range (n - rem + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) →
      (sinTaylorLoop S uI u2I n rem termI accI).Mem S
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ ha; simpa [sinTaylorLoop] using ha
  | succ rem ih =>
    intro hle termI accI ht ha
    simp only [sinTaylorLoop]
    set j := n - (rem + 1)
    have hjs : n - rem = j + 1 := by omega
    have hdiv_pos : 0 < (2 * (n - rem)) * (2 * (n - rem) + 1) := by
      have : 1 ≤ n - rem := by omega
      positivity
    have hnt : (((Ivl.mul S termI u2I).neg).divNat ((2 * (n - rem)) * (2 * (n - rem) + 1))).Mem S
        ((-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem) + 1) / ((2 * (n - rem) + 1).factorial : ℝ)) := by
      have hm := Ivl.mem_divNat hS hdiv_pos (Ivl.mem_neg (Ivl.mem_mul hS ht hu2))
      convert hm using 1
      rw [hjs, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
        Nat.factorial_succ (2 * j + 2), Nat.factorial_succ (2 * j + 1),
        pow_succ (-1 : ℝ) j, pow_add u (2 * j + 1) 2]
      push_cast; field_simp; ring
    have hna := Ivl.mem_add ha hnt
    have hsum : ∑ k ∈ Finset.range (n - rem + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
        ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
          (-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem) + 1) / ((2 * (n - rem) + 1).factorial : ℝ) := by
      rw [hjs, Finset.sum_range_succ]
    rw [← hsum] at hna
    exact ih (Nat.le_of_succ_le hle) hnt hna

lemma cosTaylorLoop_sound {S : Nat} (hS : 0 < S) {u2I : Ivl} {u : ℝ}
    (hu2 : u2I.Mem S (u ^ 2)) (n : Nat) :
    ∀ rem : Nat, rem ≤ n → ∀ {termI accI : Ivl},
      termI.Mem S ((-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem)) / ((2 * (n - rem)).factorial : ℝ)) →
      accI.Mem S (∑ k ∈ Finset.range (n - rem + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) →
      (cosTaylorLoop S u2I n rem termI accI).Mem S
        (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ ha; simpa [cosTaylorLoop] using ha
  | succ rem ih =>
    intro hle termI accI ht ha
    simp only [cosTaylorLoop]
    set j := n - (rem + 1)
    have hjs : n - rem = j + 1 := by omega
    have hdiv_pos : 0 < (2 * (n - rem) - 1) * (2 * (n - rem)) := by
      have : 1 ≤ n - rem := by omega
      exact Nat.mul_pos (by omega) (by omega)
    have hnt : (((Ivl.mul S termI u2I).neg).divNat ((2 * (n - rem) - 1) * (2 * (n - rem)))).Mem S
        ((-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem)) / ((2 * (n - rem)).factorial : ℝ)) := by
      have hm := Ivl.mem_divNat hS hdiv_pos (Ivl.mem_neg (Ivl.mem_mul hS ht hu2))
      convert hm using 1
      rw [hjs, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
        pow_succ (-1 : ℝ) j, pow_add u (2 * j) 2]
      push_cast; field_simp
    have hna := Ivl.mem_add ha hnt
    have hsum : ∑ k ∈ Finset.range (n - rem + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ) =
        ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ) +
          (-1 : ℝ) ^ (n - rem) * u ^ (2 * (n - rem)) / ((2 * (n - rem)).factorial : ℝ) := by
      rw [hjs, Finset.sum_range_succ]
    rw [← hsum] at hna
    exact ih (Nat.le_of_succ_le hle) hnt hna

/-- `m` double-angle iterations `(s, c) ↦ (2 s c, c² - s²)`. -/
def doubleAngleIter (S : Nat) : Nat → Ivl × Ivl → Ivl × Ivl
  | 0, p => p
  | m + 1, (s, c) => doubleAngleIter S m ((Ivl.mul S s c).mulInt 2, (Ivl.sq S c).sub (Ivl.sq S s))

lemma doubleAngleIter_sound {S : Nat} (hS : 0 < S) :
    ∀ m : Nat, ∀ {sI cI : Ivl} {u : ℝ},
      sI.Mem S (Real.sin u) → cI.Mem S (Real.cos u) →
      (doubleAngleIter S m (sI, cI)).1.Mem S (Real.sin ((2 ^ m : ℝ) * u)) ∧
      (doubleAngleIter S m (sI, cI)).2.Mem S (Real.cos ((2 ^ m : ℝ) * u))
  | 0, _, _, _, hs, hc => by simpa [doubleAngleIter] using ⟨hs, hc⟩
  | m + 1, sI, cI, u, hs, hc => by
    simp only [doubleAngleIter]
    have hs2 : ((Ivl.mul S sI cI).mulInt 2).Mem S (Real.sin (2 * u)) := by
      rw [Real.sin_two_mul]
      simpa [mul_assoc] using Ivl.mem_mulInt (Ivl.mem_mul hS hs hc) 2
    have hc2 : ((Ivl.sq S cI).sub (Ivl.sq S sI)).Mem S (Real.cos (2 * u)) := by
      rw [Real.cos_two_mul']
      exact Ivl.mem_sub (Ivl.mem_sq hS hc) (Ivl.mem_sq hS hs)
    have h := doubleAngleIter_sound hS m hs2 hc2
    simpa [pow_succ, mul_assoc] using h

/-- Evaluate `(sin x, cos x)` with `m` halvings and degree-`2n+1`/`2n` Taylor expansion. -/
def ivlSinCos (S : Nat) (m n : Nat) (x : Ivl) : Ivl × Ivl :=
  let u := x.divNat (2 ^ m)
  let u2 := Ivl.sq S u
  let uabs := u.abs
  let sRaw := sinTaylorLoop S u u2 n n u u
  let cRaw := cosTaylorLoop S u2 n n ⟨S, S⟩ ⟨S, S⟩
  let sErr := (Ivl.divNat (Ivl.pow S uabs (2 * (n + 1) + 1)) ((2 * (n + 1) + 1).factorial)).hi
  let cErr := (Ivl.divNat (Ivl.pow S uabs (2 * (n + 1))) ((2 * (n + 1)).factorial)).hi
  let s0 := sRaw.widen (max 0 sErr)
  let c0 := cRaw.widen (max 0 cErr)
  doubleAngleIter S m (s0, c0)

lemma ivlSinCos_sound {S : Nat} (hS : 0 < S) (m n : Nat) {xI : Ivl} {x : ℝ} (hx : xI.Mem S x) :
    (ivlSinCos S m n xI).1.Mem S (Real.sin x) ∧ (ivlSinCos S m n xI).2.Mem S (Real.cos x) := by
  have h2m_pos : 0 < 2 ^ m := by positivity
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set u := x / (2 ^ m : ℝ)
  have huI : (xI.divNat (2 ^ m)).Mem S u := by
    simpa [Nat.cast_pow] using Ivl.mem_divNat hS h2m_pos hx
  have hu2I : (Ivl.sq S (xI.divNat (2 ^ m))).Mem S (u ^ 2) := Ivl.mem_sq hS huI
  have h1 : (⟨S, S⟩ : Ivl).Mem S (1 : ℝ) := by simp [Ivl.Mem, div_self hSR.ne']
  have hsRaw := sinTaylorLoop_sound hS huI hu2I n n le_rfl (by simpa using huI) (by simpa using huI)
  have hcRaw := cosTaylorLoop_sound hS hu2I n n le_rfl (by simpa using h1) (by simpa using h1)
  have hs_rem := (abs_sin_sub_taylor_le u (n + 1)).1
  have hc_rem := (abs_sin_sub_taylor_le u (n + 1)).2
  have hsErrI := Ivl.mem_divNat (d := (2 * (n + 1) + 1).factorial) hS (Nat.factorial_pos _) (Ivl.mem_pow hS (Ivl.mem_abs hS huI) (2 * (n + 1) + 1))
  have hcErrI := Ivl.mem_divNat (d := (2 * (n + 1)).factorial) hS (Nat.factorial_pos _) (Ivl.mem_pow hS (Ivl.mem_abs hS huI) (2 * (n + 1)))
  have hs0 : ((sinTaylorLoop S (xI.divNat (2 ^ m)) (Ivl.sq S (xI.divNat (2 ^ m))) n n
      (xI.divNat (2 ^ m)) (xI.divNat (2 ^ m))).widen
      (max 0 (Ivl.divNat (Ivl.pow S (xI.divNat (2 ^ m)).abs (2 * (n + 1) + 1))
        ((2 * (n + 1) + 1).factorial)).hi)).Mem S (Real.sin u) := by
    have heq : Real.sin u = (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) +
        (Real.sin u - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by ring
    rw [heq]
    exact Ivl.mem_widen hsRaw (hs_rem.trans (hsErrI.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) hSR.le)))
  have hc0 : ((cosTaylorLoop S (Ivl.sq S (xI.divNat (2 ^ m))) n n ⟨S, S⟩ ⟨S, S⟩).widen
      (max 0 (Ivl.divNat (Ivl.pow S (xI.divNat (2 ^ m)).abs (2 * (n + 1)))
        ((2 * (n + 1)).factorial)).hi)).Mem S (Real.cos u) := by
    have heq : Real.cos u = (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) +
        (Real.cos u - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by ring
    rw [heq]
    exact Ivl.mem_widen hcRaw (hc_rem.trans (hcErrI.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) hSR.le)))
  have h := doubleAngleIter_sound hS m hs0 hc0
  have hux : (2 ^ m : ℝ) * u = x := by
    dsimp [u]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  rwa [hux] at h

/-- Certified enclosure for `Real.pi` at any scale `S`. -/
def ivlPi (S : Nat) : Ivl :=
  ⟨fdivDown (314159265358979323846 * S) (10 ^ 20),
   fdivUp   (314159265358979323847 * S) (10 ^ 20)⟩

lemma ivlPi_sound {S : Nat} (hS : 0 < S) : (ivlPi S).Mem S Real.pi := by
  have h10 : ((10 ^ 20 : Nat) : ℝ) = (10 : ℝ) ^ 20 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlo : (314159265358979323846 : ℝ) / ((10 ^ 20 : Nat) : ℝ) ≤ Real.pi := by
    rw [h10, show (314159265358979323846 : ℝ) / (10 : ℝ) ^ 20 = 3.14159265358979323846 by norm_num]
    exact Real.pi_gt_d20.le
  have hhi : Real.pi ≤ (314159265358979323847 : ℝ) / ((10 ^ 20 : Nat) : ℝ) := by
    rw [h10, show (314159265358979323847 : ℝ) / (10 : ℝ) ^ 20 = 3.14159265358979323847 by norm_num]
    exact Real.pi_lt_d20.le
  have hq : 0 < (10 ^ 20 : Nat) := Nat.pow_pos (by norm_num)
  have h1 := (Ivl.mem_ofRat hS hq 314159265358979323846).1
  have h2 := (Ivl.mem_ofRat hS hq 314159265358979323847).2
  dsimp only [Ivl.ofRat] at h1 h2
  exact ⟨h1.trans hlo, hhi.trans h2⟩

end WinRigorousLean.IntervalArith
