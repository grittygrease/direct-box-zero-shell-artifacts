import DelsarteThetaTailLean4.GegenbauerPSD
import DelsarteThetaTailLean4.ShellDelsarte
import DelsarteThetaTailLean4.RationalCertKernel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

namespace DelsarteThetaTailLean4

open Polynomial
open scoped BigOperators

noncomputable section

/-! ### Part 1: Universal soundness of `checkShellCert` -/

/-- Interpret a low-to-high list of integer coefficients as a real polynomial. -/
def listIntToPoly : List Int → Polynomial ℝ
  | [] => 0
  | a :: p => Polynomial.C (a : ℝ) + Polynomial.X * listIntToPoly p

@[simp] lemma listIntToPoly_nil : listIntToPoly [] = 0 := rfl

@[simp] lemma listIntToPoly_cons (a : Int) (p : List Int) :
    listIntToPoly (a :: p) = Polynomial.C (a : ℝ) + Polynomial.X * listIntToPoly p := rfl

@[simp] lemma listIntToPoly_zero_cons (p : List Int) :
    listIntToPoly (0 :: p) = Polynomial.X * listIntToPoly p := by
  simp [listIntToPoly]

lemma listIntToPoly_polyAdd : ∀ (p q : List Int),
    listIntToPoly (polyAdd p q) = listIntToPoly p + listIntToPoly q
  | [], q => by rw [show polyAdd [] q = q from rfl, listIntToPoly_nil, zero_add]
  | a :: p, [] => by rw [show polyAdd (a :: p) [] = a :: p from rfl]; simp
  | a :: p, b :: q => by
      rw [show polyAdd (a :: p) (b :: q) = (a + b) :: polyAdd p q from rfl]
      simp only [listIntToPoly_cons, listIntToPoly_polyAdd p q, Int.cast_add]
      rw [Polynomial.C_add]
      ring

lemma listIntToPoly_polyNeg : ∀ (p : List Int),
    listIntToPoly (polyNeg p) = - listIntToPoly p
  | [] => by rw [show polyNeg [] = [] from rfl]; simp
  | a :: p => by
      rw [show polyNeg (a :: p) = (-a) :: polyNeg p from rfl]
      simp only [listIntToPoly_cons, listIntToPoly_polyNeg p, Int.cast_neg]
      rw [Polynomial.C_neg]
      ring

lemma listIntToPoly_polySub : ∀ (p q : List Int),
    listIntToPoly (polySub p q) = listIntToPoly p - listIntToPoly q
  | [], q => by
      rw [show polySub [] q = polyNeg q from rfl]
      rw [listIntToPoly_polyNeg]
      simp
  | a :: p, [] => by
      rw [show polySub (a :: p) [] = a :: p from rfl]
      simp
  | a :: p, b :: q => by
      rw [show polySub (a :: p) (b :: q) = (a - b) :: polySub p q from rfl]
      simp only [listIntToPoly_cons, listIntToPoly_polySub p q, Int.cast_sub]
      rw [Polynomial.C_sub]
      ring

lemma listIntToPoly_polyScale : ∀ (c : Int) (p : List Int),
    listIntToPoly (polyScale c p) = Polynomial.C (c : ℝ) * listIntToPoly p
  | c, [] => by rw [show polyScale c [] = [] from rfl]; simp
  | c, a :: p => by
      rw [show polyScale c (a :: p) = (c * a) :: polyScale c p from rfl]
      simp only [listIntToPoly_cons, listIntToPoly_polyScale c p, Int.cast_mul]
      rw [Polynomial.C_mul]
      ring

lemma listIntToPoly_polyMul : ∀ (p q : List Int),
    listIntToPoly (polyMul p q) = listIntToPoly p * listIntToPoly q
  | [], q => by rw [show polyMul [] q = [] from rfl]; simp
  | a :: p, [] => by rw [show polyMul (a :: p) [] = [] from rfl]; simp
  | a :: p, b :: q => by
      rw [show polyMul (a :: p) (b :: q) =
        polyAdd (polyScale a (b :: q)) (0 :: polyMul p (b :: q)) from rfl]
      rw [listIntToPoly_polyAdd, listIntToPoly_polyScale]
      simp only [listIntToPoly_zero_cons]
      rw [listIntToPoly_polyMul p (b :: q)]
      simp only [listIntToPoly_cons]
      ring

lemma listIntToPoly_eval_one : ∀ (p : List Int),
    (listIntToPoly p).eval 1 = (polySum p : ℝ)
  | [] => by simp [polySum]
  | a :: p => by
      simp only [listIntToPoly_cons, polySum, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_mul]
      rw [listIntToPoly_eval_one p]
      push_cast
      ring

lemma intNonneg_sound {a : Int} (h : intNonneg a = true) : (0 : ℝ) ≤ (a : ℝ) := by
  cases a with
  | ofNat n =>
      exact (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
  | negSucc n => simp [intNonneg] at h

lemma intPos_sound {a : Int} (h : intPos a = true) : (0 : ℝ) < (a : ℝ) := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => simp [intPos] at h
      | succ n =>
          have hpos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos n
          exact hpos
  | negSucc n => simp [intPos] at h

lemma natPos_sound {n : Nat} (h : natPos n = true) : 0 < n := by
  cases n with
  | zero => simp [natPos] at h
  | succ n => exact Nat.succ_pos n

lemma intEq_sound : ∀ {a b : Int}, intEq a b = true → a = b
  | Int.ofNat m, Int.ofNat n, h => by
      simp only [intEq] at h
      revert h
      cases m <;> cases n <;> simp
  | Int.negSucc m, Int.negSucc n, h => by
      simp only [intEq] at h
      revert h
      cases m <;> cases n <;> simp
  | Int.ofNat _, Int.negSucc _, h => by simp [intEq] at h
  | Int.negSucc _, Int.ofNat _, h => by simp [intEq] at h

lemma listIntEq_sound : ∀ {p q : List Int},
    listIntEq p q = true → listIntToPoly p = listIntToPoly q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listIntEq] at h
  | _ :: _, [], h => by simp [listIntEq] at h
  | a :: p, b :: q, h => by
      simp only [listIntEq, Bool.and_eq_true] at h
      obtain ⟨hab, hpq⟩ := h
      have h1 : a = b := intEq_sound hab
      have h2 : listIntToPoly p = listIntToPoly q := listIntEq_sound hpq
      simp [listIntToPoly, h1, h2]

lemma allNonneg_sound : ∀ {l : List Int},
    allNonneg l = true → ∀ x ∈ l, (0 : ℝ) ≤ (x : ℝ)
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
      simp only [allNonneg, Bool.and_eq_true] at h
      obtain ⟨ha, hl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact intNonneg_sound ha
      · exact allNonneg_sound hl x hmem

lemma allNonneg_getD : ∀ {l : List Int},
    allNonneg l = true → ∀ k : Nat, (0 : ℝ) ≤ ((l.getD k 0 : Int) : ℝ)
  | [], _, k => by simp
  | a :: l, h, 0 => by
      simp only [allNonneg, Bool.and_eq_true, List.getD_cons_zero] at h ⊢
      exact intNonneg_sound h.1
  | a :: l, h, k + 1 => by
      simp only [allNonneg, Bool.and_eq_true, List.getD_cons_succ] at h ⊢
      exact allNonneg_getD h.2 k

private lemma listIntToPoly_lin {gNum gDen : Nat} (hgDen : 0 < gDen) :
    listIntToPoly ([-(Int.ofNat gNum), Int.ofNat gDen] : List Int) =
      Polynomial.C (gDen : ℝ) *
        (Polynomial.X - Polynomial.C ((gNum : ℝ) / (gDen : ℝ))) := by
  have hgDenR : (gDen : ℝ) ≠ 0 := by exact_mod_cast hgDen.ne'
  have hcast1 : ((-(Int.ofNat gNum) : Int) : ℝ) = -((gNum : ℝ)) := by
    rw [Int.cast_neg]
    rfl
  have hcast2 : (((Int.ofNat gDen : Int)) : ℝ) = (gDen : ℝ) := rfl
  have h1 : (listIntToPoly ([-(Int.ofNat gNum), Int.ofNat gDen] : List Int)) =
      Polynomial.C (-((gNum : ℝ))) + Polynomial.X * Polynomial.C (gDen : ℝ) := by
    simp only [listIntToPoly_cons, listIntToPoly_nil, mul_zero, add_zero]
    rw [hcast1, hcast2]
  rw [h1]
  have hCneg : Polynomial.C (-((gNum : ℝ))) = - Polynomial.C (gNum : ℝ) := Polynomial.C_neg
  have hCmul : Polynomial.C (gDen : ℝ) * Polynomial.C ((gNum : ℝ) / (gDen : ℝ)) =
      Polynomial.C (gNum : ℝ) := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [hgDenR]
  rw [hCneg, mul_sub, hCmul]
  ring

lemma listIntToPoly_buildF_false {gNum gDen : Nat} (hgDen : 0 < gDen) (Q : List Int) :
    listIntToPoly (buildF gNum gDen false Q) =
      Polynomial.C (gDen : ℝ) *
        ((Polynomial.X - Polynomial.C ((gNum : ℝ) / (gDen : ℝ))) *
          (listIntToPoly Q) ^ 2) := by
  simp only [buildF, Bool.false_eq_true, ite_false]
  rw [listIntToPoly_polyMul, listIntToPoly_polyMul, listIntToPoly_lin hgDen]
  ring

lemma listIntToPoly_buildF_true {gNum gDen : Nat} (hgDen : 0 < gDen) (Q : List Int) :
    listIntToPoly (buildF gNum gDen true Q) =
      Polynomial.C (gDen : ℝ) *
        ((1 + Polynomial.X) * (Polynomial.X - Polynomial.C ((gNum : ℝ) / (gDen : ℝ))) *
          (listIntToPoly Q) ^ 2) := by
  have h11 : listIntToPoly ([1, 1] : List Int) = (1 : Polynomial ℝ) + Polynomial.X := by
    simp only [listIntToPoly_cons, listIntToPoly_nil, mul_zero, add_zero,
      Int.cast_one, Polynomial.C_1]
    ring
  simp only [buildF, ite_true]
  rw [listIntToPoly_polyMul, listIntToPoly_polyMul, listIntToPoly_polyMul,
    listIntToPoly_lin hgDen, h11]
  ring

/-! ### Integer-scaled Gegenbauer polynomials -/

/-- Positive integer scale factor of `intGegenbauer` relative to `gegenbauerPoly`. -/
def gegScale (s : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + s - 1) * gegScale s (k + 1)

lemma gegScale_pos {s : Nat} (hs : 2 ≤ s) : ∀ k : Nat, 0 < gegScale s k
  | 0 => by simp [gegScale]
  | 1 => by simp [gegScale]
  | k + 2 => by
      rw [gegScale]
      apply Nat.mul_pos
      · omega
      · exact gegScale_pos hs (k + 1)

lemma gegScale_step1 {s k : Nat} (hk : 1 ≤ k) :
    gegScale s (k + 1) = (k + s - 2) * gegScale s k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show k' + 1 + 1 = k' + 2 by omega, gegScale]
  congr 1
  omega

lemma gegScale_step2 {s k : Nat} (hk : 2 ≤ k) :
    gegScale s k = (k + s - 3) * gegScale s (k - 1) := by
  have h := gegScale_step1 (s := s) (k := k - 1) (by omega)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at h
  have hsub : k - 1 + s - 2 = k + s - 3 := by omega
  rwa [hsub] at h

private lemma natCast_two_k_add_s_sub_two {s k : Nat} (hs : 2 ≤ s) :
    ((2 * k + s - 2 : Nat) : ℝ) = 2 * (k : ℝ) + (s : ℝ) - 2 := by
  have hsub : 2 ≤ 2 * k + s := by omega
  rw [Nat.cast_sub hsub]
  push_cast
  ring

private lemma natCast_k_add_s_sub_two {s k : Nat} (hs : 2 ≤ s) :
    ((k + s - 2 : Nat) : ℝ) = (k : ℝ) + (s : ℝ) - 2 := by
  have hsub : 2 ≤ k + s := by omega
  rw [Nat.cast_sub hsub]
  push_cast
  ring

private lemma natCast_k_add_s_sub_three {s k : Nat} (hs : 2 ≤ s) (hk : 2 ≤ k) :
    ((k + s - 3 : Nat) : ℝ) = (k : ℝ) + (s : ℝ) - 3 := by
  have hsub : 3 ≤ k + s := by omega
  rw [Nat.cast_sub hsub]
  push_cast
  ring

private lemma gegScale_step1_real {s k : Nat} (hs : 2 ≤ s) (hk : 1 ≤ k) :
    (gegScale s (k + 1) : ℝ) = ((k : ℝ) + (s : ℝ) - 2) * (gegScale s k : ℝ) := by
  have h := gegScale_step1 (s := s) (k := k) hk
  have hcast := congrArg (fun n : Nat => (n : ℝ)) h
  rw [Nat.cast_mul, natCast_k_add_s_sub_two hs] at hcast
  exact hcast

private lemma gegScale_step2_real {s k : Nat} (hs : 2 ≤ s) (hk : 2 ≤ k) :
    (gegScale s k : ℝ) = ((k : ℝ) + (s : ℝ) - 3) * (gegScale s (k - 1) : ℝ) := by
  have h := gegScale_step2 (s := s) (k := k) hk
  have hcast := congrArg (fun n : Nat => (n : ℝ)) h
  rw [Nat.cast_mul, natCast_k_add_s_sub_three hs hk] at hcast
  exact hcast

/-- One recurrence step from scaled Gegenbauer polynomials `k-1, k` to `k+1`. -/
private lemma intGegenbauer_step {s k : Nat} (hs : 2 ≤ s) (hk : 2 ≤ k)
    {gkm1 gk : List Int}
    (hgkm1 : listIntToPoly gkm1 =
      Polynomial.C (gegScale s (k - 1) : ℝ) * gegenbauerPoly s (k - 1))
    (hgk : listIntToPoly gk =
      Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k) :
    let A : Int := Int.ofNat (2 * k + s - 2)
    let B : Int := Int.ofNat (k * (k + s - 3))
    let gn : List Int := polySub (polyScale A (0 :: gk)) (polyScale B gkm1)
    listIntToPoly gn = Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := by
  intro A B gn
  have hA : (A : ℝ) = 2 * (k : ℝ) + (s : ℝ) - 2 := by
    dsimp [A]
    exact natCast_two_k_add_s_sub_two hs
  have hB : (B : ℝ) = (k : ℝ) * ((k : ℝ) + (s : ℝ) - 3) := by
    dsimp [B]
    change ((k * (k + s - 3) : Nat) : ℝ) = _
    rw [Nat.cast_mul, natCast_k_add_s_sub_three hs hk]
  have hrec := gegenbauerPoly_recur hs k
  have hc1 := gegScale_step1_real (s := s) (k := k) hs (by omega : 1 ≤ k)
  have hc2 := gegScale_step2_real (s := s) (k := k) hs hk
  have hstep : listIntToPoly gn =
      Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) *
          (Polynomial.X * (Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k))
        - Polynomial.C ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) *
          (Polynomial.C (gegScale s (k - 1) : ℝ) * gegenbauerPoly s (k - 1)) := by
    dsimp [gn]
    rw [listIntToPoly_polySub, listIntToPoly_polyScale, listIntToPoly_polyScale,
      listIntToPoly_zero_cons, hgk, hgkm1, hA, hB]
  rw [hstep]
  let ck : ℝ := (gegScale s k : ℝ)
  let ckm1 : ℝ := (gegScale s (k - 1) : ℝ)
  have hck : ck = ((k : ℝ) + (s : ℝ) - 3) * ckm1 := hc2
  have hck1 : (gegScale s (k + 1) : ℝ) = ((k : ℝ) + (s : ℝ) - 2) * ck := hc1
  have hBc : ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) * ckm1 = (k : ℝ) * ck := by
    rw [hck]; ring
  have hmul := congrArg (fun p : Polynomial ℝ => Polynomial.C ck * p) hrec
  have h1 : Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) *
      (Polynomial.X * (Polynomial.C ck * gegenbauerPoly s k)) =
      Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
        gegenbauerPoly s k) := by ring
  have h2 : Polynomial.C ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) *
      (Polynomial.C ckm1 * gegenbauerPoly s (k - 1)) =
      Polynomial.C ((k : ℝ) * ck) * gegenbauerPoly s (k - 1) := by
    calc
      Polynomial.C ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) *
          (Polynomial.C ckm1 * gegenbauerPoly s (k - 1))
          = (Polynomial.C ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) * Polynomial.C ckm1) *
              gegenbauerPoly s (k - 1) := by ring
      _ = Polynomial.C (((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) * ckm1) *
              gegenbauerPoly s (k - 1) := by rw [← Polynomial.C_mul]
      _ = Polynomial.C ((k : ℝ) * ck) * gegenbauerPoly s (k - 1) := by rw [hBc]
  have h3 : Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
        gegenbauerPoly s k) - Polynomial.C ((k : ℝ) * ck) * gegenbauerPoly s (k - 1) =
      Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
        gegenbauerPoly s k - Polynomial.C (k : ℝ) * gegenbauerPoly s (k - 1)) := by
    have hc : Polynomial.C ((k : ℝ) * ck) = Polynomial.C ck * Polynomial.C (k : ℝ) := by
      rw [show (k : ℝ) * ck = ck * (k : ℝ) by ring, Polynomial.C_mul]
    rw [hc]
    ring
  have h4 : Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
        gegenbauerPoly s k - Polynomial.C (k : ℝ) * gegenbauerPoly s (k - 1)) =
      Polynomial.C ck * (Polynomial.C ((k : ℝ) + (s : ℝ) - 2) * gegenbauerPoly s (k + 1)) := by
    rw [← hmul]
  have h5 : Polynomial.C ck * (Polynomial.C ((k : ℝ) + (s : ℝ) - 2) * gegenbauerPoly s (k + 1)) =
      Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := by
    have hprod : Polynomial.C ck * Polynomial.C ((k : ℝ) + (s : ℝ) - 2) =
        Polynomial.C (gegScale s (k + 1) : ℝ) := by
      rw [← Polynomial.C_mul]
      congr 1
      rw [mul_comm, ← hck1]
    calc
      Polynomial.C ck * (Polynomial.C ((k : ℝ) + (s : ℝ) - 2) * gegenbauerPoly s (k + 1))
          = (Polynomial.C ck * Polynomial.C ((k : ℝ) + (s : ℝ) - 2)) *
              gegenbauerPoly s (k + 1) := by ring
      _ = Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := by rw [hprod]
  calc
    Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) *
        (Polynomial.X * (Polynomial.C ck * gegenbauerPoly s k))
      - Polynomial.C ((k : ℝ) * ((k : ℝ) + (s : ℝ) - 3)) *
        (Polynomial.C ckm1 * gegenbauerPoly s (k - 1))
        = Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
              gegenbauerPoly s k) -
          Polynomial.C ((k : ℝ) * ck) * gegenbauerPoly s (k - 1) := by rw [h1, h2]
    _ = Polynomial.C ck * (Polynomial.C (2 * (k : ℝ) + (s : ℝ) - 2) * Polynomial.X *
              gegenbauerPoly s k -
            Polynomial.C (k : ℝ) * gegenbauerPoly s (k - 1)) := h3
    _ = Polynomial.C ck * (Polynomial.C ((k : ℝ) + (s : ℝ) - 2) *
            gegenbauerPoly s (k + 1)) := h4
    _ = Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := h5

private lemma intGegenbauerAux_succ (s m k : Nat) (gkm1 gk : List Int) :
    intGegenbauerAux s (m + 1) k gkm1 gk =
      intGegenbauerAux s m (k + 1) gk
        (polySub (polyScale (Int.ofNat (2 * k + s - 2)) (0 :: gk))
          (polyScale (Int.ofNat (k * (k + s - 3))) gkm1)) := rfl

lemma intGegenbauerAux_correct {s : Nat} (hs : 2 ≤ s) :
    ∀ (m k : Nat) (gkm1 gk : List Int), 2 ≤ k →
      listIntToPoly gkm1 =
        Polynomial.C (gegScale s (k - 1) : ℝ) * gegenbauerPoly s (k - 1) →
      listIntToPoly gk =
        Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k →
      listIntToPoly (intGegenbauerAux s m k gkm1 gk) =
        Polynomial.C (gegScale s (k + m) : ℝ) * gegenbauerPoly s (k + m)
  | 0, k, gkm1, gk, _, _, hgk => by
      change listIntToPoly gk = Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k
      exact hgk
  | m + 1, k, gkm1, gk, hk, hgkm1, hgk => by
      let gn : List Int := polySub (polyScale (Int.ofNat (2 * k + s - 2)) (0 :: gk))
        (polyScale (Int.ofNat (k * (k + s - 3))) gkm1)
      have hgn : listIntToPoly gn =
          Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := by
        have h := intGegenbauer_step hs hk hgkm1 hgk
        simpa [gn] using h
      have hgk' : listIntToPoly gk =
          Polynomial.C (gegScale s ((k + 1) - 1) : ℝ) * gegenbauerPoly s ((k + 1) - 1) := by
        simpa using hgk
      have hih := intGegenbauerAux_correct hs m (k + 1) gk gn (by omega : 2 ≤ k + 1) hgk' hgn
      rw [intGegenbauerAux_succ]
      change listIntToPoly (intGegenbauerAux s m (k + 1) gk gn) =
        Polynomial.C (gegScale s (k + (m + 1)) : ℝ) * gegenbauerPoly s (k + (m + 1))
      have hindex : k + 1 + m = k + (m + 1) := by omega
      rw [← hindex]
      exact hih

private lemma listIntToPoly_intGegenbauer_zero {s : Nat} :
    listIntToPoly (intGegenbauer s 0) =
      Polynomial.C (gegScale s 0 : ℝ) * gegenbauerPoly s 0 := by
  simp [intGegenbauer, gegScale, listIntToPoly]

private lemma listIntToPoly_intGegenbauer_one {s : Nat} :
    listIntToPoly (intGegenbauer s 1) =
      Polynomial.C (gegScale s 1 : ℝ) * gegenbauerPoly s 1 := by
  simp [intGegenbauer, gegScale, listIntToPoly]

private lemma listIntToPoly_intGegenbauer_two {s : Nat} (hs : 2 ≤ s) :
    listIntToPoly (intGegenbauer s 2) =
      Polynomial.C (gegScale s 2 : ℝ) * gegenbauerPoly s 2 := by
  have hs1 : 1 ≤ s := by omega
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1ne : (s : ℝ) - 1 ≠ 0 := by linarith
  have hgeg2 : gegScale s 2 = s - 1 := by
    rw [show (2 : Nat) = 0 + 2 from rfl, gegScale, gegScale]
    simp
  have hscale2 : (gegScale s 2 : ℝ) = (s : ℝ) - 1 := by
    rw [hgeg2, Nat.cast_sub hs1]
    norm_num
  have hlhs : listIntToPoly (intGegenbauer s 2) =
      Polynomial.C (-1 : ℝ) + Polynomial.C (s : ℝ) * Polynomial.X ^ 2 := by
    rw [show intGegenbauer s 2 = [-1, 0, Int.ofNat s] from rfl]
    have hcast : (((Int.ofNat s : Int)) : ℝ) = (s : ℝ) := rfl
    simp only [listIntToPoly_cons, listIntToPoly_nil, mul_zero, add_zero, hcast]
    simp only [pow_two]
    ring_nf
    simp [Polynomial.C_0]
  have hp2 : gegenbauerPoly s 2 =
      Polynomial.C ((s : ℝ) - 1)⁻¹ *
        (Polynomial.C (s : ℝ) * Polynomial.X * Polynomial.X - 1) := by
    rw [gegenbauerPoly_succ_succ s 0]
    simp only [Nat.cast_zero, mul_zero, zero_add, gegenbauerPoly_one, gegenbauerPoly_zero,
      Nat.cast_one, Polynomial.C_1, one_mul]
  rw [hlhs, hscale2, hp2]
  have hcoef : Polynomial.C ((s : ℝ) - 1) * Polynomial.C ((s : ℝ) - 1)⁻¹ = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hs1ne, Polynomial.C_1]
  calc
    Polynomial.C (-1 : ℝ) + Polynomial.C (s : ℝ) * Polynomial.X ^ 2
        = Polynomial.C ((s : ℝ) - 1) *
            (Polynomial.C ((s : ℝ) - 1)⁻¹ *
            (Polynomial.C (s : ℝ) * Polynomial.X * Polynomial.X - 1)) := by
              rw [← mul_assoc, hcoef, one_mul, pow_two]
              rw [show Polynomial.C (-1 : ℝ) = (-1 : Polynomial ℝ) by simp]
              ring

lemma listIntToPoly_intGegenbauer {s : Nat} (hs : 2 ≤ s) :
    ∀ k : Nat,
      listIntToPoly (intGegenbauer s k) =
        Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k
  | 0 => listIntToPoly_intGegenbauer_zero
  | 1 => listIntToPoly_intGegenbauer_one
  | 2 => listIntToPoly_intGegenbauer_two hs
  | n + 3 => by
      have h2 := listIntToPoly_intGegenbauer_two hs
      have h1 : listIntToPoly ([0, 1] : List Int) =
          Polynomial.C (gegScale s 1 : ℝ) * gegenbauerPoly s 1 := by
        simp [listIntToPoly, gegScale]
      have hgkm1 : listIntToPoly ([0, 1] : List Int) =
          Polynomial.C (gegScale s (2 - 1) : ℝ) * gegenbauerPoly s (2 - 1) := by
        simpa using h1
      have hgk : listIntToPoly ([-1, 0, Int.ofNat s] : List Int) =
          Polynomial.C (gegScale s 2 : ℝ) * gegenbauerPoly s 2 := by
        simpa [intGegenbauer] using h2
      have h := intGegenbauerAux_correct hs (n + 1) 2 [0, 1] [-1, 0, Int.ofNat s]
        (by norm_num) hgkm1 hgk
      have hidx : 2 + (n + 1) = n + 3 := by omega
      rw [hidx] at h
      rw [show intGegenbauer s (n + 3) =
        intGegenbauerAux s (n + 1) 2 [0, 1] [-1, 0, Int.ofNat s] from rfl]
      exact h

private lemma polyGegCombAux_cons (s k : Nat) (gkm1 gk acc : List Int) (c : Int)
    (rest : List Int) :
    polyGegCombAux s k gkm1 gk acc (c :: rest) =
      polyGegCombAux s (k + 1) gk
        (polySub (polyScale (Int.ofNat (2 * k + s - 2)) (0 :: gk))
          (polyScale (Int.ofNat (k * (k + s - 3))) gkm1))
        (polyAdd acc (polyScale c
          (polySub (polyScale (Int.ofNat (2 * k + s - 2)) (0 :: gk))
            (polyScale (Int.ofNat (k * (k + s - 3))) gkm1)))) rest := rfl

private lemma polyGegCombAux_correct {s : Nat} (hs : 2 ≤ s) :
    ∀ (rest : List Int) (k : Nat) (gkm1 gk acc : List Int), 2 ≤ k →
      listIntToPoly gkm1 =
        Polynomial.C (gegScale s (k - 1) : ℝ) * gegenbauerPoly s (k - 1) →
      listIntToPoly gk =
        Polynomial.C (gegScale s k : ℝ) * gegenbauerPoly s k →
      listIntToPoly (polyGegCombAux s k gkm1 gk acc rest) =
        listIntToPoly acc +
          ∑ j ∈ Finset.range rest.length,
            Polynomial.C (((rest.getD j 0 : Int) : ℝ) * (gegScale s (k + 1 + j) : ℝ)) *
              gegenbauerPoly s (k + 1 + j)
  | [], k, gkm1, gk, acc, _, _, _ => by
      change listIntToPoly acc = listIntToPoly acc + 0
      simp
  | c :: rest', k, gkm1, gk, acc, hk, hgkm1, hgk => by
      let gn : List Int := polySub (polyScale (Int.ofNat (2 * k + s - 2)) (0 :: gk))
        (polyScale (Int.ofNat (k * (k + s - 3))) gkm1)
      have hgn : listIntToPoly gn =
          Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1) := by
        have h := intGegenbauer_step hs hk hgkm1 hgk
        simpa [gn] using h
      have hk1 : 2 ≤ k + 1 := by omega
      have hgk' : listIntToPoly gk =
          Polynomial.C (gegScale s ((k + 1) - 1) : ℝ) * gegenbauerPoly s ((k + 1) - 1) := by
        simpa using hgk
      have hih := polyGegCombAux_correct hs rest' (k + 1) gk gn
        (polyAdd acc (polyScale c gn)) hk1 hgk' hgn
      rw [polyGegCombAux_cons]
      change listIntToPoly (polyGegCombAux s (k + 1) gk gn (polyAdd acc (polyScale c gn)) rest') = _
      rw [hih]
      have hacc' : listIntToPoly (polyAdd acc (polyScale c gn)) =
          listIntToPoly acc + Polynomial.C (c : ℝ) * listIntToPoly gn := by
        rw [listIntToPoly_polyAdd, listIntToPoly_polyScale]
      rw [hacc', hgn]
      have hhead : Polynomial.C (c : ℝ) *
          (Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1)) =
          Polynomial.C (((c : Int) : ℝ) * (gegScale s (k + 1) : ℝ)) *
            gegenbauerPoly s (k + 1) := by
        calc
          Polynomial.C (c : ℝ) *
              (Polynomial.C (gegScale s (k + 1) : ℝ) * gegenbauerPoly s (k + 1))
              = (Polynomial.C (c : ℝ) * Polynomial.C (gegScale s (k + 1) : ℝ)) *
                  gegenbauerPoly s (k + 1) := by ring
          _ = Polynomial.C (((c : Int) : ℝ) * (gegScale s (k + 1) : ℝ)) *
                  gegenbauerPoly s (k + 1) := by rw [Polynomial.C_mul]
      rw [hhead]
      have hlen : (c :: rest').length = rest'.length + 1 := rfl
      rw [hlen, Finset.sum_range_succ']
      have hf0 : Polynomial.C ((((c :: rest').getD 0 0 : Int) : ℝ) *
          (gegScale s (k + 1 + 0) : ℝ)) * gegenbauerPoly s (k + 1 + 0) =
          Polynomial.C (((c : Int) : ℝ) * (gegScale s (k + 1) : ℝ)) *
            gegenbauerPoly s (k + 1) := by
        simp
      rw [hf0]
      have hsum_eq : (∑ j ∈ Finset.range rest'.length,
          Polynomial.C ((((c :: rest').getD (j + 1) 0 : Int) : ℝ) *
            (gegScale s (k + 1 + (j + 1)) : ℝ)) * gegenbauerPoly s (k + 1 + (j + 1)))
          = ∑ j ∈ Finset.range rest'.length,
            Polynomial.C (((rest'.getD j 0 : Int) : ℝ) *
              (gegScale s (k + 1 + 1 + j) : ℝ)) * gegenbauerPoly s (k + 1 + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [List.getD_cons_succ]
        have hidx : k + 1 + (j + 1) = k + 1 + 1 + j := by omega
        rw [hidx]
      rw [hsum_eq]
      ring

/-- The integer-scaled Gegenbauer expansion matches the real Gegenbauer expansion. -/
lemma listIntToPoly_polyGegComb {s : Nat} (hs : 2 ≤ s) :
    ∀ cs : List Int,
      listIntToPoly (polyGegComb s cs) =
        ∑ k ∈ Finset.range cs.length,
          Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ))) *
            gegenbauerPoly s k := by
  intro cs
  cases cs with
  | nil => simp [polyGegComb]
  | cons c0 rest =>
      cases rest with
      | nil =>
          have hpoly : polyGegComb s [c0] = polyScale c0 [1] := rfl
          rw [hpoly, listIntToPoly_polyScale]
          simp [listIntToPoly, gegScale]
      | cons c1 rest1 =>
          cases rest1 with
          | nil =>
              have hpoly : polyGegComb s [c0, c1] =
                  polyAdd (polyScale c0 [1]) (polyScale c1 [0, 1]) := rfl
              rw [hpoly, listIntToPoly_polyAdd, listIntToPoly_polyScale,
                listIntToPoly_polyScale]
              simp [listIntToPoly, gegScale, Finset.sum_range_succ, Polynomial.C_mul]
          | cons c2 rest2 =>
              let g2 : List Int := [-1, 0, Int.ofNat s]
              let acc0 : List Int := polyScale c0 [1]
              let acc1 : List Int := polyAdd acc0 (polyScale c1 [0, 1])
              let acc2 : List Int := polyAdd acc1 (polyScale c2 g2)
              have hg2 : listIntToPoly g2 =
                  Polynomial.C (gegScale s 2 : ℝ) * gegenbauerPoly s 2 := by
                have h2 := listIntToPoly_intGegenbauer_two hs
                simpa [g2, intGegenbauer] using h2
              have h01 : listIntToPoly ([0, 1] : List Int) =
                  Polynomial.C (gegScale s 1 : ℝ) * gegenbauerPoly s 1 := by
                simp [listIntToPoly, gegScale]
              have haux := polyGegCombAux_correct hs rest2 2 [0, 1] g2 acc2
                (by norm_num) (by simpa using h01) hg2
              have hpoly : polyGegComb s (c0 :: c1 :: c2 :: rest2) =
                  polyGegCombAux s 2 [0, 1] g2 acc2 rest2 := rfl
              rw [hpoly, haux]
              have hlen : (c0 :: c1 :: c2 :: rest2).length = 3 + rest2.length := by simp; omega
              rw [hlen]
              have hacc : listIntToPoly acc2 =
                  ∑ k ∈ Finset.range 3,
                    Polynomial.C ((((c0 :: c1 :: c2 :: rest2).getD k 0 : Int) : ℝ) *
                      (gegScale s k : ℝ)) * gegenbauerPoly s k := by
                have hc0 : listIntToPoly (polyScale c0 [1]) =
                    Polynomial.C ((((c0 :: c1 :: c2 :: rest2).getD 0 0 : Int) : ℝ) *
                      (gegScale s 0 : ℝ)) * gegenbauerPoly s 0 := by
                  rw [listIntToPoly_polyScale]
                  simp [listIntToPoly, gegScale]
                have hc1 : listIntToPoly (polyScale c1 [0, 1]) =
                    Polynomial.C ((((c0 :: c1 :: c2 :: rest2).getD 1 0 : Int) : ℝ) *
                      (gegScale s 1 : ℝ)) * gegenbauerPoly s 1 := by
                  rw [listIntToPoly_polyScale]
                  simp [listIntToPoly, gegScale]
                have hc2 : listIntToPoly (polyScale c2 g2) =
                    Polynomial.C ((((c0 :: c1 :: c2 :: rest2).getD 2 0 : Int) : ℝ) *
                      (gegScale s 2 : ℝ)) * gegenbauerPoly s 2 := by
                  rw [listIntToPoly_polyScale, hg2]
                  have hgd : (c0 :: c1 :: c2 :: rest2).getD 2 0 = c2 := by
                    rw [show (2 : Nat) = 1 + 1 by norm_num, List.getD_cons_succ,
                      show (1 : Nat) = 0 + 1 by norm_num, List.getD_cons_succ,
                      List.getD_cons_zero]
                  rw [hgd]
                  calc
                    Polynomial.C (c2 : ℝ) *
                        (Polynomial.C (gegScale s 2 : ℝ) * gegenbauerPoly s 2)
                        = (Polynomial.C (c2 : ℝ) * Polynomial.C (gegScale s 2 : ℝ)) *
                            gegenbauerPoly s 2 := by ring
                    _ = Polynomial.C ((c2 : ℝ) * (gegScale s 2 : ℝ)) *
                            gegenbauerPoly s 2 := by rw [← Polynomial.C_mul]
                dsimp [acc0, acc1, acc2]
                rw [listIntToPoly_polyAdd, listIntToPoly_polyAdd]
                rw [hc0, hc1, hc2]
                simp [Finset.sum_range_succ, add_assoc]
              rw [hacc]
              rw [Finset.sum_range_add]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              have hget : (c0 :: c1 :: c2 :: rest2).getD (3 + j) 0 = rest2.getD j 0 := by
                rw [show 3 + j = j + 3 by omega]
                have h1 : j + 3 = (j + 2) + 1 := by omega
                rw [h1, List.getD_cons_succ]
                have h2 : j + 2 = (j + 1) + 1 := by omega
                rw [h2, List.getD_cons_succ, List.getD_cons_succ]
              rw [hget]

/-! ### Universal soundness of `checkShellCert` -/

private lemma checkShellCert_parts {s gNum gDen scaleC mNum mDen : Nat} {even : Bool}
    {Q cs : List Int}
    (h : checkShellCert s gNum gDen even Q scaleC cs mNum mDen = true) :
    0 < gDen ∧ 0 < scaleC ∧ 0 < mDen ∧
      ∃ c0 rest, cs = c0 :: rest ∧ 0 < (c0 : ℝ) ∧
        allNonneg rest = true ∧
        listIntToPoly (polyScale (Int.ofNat scaleC) (buildF gNum gDen even Q)) =
          listIntToPoly (polyGegComb s cs) ∧
        (0 : ℝ) ≤ (mNum : ℝ) * (c0 : ℝ) -
          (mDen : ℝ) * (scaleC : ℝ) * (polySum (buildF gNum gDen even Q) : ℝ) := by
  unfold checkShellCert at h
  cases cs with
  | nil => simp at h
  | cons c0 rest =>
      simp only [Bool.and_eq_true, and_assoc] at h
      rcases h with ⟨hgDen', hscaleC', hmDen', hc0', hall', hEq', hVal'⟩
      refine ⟨natPos_sound hgDen', natPos_sound hscaleC', natPos_sound hmDen',
        c0, rest, rfl, intPos_sound hc0', hall', listIntEq_sound hEq', ?_⟩
      have hv := intNonneg_sound hVal'
      simpa [polyEval1, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hv

private lemma poly_eq_geg_sum {s gNum gDen scaleC : Nat} {even : Bool} {Q cs : List Int}
    {f_base : Polynomial ℝ}
    (hs : 2 ≤ s) (hgDen : 0 < gDen) (hscaleC : 0 < scaleC)
    (hEq : listIntToPoly (polyScale (Int.ofNat scaleC) (buildF gNum gDen even Q)) =
           listIntToPoly (polyGegComb s cs))
    (hFform : listIntToPoly (buildF gNum gDen even Q) = Polynomial.C (gDen : ℝ) * f_base) :
    f_base = ∑ k ∈ Finset.range cs.length,
      Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ)) /
        ((scaleC : ℝ) * (gDen : ℝ))) * gegenbauerPoly s k := by
  have hscaleCR : (0 : ℝ) < (scaleC : ℝ) := by exact_mod_cast hscaleC
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
  have hSG : ((scaleC : ℝ) * (gDen : ℝ)) ≠ 0 := by positivity
  have hCne : Polynomial.C ((scaleC : ℝ) * (gDen : ℝ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hSG
  have h1 : Polynomial.C ((scaleC : ℝ) * (gDen : ℝ)) * f_base =
      ∑ k ∈ Finset.range cs.length,
        Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ))) *
          gegenbauerPoly s k := by
    calc
      Polynomial.C ((scaleC : ℝ) * (gDen : ℝ)) * f_base
          = Polynomial.C (scaleC : ℝ) * (Polynomial.C (gDen : ℝ) * f_base) := by
              rw [Polynomial.C_mul]
              ring
      _ = Polynomial.C (scaleC : ℝ) * listIntToPoly (buildF gNum gDen even Q) := by
              rw [hFform]
      _ = listIntToPoly (polyScale (Int.ofNat scaleC) (buildF gNum gDen even Q)) := by
              rw [listIntToPoly_polyScale]
              simp [Int.cast_natCast]
      _ = listIntToPoly (polyGegComb s cs) := hEq
      _ = _ := listIntToPoly_polyGegComb hs cs
  have h2 : Polynomial.C ((scaleC : ℝ) * (gDen : ℝ)) *
      (∑ k ∈ Finset.range cs.length,
        Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ)) /
          ((scaleC : ℝ) * (gDen : ℝ))) * gegenbauerPoly s k) =
      ∑ k ∈ Finset.range cs.length,
        Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ))) *
          gegenbauerPoly s k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_assoc]
    have hC : Polynomial.C ((scaleC : ℝ) * (gDen : ℝ)) *
        Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ)) /
          ((scaleC : ℝ) * (gDen : ℝ))) =
        Polynomial.C ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ))) := by
      rw [← Polynomial.C_mul]
      congr 1
      field_simp [hSG]
    rw [hC]
  exact mul_left_cancel₀ hCne (h1.trans h2.symm)

private lemma coef_zero_pos {s gDen scaleC : Nat} {cs : List Int} {c0 : Int}
    {rest : List Int}
    (hgDen : 0 < gDen) (hscaleC : 0 < scaleC)
    (hcs : cs = c0 :: rest) (hc0 : 0 < (c0 : ℝ)) :
    0 < ((((cs.getD 0 0 : Int) : ℝ) * (gegScale s 0 : ℝ)) /
      ((scaleC : ℝ) * (gDen : ℝ))) := by
  rw [hcs]
  simp only [List.getD_cons_zero, gegScale, Nat.cast_one, mul_one]
  have hscaleCR : (0 : ℝ) < (scaleC : ℝ) := by exact_mod_cast hscaleC
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
  exact div_pos hc0 (by positivity)

private lemma coef_nonneg {s gDen scaleC : Nat} {cs : List Int} {c0 : Int}
    {rest : List Int}
    (hgDen : 0 < gDen) (hscaleC : 0 < scaleC)
    (hcs : cs = c0 :: rest) (hall : allNonneg rest = true) :
    ∀ k ∈ Finset.Ico 1 cs.length,
      0 ≤ ((((cs.getD k 0 : Int) : ℝ) * (gegScale s k : ℝ)) /
        ((scaleC : ℝ) * (gDen : ℝ))) := by
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hk1 : 1 ≤ k := hk.1
  have hget : cs.getD k 0 = rest.getD (k - 1) 0 := by
    rw [hcs]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [List.getD_cons_succ]
  have hnonneg : (0 : ℝ) ≤ ((cs.getD k 0 : Int) : ℝ) := by
    rw [hget]
    exact allNonneg_getD hall (k - 1)
  have hscale : (0 : ℝ) ≤ (gegScale s k : ℝ) := by
    exact_mod_cast Nat.zero_le (gegScale s k)
  have hscaleCR : (0 : ℝ) < (scaleC : ℝ) := by exact_mod_cast hscaleC
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
  exact div_nonneg (mul_nonneg hnonneg hscale) (mul_pos hscaleCR hgDenR).le

private lemma f_eval_div_le {gNum gDen scaleC mNum mDen : Nat} {c0 : ℝ}
    {Q : List Int} {even : Bool} {f_base : Polynomial ℝ}
    (hgDen : 0 < gDen) (hscaleC : 0 < scaleC) (hmDen : 0 < mDen) (hc0pos : 0 < c0)
    (hFform : listIntToPoly (buildF gNum gDen even Q) = Polynomial.C (gDen : ℝ) * f_base)
    (hval : 0 ≤ (mNum : ℝ) * c0 -
      (mDen : ℝ) * (scaleC : ℝ) * (polySum (buildF gNum gDen even Q) : ℝ)) :
    f_base.eval 1 / (c0 / ((scaleC : ℝ) * (gDen : ℝ))) ≤ (mNum : ℝ) / (mDen : ℝ) := by
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
  have hscaleCR : (0 : ℝ) < (scaleC : ℝ) := by exact_mod_cast hscaleC
  have hmDenR : (0 : ℝ) < (mDen : ℝ) := by exact_mod_cast hmDen
  have hPsum : (polySum (buildF gNum gDen even Q) : ℝ) = (gDen : ℝ) * f_base.eval 1 := by
    rw [← listIntToPoly_eval_one, hFform, Polynomial.eval_mul, Polynomial.eval_C]
  have hkey : (mDen : ℝ) * (scaleC : ℝ) * (gDen : ℝ) * f_base.eval 1 ≤ (mNum : ℝ) * c0 := by
    have h := hval
    rw [hPsum] at h
    linarith [h]
  have hSG : (0 : ℝ) < (scaleC : ℝ) * (gDen : ℝ) := by positivity
  calc
    f_base.eval 1 / (c0 / ((scaleC : ℝ) * (gDen : ℝ)))
        = (f_base.eval 1 * ((scaleC : ℝ) * (gDen : ℝ))) / c0 := by
            field_simp [hc0pos.ne', hSG.ne']
    _ ≤ (mNum : ℝ) / (mDen : ℝ) := by
            rw [div_le_div_iff₀ hc0pos hmDenR]
            linarith [hkey]

/-- Universal soundness of the exact-integer Delsarte-Gegenbauer shell certificate verifier. -/
theorem delsarte_bound_of_checkShellCert {s gNum gDen scaleC mNum mDen : Nat} {even : Bool}
    {Q cs : List Int} (hs : 2 ≤ s)
    (hcheck : checkShellCert s gNum gDen even Q scaleC cs mNum mDen = true)
    (C : Finset (Fin s → ℝ))
    (hunit : ∀ x ∈ C, ∑ i : Fin s, (x i) ^ 2 = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i : Fin s, x i * y i ≤ (gNum : ℝ) / (gDen : ℝ)) :
    (C.card : ℝ) ≤ (mNum : ℝ) / (mDen : ℝ) := by
  obtain ⟨hgDen, hscaleC, hmDen, c0, rest, rfl, hc0pos, hall, hEq, hval⟩ :=
    checkShellCert_parts hcheck
  have hcoef0 : (((((c0 :: rest).getD 0 0 : Int) : ℝ) * (gegScale s 0 : ℝ)) /
      ((scaleC : ℝ) * (gDen : ℝ))) = (c0 : ℝ) / ((scaleC : ℝ) * (gDen : ℝ)) := by
    simp [gegScale]
  let coef : Nat → ℝ := fun k =>
    ((((c0 :: rest).getD k 0 : Int) : ℝ) * (gegScale s k : ℝ)) /
      ((scaleC : ℝ) * (gDen : ℝ))
  cases even with
  | false =>
      let Qp : Polynomial ℝ := listIntToPoly Q
      let γ : ℝ := (gNum : ℝ) / (gDen : ℝ)
      let f_base : Polynomial ℝ := (Polynomial.X - Polynomial.C γ) * Qp ^ 2
      have hFform : listIntToPoly (buildF gNum gDen false Q) =
          Polynomial.C (gDen : ℝ) * f_base := by
        simpa [f_base, Qp, γ] using listIntToPoly_buildF_false hgDen Q
      have hf := poly_eq_geg_sum hs hgDen hscaleC hEq hFform
      have hcoef0' : coef 0 = (c0 : ℝ) / ((scaleC : ℝ) * (gDen : ℝ)) := by
        dsimp [coef]
        exact hcoef0
      have hc0 : 0 < coef 0 := coef_zero_pos (s := s) hgDen hscaleC rfl hc0pos
      have hc : ∀ k ∈ Finset.Ico 1 (c0 :: rest).length, 0 ≤ coef k :=
        coef_nonneg (s := s) hgDen hscaleC rfl hall
      have hD := delsarte_spherical_code_bound_odd_sos (D := rest.length)
        hs C γ f_base Qp coef hunit hsep (by rfl) hf hc0 hc
      have hfin := f_eval_div_le (gNum := gNum) (Q := Q) (even := false)
        hgDen hscaleC hmDen hc0pos hFform hval
      rw [hcoef0'] at hD
      exact le_trans hD hfin
  | true =>
      let Qp : Polynomial ℝ := listIntToPoly Q
      let γ : ℝ := (gNum : ℝ) / (gDen : ℝ)
      let f_base : Polynomial ℝ :=
        (1 + Polynomial.X) * (Polynomial.X - Polynomial.C γ) * Qp ^ 2
      have hFform : listIntToPoly (buildF gNum gDen true Q) =
          Polynomial.C (gDen : ℝ) * f_base := by
        simpa [f_base, Qp, γ] using listIntToPoly_buildF_true hgDen Q
      have hf := poly_eq_geg_sum hs hgDen hscaleC hEq hFform
      have hcoef0' : coef 0 = (c0 : ℝ) / ((scaleC : ℝ) * (gDen : ℝ)) := by
        dsimp [coef]
        exact hcoef0
      have hc0 : 0 < coef 0 := coef_zero_pos (s := s) hgDen hscaleC rfl hc0pos
      have hc : ∀ k ∈ Finset.Ico 1 (c0 :: rest).length, 0 ≤ coef k :=
        coef_nonneg (s := s) hgDen hscaleC rfl hall
      have hD := delsarte_spherical_code_bound_even_sos (D := rest.length)
        hs C γ f_base Qp coef hunit hsep (by rfl) hf hc0 hc
      have hfin := f_eval_div_le (gNum := gNum) (Q := Q) (even := true)
        hgDen hscaleC hmDen hc0pos hFform hval
      rw [hcoef0'] at hD
      exact le_trans hD hfin

/-! ### Part 2: Rigorous rational, Taylor and exponential machinery -/

private lemma rat_div_le_of_mul_le {a b p q : Nat} (hb : 0 < b) (hq : 0 < q)
    (h : a * q ≤ p * b) : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hq)]
  exact_mod_cast h

private lemma pos_mul_pow_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    0 < x * y ^ n :=
  mul_pos hx (pow_pos hy n)

private def p10_6 : Nat := 10 ^ 6
private def p10_50 : Nat := 10 ^ 50
private def pow10E : Nat := p10_50 * p10_6 ^ 64
private def taylorM : Nat := 64000000
private def taylorLhsCoeff : Nat := 362880 * taylorM ^ 9

private def taylorScaled10 (Y M : Nat) : Nat :=
  let M2 := M * M
  let M3 := M2 * M
  let M4 := M3 * M
  let M5 := M4 * M
  let M6 := M5 * M
  let M7 := M6 * M
  let M8 := M7 * M
  let M9 := M8 * M
  (((((((((Y + 9 * M) * Y + 72 * M2) * Y + 504 * M3) * Y + 3024 * M4) * Y +
    15120 * M5) * Y + 60480 * M6) * Y + 181440 * M7) * Y + 362880 * M8) * Y +
    362880 * M9)

private def taylorScaled10R (Y M : ℝ) : ℝ :=
  let M2 := M * M
  let M3 := M2 * M
  let M4 := M3 * M
  let M5 := M4 * M
  let M6 := M5 * M
  let M7 := M6 * M
  let M8 := M7 * M
  let M9 := M8 * M
  (((((((((Y + 9 * M) * Y + 72 * M2) * Y + 504 * M3) * Y + 3024 * M4) * Y +
    15120 * M5) * Y + 60480 * M6) * Y + 181440 * M7) * Y + 362880 * M8) * Y +
    362880 * M9)

private lemma taylorScaled10_cast (Y M : Nat) :
    (taylorScaled10 Y M : ℝ) = taylorScaled10R (Y : ℝ) (M : ℝ) := by
  simp only [taylorScaled10, taylorScaled10R]
  push_cast
  ring

private lemma taylor10_sum_eq (Y M : ℝ) (hM : M ≠ 0) :
    ∑ i ∈ Finset.range 10, (Y / M) ^ i / (i.factorial : ℝ) =
      taylorScaled10R Y M / ((Nat.factorial 9 : ℝ) * M ^ 9) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, taylorScaled10R]
  field_simp [hM]
  ring

private lemma taylorLhsCoeff_cast :
    (taylorLhsCoeff : ℝ) = 362880 * (taylorM : ℝ) ^ 9 := by
  rw [taylorLhsCoeff]
  push_cast
  ring

private lemma taylor10_le_of_nat_ble {Y lNum : Nat}
    (h : lNum * taylorLhsCoeff ≤ p10_6 * taylorScaled10 Y taylorM) :
    (lNum : ℝ) / (p10_6 : ℝ) ≤
      ∑ i ∈ Finset.range 10, (((Y : ℝ) / (taylorM : ℝ)) ^ i / (i.factorial : ℝ)) := by
  have hMneq : (taylorM : ℝ) ≠ 0 := by norm_num [taylorM]
  rw [taylor10_sum_eq (Y : ℝ) (taylorM : ℝ) hMneq]
  rw [← taylorScaled10_cast]
  have hcast : (lNum : ℝ) * (taylorLhsCoeff : ℝ) ≤
      (p10_6 : ℝ) * (taylorScaled10 Y taylorM : ℝ) := by
    exact_mod_cast h
  have hcoeff : (taylorLhsCoeff : ℝ) = (Nat.factorial 9 : ℝ) * (taylorM : ℝ) ^ 9 := by
    rw [taylorLhsCoeff_cast]
    have h9 : (Nat.factorial 9 : ℝ) = 362880 := by norm_num
    rw [h9]
  rw [hcoeff] at hcast
  have hp6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have h9pos : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by
    exact_mod_cast Nat.factorial_pos 9
  have hMpos : (0 : ℝ) < (taylorM : ℝ) := by norm_num [taylorM]
  have hden : (0 : ℝ) < (Nat.factorial 9 : ℝ) * (taylorM : ℝ) ^ 9 :=
    pos_mul_pow_pos h9pos hMpos 9
  rw [div_le_div_iff₀ hp6 hden]
  linarith [hcast]

private lemma one_le_mul_of_pow10_check {N lNum eNum : Nat}
    (h : p10_50 * p10_6 ^ N ≤ eNum * lNum ^ N) :
    (1 : ℝ) ≤ ((eNum : ℝ) / (p10_50 : ℝ)) *
      (((lNum : ℝ) / (p10_6 : ℝ)) ^ N) := by
  have hP : (0 : ℝ) < (p10_50 : ℝ) := by norm_num [p10_50]
  have h6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have hcast : ((p10_50 * p10_6 ^ N : Nat) : ℝ) ≤ (eNum : ℝ) * (lNum : ℝ) ^ N := by
    exact_mod_cast h
  have hpowE_cast : ((p10_50 * p10_6 ^ N : Nat) : ℝ) =
      (p10_50 : ℝ) * (p10_6 : ℝ) ^ N := by
    push_cast
    ring
  rw [hpowE_cast] at hcast
  have hdenpos : (0 : ℝ) < (p10_50 : ℝ) * (p10_6 : ℝ) ^ N :=
    mul_pos hP (pow_pos h6 N)
  have hEq : ((eNum : ℝ) / (p10_50 : ℝ)) * (((lNum : ℝ) / (p10_6 : ℝ)) ^ N) =
      ((eNum : ℝ) * (lNum : ℝ) ^ N) / ((p10_50 : ℝ) * (p10_6 : ℝ) ^ N) := by
    rw [div_pow, div_mul_div_comm]
  rw [hEq, one_le_div hdenpos]
  exact hcast

private lemma exp_neg_le_of_lower_bound {x xlo L E : ℝ} {N n : Nat}
    (hN : 0 < N) (_hn : 0 < n)
    (hx0 : 0 ≤ x) (hxlo0 : 0 ≤ xlo) (hxle : xlo ≤ x)
    (hT : L ≤ ∑ i ∈ Finset.range n, (xlo / (N : ℝ)) ^ i / (i.factorial : ℝ))
    (hLpos : 0 < L) (hEL : 1 ≤ E * L ^ N) :
    Real.exp (-x) ≤ E := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hy0 : 0 ≤ x / (N : ℝ) := div_nonneg hx0 hNpos.le
  have hylo0 : 0 ≤ xlo / (N : ℝ) := div_nonneg hxlo0 hNpos.le
  have hy_le : xlo / (N : ℝ) ≤ x / (N : ℝ) := by
    calc xlo / (N : ℝ) = xlo * (N : ℝ)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ x * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hxle (inv_nonneg.mpr hNpos.le)
      _ = x / (N : ℝ) := by rw [div_eq_mul_inv]
  have hsum_le : (∑ i ∈ Finset.range n, (xlo / (N : ℝ)) ^ i / (i.factorial : ℝ)) ≤
      ∑ i ∈ Finset.range n, (x / (N : ℝ)) ^ i / (i.factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hylo0 hy_le i)
      (Nat.cast_nonneg i.factorial)
  have hexp_sum : (∑ i ∈ Finset.range n, (x / (N : ℝ)) ^ i / (i.factorial : ℝ)) ≤
      Real.exp (x / (N : ℝ)) := Real.sum_le_exp_of_nonneg hy0 n
  have hL_le_exp : L ≤ Real.exp (x / (N : ℝ)) := le_trans hT (le_trans hsum_le hexp_sum)
  have hLN_le : L ^ N ≤ (Real.exp (x / (N : ℝ))) ^ N :=
    pow_le_pow_left₀ hLpos.le hL_le_exp N
  have hx_mul : x = (N : ℝ) * (x / (N : ℝ)) := by
    field_simp [hNpos.ne']
  have hexp_x : Real.exp x = (Real.exp (x / (N : ℝ))) ^ N := by
    conv_lhs => rw [hx_mul]
    rw [Real.exp_nat_mul]
  have hexp_pos : 0 < (Real.exp (x / (N : ℝ))) ^ N :=
    pow_pos (Real.exp_pos _) N
  have hLN_pos : 0 < L ^ N := pow_pos hLpos N
  have hinv_le : ((Real.exp (x / (N : ℝ))) ^ N)⁻¹ ≤ (L ^ N)⁻¹ :=
    (inv_le_inv₀ hexp_pos hLN_pos).mpr hLN_le
  have hLE : (L ^ N)⁻¹ ≤ E := (inv_le_iff_one_le_mul₀ hLN_pos).mpr hEL
  calc Real.exp (-x) = ((Real.exp (x / (N : ℝ))) ^ N)⁻¹ := by
        rw [Real.exp_neg, hexp_x]
    _ ≤ (L ^ N)⁻¹ := hinv_le
    _ ≤ E := hLE

private lemma mul_exp_neg_mono {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    B * Real.exp (-B) ≤ A * Real.exp (-A) := by
  have hABpos : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA
  have h1 : 1 + (B - A) ≤ Real.exp (B - A) := by
    linarith [Real.add_one_le_exp (B - A)]
  have h2 : B ≤ A * (1 + (B - A)) := by
    have hprod : 0 ≤ (A - 1) * (B - A) :=
      mul_nonneg (sub_nonneg.mpr hA) hABpos
    nlinarith
  have hmul : A * (1 + (B - A)) ≤ A * Real.exp (B - A) :=
    mul_le_mul_of_nonneg_left h1 hApos.le
  have h3 : B ≤ A * Real.exp (B - A) := le_trans h2 hmul
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-B)).le
  have hexp : Real.exp (B - A) * Real.exp (-B) = Real.exp (-A) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc B * Real.exp (-B) ≤ (A * Real.exp (B - A)) * Real.exp (-B) := h4
    _ = A * Real.exp (-A) := by rw [mul_assoc, hexp]

private lemma two_mul_exp_one_sub_mono {a b : ℝ} (ha : (1 : ℝ) / 2 ≤ a) (hab : a ≤ b) :
    2 * b * Real.exp (1 - 2 * b) ≤ 2 * a * Real.exp (1 - 2 * a) := by
  have hA : 1 ≤ 2 * a := by linarith
  have hAB : 2 * a ≤ 2 * b := by linarith
  have h := mul_exp_neg_mono hA hAB
  have hexp1 : Real.exp (1 - 2 * b) = Real.exp 1 * Real.exp (-(2 * b)) := by
    rw [show (1 : ℝ) - 2 * b = 1 + (-(2 * b)) by ring, Real.exp_add]
  have hexp2 : Real.exp (1 - 2 * a) = Real.exp 1 * Real.exp (-(2 * a)) := by
    rw [show (1 : ℝ) - 2 * a = 1 + (-(2 * a)) by ring, Real.exp_add]
  calc 2 * b * Real.exp (1 - 2 * b)
      = Real.exp 1 * (2 * b * Real.exp (-(2 * b))) := by rw [hexp1]; ring
    _ ≤ Real.exp 1 * (2 * a * Real.exp (-(2 * a))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
    _ = 2 * a * Real.exp (1 - 2 * a) := by rw [hexp2]; ring

private lemma ratio_le_of_le {A B ε εB : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B)
    (hε0 : 0 ≤ ε) (hεε : ε ≤ εB) (hεB1 : εB < 1) :
    (A + ε) / (1 - ε) ≤ (B + εB) / (1 - εB) := by
  have hnum0 : 0 ≤ A + ε := add_nonneg hA0 hε0
  have hnum_le : A + ε ≤ B + εB := add_le_add hAB hεε
  have hc0 : 0 ≤ B + εB := le_trans hnum0 hnum_le
  have hdpos : 0 < 1 - εB := sub_pos.mpr hεB1
  have hdle : 1 - εB ≤ 1 - ε := by linarith
  exact div_le_div₀ hc0 hnum_le hdpos hdle

private lemma final_total_lt {sSumNum epsNum targetNum targetDen : Nat}
    (heps : epsNum < p10_50) (htarget : 0 < targetDen)
    (h : (sSumNum + epsNum) * targetDen < targetNum * (p10_50 - epsNum)) :
    ((sSumNum : ℝ) / (p10_50 : ℝ) + (epsNum : ℝ) / (p10_50 : ℝ)) /
      (1 - (epsNum : ℝ) / (p10_50 : ℝ)) < (targetNum : ℝ) / (targetDen : ℝ) := by
  have hP : (0 : ℝ) < (p10_50 : ℝ) := by norm_num [p10_50]
  have hepsR : (epsNum : ℝ) < (p10_50 : ℝ) := by exact_mod_cast heps
  have hden : (0 : ℝ) < 1 - (epsNum : ℝ) / (p10_50 : ℝ) := by
    rw [sub_pos, div_lt_one hP]
    exact hepsR
  have htargetR : (0 : ℝ) < (targetDen : ℝ) := by exact_mod_cast htarget
  have hsubpos : (0 : ℝ) < ((p10_50 - epsNum : Nat) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt heps)
  have heq : ((sSumNum : ℝ) / (p10_50 : ℝ) + (epsNum : ℝ) / (p10_50 : ℝ)) /
      (1 - (epsNum : ℝ) / (p10_50 : ℝ)) =
      ((sSumNum + epsNum : Nat) : ℝ) / ((p10_50 - epsNum : Nat) : ℝ) := by
    have hsubcast : ((p10_50 - epsNum : Nat) : ℝ) = (p10_50 : ℝ) - (epsNum : ℝ) := by
      rw [Nat.cast_sub (le_of_lt heps)]
    rw [Nat.cast_add, hsubcast]
    field_simp [hP.ne', hden.ne']
  rw [heq]
  rw [div_lt_div_iff₀ hsubpos htargetR]
  exact_mod_cast h

private lemma sum_fin_getD_eq_sum_map {α : Type*} [Inhabited α] {K : Nat}
    (l : List α) (hlen : l.length = K) (f : α → Nat) :
    ∑ k : Fin K, f (l.getD k.val default) = (l.map f).sum := by
  subst hlen
  rw [Fin.sum_univ_eq_sum_range (fun k => f (l.getD k default))]
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
      rw [ih]
      omega

private structure ShellBound where
  mCeil : Nat
  xLo : Nat
  lNum : Nat
  eNum : Nat

private instance shellBoundInhabited : Inhabited ShellBound :=
  ⟨{ mCeil := 0, xLo := 0, lNum := 0, eNum := 0 }⟩

private def checkOneBound (kfac piNum piDen cNum cDen stepNum stepDen k : Nat)
    (p : Nat × Nat) (b : ShellBound) : Bool :=
  let uNum := stepDen + stepNum * k
  Nat.ble 1 p.2 &&
  Nat.ble p.1 (p.2 * b.mCeil) &&
  Nat.ble 1 b.lNum &&
  Nat.ble 1 b.eNum &&
  Nat.ble (b.xLo * (piDen * cDen * stepDen * stepDen))
    ((kfac * piNum * cNum * uNum * uNum) * p10_6) &&
  Nat.ble (b.lNum * taylorLhsCoeff) (p10_6 * taylorScaled10 b.xLo taylorM) &&
  Nat.ble pow10E (b.eNum * b.lNum ^ 64)

private def SingleBoundOK (kfac piNum piDen cNum cDen stepNum stepDen k : Nat)
    (p : Nat × Nat) (b : ShellBound) : Prop :=
  0 < p.2 ∧ p.1 ≤ p.2 * b.mCeil ∧ 0 < b.lNum ∧ 0 < b.eNum ∧
  b.xLo * (piDen * cDen * stepDen * stepDen) ≤
    (kfac * piNum * cNum * (stepDen + stepNum * k) * (stepDen + stepNum * k)) * p10_6 ∧
  b.lNum * taylorLhsCoeff ≤ p10_6 * taylorScaled10 b.xLo taylorM ∧
  pow10E ≤ b.eNum * b.lNum ^ 64

private lemma checkOneBound_sound (kfac piNum piDen cNum cDen stepNum stepDen k : Nat)
    (p : Nat × Nat) (b : ShellBound)
    (h : checkOneBound kfac piNum piDen cNum cDen stepNum stepDen k p b = true) :
    SingleBoundOK kfac piNum piDen cNum cDen stepNum stepDen k p b := by
  unfold checkOneBound at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [Nat.ble_eq] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private def checkBoundsList (kfac piNum piDen cNum cDen stepNum stepDen : Nat) :
    Nat → List (Nat × Nat) → List ShellBound → Bool
  | _, [], [] => true
  | k, p :: ps, b :: bs =>
      checkOneBound kfac piNum piDen cNum cDen stepNum stepDen k p b &&
      checkBoundsList kfac piNum piDen cNum cDen stepNum stepDen (k + 1) ps bs
  | _, _, _ => false

private lemma checkBoundsList_sound (kfac piNum piDen cNum cDen stepNum stepDen : Nat) :
    ∀ (k : Nat) (Ms : List (Nat × Nat)) (bs : List ShellBound),
      checkBoundsList kfac piNum piDen cNum cDen stepNum stepDen k Ms bs = true →
      Ms.length = bs.length ∧
      ∀ j (_hj : j < Ms.length),
        SingleBoundOK kfac piNum piDen cNum cDen stepNum stepDen (k + j)
          (Ms.getD j (0, 1)) (bs.getD j default) := by
  intro k Ms
  induction Ms generalizing k with
  | nil =>
      intro bs h
      cases bs with
      | nil => simp
      | cons b bs => simp [checkBoundsList] at h
  | cons p ps ih =>
      intro bs h
      cases bs with
      | nil => simp [checkBoundsList] at h
      | cons b bs =>
          simp only [checkBoundsList, Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          have hsingle := checkOneBound_sound kfac piNum piDen cNum cDen stepNum stepDen k p b h1
          have hih := ih (k + 1) bs h2
          refine ⟨by simp [hih.1], ?_⟩
          intro j hj
          cases j with
          | zero =>
              simpa using hsingle
          | succ j' =>
              have hj' : j' < ps.length := by simpa using hj
              have hstep := hih.2 j' hj'
              have hidx : k + (j' + 1) = k + 1 + j' := by omega
              simpa [List.getD_cons_succ, hidx] using hstep

private lemma shell_term_le {K : Nat} {u : Fin (K + 1) → ℝ} {α c₀ piLo cLo : ℝ}
    {kfac piNum piDen cNum cDen stepNum stepDen : Nat}
    (hα : α = (kfac : ℝ) * Real.pi)
    (hpiLo : piLo = (piNum : ℝ) / (piDen : ℝ))
    (hcLo : cLo = (cNum : ℝ) / (cDen : ℝ))
    (hpi : piLo ≤ Real.pi) (hc : cLo ≤ c₀)
    (hpi_nn : 0 ≤ piLo) (hc_nn : 0 ≤ cLo)
    (hpiDen : 0 < piDen) (hcDen : 0 < cDen) (hstepDen : 0 < stepDen)
    (hu : ∀ j : Fin (K + 1), u j = ((stepDen + stepNum * j.val : Nat) : ℝ) / (stepDen : ℝ))
    {k : Fin K} {p : Nat × Nat} {b : ShellBound}
    (hOK : SingleBoundOK kfac piNum piDen cNum cDen stepNum stepDen k.val p b) :
    ((b.mCeil : ℝ) * Real.exp (-α * c₀ * (u k.castSucc) ^ 2)) ≤
      (((b.mCeil * b.eNum : Nat) : ℝ) / (p10_50 : ℝ)) := by
  rcases hOK with ⟨hmDen, hmLe, hlPos, hePos, hxChk, hTChk, hPChk⟩
  let uNum : Nat := stepDen + stepNum * k.val
  have hqpos : 0 < piDen * cDen * stepDen * stepDen :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpiDen hcDen) hstepDen) hstepDen
  have hp6pos : 0 < p10_6 := by norm_num [p10_6]
  have hx_rat : (b.xLo : ℝ) / (p10_6 : ℝ) ≤
      ((kfac * piNum * cNum * uNum * uNum : Nat) : ℝ) /
        ((piDen * cDen * stepDen * stepDen : Nat) : ℝ) := by
    apply rat_div_le_of_mul_le hp6pos hqpos
    simpa [uNum] using hxChk
  have hpiDenR : ((piDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hpiDen.ne'
  have hcDenR : ((cDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hcDen.ne'
  have hstepDenR : ((stepDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hstepDen.ne'
  have hx_eq : ((kfac * piNum * cNum * uNum * uNum : Nat) : ℝ) /
        ((piDen * cDen * stepDen * stepDen : Nat) : ℝ) =
      (kfac : ℝ) * piLo * cLo * (u k.castSucc) ^ 2 := by
    rw [hu k.castSucc, hpiLo, hcLo]
    dsimp [uNum]
    push_cast
    field_simp [hpiDenR, hcDenR, hstepDenR]
  have hx_rat' : (b.xLo : ℝ) / (p10_6 : ℝ) ≤
      (kfac : ℝ) * piLo * cLo * (u k.castSucc) ^ 2 := by
    rw [← hx_eq]
    exact hx_rat
  have hkfac_nn : (0 : ℝ) ≤ (kfac : ℝ) := Nat.cast_nonneg kfac
  have hpi_c : piLo * cLo ≤ Real.pi * c₀ :=
    mul_le_mul hpi hc hc_nn (le_trans hpi_nn hpi)
  have hkpic : (kfac : ℝ) * (piLo * cLo) ≤ (kfac : ℝ) * (Real.pi * c₀) :=
    mul_le_mul_of_nonneg_left hpi_c hkfac_nn
  have hx_le_x : (kfac : ℝ) * piLo * cLo * (u k.castSucc) ^ 2 ≤
      α * c₀ * (u k.castSucc) ^ 2 := by
    calc (kfac : ℝ) * piLo * cLo * (u k.castSucc) ^ 2
        = (kfac : ℝ) * (piLo * cLo) * (u k.castSucc) ^ 2 := by ring
      _ ≤ (kfac : ℝ) * (Real.pi * c₀) * (u k.castSucc) ^ 2 :=
          mul_le_mul_of_nonneg_right hkpic (sq_nonneg _)
      _ = α * c₀ * (u k.castSucc) ^ 2 := by rw [hα]; ring
  have hxlo_le_x : (b.xLo : ℝ) / (p10_6 : ℝ) ≤ α * c₀ * (u k.castSucc) ^ 2 :=
    le_trans hx_rat' hx_le_x
  have hxlo_nn : 0 ≤ (b.xLo : ℝ) / (p10_6 : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hp6pos.le)
  have hαnn : 0 ≤ α := by
    rw [hα]
    exact mul_nonneg (Nat.cast_nonneg kfac) Real.pi_pos.le
  have hc0nn : 0 ≤ c₀ := le_trans hc_nn hc
  have hx0 : 0 ≤ α * c₀ * (u k.castSucc) ^ 2 :=
    mul_nonneg (mul_nonneg hαnn hc0nn) (sq_nonneg _)
  have hT_raw := taylor10_le_of_nat_ble (Y := b.xLo) (lNum := b.lNum) hTChk
  have hT : (b.lNum : ℝ) / (p10_6 : ℝ) ≤
      ∑ i ∈ Finset.range 10, (((b.xLo : ℝ) / (p10_6 : ℝ) / (64 : ℝ)) ^ i /
        (i.factorial : ℝ)) := by
    have heq : (∑ i ∈ Finset.range 10,
        (((b.xLo : ℝ) / (p10_6 : ℝ) / (64 : ℝ)) ^ i / (i.factorial : ℝ))) =
        ∑ i ∈ Finset.range 10, (((b.xLo : ℝ) / (taylorM : ℝ)) ^ i / (i.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
      rw [div_div]
      congr 1
      rw [taylorM, p10_6]
      norm_num
    rw [heq]
    exact hT_raw
  have hLpos : 0 < (b.lNum : ℝ) / (p10_6 : ℝ) :=
    div_pos (by exact_mod_cast hlPos) (by exact_mod_cast hp6pos)
  have hEL := one_le_mul_of_pow10_check (lNum := b.lNum) (eNum := b.eNum) hPChk
  have hExp := exp_neg_le_of_lower_bound (x := α * c₀ * (u k.castSucc) ^ 2)
    (xlo := (b.xLo : ℝ) / (p10_6 : ℝ)) (L := (b.lNum : ℝ) / (p10_6 : ℝ))
    (E := (b.eNum : ℝ) / (p10_50 : ℝ)) (N := 64) (n := 10)
    (by norm_num) (by norm_num) hx0 hxlo_nn hxlo_le_x hT hLpos
    (by simpa [div_pow] using hEL)
  have hExp' : Real.exp (-α * c₀ * (u k.castSucc) ^ 2) ≤
      (b.eNum : ℝ) / (p10_50 : ℝ) := by
    have harg : -α * c₀ * (u k.castSucc) ^ 2 = -(α * c₀ * (u k.castSucc) ^ 2) := by ring
    rw [harg]
    exact hExp
  have hmul := mul_le_mul_of_nonneg_left hExp' (Nat.cast_nonneg b.mCeil)
  have hcast_mul : ((b.mCeil * b.eNum : Nat) : ℝ) / (p10_50 : ℝ) =
      (b.mCeil : ℝ) * ((b.eNum : ℝ) / (p10_50 : ℝ)) := by
    push_cast
    ring
  rw [hcast_mul]
  exact hmul

private lemma thetaTail_lt_of_abstract {S K : Nat} (hS : 2 ≤ S)
    (Λ : FullRankLattice S) {c₀ α : ℝ} (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀)
    (hα : 0 < α)
    (u : Fin (K + 1) → ℝ) (hu_strict : StrictMono u) (hu0 : u 0 = 1)
    (hu_prod : ∀ k : Fin K, u k.succ * (u k.succ - u k.castSucc) ≤ 1)
    (M : Fin K → ℝ)
    (hM : ∀ (k : Fin K) (C : Finset (Fin S → ℝ)),
      (∀ x ∈ C, ∑ i : Fin S, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin S, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k)
    (hB : BanaszczykTailBound)
    (hM_nonneg : ∀ k : Fin K, 0 ≤ M k)
    (sSumNum epsNum targetNum targetDen : Nat)
    (betaLo Eexp baseB epsB : ℝ)
    (hSsum : ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) ≤
      (sSumNum : ℝ) / (p10_50 : ℝ))
    (hβ_ge : betaLo ≤ α * (Real.sqrt c₀ * u (Fin.last K)) ^ 2 / (S : ℝ))
    (hβ_gt : (1 : ℝ) / 2 < betaLo)
    (hEexp : Real.exp (-(2 * betaLo - 1)) ≤ Eexp)
    (hbase : 2 * betaLo * Eexp ≤ baseB)
    (hpow : baseB ^ ((S : ℝ) / 2) ≤ epsB)
    (hepsB_lt : epsB < 1)
    (heps_def : epsB = (epsNum : ℝ) / (p10_50 : ℝ))
    (hepsNum_lt : epsNum < p10_50)
    (htarget_pos : 0 < targetDen)
    (hfinal : (sSumNum + epsNum) * targetDen < targetNum * (p10_50 - epsNum)) :
    thetaTail Λ α < (targetNum : ℝ) / (targetDen : ℝ) := by
  let β : ℝ := α * (Real.sqrt c₀ * u (Fin.last K)) ^ 2 / (S : ℝ)
  let ε : ℝ := (2 * β * Real.exp (1 - 2 * β)) ^ ((S : ℝ) / 2)
  have hβpos : (1 : ℝ) / 2 < β := lt_of_lt_of_le hβ_gt hβ_ge
  have hβnn : 0 ≤ β := le_of_lt (lt_trans (by norm_num) hβpos)
  have hbase_nn : 0 ≤ 2 * β * Real.exp (1 - 2 * β) := by positivity
  have hmono := two_mul_exp_one_sub_mono (le_of_lt hβ_gt) hβ_ge
  have hexp_eq : Real.exp (1 - 2 * betaLo) = Real.exp (-(2 * betaLo - 1)) := by
    congr 1
    ring
  have hbase_lo_le : 2 * β * Real.exp (1 - 2 * β) ≤
      2 * betaLo * Real.exp (1 - 2 * betaLo) := hmono
  have hbase_le_E : 2 * betaLo * Real.exp (1 - 2 * betaLo) ≤ 2 * betaLo * Eexp := by
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left hEexp (by linarith)
  have hbase_le_B : 2 * β * Real.exp (1 - 2 * β) ≤ baseB :=
    le_trans hbase_lo_le (le_trans hbase_le_E hbase)
  have hSexp_nonneg : (0 : ℝ) ≤ (S : ℝ) / 2 := by positivity
  have hε_le : ε ≤ epsB := by
    calc ε = (2 * β * Real.exp (1 - 2 * β)) ^ ((S : ℝ) / 2) := rfl
      _ ≤ baseB ^ ((S : ℝ) / 2) := Real.rpow_le_rpow hbase_nn hbase_le_B hSexp_nonneg
      _ ≤ epsB := hpow
  have hε_nn : 0 ≤ ε := Real.rpow_nonneg hbase_nn _
  have hε_lt : ε < 1 := lt_of_le_of_lt hε_le hepsB_lt
  have hbound := thetaTail_le_of_shell_bounds hS Λ hc₀ hmin hα K u hu_strict hu0 hu_prod
    M hM hB hβpos hε_lt
  have hSsum_nn : 0 ≤ ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hM_nonneg k) (Real.exp_nonneg _))
  have hratio := ratio_le_of_le hSsum_nn hSsum hε_nn hε_le hepsB_lt
  have hfinal_lt := final_total_lt (sSumNum := sSumNum) (epsNum := epsNum)
    (targetNum := targetNum) (targetDen := targetDen) hepsNum_lt htarget_pos hfinal
  rw [heps_def] at hratio
  exact lt_of_le_of_lt hbound (lt_of_le_of_lt hratio hfinal_lt)

/-! ### Part 3: Certified shell data and end-to-end regimes -/

private structure ShellSpec (S : Nat) where
  gNum : Nat
  gDen : Nat
  mNum : Nat
  mDen : Nat
  cert : ∃ (even : Bool) (Q : List Int) (scaleC : Nat) (cs : List Int),
    checkShellCert S gNum gDen even Q scaleC cs mNum mDen = true

private def specs_s40_siegel : List (ShellSpec 40) := [
  { gNum := 881, gDen := 1681,
    mNum := (Ms_s40_siegel.getD 0 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 0 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_00⟩ },
  { gNum := 241, gDen := 441,
    mNum := (Ms_s40_siegel.getD 1 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 1 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_01⟩ },
  { gNum := 1049, gDen := 1849,
    mNum := (Ms_s40_siegel.getD 2 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 2 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_02⟩ },
  { gNum := 71, gDen := 121,
    mNum := (Ms_s40_siegel.getD 3 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 3 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_03⟩ },
  { gNum := 49, gDen := 81,
    mNum := (Ms_s40_siegel.getD 4 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 4 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_04⟩ },
  { gNum := 329, gDen := 529,
    mNum := (Ms_s40_siegel.getD 5 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 5 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_05⟩ },
  { gNum := 1409, gDen := 2209,
    mNum := (Ms_s40_siegel.getD 6 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 6 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_06⟩ },
  { gNum := 47, gDen := 72,
    mNum := (Ms_s40_siegel.getD 7 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 7 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_07⟩ },
  { gNum := 1601, gDen := 2401,
    mNum := (Ms_s40_siegel.getD 8 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 8 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_08⟩ },
  { gNum := 17, gDen := 25,
    mNum := (Ms_s40_siegel.getD 9 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 9 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_09⟩ },
  { gNum := 1801, gDen := 2601,
    mNum := (Ms_s40_siegel.getD 10 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 10 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_10⟩ },
  { gNum := 119, gDen := 169,
    mNum := (Ms_s40_siegel.getD 11 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 11 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_11⟩ },
  { gNum := 2009, gDen := 2809,
    mNum := (Ms_s40_siegel.getD 12 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 12 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_12⟩ },
  { gNum := 529, gDen := 729,
    mNum := (Ms_s40_siegel.getD 13 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 13 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_13⟩ },
  { gNum := 89, gDen := 121,
    mNum := (Ms_s40_siegel.getD 14 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 14 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_14⟩ },
  { gNum := 73, gDen := 98,
    mNum := (Ms_s40_siegel.getD 15 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 15 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_15⟩ },
  { gNum := 2449, gDen := 3249,
    mNum := (Ms_s40_siegel.getD 16 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 16 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_16⟩ },
  { gNum := 641, gDen := 841,
    mNum := (Ms_s40_siegel.getD 17 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 17 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_17⟩ },
  { gNum := 2681, gDen := 3481,
    mNum := (Ms_s40_siegel.getD 18 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 18 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_18⟩ },
  { gNum := 7, gDen := 9,
    mNum := (Ms_s40_siegel.getD 19 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 19 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_19⟩ },
  { gNum := 2921, gDen := 3721,
    mNum := (Ms_s40_siegel.getD 20 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 20 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_20⟩ },
  { gNum := 761, gDen := 961,
    mNum := (Ms_s40_siegel.getD 21 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 21 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_21⟩ },
  { gNum := 3169, gDen := 3969,
    mNum := (Ms_s40_siegel.getD 22 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 22 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_22⟩ },
  { gNum := 103, gDen := 128,
    mNum := (Ms_s40_siegel.getD 23 (0, 1)).1,
    mDen := (Ms_s40_siegel.getD 23 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s40_siegel_23⟩ },
]

private def specs_s76 : List (ShellSpec 76) := [
  { gNum := 121969, gDen := 237169,
    mNum := (Ms_s76.getD 0 (0, 1)).1,
    mDen := (Ms_s76.getD 0 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_00⟩ },
  { gNum := 32209, gDen := 61009,
    mNum := (Ms_s76.getD 1 (0, 1)).1,
    mDen := (Ms_s76.getD 1 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_01⟩ },
  { gNum := 15089, gDen := 27889,
    mNum := (Ms_s76.getD 2 (0, 1)).1,
    mDen := (Ms_s76.getD 2 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_02⟩ },
  { gNum := 8929, gDen := 16129,
    mNum := (Ms_s76.getD 3 (0, 1)).1,
    mDen := (Ms_s76.getD 3 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_03⟩ },
  { gNum := 6001, gDen := 10609,
    mNum := (Ms_s76.getD 4 (0, 1)).1,
    mDen := (Ms_s76.getD 4 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_04⟩ },
  { gNum := 4369, gDen := 7569,
    mNum := (Ms_s76.getD 5 (0, 1)).1,
    mDen := (Ms_s76.getD 5 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_05⟩ },
  { gNum := 164641, gDen := 279841,
    mNum := (Ms_s76.getD 6 (0, 1)).1,
    mDen := (Ms_s76.getD 6 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_06⟩ },
  { gNum := 2689, gDen := 4489,
    mNum := (Ms_s76.getD 7 (0, 1)).1,
    mDen := (Ms_s76.getD 7 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_07⟩ },
  { gNum := 19961, gDen := 32761,
    mNum := (Ms_s76.getD 8 (0, 1)).1,
    mDen := (Ms_s76.getD 8 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_08⟩ },
  { gNum := 1873, gDen := 3025,
    mNum := (Ms_s76.getD 9 (0, 1)).1,
    mDen := (Ms_s76.getD 9 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_09⟩ },
  { gNum := 195049, gDen := 310249,
    mNum := (Ms_s76.getD 10 (0, 1)).1,
    mDen := (Ms_s76.getD 10 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_10⟩ },
  { gNum := 1409, gDen := 2209,
    mNum := (Ms_s76.getD 11 (0, 1)).1,
    mDen := (Ms_s76.getD 11 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_11⟩ },
  { gNum := 210841, gDen := 326041,
    mNum := (Ms_s76.getD 12 (0, 1)).1,
    mDen := (Ms_s76.getD 12 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_12⟩ },
  { gNum := 54721, gDen := 83521,
    mNum := (Ms_s76.getD 13 (0, 1)).1,
    mDen := (Ms_s76.getD 13 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_13⟩ },
  { gNum := 1009, gDen := 1521,
    mNum := (Ms_s76.getD 14 (0, 1)).1,
    mDen := (Ms_s76.getD 14 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_14⟩ },
  { gNum := 919, gDen := 1369,
    mNum := (Ms_s76.getD 15 (0, 1)).1,
    mDen := (Ms_s76.getD 15 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_15⟩ },
  { gNum := 243601, gDen := 358801,
    mNum := (Ms_s76.getD 16 (0, 1)).1,
    mDen := (Ms_s76.getD 16 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_16⟩ },
  { gNum := 7001, gDen := 10201,
    mNum := (Ms_s76.getD 17 (0, 1)).1,
    mDen := (Ms_s76.getD 17 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_17⟩ },
  { gNum := 260569, gDen := 375769,
    mNum := (Ms_s76.getD 18 (0, 1)).1,
    mDen := (Ms_s76.getD 18 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_18⟩ },
  { gNum := 673, gDen := 961,
    mNum := (Ms_s76.getD 19 (0, 1)).1,
    mDen := (Ms_s76.getD 19 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_19⟩ },
  { gNum := 30881, gDen := 43681,
    mNum := (Ms_s76.getD 20 (0, 1)).1,
    mDen := (Ms_s76.getD 20 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_20⟩ },
  { gNum := 71689, gDen := 100489,
    mNum := (Ms_s76.getD 21 (0, 1)).1,
    mDen := (Ms_s76.getD 21 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_21⟩ },
  { gNum := 295681, gDen := 410881,
    mNum := (Ms_s76.getD 22 (0, 1)).1,
    mDen := (Ms_s76.getD 22 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_22⟩ },
  { gNum := 529, gDen := 729,
    mNum := (Ms_s76.getD 23 (0, 1)).1,
    mDen := (Ms_s76.getD 23 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s76_23⟩ },
]

private def specs_s32_literal : List (ShellSpec 32) := [
  { gNum := 881, gDen := 1681,
    mNum := (Ms_s32_literal.getD 0 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 0 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_00⟩ },
  { gNum := 241, gDen := 441,
    mNum := (Ms_s32_literal.getD 1 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 1 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_01⟩ },
  { gNum := 1049, gDen := 1849,
    mNum := (Ms_s32_literal.getD 2 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 2 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_02⟩ },
  { gNum := 71, gDen := 121,
    mNum := (Ms_s32_literal.getD 3 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 3 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_03⟩ },
  { gNum := 49, gDen := 81,
    mNum := (Ms_s32_literal.getD 4 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 4 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_04⟩ },
  { gNum := 329, gDen := 529,
    mNum := (Ms_s32_literal.getD 5 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 5 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_05⟩ },
  { gNum := 1409, gDen := 2209,
    mNum := (Ms_s32_literal.getD 6 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 6 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_06⟩ },
  { gNum := 47, gDen := 72,
    mNum := (Ms_s32_literal.getD 7 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 7 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_07⟩ },
  { gNum := 1601, gDen := 2401,
    mNum := (Ms_s32_literal.getD 8 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 8 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_08⟩ },
  { gNum := 17, gDen := 25,
    mNum := (Ms_s32_literal.getD 9 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 9 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_09⟩ },
  { gNum := 1801, gDen := 2601,
    mNum := (Ms_s32_literal.getD 10 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 10 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_10⟩ },
  { gNum := 119, gDen := 169,
    mNum := (Ms_s32_literal.getD 11 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 11 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_11⟩ },
  { gNum := 2009, gDen := 2809,
    mNum := (Ms_s32_literal.getD 12 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 12 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_12⟩ },
  { gNum := 529, gDen := 729,
    mNum := (Ms_s32_literal.getD 13 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 13 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_13⟩ },
  { gNum := 89, gDen := 121,
    mNum := (Ms_s32_literal.getD 14 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 14 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_14⟩ },
  { gNum := 73, gDen := 98,
    mNum := (Ms_s32_literal.getD 15 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 15 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_15⟩ },
  { gNum := 2449, gDen := 3249,
    mNum := (Ms_s32_literal.getD 16 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 16 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_16⟩ },
  { gNum := 641, gDen := 841,
    mNum := (Ms_s32_literal.getD 17 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 17 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_17⟩ },
  { gNum := 2681, gDen := 3481,
    mNum := (Ms_s32_literal.getD 18 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 18 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_18⟩ },
  { gNum := 7, gDen := 9,
    mNum := (Ms_s32_literal.getD 19 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 19 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_19⟩ },
  { gNum := 2921, gDen := 3721,
    mNum := (Ms_s32_literal.getD 20 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 20 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_20⟩ },
  { gNum := 761, gDen := 961,
    mNum := (Ms_s32_literal.getD 21 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 21 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_21⟩ },
  { gNum := 3169, gDen := 3969,
    mNum := (Ms_s32_literal.getD 22 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 22 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_22⟩ },
  { gNum := 103, gDen := 128,
    mNum := (Ms_s32_literal.getD 23 (0, 1)).1,
    mDen := (Ms_s32_literal.getD 23 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s32_literal_23⟩ },
]

private def specs_s11_literal : List (ShellSpec 11) := [
  { gNum := 161, gDen := 289,
    mNum := (Ms_s11_literal.getD 0 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 0 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_00⟩ },
  { gNum := 49, gDen := 81,
    mNum := (Ms_s11_literal.getD 1 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 1 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_01⟩ },
  { gNum := 233, gDen := 361,
    mNum := (Ms_s11_literal.getD 2 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 2 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_02⟩ },
  { gNum := 17, gDen := 25,
    mNum := (Ms_s11_literal.getD 3 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 3 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_03⟩ },
  { gNum := 313, gDen := 441,
    mNum := (Ms_s11_literal.getD 4 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 4 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_04⟩ },
  { gNum := 89, gDen := 121,
    mNum := (Ms_s11_literal.getD 5 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 5 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_05⟩ },
  { gNum := 401, gDen := 529,
    mNum := (Ms_s11_literal.getD 6 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 6 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_06⟩ },
  { gNum := 7, gDen := 9,
    mNum := (Ms_s11_literal.getD 7 (0, 1)).1,
    mDen := (Ms_s11_literal.getD 7 (0, 1)).2,
    cert := ⟨_, _, _, _, cert_s11_literal_07⟩ },
]

private lemma rat_eq_sep_of_cross {gNum gDen U D : Nat}
    (hD : 0 < D) (hg : 0 < gDen) (hU : 0 < U)
    (hU2 : D * D ≤ 2 * U * U)
    (hcross : gNum * (2 * U * U) = gDen * (2 * U * U - D * D)) :
    (gNum : ℝ) / (gDen : ℝ) =
      1 - 1 / (2 * ((U : ℝ) / (D : ℝ)) ^ 2) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hgR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hg
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hsubcast : ((2 * U * U - D * D : Nat) : ℝ) =
      2 * (U : ℝ) ^ 2 - (D : ℝ) ^ 2 := by
    rw [Nat.cast_sub hU2]
    push_cast
    ring
  have hcrossR : (gNum : ℝ) * (2 * (U : ℝ) ^ 2) =
      (gDen : ℝ) * (2 * (U : ℝ) ^ 2 - (D : ℝ) ^ 2) := by
    have hcast : ((gNum * (2 * U * U) : Nat) : ℝ) =
        ((gDen * (2 * U * U - D * D) : Nat) : ℝ) := by
      exact_mod_cast hcross
    push_cast at hcast
    rw [hsubcast] at hcast
    simpa [mul_comm, mul_left_comm, mul_assoc, pow_two] using hcast
  have hRHS : 1 - 1 / (2 * ((U : ℝ) / (D : ℝ)) ^ 2) =
      (2 * (U : ℝ) ^ 2 - (D : ℝ) ^ 2) / (2 * (U : ℝ) ^ 2) := by
    field_simp [hDR.ne', hUR.ne']
  rw [hRHS, div_eq_div_iff hgR.ne' (by positivity)]
  simpa [mul_comm] using hcrossR

private def checkSepList {S : Nat} (stepNum stepDen : Nat) :
    Nat → List (ShellSpec S) → Bool
  | _, [] => true
  | k, s :: rest =>
      let U := stepDen + stepNum * (k + 1)
      Nat.ble 1 s.gDen &&
      Nat.ble (stepDen * stepDen) (2 * U * U) &&
      Nat.beq (s.gNum * (2 * U * U)) (s.gDen * (2 * U * U - stepDen * stepDen)) &&
      checkSepList stepNum stepDen (k + 1) rest

private lemma checkSepList_sound {S : Nat} (stepNum stepDen : Nat) :
    ∀ (k : Nat) (l : List (ShellSpec S)),
      checkSepList stepNum stepDen k l = true →
      ∀ j (hj : j < l.length),
        0 < (l[j]'hj).gDen ∧
        stepDen * stepDen ≤
          2 * (stepDen + stepNum * (k + j + 1)) * (stepDen + stepNum * (k + j + 1)) ∧
        (l[j]'hj).gNum *
            (2 * (stepDen + stepNum * (k + j + 1)) * (stepDen + stepNum * (k + j + 1))) =
          (l[j]'hj).gDen *
            (2 * (stepDen + stepNum * (k + j + 1)) * (stepDen + stepNum * (k + j + 1)) -
              stepDen * stepDen) := by
  intro k l
  induction l generalizing k with
  | nil =>
      intro h j hj
      simp at hj
  | cons s t ih =>
      intro h j hj
      simp only [checkSepList, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [Nat.ble_eq] at h1 h2
      have h3' : s.gNum * (2 * (stepDen + stepNum * (k + 1)) *
          (stepDen + stepNum * (k + 1))) =
          s.gDen * (2 * (stepDen + stepNum * (k + 1)) *
            (stepDen + stepNum * (k + 1)) - stepDen * stepDen) :=
        Nat.eq_of_beq_eq_true h3
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨by omega, ?_, ?_⟩
          · simpa using h2
          · simpa using h3'
      | succ j' =>
          have hj' : j' < t.length := by simpa using hj
          have hstep := ih (k + 1) h4 j' hj'
          have hidx : k + (j' + 1) + 1 = k + 1 + j' + 1 := by omega
          simp only [List.getElem_cons_succ]
          simpa [hidx] using hstep

private def shellU (stepNum stepDen K : Nat) (j : Fin (K + 1)) : ℝ :=
  ((stepDen + stepNum * j.val : Nat) : ℝ) / (stepDen : ℝ)

private lemma shellU_zero (stepNum stepDen K : Nat) (hD : 0 < stepDen) :
    shellU stepNum stepDen K 0 = 1 := by
  have hDne : ((stepDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [shellU, hDne]

private lemma shellU_last (stepNum stepDen K : Nat) :
    shellU stepNum stepDen K (Fin.last K) =
      ((stepDen + stepNum * K : Nat) : ℝ) / (stepDen : ℝ) := by
  simp [shellU]

private lemma shellU_strictMono (stepNum stepDen K : Nat)
    (hstepNum : 0 < stepNum) (hstepDen : 0 < stepDen) :
    StrictMono (shellU stepNum stepDen K) := by
  intro a b hab
  dsimp [shellU]
  have hval : a.val < b.val := hab
  have hnumNat : stepDen + stepNum * a.val < stepDen + stepNum * b.val := by
    have hmul : stepNum * a.val < stepNum * b.val :=
      Nat.mul_lt_mul_of_pos_left hval hstepNum
    omega
  have hnumR : ((stepDen + stepNum * a.val : Nat) : ℝ) <
      ((stepDen + stepNum * b.val : Nat) : ℝ) := by exact_mod_cast hnumNat
  exact div_lt_div_of_pos_right hnumR (by exact_mod_cast hstepDen)

private lemma shellU_prod_le (stepNum stepDen K : Nat)
    (hstepDen : 0 < stepDen)
    (hstepProd : stepNum * (stepDen + stepNum * K) ≤ stepDen * stepDen) :
    ∀ k : Fin K, shellU stepNum stepDen K k.succ *
      (shellU stepNum stepDen K k.succ - shellU stepNum stepDen K k.castSucc) ≤ 1 := by
  intro k
  have hk : k.val + 1 ≤ K := Nat.succ_le_of_lt k.isLt
  have hUk : stepDen + stepNum * (k.val + 1) ≤ stepDen + stepNum * K := by
    have hm := Nat.mul_le_mul_left stepNum hk
    omega
  have hprodNat : stepNum * (stepDen + stepNum * (k.val + 1)) ≤ stepDen * stepDen := by
    have h1 : stepNum * (stepDen + stepNum * (k.val + 1)) ≤
        stepNum * (stepDen + stepNum * K) := Nat.mul_le_mul_left stepNum hUk
    omega
  have hDne : ((stepDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hstepDen.ne'
  have hdiff : shellU stepNum stepDen K k.succ -
      shellU stepNum stepDen K k.castSucc = (stepNum : ℝ) / (stepDen : ℝ) := by
    dsimp [shellU]
    push_cast
    field_simp [hDne]
    ring
  rw [hdiff]
  have hprodR : ((stepDen + stepNum * (k.val + 1) : Nat) : ℝ) * (stepNum : ℝ) ≤
      (stepDen : ℝ) ^ 2 := by
    have hcast : ((stepNum * (stepDen + stepNum * (k.val + 1)) : Nat) : ℝ) ≤
        ((stepDen * stepDen : Nat) : ℝ) := by exact_mod_cast hprodNat
    push_cast at hcast
    simpa [mul_comm, mul_left_comm, mul_assoc, pow_two] using hcast
  have hcalc : shellU stepNum stepDen K k.succ * ((stepNum : ℝ) / (stepDen : ℝ)) =
      (((stepDen + stepNum * (k.val + 1) : Nat) : ℝ) * (stepNum : ℝ)) /
        (stepDen : ℝ) ^ 2 := by
    dsimp [shellU]
    rw [div_mul_div_comm]
    ring
  rw [hcalc, div_le_one (by positivity)]
  exact hprodR

private lemma map_getD_eq {S : Nat} (l : List (ShellSpec S)) (j : Nat)
    (hj : j < l.length) :
    (l.map (fun s => (s.mNum, s.mDen))).getD j (0, 1) =
      ((l[j]'hj).mNum, (l[j]'hj).mDen) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
      cases j with
      | zero => rfl
      | succ j' =>
          have hj' : j' < t.length := by simpa using hj
          simp only [List.map_cons, List.getD_cons_succ, List.getElem_cons_succ]
          exact ih j' hj'

private lemma card_le_of_spec {S : Nat} (hS : 2 ≤ S) (spec : ShellSpec S)
    (C : Finset (Fin S → ℝ))
    (hunit : ∀ x ∈ C, ∑ i : Fin S, (x i) ^ 2 = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∑ i : Fin S, x i * y i ≤ (spec.gNum : ℝ) / (spec.gDen : ℝ)) :
    (C.card : ℝ) ≤ (spec.mNum : ℝ) / (spec.mDen : ℝ) := by
  obtain ⟨even, Q, scaleC, cs, hcheck⟩ := spec.cert
  exact delsarte_bound_of_checkShellCert hS hcheck C hunit hsep

private lemma beta_ge_of_nat_check {S K kfac piNum piDen cNum cDen stepNum stepDen betaNum : Nat}
    {c₀ α uLast : ℝ}
    (hS : 0 < S) (hc₀ : 0 < c₀)
    (hpiDen : 0 < piDen) (hcDen : 0 < cDen) (hstepDen : 0 < stepDen)
    (huLast : uLast = ((stepDen + stepNum * K : Nat) : ℝ) / (stepDen : ℝ))
    (hcheck : betaNum * S * piDen * cDen * stepDen * stepDen ≤
      p10_6 * kfac * piNum * cNum *
        (stepDen + stepNum * K) * (stepDen + stepNum * K))
    (hpiLo : (piNum : ℝ) / (piDen : ℝ) ≤ Real.pi)
    (hcLo : (cNum : ℝ) / (cDen : ℝ) ≤ c₀)
    (hpi_nn : 0 ≤ (piNum : ℝ) / (piDen : ℝ))
    (hc_nn : 0 ≤ (cNum : ℝ) / (cDen : ℝ))
    (hαdef : α = (kfac : ℝ) * Real.pi) :
    (betaNum : ℝ) / (p10_6 : ℝ) ≤ α * (Real.sqrt c₀ * uLast) ^ 2 / (S : ℝ) := by
  have hp6Nat : 0 < p10_6 := by norm_num [p10_6]
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hqNat : 0 < S * piDen * cDen * stepDen * stepDen :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS hpiDen) hcDen) hstepDen) hstepDen
  have hrat : (betaNum : ℝ) / (p10_6 : ℝ) ≤
      ((kfac * piNum * cNum * (stepDen + stepNum * K) * (stepDen + stepNum * K) : Nat) : ℝ) /
        ((S * piDen * cDen * stepDen * stepDen : Nat) : ℝ) := by
    apply rat_div_le_of_mul_le hp6Nat hqNat
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hcheck
  have hAeq : ((kfac * piNum * cNum * (stepDen + stepNum * K) *
        (stepDen + stepNum * K) : Nat) : ℝ) /
        ((S * piDen * cDen * stepDen * stepDen : Nat) : ℝ) =
      (kfac : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) *
        uLast ^ 2 / (S : ℝ) := by
    have hpiDenR : ((piDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hpiDen.ne'
    have hcDenR : ((cDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hcDen.ne'
    have hstepR : ((stepDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hstepDen.ne'
    have hSRne : ((S : Nat) : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [huLast]
    push_cast
    field_simp [hpiDenR, hcDenR, hstepR, hSRne]
  have hpi_c : ((piNum : ℝ) / (piDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ≤
      Real.pi * c₀ :=
    mul_le_mul hpiLo hcLo hc_nn (le_trans hpi_nn hpiLo)
  have hkfac_nn : (0 : ℝ) ≤ (kfac : ℝ) := Nat.cast_nonneg kfac
  have hnum_le : (kfac : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) * uLast ^ 2 ≤
      (kfac : ℝ) * Real.pi * c₀ * uLast ^ 2 := by
    calc (kfac : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) * uLast ^ 2
        = (kfac : ℝ) * (((piNum : ℝ) / (piDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ))) *
            uLast ^ 2 := by ring
      _ ≤ (kfac : ℝ) * (Real.pi * c₀) * uLast ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_c hkfac_nn) (sq_nonneg _)
      _ = (kfac : ℝ) * Real.pi * c₀ * uLast ^ 2 := by ring
  have hdiv := div_le_div_of_nonneg_right hnum_le hSR.le
  calc (betaNum : ℝ) / (p10_6 : ℝ)
      ≤ (kfac : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) *
          uLast ^ 2 / (S : ℝ) := by
        rw [hAeq] at hrat
        exact hrat
    _ ≤ (kfac : ℝ) * Real.pi * c₀ * uLast ^ 2 / (S : ℝ) := hdiv
    _ = α * (Real.sqrt c₀ * uLast) ^ 2 / (S : ℝ) := by
        rw [hαdef, mul_pow, Real.sq_sqrt (le_of_lt hc₀)]
        ring

private lemma exp_neg_beta_le_of_nat_checks {N betaNum lEps eEps : Nat}
    (hN : N = 64)
    (hbetaGt : p10_6 < 2 * betaNum)
    (hlPos : 0 < lEps)
    (hT : lEps * taylorLhsCoeff ≤
      p10_6 * taylorScaled10 (2 * betaNum - p10_6) taylorM)
    (hP : p10_50 * p10_6 ^ N ≤ eEps * lEps ^ N) :
    Real.exp (-(2 * ((betaNum : ℝ) / (p10_6 : ℝ)) - 1)) ≤ (eEps : ℝ) / (p10_50 : ℝ) := by
  let Y : Nat := 2 * betaNum - p10_6
  have hYcast : (Y : ℝ) = 2 * (betaNum : ℝ) - (p10_6 : ℝ) := by
    dsimp [Y]
    rw [Nat.cast_sub (le_of_lt hbetaGt)]
    push_cast
    ring
  have hp6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have hxeq : 2 * ((betaNum : ℝ) / (p10_6 : ℝ)) - 1 = (Y : ℝ) / (p10_6 : ℝ) := by
    rw [hYcast]
    field_simp [hp6.ne']
  have hx0 : 0 ≤ (Y : ℝ) / (p10_6 : ℝ) := by
    rw [← hxeq]
    have hhalf : (1 : ℝ) / 2 < (betaNum : ℝ) / (p10_6 : ℝ) := by
      rw [lt_div_iff₀ hp6]
      have h : (p10_6 : ℝ) < 2 * (betaNum : ℝ) := by exact_mod_cast hbetaGt
      linarith
    linarith
  have hlR : 0 < (lEps : ℝ) / (p10_6 : ℝ) :=
    div_pos (by exact_mod_cast hlPos) hp6
  have hT64 : (lEps : ℝ) / (p10_6 : ℝ) ≤
      ∑ i ∈ Finset.range 10, ((((Y : ℝ) / (p10_6 : ℝ)) / (64 : ℝ)) ^ i /
        (i.factorial : ℝ)) := by
    have hraw := taylor10_le_of_nat_ble (Y := Y) (lNum := lEps) hT
    have heq : (∑ i ∈ Finset.range 10,
        ((((Y : ℝ) / (p10_6 : ℝ)) / (64 : ℝ)) ^ i / (i.factorial : ℝ))) =
        ∑ i ∈ Finset.range 10, (((Y : ℝ) / (taylorM : ℝ)) ^ i /
          (i.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      congr 2
      have hb : ((Y : ℝ) / (p10_6 : ℝ)) / (64 : ℝ) = (Y : ℝ) / (taylorM : ℝ) := by
        have htm : (taylorM : ℝ) = (p10_6 : ℝ) * 64 := by norm_num [taylorM, p10_6]
        rw [htm, div_div]
      rw [hb]
    rw [heq]
    exact hraw
  have hT' : (lEps : ℝ) / (p10_6 : ℝ) ≤
      ∑ i ∈ Finset.range 10, ((((Y : ℝ) / (p10_6 : ℝ)) / ((N : Nat) : ℝ)) ^ i /
        (i.factorial : ℝ)) := by
    rw [hN]
    exact hT64
  have hEL : 1 ≤ ((eEps : ℝ) / (p10_50 : ℝ)) *
      (((lEps : ℝ) / (p10_6 : ℝ)) ^ N) := by
    have h := one_le_mul_of_pow10_check (N := N) (lNum := lEps) (eNum := eEps) hP
    simpa [div_pow] using h
  have hres := exp_neg_le_of_lower_bound (x := (Y : ℝ) / (p10_6 : ℝ))
    (xlo := (Y : ℝ) / (p10_6 : ℝ)) (L := (lEps : ℝ) / (p10_6 : ℝ))
    (E := (eEps : ℝ) / (p10_50 : ℝ)) (N := N) (n := 10)
    (by omega) (by norm_num) hx0 hx0 (le_refl _) hT' hlR hEL
  rw [← hxeq] at hres
  exact hres

private lemma rpow_half_even_le {baseNum epsNum half : Nat}
    (h : baseNum ^ half * p10_50 ≤ epsNum * p10_6 ^ half) :
    ((baseNum : ℝ) / (p10_6 : ℝ)) ^ (((2 * half : Nat) : ℝ) / 2) ≤
      (epsNum : ℝ) / (p10_50 : ℝ) := by
  have hp6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have hp50 : (0 : ℝ) < (p10_50 : ℝ) := by norm_num [p10_50]
  have hexp : (((2 * half : Nat) : ℝ) / 2) = (half : ℝ) := by
    push_cast
    field_simp
  rw [hexp, Real.rpow_natCast]
  have hcast : (baseNum : ℝ) ^ half * (p10_50 : ℝ) ≤
      (epsNum : ℝ) * (p10_6 : ℝ) ^ half := by
    have hh : ((baseNum ^ half * p10_50 : Nat) : ℝ) ≤
        ((epsNum * p10_6 ^ half : Nat) : ℝ) := by exact_mod_cast h
    push_cast at hh
    exact hh
  rw [div_pow, div_le_div_iff₀ (pow_pos hp6 half) hp50]
  exact hcast

private lemma rpow_eleven_half_le {baseNum epsNum r : Nat}
    (hr : baseNum * p10_6 ≤ r * r)
    (h : r ^ 11 * p10_50 ≤ epsNum * p10_6 ^ 11) :
    ((baseNum : ℝ) / (p10_6 : ℝ)) ^ (((11 : Nat) : ℝ) / 2) ≤
      (epsNum : ℝ) / (p10_50 : ℝ) := by
  have hp6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have hp50 : (0 : ℝ) < (p10_50 : ℝ) := by norm_num [p10_50]
  let B : ℝ := (baseNum : ℝ) / (p10_6 : ℝ)
  have hBnn : 0 ≤ B := by dsimp [B]; positivity
  have hrR : (baseNum : ℝ) * (p10_6 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hc : ((baseNum * p10_6 : Nat) : ℝ) ≤ ((r * r : Nat) : ℝ) := by exact_mod_cast hr
    push_cast at hc
    nlinarith
  have hsqrt_le : Real.sqrt B ≤ (r : ℝ) / (p10_6 : ℝ) := by
    have hsq : (Real.sqrt B) ^ 2 ≤ ((r : ℝ) / (p10_6 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hBnn, div_pow]
      have hB : B = ((baseNum : ℝ) * (p10_6 : ℝ)) / (p10_6 : ℝ) ^ 2 := by
        dsimp [B]
        field_simp [hp6.ne']
      rw [hB]
      exact div_le_div_of_nonneg_right hrR (by positivity)
    nlinarith [Real.sqrt_nonneg B, div_nonneg (Nat.cast_nonneg r) hp6.le, hsq]
  have hbasepow : B ^ ((11 : ℝ) / 2) = (Real.sqrt B) ^ 11 := by
    calc B ^ ((11 : ℝ) / 2) = B ^ ((1 / 2) * 11) := by norm_num
      _ = (B ^ (1 / 2)) ^ 11 := Real.rpow_mul hBnn (1 / 2) 11
      _ = (Real.sqrt B) ^ 11 := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_natCast (B ^ (1 / 2) : ℝ) 11
  have hexp : (((11 : Nat) : ℝ) / 2) = (11 : ℝ) / 2 := by norm_num
  rw [hexp]
  change B ^ ((11 : ℝ) / 2) ≤ (epsNum : ℝ) / (p10_50 : ℝ)
  rw [hbasepow]
  have hpowle : (Real.sqrt B) ^ 11 ≤ ((r : ℝ) / (p10_6 : ℝ)) ^ 11 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg B) hsqrt_le 11
  have hcast : ((r : ℝ) / (p10_6 : ℝ)) ^ 11 = (r : ℝ) ^ 11 / (p10_6 : ℝ) ^ 11 := by
    rw [div_pow]
  rw [hcast] at hpowle
  have hfinal : (r : ℝ) ^ 11 / (p10_6 : ℝ) ^ 11 ≤ (epsNum : ℝ) / (p10_50 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp50]
    have hc : ((r ^ 11 * p10_50 : Nat) : ℝ) ≤ ((epsNum * p10_6 ^ 11 : Nat) : ℝ) := by
      exact_mod_cast h
    push_cast at hc
    exact hc
  exact le_trans hpowle hfinal

private lemma nat_div_lt_of_mul_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : (a : ℝ) / (b : ℝ) < (c : ℝ) / (d : ℝ) := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast h

private theorem thetaTail_lt_of_regime
    {S K N : Nat} (hS : 2 ≤ S)
    (Λ : FullRankLattice S) {c₀ α : ℝ}
    (hc₀ : 0 < c₀) (hmin : HasMinSqNorm Λ c₀) (hαpos : 0 < α)
    (kfac piNum piDen cNum cDen stepNum stepDen : Nat)
    (specs : List (ShellSpec S)) (bs : List ShellBound)
    (hspecLen : specs.length = K) (hbsLen : bs.length = K)
    (hstepNum : 0 < stepNum) (hstepDen : 0 < stepDen)
    (hstepProd : stepNum * (stepDen + stepNum * K) ≤ stepDen * stepDen)
    (hpiLo : (piNum : ℝ) / (piDen : ℝ) ≤ Real.pi)
    (hcLo : (cNum : ℝ) / (cDen : ℝ) ≤ c₀)
    (hpi_nn : 0 ≤ (piNum : ℝ) / (piDen : ℝ))
    (hc_nn : 0 ≤ (cNum : ℝ) / (cDen : ℝ))
    (hpiDen : 0 < piDen) (hcDen : 0 < cDen)
    (hαdef : α = (kfac : ℝ) * Real.pi)
    (hsepCheck : checkSepList stepNum stepDen 0 specs = true)
    (hboundsCheck : checkBoundsList kfac piNum piDen cNum cDen stepNum stepDen 0
        (specs.map (fun s => (s.mNum, s.mDen))) bs = true)
    (hB : BanaszczykTailBound)
    (betaNum eEps lEps baseNum epsNum targetNum targetDen : Nat)
    (hN : N = 64)
    (hbetaGt : p10_6 < 2 * betaNum)
    (hbetaNat : betaNum * S * piDen * cDen * stepDen * stepDen ≤
      p10_6 * kfac * piNum * cNum *
        (stepDen + stepNum * K) * (stepDen + stepNum * K))
    (hlEpsPos : 0 < lEps)
    (hTeps : lEps * taylorLhsCoeff ≤
      p10_6 * taylorScaled10 (2 * betaNum - p10_6) taylorM)
    (hPeps : p10_50 * p10_6 ^ N ≤ eEps * lEps ^ N)
    (hbaseNat : 2 * betaNum * eEps ≤ baseNum * p10_50)
    (hpow : ((baseNum : ℝ) / (p10_6 : ℝ)) ^ ((S : ℝ) / 2) ≤
      (epsNum : ℝ) / (p10_50 : ℝ))
    (hepsNumLt : epsNum < p10_50)
    (htargetPos : 0 < targetDen)
    (hfinalNat : ((bs.map (fun b => b.mCeil * b.eNum)).sum + epsNum) * targetDen <
      targetNum * (p10_50 - epsNum)) :
    thetaTail Λ α < (targetNum : ℝ) / (targetDen : ℝ) := by
  let u : Fin (K + 1) → ℝ := shellU stepNum stepDen K
  have hu_strict : StrictMono u := shellU_strictMono stepNum stepDen K hstepNum hstepDen
  have hu0 : u 0 = 1 := shellU_zero stepNum stepDen K hstepDen
  have hu_prod : ∀ k : Fin K,
      u k.succ * (u k.succ - u k.castSucc) ≤ 1 :=
    shellU_prod_le stepNum stepDen K hstepDen hstepProd
  let Ms : List (Nat × Nat) := specs.map (fun s => (s.mNum, s.mDen))
  let M : Fin K → ℝ := fun k =>
    ((Ms.getD k.val (0, 1)).1 : ℝ) / ((Ms.getD k.val (0, 1)).2 : ℝ)
  let sSum : Nat := (bs.map (fun b => b.mCeil * b.eNum)).sum
  have hMsLen : Ms.length = K := by
    dsimp [Ms]
    rw [List.length_map, hspecLen]
  obtain ⟨hMsBsLen, hOK⟩ :=
    checkBoundsList_sound kfac piNum piDen cNum cDen stepNum stepDen 0 Ms bs hboundsCheck
  have hM : ∀ (k : Fin K) (C : Finset (Fin S → ℝ)),
      (∀ x ∈ C, ∑ i : Fin S, (x i) ^ 2 = 1) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∑ i : Fin S, x i * y i ≤ 1 - 1 / (2 * (u k.succ) ^ 2)) →
      (C.card : ℝ) ≤ M k := by
    intro k C hunit hsepC
    have hklen : k.val < specs.length := by omega
    let spec : ShellSpec S := specs[k.val]'hklen
    have hkMs : k.val < Ms.length := by omega
    have hmsEq : Ms.getD k.val (0, 1) = (spec.mNum, spec.mDen) := by
      dsimp [Ms]
      exact map_getD_eq specs k.val hklen
    have hSepK := checkSepList_sound stepNum stepDen 0 specs hsepCheck k.val hklen
    obtain ⟨hgDenPos, hU2le, hcross⟩ := hSepK
    have hUpos : 0 < stepDen + stepNum * (0 + k.val + 1) := by omega
    have hUeq : stepDen + stepNum * (0 + k.val + 1) =
        stepDen + stepNum * (k.succ).val := by simp
    have hsepEq : (spec.gNum : ℝ) / (spec.gDen : ℝ) =
        1 - 1 / (2 * (u k.succ) ^ 2) := by
      have h := rat_eq_sep_of_cross (gNum := spec.gNum) (gDen := spec.gDen)
        (U := stepDen + stepNum * (0 + k.val + 1)) (D := stepDen)
        hstepDen hgDenPos hUpos hU2le hcross
      have huks : u k.succ =
          ((stepDen + stepNum * (0 + k.val + 1) : Nat) : ℝ) / (stepDen : ℝ) := by
        dsimp [u, shellU]
        rw [hUeq]
        rfl
      rw [huks]
      exact h
    have hbound : (C.card : ℝ) ≤ (spec.mNum : ℝ) / (spec.mDen : ℝ) := by
      apply card_le_of_spec hS spec C hunit
      intro x hx y hy hne
      have h := hsepC x hx y hy hne
      rw [hsepEq]
      exact h
    have hMk : M k = (spec.mNum : ℝ) / (spec.mDen : ℝ) := by
      dsimp [M]
      rw [hmsEq]
    rw [hMk]
    exact hbound
  have hM_nonneg : ∀ k : Fin K, 0 ≤ M k := by
    intro k
    have hkMs : k.val < Ms.length := by omega
    have hOKk := hOK k.val hkMs
    obtain ⟨hmDen, _hmLe, _hl, _he, _hx, _hT, _hP⟩ := hOKk
    dsimp [M]
    exact div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hmDen.le)
  have hSsum : ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) ≤
      (sSum : ℝ) / (p10_50 : ℝ) := by
    have hterm : ∀ k : Fin K,
        M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2) ≤
          (((bs.getD k.val default).mCeil * (bs.getD k.val default).eNum : Nat) : ℝ) /
            (p10_50 : ℝ) := by
      intro k
      have hkMs : k.val < Ms.length := by omega
      have hOKk : SingleBoundOK kfac piNum piDen cNum cDen stepNum stepDen k.val
          (Ms.getD k.val (0, 1)) (bs.getD k.val default) := by
        simpa using hOK k.val hkMs
      have hOKkCopy := hOKk
      obtain ⟨hmDen, hmLe, _hl, _he, _hx, _hT, _hP⟩ := hOKkCopy
      have hmDenR : (0 : ℝ) < ((Ms.getD k.val (0, 1)).2 : ℝ) := by
        exact_mod_cast hmDen
      have hMle : M k ≤ ((bs.getD k.val default).mCeil : ℝ) := by
        dsimp [M]
        rw [div_le_iff₀ hmDenR]
        have hcast : (((Ms.getD k.val (0, 1)).1 : Nat) : ℝ) ≤
            ((((Ms.getD k.val (0, 1)).2 * (bs.getD k.val default).mCeil : Nat)) : ℝ) := by
          exact_mod_cast hmLe
        push_cast at hcast
        simpa [mul_comm] using hcast
      have hterm1 := mul_le_mul_of_nonneg_right hMle
        (Real.exp_nonneg (-α * c₀ * (u k.castSucc) ^ 2))
      have hterm2 := shell_term_le (K := K) (u := u) (α := α) (c₀ := c₀)
        (piLo := (piNum : ℝ) / (piDen : ℝ)) (cLo := (cNum : ℝ) / (cDen : ℝ))
        (kfac := kfac) (piNum := piNum) (piDen := piDen) (cNum := cNum) (cDen := cDen)
        (stepNum := stepNum) (stepDen := stepDen)
        hαdef rfl rfl hpiLo hcLo hpi_nn hc_nn hpiDen hcDen hstepDen
        (fun _ => rfl) hOKk
      exact le_trans hterm1 hterm2
    calc ∑ k : Fin K, M k * Real.exp (-α * c₀ * (u k.castSucc) ^ 2)
        ≤ ∑ k : Fin K, (((bs.getD k.val default).mCeil *
            (bs.getD k.val default).eNum : Nat) : ℝ) / (p10_50 : ℝ) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = (sSum : ℝ) / (p10_50 : ℝ) := by
          have hsum := sum_fin_getD_eq_sum_map (K := K) bs hbsLen
            (fun b => b.mCeil * b.eNum)
          rw [show sSum = (bs.map (fun b => b.mCeil * b.eNum)).sum from rfl]
          rw [← hsum]
          push_cast
          rw [Finset.sum_div]
  have hβ_ge : (betaNum : ℝ) / (p10_6 : ℝ) ≤
      α * (Real.sqrt c₀ * u (Fin.last K)) ^ 2 / (S : ℝ) := by
    have hlast : u (Fin.last K) =
        ((stepDen + stepNum * K : Nat) : ℝ) / (stepDen : ℝ) := by
      dsimp [u]
      exact shellU_last stepNum stepDen K
    exact beta_ge_of_nat_check (S := S) (K := K) (kfac := kfac) (piNum := piNum)
      (piDen := piDen) (cNum := cNum) (cDen := cDen) (stepNum := stepNum)
      (stepDen := stepDen) (betaNum := betaNum) (c₀ := c₀) (α := α)
      (uLast := u (Fin.last K)) (by omega) hc₀ hpiDen hcDen hstepDen hlast
      hbetaNat hpiLo hcLo hpi_nn hc_nn hαdef
  have hp6 : (0 : ℝ) < (p10_6 : ℝ) := by norm_num [p10_6]
  have hp50 : (0 : ℝ) < (p10_50 : ℝ) := by norm_num [p10_50]
  have hβ_gt : (1 : ℝ) / 2 < (betaNum : ℝ) / (p10_6 : ℝ) := by
    rw [lt_div_iff₀ hp6]
    have h : (p10_6 : ℝ) < 2 * (betaNum : ℝ) := by exact_mod_cast hbetaGt
    linarith
  have hEexp : Real.exp (-(2 * ((betaNum : ℝ) / (p10_6 : ℝ)) - 1)) ≤
      (eEps : ℝ) / (p10_50 : ℝ) :=
    exp_neg_beta_le_of_nat_checks (N := N) hN hbetaGt hlEpsPos hTeps hPeps
  have hbaseR : 2 * ((betaNum : ℝ) / (p10_6 : ℝ)) * ((eEps : ℝ) / (p10_50 : ℝ)) ≤
      (baseNum : ℝ) / (p10_6 : ℝ) := by
    have hcast : 2 * (betaNum : ℝ) * (eEps : ℝ) ≤ (baseNum : ℝ) * (p10_50 : ℝ) := by
      have h : ((2 * betaNum * eEps : Nat) : ℝ) ≤
          ((baseNum * p10_50 : Nat) : ℝ) := by exact_mod_cast hbaseNat
      push_cast at h
      simpa [mul_assoc] using h
    have h1 : (2 * (betaNum : ℝ) * (eEps : ℝ)) /
        ((p10_6 : ℝ) * (p10_50 : ℝ)) ≤
        ((baseNum : ℝ) * (p10_50 : ℝ)) / ((p10_6 : ℝ) * (p10_50 : ℝ)) :=
      div_le_div_of_nonneg_right hcast (by positivity)
    calc 2 * ((betaNum : ℝ) / (p10_6 : ℝ)) * ((eEps : ℝ) / (p10_50 : ℝ))
        = (2 * (betaNum : ℝ) * (eEps : ℝ)) / ((p10_6 : ℝ) * (p10_50 : ℝ)) := by
          field_simp [hp6.ne', hp50.ne']
      _ ≤ ((baseNum : ℝ) * (p10_50 : ℝ)) / ((p10_6 : ℝ) * (p10_50 : ℝ)) := h1
      _ = (baseNum : ℝ) / (p10_6 : ℝ) := by
          field_simp [hp6.ne', hp50.ne']
  have hepsLt : (epsNum : ℝ) / (p10_50 : ℝ) < 1 := by
    rw [div_lt_one hp50]
    exact_mod_cast hepsNumLt
  have hfinalNat' : (sSum + epsNum) * targetDen < targetNum * (p10_50 - epsNum) := by
    simpa [sSum] using hfinalNat
  exact thetaTail_lt_of_abstract hS Λ hc₀ hmin hαpos u hu_strict hu0 hu_prod M hM hB
    hM_nonneg sSum epsNum targetNum targetDen
    ((betaNum : ℝ) / (p10_6 : ℝ)) ((eEps : ℝ) / (p10_50 : ℝ))
    ((baseNum : ℝ) / (p10_6 : ℝ)) ((epsNum : ℝ) / (p10_50 : ℝ))
    hSsum hβ_ge hβ_gt hEexp hbaseR hpow hepsLt rfl hepsNumLt htargetPos hfinalNat'

private def sb (mCeil xLo lNum eNum : Nat) : ShellBound :=
  { mCeil := mCeil, xLo := xLo, lNum := lNum, eNum := eNum }

private def bs_s40_siegel : List ShellBound := [
  sb 172785360 21751402 1404758 35768695434137023025083824407957391811995,
  sb 471554427 22852567 1429137 11892489008788484802403647770298506956984,
  sb 1213775734 23980921 1454557 3847975865022853638441242981104253029378,
  sb 3274834770 25136464 1481058 1211679482324093360960227311956009889478,
  sb 7907914042 26319197 1508683 371302789278094750051743228029733168385,
  sb 20049683325 27529119 1537476 110730155430471888124442623908904020943,
  sb 48030486754 28766230 1567484 32136645687341935084049475119852828022,
  sb 112682767470 30030530 1598757 9076588020349462658276602773497480890,
  sb 264369002509 31322020 1631347 2494788237560209542838293228537532992,
  sb 593915467148 32640698 1665309 667315071705001704390219136752617567,
  sb 1365808924556 33986566 1700700 173710652064473272754089962875857439,
  sb 2980497893570 35359624 1737581 44006438470321568046396995783186392,
  sb 6445112113485 36759870 1776016 10849258693154487752213475228858431,
  sb 13797335073775 38187306 1816073 2602967170927746403987425202615196,
  sb 28802106342152 39641931 1857822 607767551671541291363222601982585,
  sb 60923159572165 41123745 1901339 138098316847906364046846324203095,
  sb 123512959888404 42632749 1946702 30537508153329220912251794099364,
  sb 249305399562591 44168942 1993994 6571640253252689577956823587663,
  sb 497480136477350 45732324 2043302 1376309647095776601280679079681,
  sb 974690365559031 47322895 2094720 280502880441342446098442319427,
  sb 1924285396878073 48940656 2148344 55635924664598227733540091675,
  sb 3681839760767785 50585606 2204278 10738721167371611606815460072,
  sb 6993755661074738 52257745 2262628 2017241705426979040195094661,
  sb 13180927988903967 53957073 2323510 368764460266773599128575709
]

private theorem siegel_tau2_dim40 (Λ : FullRankLattice 40)
    (hmin : HasMinSqNorm Λ (Real.sqrt (767 / 1024 : ℝ)))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (8 * Real.pi) < 2972 / 10000 := by
  have hc0 : (0 : ℝ) < Real.sqrt (767 / 1024 : ℝ) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hαpos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hpiLo : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
    rw [show (3141592 : ℝ) / 1000000 = 3.141592 by norm_num]
    exact le_of_lt Real.pi_gt_d6
  have hcLo : (865461 : ℝ) / 1000000 ≤ Real.sqrt (767 / 1024 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hpow : ((467562 : ℝ) / (p10_6 : ℝ)) ^ (((40 : Nat) : ℝ) / 2) ≤
      (24933552077500539244460671058147694106325273 : ℝ) / (p10_50 : ℝ) := by
    have h := rpow_half_even_le (baseNum := 467562)
      (epsNum := 24933552077500539244460671058147694106325273) (half := 20) (by decide)
    simpa using h
  refine thetaTail_lt_of_regime (S := 40) (K := 24) (N := 64) (by norm_num)
    Λ hc0 hmin hαpos 8 3141592 1000000 865461 1000000 1 40
    specs_s40_siegel bs_s40_siegel rfl rfl (by decide) (by decide) (by decide)
    hpiLo hcLo (by positivity) (by positivity) (by norm_num) (by norm_num) rfl
    (by decide) (by decide) hB
    1392089 16793507685406743058912992332486363041424082149295 1028270 467562
    24933552077500539244460671058147694106325273 2972 10000
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpow (by decide) (by norm_num) (by decide)

private def bs_s76_siegel : List ShellBound := [
  sb 35040921549680 43502805 1973347 12793181882676434354627519055176,
  sb 104081586869509 44780889 2013151 3563801666778546760777313564047,
  sb 333089758041246 46077476 2054352 974560962361330307565362570376,
  sb 930927980905904 47392568 2097002 261621807064142642410149815858,
  sb 2887400585653990 48726163 2141156 68945852654392286580272140453,
  sb 8065725424398751 50078262 2186873 17835775235448484253412221611,
  sb 23166459000667137 51448865 2234211 4529519304833890755388614884,
  sb 65160698234512101 52837971 2283234 1129205357864429120348129213,
  sb 176817349410149462 54245581 2334008 276344115666680860433770374,
  sb 504112124037610829 55671695 2386601 66388312766690292103443644,
  sb 1303696699714675255 57116313 2441084 15656895537488023115250546,
  sb 3573216542906696659 58579435 2497533 3624774063992596844556180,
  sb 9318052288406230792 60061061 2556026 823802112179436536398352,
  sb 23924038082489024639 61561190 2616646 183789965994412992381343,
  sb 62458200202771107083 63079823 2679478 40252001654610262762733,
  sb 154806792425329219887 64616960 2744612 8654036025142720881096,
  sb 399071788584033494582 66172601 2812142 1826485415512915679326,
  sb 980974468030522944727 67746745 2882167 378420761631809961947,
  sb 2384531899603656471398 69339393 2954790 76965533584908977582,
  sb 5844412941143755698110 70950545 3030119 15366684847240259835,
  sb 13809838176343826756915 72580201 3108266 3011872722893986867,
  sb 33559829275357982985749 74228361 3189351 579497642235371781,
  sb 78399110655922101965786 75895024 3273498 109452802303576582,
  sb 181277322150462838488323 77580192 3360836 20294178906053903
]

private def bs_s76_literal : List ShellBound := [
  sb 35040921549680 37650016 1800890 4454716414543077658354823553399831,
  sb 104081586869509 38756149 1832286 1473774879076760460196436153887080,
  sb 333089758041246 39878296 1864696 479827893146795848432114471505945,
  sb 930927980905904 41016457 1898154 153740239840572624358026164024509,
  sb 2887400585653990 42170633 1932696 48476687903643793474194119574711,
  sb 8065725424398751 43340823 1968359 15042642715158735405437870151718,
  sb 23166459000667137 44527027 2005181 4593786713455791580596622739600,
  sb 65160698234512101 45729246 2043204 1380540878598536970752436293369,
  sb 176817349410149462 46947479 2082469 408294106208304472497759931135,
  sb 504112124037610829 48181726 2123019 118836984152896208565473776216,
  sb 1303696699714675255 49431987 2164901 34038104973733159618016747743,
  sb 3573216542906696659 50698263 2208161 9594734167654274641443058012,
  sb 9318052288406230792 51980554 2252850 2661548066134966251497804091,
  sb 23924038082489024639 53278858 2299018 726587998558849381063572329,
  sb 62458200202771107083 54593177 2346719 195204698703207773810973813,
  sb 154806792425329219887 55923511 2396009 51610672444659034094241937,
  sb 399071788584033494582 57269858 2446947 13428514778064021431093857,
  sb 980974468030522944727 58632220 2499594 3438378596180860627213369,
  sb 2384531899603656471398 60010596 2554012 866427560629203261870857,
  sb 5844412941143755698110 61404987 2610267 214864315849476472371899,
  sb 13809838176343826756915 62815392 2668430 52435796109626683768829,
  sb 33559829275357982985749 64241811 2728571 12593412318382670088594,
  sb 78399110655922101965786 65684245 2790766 2976465875817573008861,
  sb 181277322150462838488323 67142693 2855092 692329988096880208935
]

private def bs_s32_literal : List ShellBound := [
  sb 8101399 18825008 1341972 667450272995913935073914349327722578222213,
  sb 18220960 19778024 1362105 257348963333692074812270106324843214131402,
  sb 39137540 20754571 1383048 96920536522480792616934663234146115196562,
  sb 83933624 21754650 1404830 35651559313516826233059234774047049525009,
  sb 174745948 22778260 1427479 12809654352522762811843223285904201752004,
  sb 360106959 23825401 1451027 4495400673091623727043447084525470083573,
  sb 726401817 24896073 1475506 1540910055546608433110619074093691158184,
  sb 1445874276 25990277 1500949 515917319685493718116731681889973070163,
  sb 2829744716 27108011 1527393 168713199555496771579770271638905643535,
  sb 5461123780 28249278 1554874 53889865909884618201597836606660655655,
  sb 10390018578 29414075 1583432 16812692976111923127288514493943426400,
  sb 19479279436 30602404 1613107 5123382125203886603853739902510388012,
  sb 36138559970 31814264 1643943 1524922110864654916070572905688018119,
  sb 65945312391 33049655 1675984 443331337431082706546403629841357680,
  sb 119599499043 34308577 1709278 125888777199618938616260906527137457,
  sb 213066700169 35591031 1743875 34915437620653562274598283539176695,
  sb 378078935984 36897016 1779826 9458821054315186937372569305991333,
  sb 659134454566 38226532 1817186 2502877162795548746044175540381755,
  sb 1145584889316 39579579 1856013 646867179224037530282070336044882,
  sb 1958224613715 40956158 1896367 163292819490546207500390904011710,
  sb 3337304950632 42356268 1938310 40263625103923169543629039304209,
  sb 5602414220105 43779909 1981910 9696802414413426582931316506739,
  sb 9373012392503 45227082 2027235 2281066141561287307359951102378,
  sb 15473934860040 46697786 2074360 524101887408374709036348026986
]

private def bs_s11_literal : List ShellBound := [
  sb 1872 9412504 1158435 8169831324710739463797214812688930403774465374,
  sb 3394 10625834 1180606 2428180090203495422387150884727650810182935149,
  sb 6164 11912700 1204585 670506736599374977341215329973159746407394140,
  sb 10493 13273101 1230465 172015287507288377004264142077793692711996095,
  sb 17619 14707037 1258345 41003168783303942378659150946359892037278458,
  sb 28636 16214509 1288336 9081025233659557728851088725838584662358577,
  sb 45463 17795515 1320558 1868621088330051013655051615715081002831178,
  sb 70786 19450057 1355143 357233296000442420448734573965825906370466
]

private theorem siegel_tau3_dim76 (Λ : FullRankLattice 76)
    (hmin : HasMinSqNorm Λ (Real.sqrt (767 / 1024 : ℝ)))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (16 * Real.pi) < 1 / 1000 := by
  have hc0 : (0 : ℝ) < Real.sqrt (767 / 1024 : ℝ) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hαpos : (0 : ℝ) < 16 * Real.pi := by positivity
  have hpiLo : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
    rw [show (3141592 : ℝ) / 1000000 = 3.141592 by norm_num]
    exact le_of_lt Real.pi_gt_d6
  have hcLo : (865461 : ℝ) / 1000000 ≤ Real.sqrt (767 / 1024 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hpow : ((704013 : ℝ) / (p10_6 : ℝ)) ^ (((76 : Nat) : ℝ) / 2) ≤
      (161460313351639926893797861885695120039895210 : ℝ) / (p10_50 : ℝ) := by
    have h := rpow_half_even_le (baseNum := 704013)
      (epsNum := 161460313351639926893797861885695120039895210) (half := 38) (by decide)
    simpa using h
  refine thetaTail_lt_of_regime (S := 76) (K := 24) (N := 64) (by norm_num)
    Λ hc0 hmin hαpos 16 3141592 1000000 865461 1000000 7 480
    specs_s76 bs_s76_siegel rfl rfl (by decide) (by decide) (by decide)
    hpiLo hcLo (by positivity) (by positivity) (by norm_num) (by norm_num) rfl
    (by decide) (by decide) hB
    1043208 33742680401561408143968866831947343964944673378834 1017120 704013
    161460313351639926893797861885695120039895210 1 1000
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpow (by decide) (by norm_num) (by decide)

private theorem literal_tau4_dim76 (Λ : FullRankLattice 76)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (16 * Real.pi) < 1 / 50 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hαpos : (0 : ℝ) < 16 * Real.pi := by positivity
  have hpiLo : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
    rw [show (3141592 : ℝ) / 1000000 = 3.141592 by norm_num]
    exact le_of_lt Real.pi_gt_d6
  have hcLo : (767 : ℝ) / 1024 ≤ (767 : ℝ) / 1024 := le_rfl
  have hpow : ((806781 : ℝ) / (p10_6 : ℝ)) ^ (((76 : Nat) : ℝ) / 2) ≤
      (28623000008868851440023231303628070997238780817 : ℝ) / (p10_50 : ℝ) := by
    have h := rpow_half_even_le (baseNum := 806781)
      (epsNum := 28623000008868851440023231303628070997238780817) (half := 38) (by decide)
    simpa using h
  refine thetaTail_lt_of_regime (S := 76) (K := 24) (N := 64) (by norm_num)
    Λ hc0 hmin hαpos 16 3141592 1000000 767 1024 7 480
    specs_s76 bs_s76_literal rfl rfl (by decide) (by decide) (by decide)
    hpiLo hcLo (by positivity) (by positivity) (by norm_num) (by norm_num) rfl
    (by decide) (by decide) hB
    902857 44679309856958719615553448712961013756162354224308 1012668 806781
    28623000008868851440023231303628070997238780817 1 50
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpow (by decide) (by norm_num) (by decide)

private theorem literal_tau3_dim32 (Λ : FullRankLattice 32)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (8 * Real.pi) < 1 / 4 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hαpos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hpiLo : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
    rw [show (3141592 : ℝ) / 1000000 = 3.141592 by norm_num]
    exact le_of_lt Real.pi_gt_d6
  have hcLo : (767 : ℝ) / 1024 ≤ (767 : ℝ) / 1024 := le_rfl
  have hpow : ((402790 : ℝ) / (p10_6 : ℝ)) ^ (((32 : Nat) : ℝ) / 2) ≤
      (48001949725016356687682798415361807621938717 : ℝ) / (p10_50 : ℝ) := by
    have h := rpow_half_even_le (baseNum := 402790)
      (epsNum := 48001949725016356687682798415361807621938717) (half := 16) (by decide)
    simpa using h
  refine thetaTail_lt_of_regime (S := 32) (K := 24) (N := 64) (by norm_num)
    Λ hc0 hmin hαpos 8 3141592 1000000 767 1024 1 40
    specs_s32_literal bs_s32_literal rfl rfl (by decide) (by decide) (by decide)
    hpiLo hcLo (by positivity) (by positivity) (by norm_num) (by norm_num) rfl
    (by decide) (by decide) hB
    1506000 13372824288230527583385838125077673682124758509176 1031936 402790
    48001949725016356687682798415361807621938717 1 4
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpow (by decide) (by norm_num) (by decide)

private theorem literal_tau2_dim11 (Λ : FullRankLattice 11)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (4 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hαpos : (0 : ℝ) < 4 * Real.pi := by positivity
  have hpiLo : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
    rw [show (3141592 : ℝ) / 1000000 = 3.141592 by norm_num]
    exact le_of_lt Real.pi_gt_d6
  have hcLo : (767 : ℝ) / 1024 ≤ (767 : ℝ) / 1024 := le_rfl
  have hpow : ((222620 : ℝ) / (p10_6 : ℝ)) ^ (((11 : Nat) : ℝ) / 2) ≤
      (25799464061231902420829027454991005588479954109 : ℝ) / (p10_50 : ℝ) := by
    exact rpow_eleven_half_le (baseNum := 222620)
      (epsNum := 25799464061231902420829027454991005588479954109) (r := 471827)
      (by decide) (by decide)
  refine thetaTail_lt_of_regime (S := 11) (K := 8) (N := 64) (by norm_num)
    Λ hc0 hmin hαpos 4 3141592 1000000 767 1024 1 16
    specs_s11_literal bs_s11_literal rfl rfl (by decide) (by decide) (by decide)
    hpiLo hcLo (by positivity) (by positivity) (by norm_num) (by norm_num) rfl
    (by decide) (by decide) hB
    1925284 5781476024378446066149615162907259125657946131129 1045546 222620
    25799464061231902420829027454991005588479954109 1 3
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpow (by decide) (by norm_num) (by decide)

theorem siegel_tau2_lt_one_third_le_40 {s : ℕ} (hs : 1 ≤ s) (hsS : s ≤ 40)
    (Λ : FullRankLattice s)
    (hmin : HasMinSqNorm Λ (Real.sqrt (767 / 1024 : ℝ)))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (8 * Real.pi) < 2972 / 10000 ∧
      thetaTail Λ (8 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < Real.sqrt (767 / 1024 : ℝ) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hα : (0 : ℝ) < 8 * Real.pi := by positivity
  obtain ⟨Λ', hmin', hle⟩ :=
    thetaTail_le_embed_dim (s := s) (S := 40) (c₀ := Real.sqrt (767 / 1024 : ℝ))
      (α := 8 * Real.pi) hs hsS Λ hc0 hα hmin
  have hlt := siegel_tau2_dim40 Λ' hmin' hB
  have hlt' : thetaTail Λ (8 * Real.pi) < 2972 / 10000 := lt_of_le_of_lt hle hlt
  refine ⟨hlt', ?_⟩
  have hratio : (2972 : ℝ) / 10000 < 1 / 3 := by norm_num
  exact lt_trans hlt' hratio

theorem siegel_tau3_lt_one_third_le_76 {s : ℕ} (hs : 1 ≤ s) (hsS : s ≤ 76)
    (Λ : FullRankLattice s)
    (hmin : HasMinSqNorm Λ (Real.sqrt (767 / 1024 : ℝ)))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (16 * Real.pi) < 1 / 1000 ∧
      thetaTail Λ (16 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < Real.sqrt (767 / 1024 : ℝ) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hα : (0 : ℝ) < 16 * Real.pi := by positivity
  obtain ⟨Λ', hmin', hle⟩ :=
    thetaTail_le_embed_dim (s := s) (S := 76) (c₀ := Real.sqrt (767 / 1024 : ℝ))
      (α := 16 * Real.pi) hs hsS Λ hc0 hα hmin
  have hlt := siegel_tau3_dim76 Λ' hmin' hB
  have hlt' : thetaTail Λ (16 * Real.pi) < 1 / 1000 := lt_of_le_of_lt hle hlt
  refine ⟨hlt', ?_⟩
  have hratio : (1 : ℝ) / 1000 < 1 / 3 := by norm_num
  exact lt_trans hlt' hratio

theorem literal_tau4_lt_one_third_le_76 {s : ℕ} (hs : 1 ≤ s) (hsS : s ≤ 76)
    (Λ : FullRankLattice s)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (16 * Real.pi) < 1 / 50 ∧
      thetaTail Λ (16 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hα : (0 : ℝ) < 16 * Real.pi := by positivity
  obtain ⟨Λ', hmin', hle⟩ :=
    thetaTail_le_embed_dim (s := s) (S := 76) (c₀ := (767 : ℝ) / 1024)
      (α := 16 * Real.pi) hs hsS Λ hc0 hα hmin
  have hlt := literal_tau4_dim76 Λ' hmin' hB
  have hlt' : thetaTail Λ (16 * Real.pi) < 1 / 50 := lt_of_le_of_lt hle hlt
  refine ⟨hlt', ?_⟩
  have hratio : (1 : ℝ) / 50 < 1 / 3 := by norm_num
  exact lt_trans hlt' hratio

theorem literal_tau3_lt_one_third_le_32 {s : ℕ} (hs : 1 ≤ s) (hsS : s ≤ 32)
    (Λ : FullRankLattice s)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (8 * Real.pi) < 1 / 4 ∧
      thetaTail Λ (8 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hα : (0 : ℝ) < 8 * Real.pi := by positivity
  obtain ⟨Λ', hmin', hle⟩ :=
    thetaTail_le_embed_dim (s := s) (S := 32) (c₀ := (767 : ℝ) / 1024)
      (α := 8 * Real.pi) hs hsS Λ hc0 hα hmin
  have hlt := literal_tau3_dim32 Λ' hmin' hB
  have hlt' : thetaTail Λ (8 * Real.pi) < 1 / 4 := lt_of_le_of_lt hle hlt
  refine ⟨hlt', ?_⟩
  have hratio : (1 : ℝ) / 4 < 1 / 3 := by norm_num
  exact lt_trans hlt' hratio

theorem literal_tau2_lt_one_third_le_11 {s : ℕ} (hs : 1 ≤ s) (hsS : s ≤ 11)
    (Λ : FullRankLattice s)
    (hmin : HasMinSqNorm Λ ((767 : ℝ) / 1024))
    (hB : BanaszczykTailBound) :
    thetaTail Λ (4 * Real.pi) < 1 / 3 := by
  have hc0 : (0 : ℝ) < (767 : ℝ) / 1024 := by norm_num
  have hα : (0 : ℝ) < 4 * Real.pi := by positivity
  obtain ⟨Λ', hmin', hle⟩ :=
    thetaTail_le_embed_dim (s := s) (S := 11) (c₀ := (767 : ℝ) / 1024)
      (α := 4 * Real.pi) hs hsS Λ hc0 hα hmin
  have hlt := literal_tau2_dim11 Λ' hmin' hB
  exact lt_of_le_of_lt hle hlt

end

end DelsarteThetaTailLean4
