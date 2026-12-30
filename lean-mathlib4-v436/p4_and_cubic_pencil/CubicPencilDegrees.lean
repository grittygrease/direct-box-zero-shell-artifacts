import Mathlib

namespace CubicPencilDegrees

universe u

structure HomogCubic (K : Type u) where
  c300 : K
  c210 : K
  c120 : K
  c030 : K
  c201 : K
  c111 : K
  c021 : K
  c102 : K
  c012 : K
  c003 : K

def HomogCubic.evalAt {K : Type u} [CommRing K] (F : HomogCubic K) (x y z : K) : K :=
  F.c300 * x ^ 3 + F.c210 * x ^ 2 * y + F.c120 * x * y ^ 2 + F.c030 * y ^ 3 +
  F.c201 * x ^ 2 * z + F.c111 * x * y * z + F.c021 * y ^ 2 * z +
  F.c102 * x * z ^ 2 + F.c012 * y * z ^ 2 + F.c003 * z ^ 3

def HomogCubic.affineEval {K : Type u} [CommRing K] (F : HomogCubic K) (x y : K) : K :=
  F.evalAt x y 1

@[simp] theorem HomogCubic.evalAt_zero_one_zero {K : Type u} [CommRing K] (F : HomogCubic K) :
    F.evalAt 0 1 0 = F.c030 := by
  simp [HomogCubic.evalAt]

structure CubicPencil (K : Type u) [CommRing K] where
  P : HomogCubic K
  Q : HomogCubic K
  hP : P.c030 = 0
  hQ : Q.c030 = 0

theorem cubicPencil_P_at_O {K : Type u} [CommRing K] (P : CubicPencil K) :
    P.P.evalAt 0 1 0 = 0 := by
  simp [P.hP]

theorem cubicPencil_Q_at_O {K : Type u} [CommRing K] (P : CubicPencil K) :
    P.Q.evalAt 0 1 0 = 0 := by
  simp [P.hQ]

noncomputable def linPoly {K : Type u} [CommRing K] (a0 a1 : K) : Polynomial K :=
  Polynomial.C a0 + Polynomial.C a1 * Polynomial.X

theorem linPoly_natDegree_le_one {K : Type u} [CommRing K] (a0 a1 : K) :
    (linPoly a0 a1).natDegree ≤ 1 := by
  unfold linPoly
  have h1 : (Polynomial.C a1 * Polynomial.X).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (Polynomial.C a1 : Polynomial K)) (q := (Polynomial.X : Polynomial K))
    have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := Polynomial.natDegree_X_le
    have hCa1 : (Polynomial.C a1 : Polynomial K).natDegree = 0 := Polynomial.natDegree_C a1
    omega
  have hC : (Polynomial.C a0 : Polynomial K).natDegree = 0 := Polynomial.natDegree_C a0
  have h2 := Polynomial.natDegree_add_le (Polynomial.C a0 : Polynomial K) (Polynomial.C a1 * Polynomial.X)
  omega

variable {K : Type u} [CommRing K]

noncomputable def c2Poly (P : CubicPencil K) (x : K) : Polynomial K :=
  linPoly P.P.c120 P.Q.c120 * Polynomial.C x + linPoly P.P.c021 P.Q.c021

noncomputable def c1Poly (P : CubicPencil K) (x : K) : Polynomial K :=
  linPoly P.P.c210 P.Q.c210 * Polynomial.C (x ^ 2) +
    linPoly P.P.c111 P.Q.c111 * Polynomial.C x +
    linPoly P.P.c012 P.Q.c012

noncomputable def c0Poly (P : CubicPencil K) (x : K) : Polynomial K :=
  linPoly P.P.c300 P.Q.c300 * Polynomial.C (x ^ 3) +
    linPoly P.P.c201 P.Q.c201 * Polynomial.C (x ^ 2) +
    linPoly P.P.c102 P.Q.c102 * Polynomial.C x +
    linPoly P.P.c003 P.Q.c003

theorem c2Poly_natDegree_le_one (P : CubicPencil K) (x : K) :
    (c2Poly P x).natDegree ≤ 1 := by
  unfold c2Poly
  have hmul : (linPoly P.P.c120 P.Q.c120 * Polynomial.C x).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c120 P.Q.c120) (q := Polynomial.C x)
    have hx : (Polynomial.C x).natDegree = 0 := Polynomial.natDegree_C x
    have hlin := linPoly_natDegree_le_one P.P.c120 P.Q.c120
    omega
  have hadd := Polynomial.natDegree_add_le
    (linPoly P.P.c120 P.Q.c120 * Polynomial.C x) (linPoly P.P.c021 P.Q.c021)
  have hlin := linPoly_natDegree_le_one P.P.c021 P.Q.c021
  omega

theorem c1Poly_natDegree_le_one (P : CubicPencil K) (x : K) :
    (c1Poly P x).natDegree ≤ 1 := by
  unfold c1Poly
  have hmul1 : (linPoly P.P.c210 P.Q.c210 * Polynomial.C (x ^ 2)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c210 P.Q.c210) (q := Polynomial.C (x ^ 2))
    have hx : (Polynomial.C (x ^ 2)).natDegree = 0 := Polynomial.natDegree_C _
    have hlin := linPoly_natDegree_le_one P.P.c210 P.Q.c210
    omega
  have hmul2 : (linPoly P.P.c111 P.Q.c111 * Polynomial.C x).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c111 P.Q.c111) (q := Polynomial.C x)
    have hx : (Polynomial.C x).natDegree = 0 := Polynomial.natDegree_C _
    have hlin := linPoly_natDegree_le_one P.P.c111 P.Q.c111
    omega
  have hadd1 := Polynomial.natDegree_add_le
    (linPoly P.P.c210 P.Q.c210 * Polynomial.C (x ^ 2))
    (linPoly P.P.c111 P.Q.c111 * Polynomial.C x)
  have hadd2 := Polynomial.natDegree_add_le
    (linPoly P.P.c210 P.Q.c210 * Polynomial.C (x ^ 2) +
      linPoly P.P.c111 P.Q.c111 * Polynomial.C x)
    (linPoly P.P.c012 P.Q.c012)
  have hlin := linPoly_natDegree_le_one P.P.c012 P.Q.c012
  omega

theorem c0Poly_natDegree_le_one (P : CubicPencil K) (x : K) :
    (c0Poly P x).natDegree ≤ 1 := by
  unfold c0Poly
  have hmul1 : (linPoly P.P.c300 P.Q.c300 * Polynomial.C (x ^ 3)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c300 P.Q.c300) (q := Polynomial.C (x ^ 3))
    have hx : (Polynomial.C (x ^ 3)).natDegree = 0 := Polynomial.natDegree_C _
    have hlin := linPoly_natDegree_le_one P.P.c300 P.Q.c300
    omega
  have hmul2 : (linPoly P.P.c201 P.Q.c201 * Polynomial.C (x ^ 2)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c201 P.Q.c201) (q := Polynomial.C (x ^ 2))
    have hx : (Polynomial.C (x ^ 2)).natDegree = 0 := Polynomial.natDegree_C _
    have hlin := linPoly_natDegree_le_one P.P.c201 P.Q.c201
    omega
  have hmul3 : (linPoly P.P.c102 P.Q.c102 * Polynomial.C x).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := linPoly P.P.c102 P.Q.c102) (q := Polynomial.C x)
    have hx : (Polynomial.C x).natDegree = 0 := Polynomial.natDegree_C _
    have hlin := linPoly_natDegree_le_one P.P.c102 P.Q.c102
    omega
  have hadd1 := Polynomial.natDegree_add_le
    (linPoly P.P.c300 P.Q.c300 * Polynomial.C (x ^ 3))
    (linPoly P.P.c201 P.Q.c201 * Polynomial.C (x ^ 2))
  have hadd2 := Polynomial.natDegree_add_le
    (linPoly P.P.c300 P.Q.c300 * Polynomial.C (x ^ 3) +
      linPoly P.P.c201 P.Q.c201 * Polynomial.C (x ^ 2))
    (linPoly P.P.c102 P.Q.c102 * Polynomial.C x)
  have hadd3 := Polynomial.natDegree_add_le
    (linPoly P.P.c300 P.Q.c300 * Polynomial.C (x ^ 3) +
      linPoly P.P.c201 P.Q.c201 * Polynomial.C (x ^ 2) +
      linPoly P.P.c102 P.Q.c102 * Polynomial.C x)
    (linPoly P.P.c003 P.Q.c003)
  have hlin := linPoly_natDegree_le_one P.P.c003 P.Q.c003
  omega

theorem cubicPencil_affine_eq (P : CubicPencil K) (x y S : K) :
    P.P.affineEval x y + S * P.Q.affineEval x y =
      (P.P.c120 * x + P.P.c021 + S * (P.Q.c120 * x + P.Q.c021)) * y ^ 2 +
      ((P.P.c210 * x ^ 2 + P.P.c111 * x + P.P.c012) +
        S * (P.Q.c210 * x ^ 2 + P.Q.c111 * x + P.Q.c012)) * y +
      ((P.P.c300 * x ^ 3 + P.P.c201 * x ^ 2 + P.P.c102 * x + P.P.c003) +
        S * (P.Q.c300 * x ^ 3 + P.Q.c201 * x ^ 2 + P.Q.c102 * x + P.Q.c003)) := by
  unfold HomogCubic.affineEval HomogCubic.evalAt
  rw [P.hP, P.hQ]
  ring

end CubicPencilDegrees

#print axioms CubicPencilDegrees.cubicPencil_affine_eq
#print axioms CubicPencilDegrees.c2Poly_natDegree_le_one
#print axioms CubicPencilDegrees.c1Poly_natDegree_le_one
#print axioms CubicPencilDegrees.c0Poly_natDegree_le_one
