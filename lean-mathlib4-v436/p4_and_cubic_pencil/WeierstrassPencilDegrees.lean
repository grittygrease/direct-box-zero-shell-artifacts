import Mathlib

namespace WeierstrassPencilDegrees

universe u

variable {K : Type u} [CommRing K]

theorem two_eq_C : (2 : Polynomial K) = Polynomial.C (2 : K) := (Polynomial.C_ofNat 2).symm
theorem three_eq_C : (3 : Polynomial K) = Polynomial.C (3 : K) := (Polynomial.C_ofNat 3).symm
theorem four_eq_C : (4 : Polynomial K) = Polynomial.C (4 : K) := (Polynomial.C_ofNat 4).symm
theorem nine_eq_C : (9 : Polynomial K) = Polynomial.C (9 : K) := (Polynomial.C_ofNat 9).symm
theorem twentyseven_eq_C : (27 : Polynomial K) = Polynomial.C (27 : K) := (Polynomial.C_ofNat 27).symm
theorem neg_four_eq_C : (-4 : Polynomial K) = Polynomial.C (-4 : K) := by
  have h : ((-4 : ℤ) : K) = (-4 : K) := by norm_num
  rw [← h, Polynomial.C_eq_intCast]
  norm_num

structure WeierstrassPencil (K : Type u) [CommRing K] where
  a : Polynomial K
  b1 : Polynomial K
  b0 : Polynomial K
  c3 : Polynomial K
  c2 : Polynomial K
  c1 : Polynomial K
  c0 : Polynomial K
  ha : a.natDegree ≤ 1
  hb1 : b1.natDegree ≤ 1
  hb0 : b0.natDegree ≤ 1
  hc3 : c3.natDegree ≤ 1
  hc2 : c2.natDegree ≤ 1
  hc1 : c1.natDegree ≤ 1
  hc0 : c0.natDegree ≤ 1

noncomputable def wpA3 (P : WeierstrassPencil K) : Polynomial K := (-4 : Polynomial K) * (P.a * P.c3)
noncomputable def wpA2 (P : WeierstrassPencil K) : Polynomial K := P.b1 ^ 2 - (4 : Polynomial K) * (P.a * P.c2)
noncomputable def wpA1 (P : WeierstrassPencil K) : Polynomial K := (2 : Polynomial K) * (P.b0 * P.b1) - (4 : Polynomial K) * (P.a * P.c1)
noncomputable def wpA0 (P : WeierstrassPencil K) : Polynomial K := P.b0 ^ 2 - (4 : Polynomial K) * (P.a * P.c0)
noncomputable def wpE (P : WeierstrassPencil K) (x y : K) : Polynomial K :=
  P.a * (Polynomial.C y) ^ 2 + (P.b1 * Polynomial.C x + P.b0) * Polynomial.C y +
    P.c3 * (Polynomial.C x) ^ 3 + P.c2 * (Polynomial.C x) ^ 2 +
    P.c1 * Polynomial.C x + P.c0
noncomputable def wpX (P : WeierstrassPencil K) (x : K) : Polynomial K :=
  (9 : Polynomial K) * wpA3 P * Polynomial.C x + (3 : Polynomial K) * wpA2 P
noncomputable def wpY (P : WeierstrassPencil K) (x y : K) : Polynomial K :=
  (27 : Polynomial K) * wpA3 P *
    ((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x + P.b0)
noncomputable def wpAW (P : WeierstrassPencil K) : Polynomial K :=
  (27 : Polynomial K) * ((3 : Polynomial K) * (wpA3 P * wpA1 P) - wpA2 P ^ 2)
noncomputable def wpBW (P : WeierstrassPencil K) : Polynomial K :=
  (27 : Polynomial K) *
    ((2 : Polynomial K) * wpA2 P ^ 3 -
      (9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P) +
      (27 : Polynomial K) * (wpA3 P ^ 2 * wpA0 P))

theorem weierstrass_identity_pencil (P : WeierstrassPencil K) (x y : K) :
    wpY P x y ^ 2 =
      wpX P x ^ 3 + wpAW P * wpX P x + wpBW P +
      (2916 : Polynomial K) * wpA3 P ^ 2 * P.a * wpE P x y := by
  unfold wpY wpX wpAW wpBW wpA3 wpA2 wpA1 wpA0 wpE
  ring

theorem weierstrass_equation_of_basepoint (P : WeierstrassPencil K) (x y : K)
    (hE : wpE P x y = 0) :
    wpY P x y ^ 2 = wpX P x ^ 3 + wpAW P * wpX P x + wpBW P := by
  have h := weierstrass_identity_pencil P x y
  rw [hE, mul_zero, add_zero] at h
  exact h

theorem natDegree_const (n : ℕ) : ((n : Polynomial K)).natDegree = 0 := Polynomial.natDegree_natCast n
theorem natDegree_neg4 : ((-4 : Polynomial K)).natDegree = 0 := by rw [neg_four_eq_C, Polynomial.natDegree_C]
theorem natDegree_C_le_zero (a : K) : (Polynomial.C a).natDegree ≤ 0 := le_of_eq (Polynomial.natDegree_C a)

theorem wpA3_deg (P : WeierstrassPencil K) : (wpA3 P).natDegree ≤ 2 := by
  unfold wpA3
  have h := Polynomial.natDegree_mul_le (p := P.a) (q := P.c3)
  have hm := Polynomial.natDegree_mul_le (p := (-4 : Polynomial K)) (q := P.a * P.c3)
  have ha := P.ha; have hc := P.hc3
  have h0 := natDegree_neg4 (K := K)
  omega

theorem wpA2_deg (P : WeierstrassPencil K) : (wpA2 P).natDegree ≤ 2 := by
  unfold wpA2
  have hp := Polynomial.natDegree_pow_le (p := P.b1) (n := 2)
  have hb := P.hb1
  have hprod := Polynomial.natDegree_mul_le (p := P.a) (q := P.c2)
  have ha := P.ha; have hc := P.hc2
  have h4 : ((4 : Polynomial K)).natDegree = 0 := natDegree_const 4
  have hm := Polynomial.natDegree_mul_le (p := (4 : Polynomial K)) (q := P.a * P.c2)
  have hs := Polynomial.natDegree_sub_le (P.b1 ^ 2) ((4 : Polynomial K) * (P.a * P.c2))
  omega

theorem wpA1_deg (P : WeierstrassPencil K) : (wpA1 P).natDegree ≤ 2 := by
  unfold wpA1
  have hprod := Polynomial.natDegree_mul_le (p := P.b0) (q := P.b1)
  have h0 := P.hb0; have h1 := P.hb1
  have h2 : ((2 : Polynomial K)).natDegree = 0 := natDegree_const 2
  have hl := Polynomial.natDegree_mul_le (p := (2 : Polynomial K)) (q := P.b0 * P.b1)
  have hprod2 := Polynomial.natDegree_mul_le (p := P.a) (q := P.c1)
  have ha := P.ha; have hc := P.hc1
  have h4 : ((4 : Polynomial K)).natDegree = 0 := natDegree_const 4
  have hr := Polynomial.natDegree_mul_le (p := (4 : Polynomial K)) (q := P.a * P.c1)
  have hs := Polynomial.natDegree_sub_le ((2 : Polynomial K) * (P.b0 * P.b1)) ((4 : Polynomial K) * (P.a * P.c1))
  omega

theorem wpA0_deg (P : WeierstrassPencil K) : (wpA0 P).natDegree ≤ 2 := by
  unfold wpA0
  have hp := Polynomial.natDegree_pow_le (p := P.b0) (n := 2)
  have hb := P.hb0
  have hprod := Polynomial.natDegree_mul_le (p := P.a) (q := P.c0)
  have ha := P.ha; have hc := P.hc0
  have h4 : ((4 : Polynomial K)).natDegree = 0 := natDegree_const 4
  have hm := Polynomial.natDegree_mul_le (p := (4 : Polynomial K)) (q := P.a * P.c0)
  have hs := Polynomial.natDegree_sub_le (P.b0 ^ 2) ((4 : Polynomial K) * (P.a * P.c0))
  omega

theorem wpX_deg (P : WeierstrassPencil K) (x : K) : (wpX P x).natDegree ≤ 2 := by
  unfold wpX
  have h9 : ((9 : Polynomial K)).natDegree = 0 := natDegree_const 9
  have h9A3 : ((9 : Polynomial K) * wpA3 P).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (9 : Polynomial K)) (q := wpA3 P)
    have hA := wpA3_deg P; omega
  have hleft : (((9 : Polynomial K) * wpA3 P * Polynomial.C x)).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (9 : Polynomial K) * wpA3 P) (q := Polynomial.C x)
    have hCx := natDegree_C_le_zero x; omega
  have h3 : ((3 : Polynomial K)).natDegree = 0 := natDegree_const 3
  have hright : ((3 : Polynomial K) * wpA2 P).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (3 : Polynomial K)) (q := wpA2 P)
    have hA := wpA2_deg P; omega
  have hadd := Polynomial.natDegree_add_le
    (((9 : Polynomial K) * wpA3 P * Polynomial.C x)) ((3 : Polynomial K) * wpA2 P)
  omega

theorem wpY_deg (P : WeierstrassPencil K) (x y : K) : (wpY P x y).natDegree ≤ 3 := by
  unfold wpY
  have hCx : (Polynomial.C x).natDegree ≤ 0 := natDegree_C_le_zero x
  have hCy : (Polynomial.C y).natDegree ≤ 0 := natDegree_C_le_zero y
  have h2 : ((2 : Polynomial K)).natDegree = 0 := natDegree_const 2
  have h2a : ((2 : Polynomial K) * P.a).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K)) (q := P.a)
    have ha := P.ha; omega
  have ht1 : (((2 : Polynomial K) * P.a * Polynomial.C y)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K) * P.a) (q := Polynomial.C y); omega
  have ht2 : (P.b1 * Polynomial.C x).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := P.b1) (q := Polynomial.C x)
    have hb := P.hb1; omega
  have hsum1 : (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le ((2 : Polynomial K) * P.a * Polynomial.C y) (P.b1 * Polynomial.C x)
    omega
  have hinner : (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x + P.b0)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x)) P.b0
    have hb0 := P.hb0; omega
  have h27 : ((27 : Polynomial K)).natDegree = 0 := natDegree_const 27
  have h27A3 : ((27 : Polynomial K) * wpA3 P).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (27 : Polynomial K)) (q := wpA3 P)
    have hA := wpA3_deg P; omega
  have hfin := Polynomial.natDegree_mul_le
    (p := (27 : Polynomial K) * wpA3 P)
    (q := (2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x + P.b0)
  omega

theorem wpAW_deg (P : WeierstrassPencil K) : (wpAW P).natDegree ≤ 4 := by
  unfold wpAW
  have hA3 := wpA3_deg P
  have hA1 := wpA1_deg P
  have hA2 := wpA2_deg P
  have h31 : (wpA3 P * wpA1 P).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_mul_le (p := wpA3 P) (q := wpA1 P); omega
  have h3 : ((3 : Polynomial K)).natDegree = 0 := natDegree_const 3
  have hleft : ((3 : Polynomial K) * (wpA3 P * wpA1 P)).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_mul_le (p := (3 : Polynomial K)) (q := wpA3 P * wpA1 P); omega
  have hsq : (wpA2 P ^ 2).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_pow_le (p := wpA2 P) (n := 2); omega
  have hsub := Polynomial.natDegree_sub_le ((3 : Polynomial K) * (wpA3 P * wpA1 P)) (wpA2 P ^ 2)
  have h27 : ((27 : Polynomial K)).natDegree = 0 := natDegree_const 27
  have hfin := Polynomial.natDegree_mul_le
    (p := (27 : Polynomial K))
    (q := (3 : Polynomial K) * (wpA3 P * wpA1 P) - wpA2 P ^ 2)
  omega

theorem wpBW_deg (P : WeierstrassPencil K) : (wpBW P).natDegree ≤ 6 := by
  unfold wpBW
  have hA0 := wpA0_deg P
  have hA1 := wpA1_deg P
  have hA2 := wpA2_deg P
  have hA3 := wpA3_deg P
  have h2 : ((2 : Polynomial K)).natDegree = 0 := natDegree_const 2
  have h9 : ((9 : Polynomial K)).natDegree = 0 := natDegree_const 9
  have h27 : ((27 : Polynomial K)).natDegree = 0 := natDegree_const 27
  have hcube : (wpA2 P ^ 3).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_pow_le (p := wpA2 P) (n := 3); omega
  have hterm1 : ((2 : Polynomial K) * wpA2 P ^ 3).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K)) (q := wpA2 P ^ 3); omega
  have h231 : (wpA2 P * wpA3 P * wpA1 P).natDegree ≤ 6 := by
    have h1 : (wpA2 P * wpA3 P).natDegree ≤ 4 := by
      have h := Polynomial.natDegree_mul_le (p := wpA2 P) (q := wpA3 P); omega
    have h := Polynomial.natDegree_mul_le (p := wpA2 P * wpA3 P) (q := wpA1 P); omega
  have hterm2 : ((9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P)).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_mul_le (p := (9 : Polynomial K)) (q := wpA2 P * wpA3 P * wpA1 P); omega
  have h32 : (wpA3 P ^ 2).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_pow_le (p := wpA3 P) (n := 2); omega
  have h320 : (wpA3 P ^ 2 * wpA0 P).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_mul_le (p := wpA3 P ^ 2) (q := wpA0 P); omega
  have hterm3 : ((27 : Polynomial K) * (wpA3 P ^ 2 * wpA0 P)).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_mul_le (p := (27 : Polynomial K)) (q := wpA3 P ^ 2 * wpA0 P); omega
  have hsum1 : (((2 : Polynomial K) * wpA2 P ^ 3 - (9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P))).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_sub_le ((2 : Polynomial K) * wpA2 P ^ 3) ((9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P))
    omega
  have hsum2 : (((2 : Polynomial K) * wpA2 P ^ 3 - (9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P) +
      (27 : Polynomial K) * (wpA3 P ^ 2 * wpA0 P))).natDegree ≤ 6 := by
    have h := Polynomial.natDegree_add_le
      (((2 : Polynomial K) * wpA2 P ^ 3 - (9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P)))
      ((27 : Polynomial K) * (wpA3 P ^ 2 * wpA0 P))
    omega
  have hfin := Polynomial.natDegree_mul_le
    (p := (27 : Polynomial K))
    (q := (2 : Polynomial K) * wpA2 P ^ 3 -
      (9 : Polynomial K) * (wpA2 P * wpA3 P * wpA1 P) +
      (27 : Polynomial K) * (wpA3 P ^ 2 * wpA0 P))
  omega

theorem coeff_two_mul_le_one {p q : Polynomial K}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (p * q).coeff 2 = p.coeff 1 * q.coeff 1 := by
  have h := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 1) (dg := 1) hp hq
  simpa using h

theorem wpA3_coeff_two (P : WeierstrassPencil K) :
    (wpA3 P).coeff 2 = (-4 : K) * P.a.coeff 1 * P.c3.coeff 1 := by
  unfold wpA3
  rw [neg_four_eq_C, Polynomial.coeff_C_mul, coeff_two_mul_le_one P.ha P.hc3]
  ring

theorem wpA2_coeff_two (P : WeierstrassPencil K) :
    (wpA2 P).coeff 2 = P.b1.coeff 1 ^ 2 - (4 : K) * P.a.coeff 1 * P.c2.coeff 1 := by
  unfold wpA2
  have hb1pow : (P.b1 ^ 2).coeff 2 = P.b1.coeff 1 ^ 2 := by
    have h := Polynomial.coeff_pow_of_natDegree_le (p := P.b1) (n := 1) (m := 2) P.hb1
    simpa using h
  have hprod : (P.a * P.c2).coeff 2 = P.a.coeff 1 * P.c2.coeff 1 :=
    coeff_two_mul_le_one P.ha P.hc2
  rw [Polynomial.coeff_sub, hb1pow, four_eq_C, Polynomial.coeff_C_mul, hprod]
  ring

theorem wpA1_coeff_two (P : WeierstrassPencil K) :
    (wpA1 P).coeff 2 = (2 : K) * P.b0.coeff 1 * P.b1.coeff 1 -
      (4 : K) * P.a.coeff 1 * P.c1.coeff 1 := by
  unfold wpA1
  have hprod1 : (P.b0 * P.b1).coeff 2 = P.b0.coeff 1 * P.b1.coeff 1 :=
    coeff_two_mul_le_one P.hb0 P.hb1
  have hprod2 : (P.a * P.c1).coeff 2 = P.a.coeff 1 * P.c1.coeff 1 :=
    coeff_two_mul_le_one P.ha P.hc1
  rw [Polynomial.coeff_sub, two_eq_C, Polynomial.coeff_C_mul, hprod1,
    four_eq_C, Polynomial.coeff_C_mul, hprod2]
  ring

theorem wpA0_coeff_two (P : WeierstrassPencil K) :
    (wpA0 P).coeff 2 = P.b0.coeff 1 ^ 2 - (4 : K) * P.a.coeff 1 * P.c0.coeff 1 := by
  unfold wpA0
  have hb0pow : (P.b0 ^ 2).coeff 2 = P.b0.coeff 1 ^ 2 := by
    have h := Polynomial.coeff_pow_of_natDegree_le (p := P.b0) (n := 1) (m := 2) P.hb0
    simpa using h
  have hprod : (P.a * P.c0).coeff 2 = P.a.coeff 1 * P.c0.coeff 1 :=
    coeff_two_mul_le_one P.ha P.hc0
  rw [Polynomial.coeff_sub, hb0pow, four_eq_C, Polynomial.coeff_C_mul, hprod]
  ring

theorem wpX_coeff_two (P : WeierstrassPencil K) (x : K) :
    (wpX P x).coeff 2 = (9 : K) * (wpA3 P).coeff 2 * x + (3 : K) * (wpA2 P).coeff 2 := by
  unfold wpX
  have h9A3deg : ((9 : Polynomial K) * wpA3 P).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (9 : Polynomial K)) (q := wpA3 P)
    have h9 : ((9 : Polynomial K)).natDegree = 0 := natDegree_const 9
    have hA := wpA3_deg P; omega
  have hCx : (Polynomial.C x).natDegree ≤ 0 := natDegree_C_le_zero x
  have hprod := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 2) (dg := 0) h9A3deg hCx
  have hleft : (((9 : Polynomial K) * wpA3 P * Polynomial.C x).coeff 2) =
      ((9 : Polynomial K) * wpA3 P).coeff 2 * x := by
    simp
  have h9coeff : ((9 : Polynomial K) * wpA3 P).coeff 2 = (9 : K) * (wpA3 P).coeff 2 := by
    rw [nine_eq_C, Polynomial.coeff_C_mul]
  have h3coeff : ((3 : Polynomial K) * wpA2 P).coeff 2 = (3 : K) * (wpA2 P).coeff 2 := by
    rw [three_eq_C, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_add, hleft, h9coeff, h3coeff]

theorem wpY_inner_coeff_one (P : WeierstrassPencil K) (x y : K) :
    (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x + P.b0).coeff 1) =
      (2 : K) * P.a.coeff 1 * y + P.b1.coeff 1 * x + P.b0.coeff 1 := by
  have hCy : (Polynomial.C y).natDegree ≤ 0 := natDegree_C_le_zero y
  have hCx : (Polynomial.C x).natDegree ≤ 0 := natDegree_C_le_zero x
  have h2a : ((2 : Polynomial K) * P.a).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K)) (q := P.a)
    have h2 : ((2 : Polynomial K)).natDegree = 0 := natDegree_const 2
    have ha := P.ha; omega
  have h2a_coeff : ((2 : Polynomial K) * P.a).coeff 1 = (2 : K) * P.a.coeff 1 := by
    rw [two_eq_C, Polynomial.coeff_C_mul]
  have ht1 : (((2 : Polynomial K) * P.a * Polynomial.C y).coeff 1) = (2 : K) * P.a.coeff 1 * y := by
    simp [h2a_coeff]
  have ht2 : ((P.b1 * Polynomial.C x).coeff 1) = P.b1.coeff 1 * x := by
    simp
  rw [Polynomial.coeff_add, Polynomial.coeff_add, ht1, ht2]

theorem wpY_coeff_three (P : WeierstrassPencil K) (x y : K) :
    (wpY P x y).coeff 3 =
      (27 : K) * (wpA3 P).coeff 2 *
        ((2 : K) * P.a.coeff 1 * y + P.b1.coeff 1 * x + P.b0.coeff 1) := by
  unfold wpY
  have hCx : (Polynomial.C x).natDegree ≤ 0 := natDegree_C_le_zero x
  have hCy : (Polynomial.C y).natDegree ≤ 0 := natDegree_C_le_zero y
  have h2a : ((2 : Polynomial K) * P.a).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K)) (q := P.a)
    have h2 : ((2 : Polynomial K)).natDegree = 0 := natDegree_const 2
    have ha := P.ha; omega
  have ht1deg : (((2 : Polynomial K) * P.a * Polynomial.C y)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := (2 : Polynomial K) * P.a) (q := Polynomial.C y); omega
  have ht2deg : (P.b1 * Polynomial.C x).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_mul_le (p := P.b1) (q := Polynomial.C x)
    have hb := P.hb1; omega
  have hsum1 : (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le ((2 : Polynomial K) * P.a * Polynomial.C y) (P.b1 * Polynomial.C x)
    omega
  have hinnerdeg : (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x + P.b0)).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le (((2 : Polynomial K) * P.a * Polynomial.C y + P.b1 * Polynomial.C x)) P.b0
    have hb0 := P.hb0; omega
  have h27A3deg : ((27 : Polynomial K) * wpA3 P).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_mul_le (p := (27 : Polynomial K)) (q := wpA3 P)
    have h27 : ((27 : Polynomial K)).natDegree = 0 := natDegree_const 27
    have hA := wpA3_deg P; omega
  have hprod := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 2) (dg := 1) h27A3deg hinnerdeg
  have h27coeff : ((27 : Polynomial K) * wpA3 P).coeff 2 = (27 : K) * (wpA3 P).coeff 2 := by
    rw [twentyseven_eq_C, Polynomial.coeff_C_mul]
  have hinner := wpY_inner_coeff_one P x y
  rw [show 3 = 2 + 1 from rfl, hprod, h27coeff, hinner]

theorem wpAW_coeff_four (P : WeierstrassPencil K) :
    (wpAW P).coeff 4 =
      (27 : K) * ((3 : K) * ((wpA3 P).coeff 2 * (wpA1 P).coeff 2) - (wpA2 P).coeff 2 ^ 2) := by
  unfold wpAW
  have h31 : (wpA3 P * wpA1 P).coeff 4 = (wpA3 P).coeff 2 * (wpA1 P).coeff 2 := by
    have h := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 2) (dg := 2) (wpA3_deg P) (wpA1_deg P)
    simpa using h
  have h2sq : (wpA2 P ^ 2).coeff 4 = (wpA2 P).coeff 2 ^ 2 := by
    have h := Polynomial.coeff_pow_of_natDegree_le (p := wpA2 P) (n := 2) (m := 2) (wpA2_deg P)
    simpa using h
  rw [twentyseven_eq_C, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    three_eq_C, Polynomial.coeff_C_mul, h31, h2sq]

theorem wpBW_coeff_six (P : WeierstrassPencil K) :
    (wpBW P).coeff 6 =
      (27 : K) * ((2 : K) * (wpA2 P).coeff 2 ^ 3 -
        (9 : K) * ((wpA2 P).coeff 2 * (wpA3 P).coeff 2 * (wpA1 P).coeff 2) +
        (27 : K) * ((wpA3 P).coeff 2 ^ 2 * (wpA0 P).coeff 2)) := by
  unfold wpBW
  have hA2cube : (wpA2 P ^ 3).coeff 6 = (wpA2 P).coeff 2 ^ 3 := by
    have h := Polynomial.coeff_pow_of_natDegree_le (p := wpA2 P) (n := 2) (m := 3) (wpA2_deg P)
    simpa using h
  have hA2A3deg : (wpA2 P * wpA3 P).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_mul_le (p := wpA2 P) (q := wpA3 P)
    have h2 := wpA2_deg P; have h3 := wpA3_deg P; omega
  have hA2A3 : (wpA2 P * wpA3 P).coeff 4 = (wpA2 P).coeff 2 * (wpA3 P).coeff 2 := by
    have h := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 2) (dg := 2) (wpA2_deg P) (wpA3_deg P)
    simpa using h
  have htriple : (wpA2 P * wpA3 P * wpA1 P).coeff 6 =
      (wpA2 P).coeff 2 * (wpA3 P).coeff 2 * (wpA1 P).coeff 2 := by
    have h := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 4) (dg := 2) hA2A3deg (wpA1_deg P)
    rw [show 6 = 4 + 2 from rfl, h, hA2A3]
  have hA3sq : (wpA3 P ^ 2).coeff 4 = (wpA3 P).coeff 2 ^ 2 := by
    have h := Polynomial.coeff_pow_of_natDegree_le (p := wpA3 P) (n := 2) (m := 2) (wpA3_deg P)
    simpa using h
  have hA3sqdeg : (wpA3 P ^ 2).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_pow_le (p := wpA3 P) (n := 2)
    have h3 := wpA3_deg P; omega
  have hA3sqA0 : (wpA3 P ^ 2 * wpA0 P).coeff 6 = (wpA3 P).coeff 2 ^ 2 * (wpA0 P).coeff 2 := by
    have h := Polynomial.coeff_mul_add_eq_of_natDegree_le (df := 4) (dg := 2) hA3sqdeg (wpA0_deg P)
    rw [show 6 = 4 + 2 from rfl, h, hA3sq]
  rw [twentyseven_eq_C, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    two_eq_C, Polynomial.coeff_C_mul, hA2cube,
    nine_eq_C, Polynomial.coeff_C_mul, htriple,
    Polynomial.coeff_C_mul, hA3sqA0]

theorem wpX_natDegree_eq_two (P : WeierstrassPencil K) (x : K)
    (h : (wpX P x).coeff 2 ≠ 0) : (wpX P x).natDegree = 2 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (wpX_deg P x) h

theorem wpY_natDegree_eq_three (P : WeierstrassPencil K) (x y : K)
    (h : (wpY P x y).coeff 3 ≠ 0) : (wpY P x y).natDegree = 3 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (wpY_deg P x y) h

theorem wpAW_natDegree_eq_four (P : WeierstrassPencil K)
    (h : (wpAW P).coeff 4 ≠ 0) : (wpAW P).natDegree = 4 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (wpAW_deg P) h

theorem wpBW_natDegree_eq_six (P : WeierstrassPencil K)
    (h : (wpBW P).coeff 6 ≠ 0) : (wpBW P).natDegree = 6 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (wpBW_deg P) h

noncomputable def rationalWitness : WeierstrassPencil ℚ where
  a := Polynomial.C (1 : ℚ) + Polynomial.X
  b1 := Polynomial.X
  b0 := Polynomial.C (1 : ℚ)
  c3 := Polynomial.C (1 : ℚ) + Polynomial.X
  c2 := Polynomial.C (1 : ℚ)
  c1 := Polynomial.C (1 : ℚ)
  c0 := Polynomial.C (1 : ℚ)
  ha := by
    have h := Polynomial.natDegree_add_le (Polynomial.C (1 : ℚ)) (Polynomial.X : Polynomial ℚ)
    have hC : (Polynomial.C (1 : ℚ)).natDegree = 0 := Polynomial.natDegree_C _
    have hX : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  hb1 := Polynomial.natDegree_X_le
  hb0 := by rw [Polynomial.natDegree_C]; norm_num
  hc3 := by
    have h := Polynomial.natDegree_add_le (Polynomial.C (1 : ℚ)) (Polynomial.X : Polynomial ℚ)
    have hC : (Polynomial.C (1 : ℚ)).natDegree = 0 := Polynomial.natDegree_C _
    have hX : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  hc2 := by rw [Polynomial.natDegree_C]; norm_num
  hc1 := by rw [Polynomial.natDegree_C]; norm_num
  hc0 := by rw [Polynomial.natDegree_C]; norm_num

lemma rationalWitness_a_coeff_one : rationalWitness.a.coeff 1 = 1 := by
  change (Polynomial.C (1 : ℚ) + Polynomial.X : Polynomial ℚ).coeff 1 = 1
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

lemma rationalWitness_b1_coeff_one : rationalWitness.b1.coeff 1 = 1 := by
  change (Polynomial.X : Polynomial ℚ).coeff 1 = 1
  rw [Polynomial.coeff_X]
  norm_num

lemma rationalWitness_b0_coeff_one : rationalWitness.b0.coeff 1 = 0 := by
  change (Polynomial.C (1 : ℚ) : Polynomial ℚ).coeff 1 = 0
  rw [Polynomial.coeff_C]
  norm_num

lemma rationalWitness_c3_coeff_one : rationalWitness.c3.coeff 1 = 1 := by
  change (Polynomial.C (1 : ℚ) + Polynomial.X : Polynomial ℚ).coeff 1 = 1
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

lemma rationalWitness_c2_coeff_one : rationalWitness.c2.coeff 1 = 0 := by
  change (Polynomial.C (1 : ℚ) : Polynomial ℚ).coeff 1 = 0
  rw [Polynomial.coeff_C]
  norm_num

lemma rationalWitness_c1_coeff_one : rationalWitness.c1.coeff 1 = 0 := by
  change (Polynomial.C (1 : ℚ) : Polynomial ℚ).coeff 1 = 0
  rw [Polynomial.coeff_C]
  norm_num

lemma rationalWitness_c0_coeff_one : rationalWitness.c0.coeff 1 = 0 := by
  change (Polynomial.C (1 : ℚ) : Polynomial ℚ).coeff 1 = 0
  rw [Polynomial.coeff_C]
  norm_num

theorem rationalWitness_wpX_deg : (wpX rationalWitness 0).natDegree = 2 := by
  apply wpX_natDegree_eq_two
  rw [wpX_coeff_two, wpA3_coeff_two, wpA2_coeff_two]
  rw [rationalWitness_a_coeff_one, rationalWitness_b1_coeff_one, rationalWitness_c2_coeff_one,
    rationalWitness_c3_coeff_one]
  norm_num

theorem rationalWitness_wpY_deg : (wpY rationalWitness 0 1).natDegree = 3 := by
  apply wpY_natDegree_eq_three
  rw [wpY_coeff_three, wpA3_coeff_two]
  rw [rationalWitness_a_coeff_one, rationalWitness_b1_coeff_one, rationalWitness_b0_coeff_one,
    rationalWitness_c3_coeff_one]
  norm_num

theorem rationalWitness_wpAW_deg : (wpAW rationalWitness).natDegree = 4 := by
  apply wpAW_natDegree_eq_four
  rw [wpAW_coeff_four, wpA3_coeff_two, wpA2_coeff_two, wpA1_coeff_two]
  rw [rationalWitness_a_coeff_one, rationalWitness_b1_coeff_one, rationalWitness_b0_coeff_one,
    rationalWitness_c3_coeff_one, rationalWitness_c2_coeff_one, rationalWitness_c1_coeff_one]
  norm_num

theorem rationalWitness_wpBW_deg : (wpBW rationalWitness).natDegree = 6 := by
  apply wpBW_natDegree_eq_six
  rw [wpBW_coeff_six, wpA2_coeff_two, wpA3_coeff_two, wpA1_coeff_two, wpA0_coeff_two]
  rw [rationalWitness_a_coeff_one, rationalWitness_b1_coeff_one, rationalWitness_b0_coeff_one,
    rationalWitness_c3_coeff_one, rationalWitness_c2_coeff_one, rationalWitness_c1_coeff_one,
    rationalWitness_c0_coeff_one]
  norm_num

end WeierstrassPencilDegrees

#print axioms WeierstrassPencilDegrees.weierstrass_identity_pencil
#print axioms WeierstrassPencilDegrees.weierstrass_equation_of_basepoint
#print axioms WeierstrassPencilDegrees.wpX_natDegree_eq_two
#print axioms WeierstrassPencilDegrees.wpY_natDegree_eq_three
#print axioms WeierstrassPencilDegrees.wpAW_natDegree_eq_four
#print axioms WeierstrassPencilDegrees.wpBW_natDegree_eq_six
#print axioms WeierstrassPencilDegrees.rationalWitness_wpX_deg
#print axioms WeierstrassPencilDegrees.rationalWitness_wpY_deg
#print axioms WeierstrassPencilDegrees.rationalWitness_wpAW_deg
#print axioms WeierstrassPencilDegrees.rationalWitness_wpBW_deg
