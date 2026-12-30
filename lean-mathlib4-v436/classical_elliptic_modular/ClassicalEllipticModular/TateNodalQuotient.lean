import ClassicalEllipticModular.Rank3EllipticNet

namespace TateNodalQuotient
open ClassicalEllipticModular.Rank3EllipticNet

lemma complex_sin_eq_exp (z : ℂ) :
    Complex.sin z =
      (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) / (2 * Complex.I) := by
  have h1 := Complex.exp_mul_I z
  have h2 := Complex.exp_mul_I (-z)
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [h1, h2]
  field_simp [Complex.I_ne_zero]
  simp
  ring

lemma sigmaNormProd_zero_eq_w (z : ℂ) :
    sigmaNormProd 0 z =
      (Complex.exp ((Real.pi : ℂ) * Complex.I * z) -
        Complex.exp (-((Real.pi : ℂ) * Complex.I * z))) /
        (2 * Complex.I * (Real.pi : ℂ)) := by
  rw [sigmaNormProd_cusp_zero]
  have hsin := complex_sin_eq_exp ((Real.pi : ℂ) * z)
  have harg1 : ((Real.pi : ℂ) * z) * Complex.I = (Real.pi : ℂ) * Complex.I * z := by ring
  have harg2 : -((Real.pi : ℂ) * z) * Complex.I = -((Real.pi : ℂ) * Complex.I * z) := by ring
  rw [hsin, harg1, harg2]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']

lemma sigmaNormProd_zero_single (z : ℂ) :
    sigmaNormProd 0 z =
      (Complex.exp ((Real.pi : ℂ) * Complex.I * z) -
        (Complex.exp ((Real.pi : ℂ) * Complex.I * z))⁻¹) /
        (2 * Complex.I * (Real.pi : ℂ)) := by
  rw [sigmaNormProd_zero_eq_w, Complex.exp_neg]

lemma sigmaNormProd_zero_eq_S (z : ℂ) :
    sigmaNormProd 0 z =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) - 1) /
        (2 * Complex.I * (Real.pi : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * z)) := by
  rw [sigmaNormProd_zero_single]
  have hw : Complex.exp ((Real.pi : ℂ) * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hsq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * z) ^ 2 := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * z =
      ((Real.pi : ℂ) * Complex.I * z) + ((Real.pi : ℂ) * Complex.I * z) by ring,
      Complex.exp_add]
    ring
  rw [hsq]
  field_simp [hw]

theorem hasDerivAt_sigmaNormProd_zero_cusp :
    HasDerivAt (sigmaNormProd 0) 1 0 := by
  simpa using hasDerivAt_sigmaNormProd_zero (q := 0) (by norm_num)

theorem nodal_param_on_curve {K : Type*} [Field K] (S : K) (hS : S ≠ 1) :
    let x := S / (S - 1) ^ 2
    let y := S / (S - 1) ^ 3
    y ^ 2 + x * y = x ^ 3 := by
  have h : S - 1 ≠ 0 := sub_ne_zero.mpr hS
  dsimp
  field_simp [h]
  ring_nf

lemma exp_pi_I_add (a b : ℂ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (a + b)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * a) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * b) := by
  rw [show (Real.pi : ℂ) * Complex.I * (a + b) =
      (Real.pi : ℂ) * Complex.I * a + (Real.pi : ℂ) * Complex.I * b by ring,
    Complex.exp_add]

lemma exp_pi_I_linear (zP zQ zZ : ℂ) (u w t : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I *
      (((u : ℂ) * zP) + ((w : ℂ) * zQ) + ((t : ℂ) * zZ))) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * zP) ^ u *
        Complex.exp ((Real.pi : ℂ) * Complex.I * zQ) ^ w *
        Complex.exp ((Real.pi : ℂ) * Complex.I * zZ) ^ t := by
  rw [show (Real.pi : ℂ) * Complex.I *
      (((u : ℂ) * zP) + ((w : ℂ) * zQ) + ((t : ℂ) * zZ)) =
      ((u : ℂ) * ((Real.pi : ℂ) * Complex.I * zP) +
        (w : ℂ) * ((Real.pi : ℂ) * Complex.I * zQ) +
        (t : ℂ) * ((Real.pi : ℂ) * Complex.I * zZ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul,
    Complex.exp_int_mul, Complex.exp_int_mul]

lemma sigmaNormProd_zero_add (a b : ℂ) :
    sigmaNormProd 0 (a + b) =
      ((Complex.exp ((Real.pi : ℂ) * Complex.I * a) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * b)) -
        (Complex.exp ((Real.pi : ℂ) * Complex.I * a) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * b))⁻¹) /
        (2 * Complex.I * (Real.pi : ℂ)) := by
  rw [sigmaNormProd_zero_single, exp_pi_I_add]

lemma sigmaNormProd_zero_linear (zP zQ zZ : ℂ) (u w t : ℤ) :
    sigmaNormProd 0 (((u : ℂ) * zP) + ((w : ℂ) * zQ) + ((t : ℂ) * zZ)) =
      ((Complex.exp ((Real.pi : ℂ) * Complex.I * zP) ^ u *
          Complex.exp ((Real.pi : ℂ) * Complex.I * zQ) ^ w *
          Complex.exp ((Real.pi : ℂ) * Complex.I * zZ) ^ t) -
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zP) ^ u *
          Complex.exp ((Real.pi : ℂ) * Complex.I * zQ) ^ w *
          Complex.exp ((Real.pi : ℂ) * Complex.I * zZ) ^ t)⁻¹) /
        (2 * Complex.I * (Real.pi : ℂ)) := by
  rw [sigmaNormProd_zero_single, exp_pi_I_linear]

lemma mul_div_pow_zpow (X Y C : ℂ) (p q : ℤ) (hC : C ≠ 0) :
    (X / C ^ p) * (Y / C ^ q) = (X * Y) / C ^ (p + q) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rw [show (C ^ p)⁻¹ = C ^ (-p : ℤ) by rw [zpow_neg],
      show (C ^ q)⁻¹ = C ^ (-q : ℤ) by rw [zpow_neg],
      show (C ^ (p + q))⁻¹ = C ^ (-(p + q) : ℤ) by rw [zpow_neg]]
  calc
    X * C ^ (-p : ℤ) * (Y * C ^ (-q : ℤ))
        = X * Y * (C ^ (-p : ℤ) * C ^ (-q : ℤ)) := by ring
    _ = X * Y * C ^ ((-p : ℤ) + (-q : ℤ)) := by rw [zpow_add₀ hC]
    _ = X * Y * C ^ (-(p + q) : ℤ) := by
        rw [show (-p : ℤ) + (-q : ℤ) = -(p + q) by ring]

lemma quotient_den_identity (A P C : ℂ) (S : ℤ) (hC : C ≠ 0) :
    (A / C) / (P / C ^ S) = C ^ (S - 1) * (A / P) := by
  rw [div_eq_mul_inv, inv_div]
  simp only [div_eq_mul_inv]
  rw [show C⁻¹ = C ^ (-1 : ℤ) by simp]
  calc
    A * C ^ (-1 : ℤ) * (C ^ S * P⁻¹)
        = A * P⁻¹ * (C ^ (-1 : ℤ) * C ^ S) := by ring
    _ = A * P⁻¹ * C ^ ((-1 : ℤ) + S) := by rw [← zpow_add₀ hC]
    _ = C ^ (S - 1) * (A * P⁻¹) := by
        rw [show (-1 : ℤ) + S = S - 1 by ring]
        ring

lemma six_quotient_zpow_identity (a b1 b2 b3 b4 b5 b6 c : ℂ)
    (p1 p2 p3 p4 p5 p6 : ℤ) (hc : c ≠ 0) :
    (a / c) / (((b1 / c) ^ p1) * ((b2 / c) ^ p2) * ((b3 / c) ^ p3) *
      ((b4 / c) ^ p4) * ((b5 / c) ^ p5) * ((b6 / c) ^ p6)) =
    c ^ (p1 + p2 + p3 + p4 + p5 + p6 - 1) *
      (a / (b1 ^ p1 * b2 ^ p2 * b3 ^ p3 * b4 ^ p4 * b5 ^ p5 * b6 ^ p6)) := by
  rw [div_zpow, div_zpow, div_zpow, div_zpow, div_zpow, div_zpow]
  rw [mul_div_pow_zpow _ _ _ _ _ hc]
  rw [mul_div_pow_zpow _ _ _ _ _ hc]
  rw [mul_div_pow_zpow _ _ _ _ _ hc]
  rw [mul_div_pow_zpow _ _ _ _ _ hc]
  rw [mul_div_pow_zpow _ _ _ _ _ hc]
  rw [quotient_den_identity _ _ _ _ hc]

noncomputable def nodalRank3Net (wP wQ wZ : ℂ) (v : Vec3) : ℂ :=
  let u := v 0; let w := v 1; let t := v 2
  let W := wP ^ u * wQ ^ w * wZ ^ t
  (W - W⁻¹) /
    ((wP - wP⁻¹) ^ (u ^ 2 - u * w - u * t) *
     (wQ - wQ⁻¹) ^ (w ^ 2 - u * w - w * t) *
     (wZ - wZ⁻¹) ^ (t ^ 2 - u * t - w * t) *
     (wP * wQ - (wP * wQ)⁻¹) ^ (u * w) *
     (wP * wZ - (wP * wZ)⁻¹) ^ (u * t) *
     (wQ * wZ - (wQ * wZ)⁻¹) ^ (w * t))

theorem sigma3Net_zero_eq_nodal (zP zQ zZ : ℂ) (v : Vec3) :
    sigma3Net 0 zP zQ zZ v =
      (2 * Complex.I * (Real.pi : ℂ)) ^
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 - v 0 * v 2 - v 1 * v 2 - 1) *
      nodalRank3Net
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zP))
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zQ))
        (Complex.exp ((Real.pi : ℂ) * Complex.I * zZ)) v := by
  let c : ℂ := 2 * Complex.I * (Real.pi : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  dsimp [sigma3Net, nodalRank3Net]
  rw [sigmaNormProd_zero_linear zP zQ zZ (v 0) (v 1) (v 2)]
  rw [sigmaNormProd_zero_single zP, sigmaNormProd_zero_single zQ,
    sigmaNormProd_zero_single zZ]
  rw [sigmaNormProd_zero_add zP zQ, sigmaNormProd_zero_add zP zZ,
    sigmaNormProd_zero_add zQ zZ]
  change _ = c ^ _ * _
  rw [six_quotient_zpow_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc]
  congr 2
  ring

end TateNodalQuotient

#print axioms TateNodalQuotient.sigma3Net_zero_eq_nodal
#print axioms TateNodalQuotient.hasDerivAt_sigmaNormProd_zero_cusp
