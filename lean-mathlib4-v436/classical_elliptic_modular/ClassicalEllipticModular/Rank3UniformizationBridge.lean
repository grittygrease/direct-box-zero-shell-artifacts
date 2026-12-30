import ClassicalEllipticModular.Rank3EllipticNet

open ClassicalEllipticModular.Rank3EllipticNet

namespace Rank3UniformizationBridge

theorem sigma3Net_vec3_public (q zP zQ zZ : ℂ) (u w t : ℤ) :
    sigma3Net q zP zQ zZ (vec3 u w t) =
      sigmaNormProd q (((u : ℂ) * zP) + ((w : ℂ) * zQ) + ((t : ℂ) * zZ)) /
        (sigmaNormProd q zP ^ (u ^ 2 - u * w - u * t) *
         sigmaNormProd q zQ ^ (w ^ 2 - u * w - w * t) *
         sigmaNormProd q zZ ^ (t ^ 2 - u * t - w * t) *
         sigmaNormProd q (zP + zQ) ^ (u * w) *
         sigmaNormProd q (zP + zZ) ^ (u * t) *
         sigmaNormProd q (zQ + zZ) ^ (w * t)) := by
  simp [sigma3Net, vec3]

def SigmaAllNonzero (q zP zQ zZ : ℂ) : Prop :=
  ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    sigmaNormProd q (((a : ℂ) * zP) + ((b : ℂ) * zQ) + ((c : ℂ) * zZ)) ≠ 0

theorem sigmaBaseNonzero_of_allNonzero {q zP zQ zZ : ℂ}
    (h : SigmaAllNonzero q zP zQ zZ) : SigmaBaseNonzero q zP zQ zZ := by
  have hP := h 1 0 0 (by norm_num)
  have hQ := h 0 1 0 (by norm_num)
  have hZ := h 0 0 1 (by norm_num)
  have hPQ := h 1 1 0 (by norm_num)
  have hPZ := h 1 0 1 (by norm_num)
  have hQZ := h 0 1 1 (by norm_num)
  norm_num at hP hQ hZ hPQ hPZ hQZ
  exact ⟨hP, hQ, hZ, hPQ, hPZ, hQZ⟩

theorem slice1Nonvanishing_sigma3Net {q zP zQ zZ : ℂ}
    (h : SigmaAllNonzero q zP zQ zZ) :
    Slice1Nonvanishing (sigma3Net q zP zQ zZ) := by
  have hb : SigmaBaseNonzero q zP zQ zZ := sigmaBaseNonzero_of_allNonzero h
  have hPmZ : sigmaNormProd q (zP - zZ) ≠ 0 := by
    have h1 := h 1 0 (-1) (by norm_num)
    norm_num at h1
    exact h1
  have hQmZ : sigmaNormProd q (zQ - zZ) ≠ 0 := by
    have h1 := h 0 1 (-1) (by norm_num)
    norm_num at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [sigma3Net_vec3_public]
    have huv' : u ≠ 0 ∨ v ≠ 0 := by
      rcases eq_or_ne u 0 with rfl | hu
      · right
        intro hv
        exact huv (by simp [hv])
      · left; exact hu
    have hnz : sigmaNormProd q (((u : ℂ) * zP) + ((v : ℂ) * zQ) + ((0 : ℂ) * zZ)) ≠ 0 := by
      have h1 := h u v 0 (by
        rcases huv' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h'))
      convert h1 using 2
      ring
    have hden : (sigmaNormProd q zP ^ (u ^ 2 - u * v - u * 0) *
        sigmaNormProd q zQ ^ (v ^ 2 - u * v - v * 0) *
        sigmaNormProd q zZ ^ (0 ^ 2 - u * 0 - v * 0) *
        sigmaNormProd q (zP + zQ) ^ (u * v) *
        sigmaNormProd q (zP + zZ) ^ (u * 0) *
        sigmaNormProd q (zQ + zZ) ^ (v * 0)) ≠ 0 := by
      repeat' apply mul_ne_zero
      · exact zpow_ne_zero _ hb.hP
      · exact zpow_ne_zero _ hb.hQ
      · exact zpow_ne_zero _ hb.hZ
      · exact zpow_ne_zero _ hb.hPQ
      · exact zpow_ne_zero _ hb.hPZ
      · exact zpow_ne_zero _ hb.hQZ
    exact div_ne_zero hnz hden
  · rw [show vec3 0 0 1 = e3 by simp, sigma3Net_e3 hb.hZ]
    exact one_ne_zero
  · rw [show vec3 1 0 1 = e1 + e3 by simp, sigma3Net_e1_add_e3 hb.hPZ]
    exact one_ne_zero
  · have hvec : vec3 (-1) 0 1 = -(e1 - e3) := by
      apply vec3_ext <;> simp [e1, e3, vec3]
    rw [hvec, sigma3Net_neg, sigma3Net_e1_sub_e3 hb.hP hb.hZ hb.hPZ]
    have hnum : sigmaNormProd q (zP - zZ) * sigmaNormProd q (zP + zZ) ≠ 0 :=
      mul_ne_zero hPmZ hb.hPZ
    exact neg_ne_zero.mpr (div_ne_zero hnum
      (mul_ne_zero (pow_ne_zero 2 hb.hP) (pow_ne_zero 2 hb.hZ)))
  · rw [show vec3 0 1 1 = e2 + e3 by simp, sigma3Net_e2_add_e3 hb.hQZ]
    exact one_ne_zero
  · have hvec : vec3 0 (-1) 1 = -(e2 - e3) := by
      apply vec3_ext <;> simp [e2, e3, vec3]
    rw [hvec, sigma3Net_neg, sigma3Net_e2_sub_e3 hb.hQ hb.hZ hb.hQZ]
    have hnum : sigmaNormProd q (zQ - zZ) * sigmaNormProd q (zQ + zZ) ≠ 0 :=
      mul_ne_zero hQmZ hb.hQZ
    exact neg_ne_zero.mpr (div_ne_zero hnum
      (mul_ne_zero (pow_ne_zero 2 hb.hQ) (pow_ne_zero 2 hb.hZ)))

theorem isAlgebraicRank3Net_sigma3Net {q A B zP zQ zZ : ℂ}
    {P Q Z : ShortWeierstrassPoint A B}
    (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (hU : UniformizesTriple q A B zP zQ zZ P Q Z)
    (hne : Slice1Nonvanishing (sigma3Net q zP zQ zZ)) :
    IsAlgebraicRank3Net A B P Q Z (sigma3Net q zP zQ zZ) := by
  have hb : SigmaBaseNonzero q zP zQ zZ :=
    sigmaBaseNonzero_of_slice1Nonvanishing hne
  refine {
    net := isEllipticNet_sigma3Net hq hb
    W_e1 := sigma3Net_e1 hb.hP
    W_e2 := sigma3Net_e2 hb.hQ
    W_e3 := sigma3Net_e3 hb.hZ
    W_e1_add_e2 := sigma3Net_e1_add_e2 hb.hPQ
    W_e1_add_e3 := sigma3Net_e1_add_e3 hb.hPZ
    W_e2_add_e3 := sigma3Net_e2_add_e3 hb.hQZ
    W_two_e1 := by rw [sigma3Net_two_e1]; exact hU.two_P
    W_two_e2 := by rw [sigma3Net_two_e2]; exact hU.two_Q
    W_two_e3 := by rw [sigma3Net_two_e3]; exact hU.two_Z
    W_three_e1 := by rw [sigma3Net_three_e1]; exact hU.three_P
    W_three_e2 := by rw [sigma3Net_three_e2]; exact hU.three_Q
    W_three_e3 := by rw [sigma3Net_three_e3]; exact hU.three_Z
    W_four_e1 := by rw [sigma3Net_four_e1]; exact hU.four_P
    W_four_e2 := by rw [sigma3Net_four_e2]; exact hU.four_Q
    W_four_e3 := by rw [sigma3Net_four_e3]; exact hU.four_Z
    W_e1_sub_e2 := by
      rw [sigma3Net_e1_sub_e2 hb.hP hb.hQ hb.hPQ]; exact hU.pair_PQ
    W_e1_sub_e3 := by
      rw [sigma3Net_e1_sub_e3 hb.hP hb.hZ hb.hPZ]; exact hU.pair_PZ
    W_e2_sub_e3 := by
      rw [sigma3Net_e2_sub_e3 hb.hQ hb.hZ hb.hQZ]; exact hU.pair_QZ
    W_two_e1_add_e2 := by
      rw [sigma3Net_two_e1_add_e2 hb.hP hb.hQ hb.hPQ]; exact hU.chord_PQ
    W_e1_add_two_e2 := by
      rw [sigma3Net_e1_add_two_e2 hb.hP hb.hQ hb.hPQ]; exact hU.chord_QP
    W_e1_add_e2_add_e3 := by
      rw [sigma3Net_e1_add_e2_add_e3 q zP zQ zZ hb.hP hb.hQ hb.hZ hb.hPQ hb.hPZ hb.hQZ]
      exact hU.three_point
  }

end Rank3UniformizationBridge

#print axioms Rank3UniformizationBridge.slice1Nonvanishing_sigma3Net
#print axioms Rank3UniformizationBridge.isAlgebraicRank3Net_sigma3Net
