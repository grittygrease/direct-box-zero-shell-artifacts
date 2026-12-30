import ClassicalEllipticModular.Rank3EllipticNet

namespace WeierstrassPUniformization

theorem weierstrassP_map_to_shortCurve (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    let A : ℂ := -L.g₂ / 4
    let B : ℂ := -L.g₃ / 4
    ((1 / 2 : ℂ) * L.derivWeierstrassP z) ^ 2 =
      (L.weierstrassP z) ^ 3 + A * L.weierstrassP z + B := by
  dsimp
  have h := PeriodPair.derivWeierstrassP_sq L z hz
  calc ((1 / 2 : ℂ) * L.derivWeierstrassP z) ^ 2
      = (1 / 4 : ℂ) * (L.derivWeierstrassP z) ^ 2 := by ring
    _ = (1 / 4 : ℂ) * (4 * (L.weierstrassP z) ^ 3 - L.g₂ * L.weierstrassP z - L.g₃) := by
        rw [h]
    _ = (L.weierstrassP z) ^ 3 + (-L.g₂ / 4) * L.weierstrassP z + (-L.g₃ / 4) := by ring

theorem weierstrassP_map_neg_sign (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    let A : ℂ := -L.g₂ / 4
    let B : ℂ := -L.g₃ / 4
    ((-1 / 2 : ℂ) * L.derivWeierstrassP z) ^ 2 =
      (L.weierstrassP z) ^ 3 + A * L.weierstrassP z + B := by
  have h := weierstrassP_map_to_shortCurve L z hz
  rw [show (-1 / 2 : ℂ) * L.derivWeierstrassP z = -((1 / 2 : ℂ) * L.derivWeierstrassP z) by ring]
  simpa using h

theorem weierstrassP_map_periodic (L : PeriodPair) (z : ℂ) (l : L.lattice) :
    L.weierstrassP (z + l) = L.weierstrassP z ∧
      L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  ⟨PeriodPair.weierstrassP_add_coe L z l, PeriodPair.derivWeierstrassP_add_coe L z l⟩

theorem weierstrassP_map_neg (L : PeriodPair) (z : ℂ) :
    L.weierstrassP (-z) = L.weierstrassP z ∧
      L.derivWeierstrassP (-z) = -L.derivWeierstrassP z :=
  ⟨PeriodPair.weierstrassP_neg L z, PeriodPair.derivWeierstrassP_neg L z⟩

end WeierstrassPUniformization

#print axioms WeierstrassPUniformization.weierstrassP_map_to_shortCurve
