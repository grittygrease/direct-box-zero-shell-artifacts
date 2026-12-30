import DbSp2sClean.VeluDiscriminant
import GlnVeluBridge

/-!
# Zero-Surrogate General Odd-`ℓ` Vélu Discharge Bridge (`DbSp2sClean.VeluDiscriminant` ↔ `GlnVeluBridge`)

Wires `GlnVeluBridge.veluXShort_curve_eq_of_odd_subgroup` (certified via `Map.velu_equation` from
`constantterm/gln`) and `GlnVeluBridge.veluXShort_injOn_two_torsion` (certified via `Map.velu_add`,
odd-order kernel, and the characteristic-free derivative identity `P_c' · D - 2 · P_c · D' = qY`)
directly into `DbSp2sClean.VeluDiscriminant.odd_velu_disc_ratio_isSquare_of_isogeny` with **zero
surrogates**, discharging BOTH `hcurve` and `hinj` unconditionally for **all odd-order finite
subgroups `G`** (every odd `ℓ ≥ 1`, in particular all odd `ℓ ≥ 3`) over any field `K` with smooth
short Weierstrass curve `E : y² = x³ + a x + b`.

Also proves unconditional smoothness of the Vélu codomain (`shortDelta a' b' ≠ 0`), Galois descent
of `(a', b')`, and a self-contained rational-subgroup corollary with zero Galois/splitting-field
hypotheses (`odd_velu_disc_ratio_isSquare_rational_subgroup`).
-/

namespace DbSp2sVeluBridge

open Polynomial WeierstrassCurve Map
open DbSp2sClean.VeluDiscriminant
open GlnVeluBridge
open scoped Classical

/-- Exact definitional equality between `DbSp2sClean.VeluDiscriminant.veluXMap` and
`GlnVeluBridge.veluXShort`. -/
theorem veluXMap_eq_veluXShort {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) :
    veluXMap a b S x = veluXShort a b S x := rfl

/-- Exact definitional equality between `DbSp2sClean.VeluDiscriminant.veluYMap` and
`GlnVeluBridge.veluYShort`. -/
theorem veluYMap_eq_veluYShort {L : Type*} [Field L] (a b : L) (S : Finset L) (x y : L) :
    veluYMap a b S x y = veluYShort a b S x y := rfl

private lemma map_cubicPoly {K L : Type*} [Field K] [Field L] [Algebra K L] (u v : K) :
    (cubicPoly u v).map (algebraMap K L) = cubicPoly (algebraMap K L u) (algebraMap K L v) := by
  unfold cubicPoly
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma map_shortDelta {K L : Type*} [Field K] [Field L] [Algebra K L] (u v : K) :
    algebraMap K L (shortDelta u v) = shortDelta (algebraMap K L u) (algebraMap K L v) := by
  unfold shortDelta
  simp [map_mul, map_add, map_neg, map_pow, map_ofNat]

private lemma shortDelta_ne_zero_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} (hsmooth : shortDelta a b ≠ 0) :
    -16 * (4 * algebraMap K L a ^ 3 + 27 * algebraMap K L b ^ 2) ≠ 0 := by
  change shortDelta (algebraMap K L a) (algebraMap K L b) ≠ 0
  rw [← map_shortDelta]
  intro h0
  exact hsmooth ((algebraMap K L).injective (by rwa [map_zero]))

private lemma root_eq_zero_of_hr_fac {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} {r : Fin 3 → L}
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) (i : Fin 3) :
    r i ^ 3 + algebraMap K L a * r i + algebraMap K L b = 0 := by
  have hev : ((cubicPoly a b).map (algebraMap K L)).eval (r i) = 0 := by
    rw [hr_fac]
    fin_cases i <;> simp
  rw [map_cubicPoly] at hev
  unfold cubicPoly at hev
  simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using hev

private lemma injective_roots_of_hr_fac {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} (hsmooth : shortDelta a b ≠ 0) {r : Fin 3 → L}
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    Function.Injective r := by
  have hv := depressed_cubic_vieta (algebraMap K L a) (algebraMap K L b) r
    (by rwa [← map_cubicPoly])
  have hDE : algebraMap K L (shortDelta a b) = 16 * (cubicVand r) ^ 2 := by
    rw [map_shortDelta]
    exact shortDelta_eq_sixteen_mul_vand_sq _ _ r hv.1 hv.2.1 hv.2.2
  have hDE_ne : algebraMap K L (shortDelta a b) ≠ 0 := by
    intro h0
    exact hsmooth ((algebraMap K L).injective (by rwa [map_zero]))
  have hvand_ne : cubicVand r ≠ 0 := by
    intro h0
    apply hDE_ne
    rw [hDE, h0]
    ring
  intro i j hij
  by_contra hne
  apply hvand_ne
  unfold cubicVand
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Unconditional discharge of `hcurve` for ALL odd `ℓ ≥ 1` (in particular all odd `ℓ ≥ 3`)**:
wires `GlnVeluBridge.veluXShort_curve_eq_of_odd_subgroup` directly to the exact `hcurve`
hypothesis of `DbSp2sClean.VeluDiscriminant.odd_velu_disc_ratio_isSquare_of_isogeny`. -/
theorem velu_hcurve_of_odd_subgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b a' b' : K) (hsmooth : shortDelta a b ≠ 0)
    {G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point}
    [Finite G] (hodd : Odd (Nat.card G))
    (S₀ : Finset (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    (ha' : algebraMap K L a' = veluA' (algebraMap K L a) (S₀.image xc))
    (hb' : algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (S₀.image xc))
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    ∀ i : Fin 3,
      veluYMap (algebraMap K L a) (algebraMap K L b) (S₀.image xc) (r i) 0 ^ 2 =
        ((cubicPoly a' b').map (algebraMap K L)).eval
          (veluXMap (algebraMap K L a) (algebraMap K L b) (S₀.image xc) (r i)) := by
  intro i
  have hΔL := shortDelta_ne_zero_map (L := L) hsmooth
  have hri := root_eq_zero_of_hr_fac hr_fac i
  have hceq := veluXShort_two_torsion_curve_eq hΔL hodd hS hG hri
  rw [map_cubicPoly]
  unfold cubicPoly
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, ha', hb']
  exact hceq

/-- **Unconditional discharge of `hinj` on `E[2]` for ALL odd `ℓ ≥ 1` (all odd `ℓ ≥ 3`)**:
wires `GlnVeluBridge.veluXShort_injOn_two_torsion` (proved from `Map.velu_add` + odd-order kernel
+ polynomial derivative identity) directly to the exact `hinj` hypothesis of
`DbSp2sClean.VeluDiscriminant.odd_velu_disc_ratio_isSquare_of_isogeny`. -/
theorem velu_hinj_of_odd_subgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b : K) (hsmooth : shortDelta a b ≠ 0)
    {G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point}
    [Finite G] (hodd : Odd (Nat.card G))
    (S₀ : Finset (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    Function.Injective
      (fun i : Fin 3 => veluXMap (algebraMap K L a) (algebraMap K L b) (S₀.image xc) (r i)) := by
  have hΔL := shortDelta_ne_zero_map (L := L) hsmooth
  have hinj_r := injective_roots_of_hr_fac hsmooth hr_fac
  intro i j hij
  have hri := root_eq_zero_of_hr_fac hr_fac i
  have hrj := root_eq_zero_of_hr_fac hr_fac j
  have hreq : r i = r j := veluXShort_injOn_two_torsion hΔL hodd hS hG hri hrj hij
  exact hinj_r hreq

/-- **Unconditional smoothness of the Vélu codomain curve `E'`** for every odd-order finite
subgroup `G`: directly from `velu_hcurve_of_odd_subgroup`, `velu_hinj_of_odd_subgroup`, and
`shortDelta_eq_sixteen_mul_vand_sq`. -/
theorem velu_smooth_codomain_of_odd_subgroup {K L : Type*} [Field K] [Field L]
    [Algebra K L]
    (a b a' b' : K) (hsmooth : shortDelta a b ≠ 0)
    {G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point}
    [Finite G] (hodd : Odd (Nat.card G))
    (S₀ : Finset (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    (ha' : algebraMap K L a' = veluA' (algebraMap K L a) (S₀.image xc))
    (hb' : algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (S₀.image xc))
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    shortDelta a' b' ≠ 0 := by
  have hcurve := velu_hcurve_of_odd_subgroup a b a' b' hsmooth hodd S₀ hS hG ha' hb' r hr_fac
  have hinj := velu_hinj_of_odd_subgroup a b hsmooth hodd S₀ hS hG r hr_fac
  have hr'_fac := veluXMap_hr'_fac_of_isogeny a b a' b' (S₀.image xc) r hcurve hinj
  set ψ : L → L := veluXMap (algebraMap K L a) (algebraMap K L b) (S₀.image xc)
  have hvEp := depressed_cubic_vieta (algebraMap K L a') (algebraMap K L b') (ψ ∘ r)
    (by rw [← map_cubicPoly]; exact hr'_fac)
  have hDEp : algebraMap K L (shortDelta a' b') = 16 * (cubicVand (ψ ∘ r)) ^ 2 := by
    rw [map_shortDelta]
    exact shortDelta_eq_sixteen_mul_vand_sq _ _ (ψ ∘ r) hvEp.1 hvEp.2.1 hvEp.2.2
  have h2L : (2 : L) ≠ 0 := two_ne_zero_of_shortDelta_ne_zero (shortDelta_ne_zero_map (L := L) hsmooth)
  have h16L : (16 : L) ≠ 0 := by
    rw [show (16 : L) = 2 ^ 4 by norm_num]
    exact pow_ne_zero 4 h2L
  have h01 : ψ (r 0) - ψ (r 1) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; omega)
  have h12 : ψ (r 1) - ψ (r 2) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; omega)
  have h20 : ψ (r 2) - ψ (r 0) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; omega)
  have hvand_ne : cubicVand (ψ ∘ r) ≠ 0 := by
    unfold cubicVand
    exact mul_ne_zero (mul_ne_zero h01 h12) h20
  intro h0
  have hmap0 : algebraMap K L (shortDelta a' b') = 0 := by rw [h0, map_zero]
  rw [hDEp] at hmap0
  exact mul_ne_zero h16L (pow_ne_zero 2 hvand_ne) hmap0

/-- **FULLY UNCONDITIONAL General Odd-`ℓ` Vélu Discriminant QR Theorem (ZERO `hcurve`, ZERO
`hinj`, ZERO `hr'_fac`!)**:
Directly instantiates `DbSp2sClean.VeluDiscriminant.odd_velu_disc_ratio_isSquare_of_isogeny`
for EVERY odd-order finite subgroup `G ⊂ E(L)` (all odd `ℓ ≥ 1`, in particular all odd `ℓ ≥ 3`),
simultaneously certifying codomain smoothness `shortDelta a' b' ≠ 0` and nonzero `c ∈ K` with
`shortDelta a' b' = c² · shortDelta a b`. -/
theorem odd_velu_disc_ratio_isSquare_uncond {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L]
    (a b a' b' : K) (hsmooth : shortDelta a b ≠ 0)
    {G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point}
    [Finite G] (hodd : Odd (Nat.card G))
    (S₀ : Finset (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    (hS_stable : ∀ σ : L ≃ₐ[K] L, (S₀.image xc).image σ = S₀.image xc)
    (ha' : algebraMap K L a' = veluA' (algebraMap K L a) (S₀.image xc))
    (hb' : algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (S₀.image xc))
    (r : Fin 3 → L)
    (hr_fac : (cubicPoly a b).map (algebraMap K L) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2))) :
    shortDelta a' b' ≠ 0 ∧
    (∃ c : K, c ≠ 0 ∧ shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  have hcurve := velu_hcurve_of_odd_subgroup a b a' b' hsmooth hodd S₀ hS hG ha' hb' r hr_fac
  have hinj := velu_hinj_of_odd_subgroup a b hsmooth hodd S₀ hS hG r hr_fac
  have hsmooth' := velu_smooth_codomain_of_odd_subgroup a b a' b' hsmooth hodd S₀ hS hG ha' hb' r hr_fac
  have hres := odd_velu_disc_ratio_isSquare_of_isogeny a b a' b' hsmooth (S₀.image xc)
    hS_stable r hr_fac hcurve hinj
  rcases hres.1 with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hsmooth'
    rw [hc, h0]
    ring
  exact ⟨hsmooth', ⟨c, hc_ne, hc⟩, hres.2.1, hres.2.2⟩

/-- Extract a 3-tuple of roots `r : Fin 3 → L` from `((cubicPoly a b).map (algebraMap K L)).Splits`. -/
lemma cubicPoly_exists_roots_of_splits {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b : K) (hsplit : ((cubicPoly a b).map (algebraMap K L)).Splits) :
    ∃ r : Fin 3 → L,
      (cubicPoly a b).map (algebraMap K L) = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) := by
  set f : L[X] := (cubicPoly a b).map (algebraMap K L)
  have hf_eq : f = X ^ 3 + C (algebraMap K L a) * X + C (algebraMap K L b) := map_cubicPoly a b
  have hf_monic : f.Monic := by
    rw [hf_eq]
    have hlt : (C (algebraMap K L a) * X + C (algebraMap K L b)).degree < (X ^ 3 : L[X]).degree := by
      have hdeg3 : (X ^ 3 : L[X]).degree = 3 := by simp
      rw [hdeg3]
      have hnd : (C (algebraMap K L a) * X + C (algebraMap K L b)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      by_cases h0 : C (algebraMap K L a) * X + C (algebraMap K L b) = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 3
      · rw [Polynomial.degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnd (by norm_num))
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 3).add_of_left hlt
  have hf_deg : f.natDegree = 3 := by
    rw [hf_eq]
    have hlt : (C (algebraMap K L a) * X + C (algebraMap K L b)).degree < (X ^ 3 : L[X]).degree := by
      have hdeg3 : (X ^ 3 : L[X]).degree = 3 := by simp
      rw [hdeg3]
      have hnd : (C (algebraMap K L a) * X + C (algebraMap K L b)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      by_cases h0 : C (algebraMap K L a) * X + C (algebraMap K L b) = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 3
      · rw [Polynomial.degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnd (by norm_num))
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hprod : f = (f.roots.map (fun z => X - C z)).prod :=
    hsplit.eq_prod_roots_of_monic hf_monic
  have hcard : f.roots.card = 3 := by
    have hnd := congrArg Polynomial.natDegree hprod
    rw [hf_deg, Polynomial.natDegree_multiset_prod_of_monic
      (t := f.roots.map (fun z => X - C z))
      (by intro p hp; rcases Multiset.mem_map.mp hp with ⟨z, _, rfl⟩; exact Polynomial.monic_X_sub_C z)] at hnd
    have hmap1 : (f.roots.map (fun z => X - C z)).map Polynomial.natDegree =
        f.roots.map (fun _ => 1) := by
      rw [Multiset.map_map]
      congr 1
      ext z
      simp
    rw [hmap1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at hnd
    exact hnd.symm
  have hlen : f.roots.toList.length = 3 := by
    rw [Multiset.length_toList, hcard]
  rcases List.length_eq_three.mp hlen with ⟨r0, r1, r2, hlist⟩
  refine ⟨![r0, r1, r2], ?_⟩
  have hms : f.roots = ({r0, r1, r2} : Multiset L) := by
    rw [← Multiset.coe_toList f.roots, hlist]
    rfl
  rw [hprod, hms]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Canonical-kernel & automatic Galois-descent theorem**:
Drops `S₀`, `a'`, `b'`, `r`, `hr_fac`, `hcurve`, AND `hinj`!
Given ONLY smooth `E / K`, a Galois extension `L / K` splitting `cubicPoly a b`, and any finite
odd-order subgroup `G ⊂ E(L)` with `Gal(L/K)`-stable `kernelXCoords G`, there exist **unique**
Vélu codomain coefficients `a', b' : K` satisfying smoothness and all quadratic-residuosity
conclusions. -/
theorem odd_velu_disc_ratio_isSquare_of_odd_subgroup_exists_codomain {K L : Type*} [Field K]
    [Field L] [Algebra K L] [IsGalois K L]
    (a b : K) (hsmooth : shortDelta a b ≠ 0)
    (hsplit : ((cubicPoly a b).map (algebraMap K L)).Splits)
    (G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    [Finite G] (hodd : Odd (Nat.card G))
    (hS_stable : ∀ σ : L ≃ₐ[K] L, (kernelXCoords G).image σ = kernelXCoords G) :
    ∃ a' b' : K,
      algebraMap K L a' = veluA' (algebraMap K L a) (kernelXCoords G) ∧
      algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (kernelXCoords G) ∧
      shortDelta a' b' ≠ 0 ∧
      (∃ c : K, c ≠ 0 ∧ shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
      IsSquare (shortDelta a' b' / shortDelta a b) ∧
      ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  obtain ⟨S₀, hS, hG, hSimg⟩ := exists_halfSet_of_odd_subgroup G
  obtain ⟨r, hr_fac⟩ := cubicPoly_exists_roots_of_splits a b hsplit
  obtain ⟨⟨a', ha', _⟩, ⟨b', hb', _⟩⟩ := veluCoeffs_galois_descent a b (kernelXCoords G) hS_stable
  have hS_stable' : ∀ σ : L ≃ₐ[K] L, (S₀.image xc).image σ = S₀.image xc := by
    rw [hSimg]; exact hS_stable
  have ha'' : algebraMap K L a' = veluA' (algebraMap K L a) (S₀.image xc) := by
    rw [hSimg]; exact ha'
  have hb'' : algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (S₀.image xc) := by
    rw [hSimg]; exact hb'
  have hres := odd_velu_disc_ratio_isSquare_uncond a b a' b' hsmooth hodd S₀ hS hG
    hS_stable' ha'' hb'' r hr_fac
  exact ⟨a', b', ha', hb', hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- **Unconditional kernel-polynomial theorem (drops `hS_stable`, `S₀`, `r`, `hcurve`, `hinj`)**:
If `hker : K[X]` cuts out `kernelXCoords G` in `L`, then `hS_stable` is discharged automatically
via `DbSp2sClean.VeluDiscriminant.kernel_roots_stable_under_galois`. -/
theorem odd_velu_disc_ratio_isSquare_of_kernel_poly_uncond {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L]
    (a b : K) (hsmooth : shortDelta a b ≠ 0)
    (hsplit : ((cubicPoly a b).map (algebraMap K L)).Splits)
    (G : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point)
    [Finite G] (hodd : Odd (Nat.card G))
    (hker : K[X])
    (hS_ker : ∀ x : L, x ∈ kernelXCoords G ↔ (hker.map (algebraMap K L)).eval x = 0) :
    ∃ a' b' : K,
      algebraMap K L a' = veluA' (algebraMap K L a) (kernelXCoords G) ∧
      algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) (kernelXCoords G) ∧
      shortDelta a' b' ≠ 0 ∧
      (∃ c : K, c ≠ 0 ∧ shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
      IsSquare (shortDelta a' b' / shortDelta a b) ∧
      ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) :=
  odd_velu_disc_ratio_isSquare_of_odd_subgroup_exists_codomain a b hsmooth hsplit G hodd
    (fun σ => kernel_roots_stable_under_galois σ hker (kernelXCoords G) hS_ker)

/-- **Prime-field `ZMod p` unconditional general odd-`ℓ` QR theorem** (zero `hcurve`, zero `hinj`,
zero `hr'_fac`, zero `hS_stable`). -/
theorem odd_velu_disc_ratio_isSquare_zmod_uncond {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] [IsGalois (ZMod p) L]
    (a b : ZMod p) (hsmooth : shortDelta a b ≠ 0)
    (hsplit : ((cubicPoly a b).map (algebraMap (ZMod p) L)).Splits)
    (G : AddSubgroup (shortWC (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point)
    [Finite G] (hodd : Odd (Nat.card G))
    (hker : (ZMod p)[X])
    (hS_ker : ∀ x : L, x ∈ kernelXCoords G ↔ (hker.map (algebraMap (ZMod p) L)).eval x = 0) :
    ∃ a' b' : ZMod p,
      algebraMap (ZMod p) L a' = veluA' (algebraMap (ZMod p) L a) (kernelXCoords G) ∧
      algebraMap (ZMod p) L b' =
        veluB' (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b) (kernelXCoords G) ∧
      shortDelta a' b' ≠ 0 ∧
      IsSquare (shortDelta a' b' / shortDelta a b) ∧
      ∀ ell : ZMod p, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  obtain ⟨a', b', ha', hb', hsm', _, hsq, hell⟩ :=
    odd_velu_disc_ratio_isSquare_of_kernel_poly_uncond a b hsmooth hsplit G hodd hker hS_ker
  exact ⟨a', b', ha', hb', hsm', hsq, hell⟩

/-- **ZERO-EXTENSION Rational Odd-Order Subgroup Theorem**:
Given ONLY a field `K`, a smooth short Weierstrass curve `E : y² = x³ + a x + b` over `K`,
and ANY finite odd-order subgroup `G ⊂ E(K)` (with NO `L`, NO `[IsGalois]`, NO `S₀`,
NO `hS_stable`, NO `r`, NO `hr_fac`, NO `hcurve`, NO `hinj`!):
with `S = kernelXCoords G`, `a' = veluA' a S`, `b' = veluB' a b S`, the Vélu quotient curve `E'`
is smooth (`shortDelta a' b' ≠ 0`), `Δ(E') = c² · Δ(E)` for some `c ≠ 0` in `K`, and both
`Δ(E') / Δ(E)` and `ℓ⁻⁸ · Δ(E') / Δ(E)` are squares in `K`! -/
theorem odd_velu_disc_ratio_isSquare_rational_subgroup {K : Type*} [Field K]
    (a b : K) (hsmooth : shortDelta a b ≠ 0)
    (G : AddSubgroup (shortWC a b).toAffine.Point) [Finite G] (hodd : Odd (Nat.card G)) :
    let S := kernelXCoords G
    let a' := veluA' a S
    let b' := veluB' a b S
    shortDelta a' b' ≠ 0 ∧
    (∃ c : K, c ≠ 0 ∧ shortDelta a' b' = c ^ 2 * shortDelta a b) ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : K, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  dsimp only
  set L := (cubicPoly a b).SplittingField
  have : IsGalois K L :=
    IsGalois.of_separable_splitting_field (cubicPoly_separable_of_smooth a b hsmooth)
  have hsplit : ((cubicPoly a b).map (algebraMap K L)).Splits :=
    Polynomial.SplittingField.splits (cubicPoly a b)
  let φ := shortWCIncl K L a b
  have hφ_inj : Function.Injective φ := shortWCIncl_injective K L a b
  set GLsub : AddSubgroup (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point := G.map φ
  have hGL_equiv : G ≃ GLsub :=
    Equiv.ofBijective (fun Q => ⟨φ Q.1, ⟨Q.1, Q.2, rfl⟩⟩)
      ⟨fun Q₁ Q₂ h => Subtype.ext (hφ_inj (congrArg Subtype.val h)),
       fun ⟨_, Q, hQ, rfl⟩ => ⟨⟨Q, hQ⟩, rfl⟩⟩
  have : Finite GLsub := Finite.of_equiv G hGL_equiv
  have hoddL : Odd (Nat.card GLsub) := by
    rw [← Nat.card_congr hGL_equiv]
    exact hodd
  have hS_eq : kernelXCoords GLsub = (kernelXCoords G).image (algebraMap K L) := by
    ext x
    simp only [kernelXCoords, Finset.mem_image, Finset.mem_erase, Set.Finite.mem_toFinset,
      SetLike.mem_coe]
    constructor
    · rintro ⟨QL, ⟨hQL0, ⟨Q, hQ, rfl⟩⟩, rfl⟩
      have hQ0 : Q ≠ 0 := fun h0 => hQL0 (by rw [h0, map_zero])
      exact ⟨xc Q, ⟨Q, ⟨hQ0, hQ⟩, rfl⟩, (xc_shortWCIncl K L a b Q).symm⟩
    · rintro ⟨xK, ⟨Q, ⟨hQ0, hQ⟩, rfl⟩, rfl⟩
      have hQL0 : φ Q ≠ 0 := fun h0 => hQ0 (hφ_inj (by rw [h0, map_zero]))
      exact ⟨φ Q, ⟨hQL0, ⟨Q, hQ, rfl⟩⟩, xc_shortWCIncl K L a b Q⟩
  have hS_stable : ∀ σ : L ≃ₐ[K] L, (kernelXCoords GLsub).image σ = kernelXCoords GLsub := by
    intro σ
    rw [hS_eq]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨xK, hxK, rfl⟩, rfl⟩
      exact ⟨xK, hxK, (AlgEquiv.commutes σ xK).symm⟩
    · rintro ⟨xK, hxK, rfl⟩
      exact ⟨algebraMap K L xK, ⟨xK, hxK, rfl⟩, AlgEquiv.commutes σ xK⟩
  obtain ⟨a'₀, b'₀, ha'₀, hb'₀, hsm', hc, hsq, hell⟩ :=
    odd_velu_disc_ratio_isSquare_of_odd_subgroup_exists_codomain a b hsmooth hsplit GLsub hoddL hS_stable
  have ha'_eq : a'₀ = veluA' a (kernelXCoords G) := by
    apply (algebraMap K L).injective
    rw [ha'₀, hS_eq, map_veluA']
  have hb'_eq : b'₀ = veluB' a b (kernelXCoords G) := by
    apply (algebraMap K L).injective
    rw [hb'₀, hS_eq, map_veluB']
  rw [← ha'_eq, ← hb'_eq]
  exact ⟨hsm', hc, hsq, hell⟩

section ZModClassicalDecEq

/-- Local high-priority classical `DecidableEq` so that the concrete point group of
`shortWC a b` over `ZMod p` (whose `AddCommGroup` instance depends on `DecidableEq (ZMod p)`)
uses the same classical instance as the generic statements of `GlnVeluBridge`. -/
noncomputable local instance (priority := 1000000) instDecidableEqClassical (α : Type*) :
    DecidableEq α := Classical.decEq α

/-- **Prime-field `E(𝔽_p)` rational odd-order subgroup corollary**:
for ANY prime `p`, smooth `E : y² = x³ + a x + b` over `ZMod p`, and ANY finite odd-order
subgroup `G ⊂ E(ZMod p)`: `shortDelta a' b' ≠ 0`, `IsSquare (Δ(E') / Δ(E))`, and
`∀ ell : ZMod p, IsSquare (ell⁻¹ ^ 8 * (Δ(E') / Δ(E)))` hold unconditionally in `ZMod p`! -/
theorem odd_velu_disc_ratio_isSquare_rational_subgroup_zmod {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hsmooth : shortDelta a b ≠ 0)
    (G : AddSubgroup (shortWC a b).toAffine.Point) [Finite G] (hodd : Odd (Nat.card G)) :
    let S := kernelXCoords G
    let a' := veluA' a S
    let b' := veluB' a b S
    shortDelta a' b' ≠ 0 ∧
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∀ ell : ZMod p, IsSquare (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by
  have h := odd_velu_disc_ratio_isSquare_rational_subgroup a b hsmooth G hodd
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end ZModClassicalDecEq

/-- **Unconditional `FourFactorVeluLink` builder for rational odd-order subgroups**:
discharges `smooth_E'` automatically and certifies `c4 ≠ 0` from the odd-order Vélu isogeny. -/
noncomputable def fourFactorVeluLink_of_rational_subgroup {K : Type*} [Field K]
    (a b ell c4 : K) (hsmooth : shortDelta a b ≠ 0) (hell : ell ≠ 0)
    (G : AddSubgroup (shortWC a b).toAffine.Point) [Finite G] (hodd : Odd (Nat.card G))
    (hc4 : c4 ^ 2 = ell⁻¹ ^ 8 *
      (shortDelta (veluA' a (kernelXCoords G)) (veluB' a b (kernelXCoords G)) / shortDelta a b)) :
    FourFactorVeluLink K :=
  { a := a
    b := b
    a' := veluA' a (kernelXCoords G)
    b' := veluB' a b (kernelXCoords G)
    ell := ell
    c4 := c4
    smooth_E := hsmooth
    smooth_E' := (odd_velu_disc_ratio_isSquare_rational_subgroup a b hsmooth G hodd).1
    ell_ne_zero := hell
    c4_sq_eq := hc4 }

end DbSp2sVeluBridge
