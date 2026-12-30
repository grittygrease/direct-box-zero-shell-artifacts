import AbelianVarieties.EllipticCurves.VeluSum

/-!
# General Odd-`ℓ` Vélu Curve Equation Bridge (from `github.com/constantterm/gln`)

Uses `Map.velu_equation` (certified from `constantterm/gln`,
`AbelianVarieties/EllipticCurves/VeluSum.lean`, valid over any field and any finite subgroup)
to discharge the pointwise short-Weierstrass Vélu curve equation for **all odd-order** finite
subgroups `G ⊂ E(L)` (all odd `ℓ ≥ 3`), eliminating the `hcurve` hypothesis on `E[2]` and on
every `P = (x, y) ∈ E(L) \ G`.
-/

namespace GlnVeluBridge

open WeierstrassCurve Polynomial Map
open scoped Classical

/-- Short Weierstrass curve `y² = x³ + a x + b` as a Mathlib `WeierstrassCurve`. -/
abbrev shortWC {L : Type*} [Field L] (a b : L) : WeierstrassCurve L := ⟨0, 0, 0, a, b⟩

/-- Short-Weierstrass Vélu `x`-coordinate map matching `DbSp2sClean.VeluDiscriminant.veluXMap`. -/
noncomputable def veluXShort {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) : L :=
  x + ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) + 4 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 2)

/-- Short-Weierstrass Vélu `y`-coordinate map matching `DbSp2sClean.VeluDiscriminant.veluYMap`. -/
noncomputable def veluYShort {L : Type*} [Field L] (a b : L) (S : Finset L) (x y : L) : L :=
  y * (1 - ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) ^ 2 + 8 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 3))

/-- The `x`-factor `g(x)` such that `veluYShort a b S x y = y * g(x)`. -/
noncomputable def veluYFactor {L : Type*} [Field L] (a b : L) (S : Finset L) (x : L) : L :=
  1 - ∑ xQ ∈ S,
    (2 * (3 * xQ ^ 2 + a) / (x - xQ) ^ 2 + 8 * (xQ ^ 3 + a * xQ + b) / (x - xQ) ^ 3)

lemma veluYShort_eq_mul_factor {L : Type*} [Field L] (a b : L) (S : Finset L) (x y : L) :
    veluYShort a b S x y = y * veluYFactor a b S x := rfl

lemma map_veluXShort {K F : Type*} [Field K] [Field F] (φ : K →+* F) (a b : K) (S : Finset K)
    (x : K) :
    φ (veluXShort a b S x) = veluXShort (φ a) (φ b) (S.image φ) (φ x) := by
  unfold veluXShort
  rw [Finset.sum_image (fun u _ v _ h => φ.injective h), map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_add, map_div₀, map_mul, map_pow, map_sub, map_ofNat]

lemma map_veluYFactor {K F : Type*} [Field K] [Field F] (φ : K →+* F) (a b : K) (S : Finset K)
    (x : K) :
    φ (veluYFactor a b S x) = veluYFactor (φ a) (φ b) (S.image φ) (φ x) := by
  unfold veluYFactor
  rw [Finset.sum_image (fun u _ v _ h => φ.injective h), map_sub, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_add, map_div₀, map_mul, map_pow, map_sub, map_ofNat]

lemma finset_image_comp_ringHom {A B C : Type*} [DecidableEq B] [DecidableEq C] (S : Finset A) (f : A → B) (g : B → C)
    (h : A → C) (hfg : ∀ x, g (f x) = h x) : (S.image f).image g = S.image h := by
  rw [Finset.image_image]
  have : g ∘ f = h := funext hfg
  rw [this]

lemma shortWC_Δ {L : Type*} [Field L] (a b : L) :
    (shortWC a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma shortWC_isElliptic_of_Δ_ne_zero {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0) : (shortWC a b).IsElliptic :=
  ⟨by rw [shortWC_Δ]; exact hΔ.isUnit⟩

lemma two_nsmul_ne_zero_of_odd_card {L : Type*} [Field L] {a b : L}
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {Q : (shortWC a b).toAffine.Point} (hQ : Q ∈ G) (hQ0 : Q ≠ 0) : 2 • Q ≠ 0 := by
  intro h2
  have hord_dvd_2 : addOrderOf (⟨Q, hQ⟩ : G) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext h2)
  have hord_dvd_G : addOrderOf (⟨Q, hQ⟩ : G) ∣ Nat.card G := addOrderOf_dvd_natCard _
  have hord_eq_2 : addOrderOf (⟨Q, hQ⟩ : G) = 2 := by
    have hle : addOrderOf (⟨Q, hQ⟩ : G) ≤ 2 := Nat.le_of_dvd (by norm_num) hord_dvd_2
    have hne0 : addOrderOf (⟨Q, hQ⟩ : G) ≠ 0 := by
      have hpos := addOrderOf_pos (⟨Q, hQ⟩ : G)
      omega
    have hne1 : addOrderOf (⟨Q, hQ⟩ : G) ≠ 1 := by
      intro h1
      have : (⟨Q, hQ⟩ : G) = 0 := by
        rw [← one_nsmul (⟨Q, hQ⟩ : G), ← h1, addOrderOf_nsmul_eq_zero]
      exact hQ0 (congrArg Subtype.val this)
    omega
  rw [hord_eq_2] at hord_dvd_G
  rcases hodd with ⟨k, hk⟩
  omega

lemma xc_injOn_halfSet {L : Type*} [Field L] {a b : L}
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q)) :
    Set.InjOn xc (S₀ : Set (shortWC a b).toAffine.Point) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hx
  have h₁ := hS Q₁ hQ₁
  have h₂ := hS Q₂ hQ₂
  rcases eq_or_eq_neg h₁.2.1 h₂.2.1 hx with h | h
  · exact h
  · have hneg_mem : -Q₂ ∈ S₀ := h ▸ hQ₁
    have heq : -Q₂ = Q₂ := h₂.2.2 hneg_mem
    have h2 : 2 • Q₂ = 0 := by
      rw [two_nsmul, add_eq_zero_iff_neg_eq]
      exact heq
    exact absurd h2 (two_nsmul_ne_zero_of_odd_card hodd h₂.1 h₂.2.1)

lemma veluV_short {L : Type*} [Field L] {a b : L}
    {Q : (shortWC a b).toAffine.Point} (h2Q : 2 • Q ≠ 0) :
    veluV Q = 2 * (3 * xc Q ^ 2 + a) := by
  unfold veluV
  rw [ite_eq_right h2Q]
  simp [veluGx, shortWC]

lemma veluU_short {L : Type*} [Field L] {a b : L}
    {Q : (shortWC a b).toAffine.Point} (hQ0 : Q ≠ 0) :
    veluU Q = 4 * (xc Q ^ 3 + a * xc Q + b) := by
  have heq : yc Q ^ 2 = xc Q ^ 3 + a * xc Q + b := by simpa [shortWC] using Map.equation hQ0
  unfold veluU veluGy
  change (-2 * yc Q - 0 * xc Q - 0) ^ 2 = 4 * (xc Q ^ 3 + a * xc Q + b)
  linear_combination 4 * heq

lemma veluCurve_short_eq {L : Type*} [Field L] {a b : L}
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q)) :
    let S := S₀.image xc
    let a' := a - 5 * ∑ xQ ∈ S, 2 * (3 * xQ ^ 2 + a)
    let b' := b - 7 * ∑ xQ ∈ S, (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a)))
    veluCurve S₀ = shortWC a' b' := by
  dsimp only
  have hinj := xc_injOn_halfSet hodd hS
  have hv_sum : ∑ Q ∈ S₀, veluV Q = ∑ xQ ∈ S₀.image xc, 2 * (3 * xQ ^ 2 + a) := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
    exact Finset.sum_congr rfl fun Q hQ =>
      veluV_short (two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1)
  have hu_sum : ∑ Q ∈ S₀, (veluU Q + xc Q * veluV Q) =
      ∑ xQ ∈ S₀.image xc, (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a))) := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [veluU_short (hS Q hQ).2.1,
      veluV_short (two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1)]
  rw [veluCurve, hv_sum, hu_sum]
  change (⟨0, 0, 0, a - 5 * ∑ xQ ∈ S₀.image xc, 2 * (3 * xQ ^ 2 + a),
      b - (0 ^ 2 + 4 * 0) * ∑ xQ ∈ S₀.image xc, 2 * (3 * xQ ^ 2 + a) -
        7 * ∑ xQ ∈ S₀.image xc,
          (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a)))⟩ : WeierstrassCurve L) = _
  simp [shortWC]

lemma veluX_eq_veluXShort {L F : Type*} [Field L] [Field F] [Algebra L F] {a b : L}
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q)) (x : F) :
    veluX S₀ x =
      veluXShort (algebraMap L F a) (algebraMap L F b)
        ((S₀.image xc).image (algebraMap L F)) x := by
  have hinj := xc_injOn_halfSet hodd hS
  have hinjF : Set.InjOn (algebraMap L F) (S₀.image xc : Set L) :=
    (algebraMap L F).injective.injOn
  unfold veluX veluXShort
  congr 1
  rw [Finset.sum_image (fun u hu v hv huv => hinjF hu hv huv),
    Finset.sum_image (fun u hu v hv huv => hinj hu hv huv)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [veluV_short (two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1),
    veluU_short (hS Q hQ).2.1]
  simp only [Algebra.smul_def, map_mul, map_add, map_pow, map_ofNat, div_eq_mul_inv]

lemma veluY_eq_veluYShort {L F : Type*} [Field L] [Field F] [Algebra L F] {a b : L}
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q)) (x y : F) :
    veluY S₀ x y =
      veluYShort (algebraMap L F a) (algebraMap L F b)
        ((S₀.image xc).image (algebraMap L F)) x y := by
  have hinj := xc_injOn_halfSet hodd hS
  have hinjF : Set.InjOn (algebraMap L F) (S₀.image xc : Set L) :=
    (algebraMap L F).injective.injOn
  unfold veluY veluYShort
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  rw [Finset.sum_image (fun u hu v hv huv => hinjF hu hv huv),
    Finset.sum_image (fun u hu v hv huv => hinj hu hv huv)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQ0 := (hS Q hQ).2.1
  have h2Q := two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 hQ0
  have heq : yc Q ^ 2 = xc Q ^ 3 + a * xc Q + b := by simpa [shortWC] using Map.equation hQ0
  rw [veluV_short h2Q, veluU_short hQ0]
  simp only [veluGx, veluGy, shortWC, Algebra.smul_def, map_zero, map_neg, map_mul,
    map_add, map_pow, map_ofNat, zero_mul, zero_add, add_zero, sub_zero, zero_sub]
  have hyeq : algebraMap L F (yc Q) ^ 2 =
      algebraMap L F (xc Q) ^ 3 + algebraMap L F a * algebraMap L F (xc Q) +
        algebraMap L F b := by
    simpa [map_pow, map_add, map_mul] using congrArg (algebraMap L F) heq
  ring

/-- `X² - (X³ + a X + b)` is irreducible over `Frac(L[X])` because `2 ∤ 3`. -/
lemma irred_curve_poly {L : Type*} [Field L] (a b : L) :
    Irreducible
      (X ^ 2 - C (algebraMap L[X] (FractionRing L[X]) (X ^ 3 + C a * X + C b)) :
        (FractionRing L[X])[X]) := by
  set Kx := FractionRing L[X]
  set f : L[X] := X ^ 3 + C a * X + C b
  set g : Kx := algebraMap L[X] Kx f
  have hdegf : f.natDegree = 3 := by
    have : f = X ^ 3 + (C a * X + C b) := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · compute_degree!
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hdegf
  have hdeg2 : (X ^ 2 - C g : Kx[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hmonic : (X ^ 2 - C g : Kx[X]).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg2]
    simp [Polynomial.coeff_X_pow]
  refine (hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hev : r ^ 2 = g := by
    rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hr
    exact hr
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors L[X]) r
  have hv_ne : (v : L[X]) ≠ 0 := nonZeroDivisors.ne_zero v.2
  have hpoly : u ^ 2 = f * (v : L[X]) ^ 2 := by
    apply IsFractionRing.injective L[X] Kx
    calc algebraMap L[X] Kx (u ^ 2)
        = (algebraMap L[X] Kx u) ^ 2 := by simp [map_pow]
      _ = (r * algebraMap L[X] Kx v) ^ 2 := by rw [huv]
      _ = r ^ 2 * (algebraMap L[X] Kx v) ^ 2 := by ring
      _ = g * (algebraMap L[X] Kx v) ^ 2 := by rw [hev]
      _ = algebraMap L[X] Kx (f * (v : L[X]) ^ 2) := by simp [g, map_mul, map_pow]
  have hd_eq : 2 * u.natDegree = 3 + 2 * (v : L[X]).natDegree := by
    have := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hf_ne (pow_ne_zero 2 hv_ne),
      Polynomial.natDegree_pow, hdegf] at this
    exact this
  omega

/-- Generic specialization of the short-Weierstrass Vélu identity from `Frac(L[X])` to any point
`(x, y)` on `y² = x³ + a x + b` avoiding `S`. -/
lemma veluShort_specialize {L : Type*} [Field L] (a b a' b' : L) (S : Finset L)
    (hid :
      let Kx := FractionRing L[X]
      let xK : Kx := algebraMap L[X] Kx X
      (xK ^ 3 + algebraMap L Kx a * xK + algebraMap L Kx b) *
        veluYFactor (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK ^ 2 =
      veluXShort (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK ^ 3 +
        algebraMap L Kx a' *
          veluXShort (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK +
        algebraMap L Kx b')
    {x y : L} (hxy : y ^ 2 = x ^ 3 + a * x + b) (havoid : ∀ xQ ∈ S, x ≠ xQ) :
    veluYShort a b S x y ^ 2 = veluXShort a b S x ^ 3 + a' * veluXShort a b S x + b' := by
  dsimp only at hid
  set Kx := FractionRing L[X]
  set xK : Kx := algebraMap L[X] Kx X
  set f : L[X] := X ^ 3 + C a * X + C b
  set D : L[X] := ∏ xQ ∈ S, (X - C xQ)
  have hC_map : ∀ c : L, algebraMap L[X] Kx (C c) = algebraMap L Kx c := fun c =>
    (IsScalarTower.algebraMap_apply L L[X] Kx c).symm
  have hdiv_eq : ∀ xQ ∈ S, (X - C xQ) * (D /ₘ (X - C xQ)) = D := fun xQ hxQ =>
    Polynomial.mul_divByMonic_eq_iff_isRoot.2 <|
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Finset.dvd_prod_of_mem _ hxQ) (by simp)
  have hDX_K : ∀ xQ ∈ S, xK - algebraMap L Kx xQ ≠ 0 := fun xQ hxQ h0 => by
    have h1 : (X - C xQ : L[X]) = 0 := IsFractionRing.injective L[X] Kx <| by
      rw [map_sub, hC_map, map_zero]; exact h0
    have h2 : x - xQ = 0 := by simpa using congrArg (Polynomial.eval x) h1
    exact havoid xQ hxQ (sub_eq_zero.1 h2)
  have hdm_K : ∀ xQ ∈ S, algebraMap L[X] Kx (D /ₘ (X - C xQ)) * (xK - algebraMap L Kx xQ) =
      algebraMap L[X] Kx D := fun xQ hxQ => by
    have := congrArg (algebraMap L[X] Kx) (hdiv_eq xQ hxQ)
    rw [map_mul, map_sub, hC_map] at this
    simpa [xK, mul_comm] using this
  let qX : L[X] := D ^ 2 * X +
    ∑ xQ ∈ S,
      (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
       C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)
  let qY : L[X] := D ^ 3 -
    ∑ xQ ∈ S,
      (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) ^ 2 * D +
       C (8 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 3)
  have hqX_K : algebraMap L[X] Kx qX =
      algebraMap L[X] Kx D ^ 2 *
        veluXShort (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK := by
    unfold veluXShort
    rw [Finset.sum_image (fun u _ v _ h => (algebraMap L Kx).injective h)]
    rw [mul_add, Finset.mul_sum]
    simp only [qX, map_add, map_mul, map_pow, map_sum, hC_map, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun xQ hxQ => ?_
    have hne := hDX_K xQ hxQ
    set q := algebraMap L[X] Kx (D /ₘ (X - C xQ))
    set d := xK - algebraMap L Kx xQ
    set DK := algebraMap L[X] Kx D
    have hdm : q * d = DK := hdm_K xQ hxQ
    field_simp [hne]
    rw [← hdm]
    ring
  have hqY_K : algebraMap L[X] Kx qY =
      algebraMap L[X] Kx D ^ 3 *
        veluYFactor (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK := by
    unfold veluYFactor
    rw [Finset.sum_image (fun u _ v _ h => (algebraMap L Kx).injective h)]
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp only [qY, map_sub, map_pow, map_sum, map_add, map_mul, hC_map, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun xQ hxQ => ?_
    have hne := hDX_K xQ hxQ
    set q := algebraMap L[X] Kx (D /ₘ (X - C xQ))
    set d := xK - algebraMap L Kx xQ
    set DK := algebraMap L[X] Kx D
    have hdm : q * d = DK := hdm_K xQ hxQ
    field_simp [hne]
    rw [← hdm]
    ring
  have hpoly_eq : f * qY ^ 2 = qX ^ 3 + C a' * D ^ 4 * qX + C b' * D ^ 6 := by
    apply IsFractionRing.injective L[X] Kx
    simp only [map_mul, map_pow, map_add, hC_map]
    rw [hqX_K, hqY_K]
    have hfK : algebraMap L[X] Kx f = xK ^ 3 + algebraMap L Kx a * xK + algebraMap L Kx b := by
      simp only [f, map_add, map_mul, map_pow, hC_map]; rfl
    rw [hfK]
    have h1 := congrArg (fun z => algebraMap L[X] Kx D ^ 6 * z) hid
    linear_combination h1
  have hdm_ev : ∀ xQ ∈ S, (D /ₘ (X - C xQ)).eval x * (x - xQ) = D.eval x := fun xQ hxQ => by
    have := congrArg (Polynomial.eval x) (hdiv_eq xQ hxQ)
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    rw [mul_comm]; exact this
  have hqX_ev : qX.eval x = D.eval x ^ 2 * veluXShort a b S x := by
    unfold veluXShort
    rw [mul_add, Finset.mul_sum]
    simp only [qX, eval_add, eval_mul, eval_pow, eval_X]
    rw [show eval x (∑ xQ ∈ S, _) = ∑ xQ ∈ S, eval x _ from map_sum (evalRingHom x) _ S]
    congr 1
    refine Finset.sum_congr rfl fun xQ hxQ => ?_
    have hne := sub_ne_zero.2 (havoid xQ hxQ)
    have hdm := hdm_ev xQ hxQ
    simp only [eval_add, eval_mul, eval_pow, eval_C]
    field_simp [hne]
    rw [← hdm]
    ring
  have hqY_ev : qY.eval x = D.eval x ^ 3 * veluYFactor a b S x := by
    unfold veluYFactor
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp only [qY, eval_sub, eval_pow]
    rw [show eval x (∑ xQ ∈ S, _) = ∑ xQ ∈ S, eval x _ from map_sum (evalRingHom x) _ S]
    congr 1
    refine Finset.sum_congr rfl fun xQ hxQ => ?_
    have hne := sub_ne_zero.2 (havoid xQ hxQ)
    have hdm := hdm_ev xQ hxQ
    simp only [eval_add, eval_mul, eval_pow, eval_C]
    field_simp [hne]
    rw [← hdm]
    ring
  have hD_ev_ne : D.eval x ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun xQ hxQ => by
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 (havoid xQ hxQ)
  have hev_final := congrArg (Polynomial.eval x) hpoly_eq
  simp only [eval_mul, eval_pow, eval_add, eval_C] at hev_final
  have hfev : f.eval x = y ^ 2 := by
    rw [hxy]
    simp [f]
  rw [hfev, hqX_ev, hqY_ev] at hev_final
  apply mul_left_cancel₀ (pow_ne_zero 6 hD_ev_ne)
  rw [veluYShort_eq_mul_factor]
  linear_combination hev_final

/-- **Unconditional General Odd-`ℓ` Vélu Curve Equation (over ANY field `L` with smooth curve):**
using `Map.velu_equation` from `constantterm/gln`, for EVERY odd-order finite subgroup `G ⊂ E(L)`
with half-set `S₀`, `(veluXShort a b S x, veluYShort a b S x y)` lies on `y'² = x'³ + a' x' + b'`
for EVERY `P = (x, y) ∈ E(L)` avoiding `S = S₀.image xc` (in particular every 2-torsion point!). -/
theorem veluXShort_curve_eq_of_odd_subgroup {L : Type*} [Field L]
    {a b : L} (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    {x y : L} (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (havoid : ∀ xQ ∈ S₀.image xc, x ≠ xQ) :
    let S := S₀.image xc
    let a' := a - 5 * ∑ xQ ∈ S, 2 * (3 * xQ ^ 2 + a)
    let b' := b - 7 * ∑ xQ ∈ S, (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a)))
    veluYShort a b S x y ^ 2 = veluXShort a b S x ^ 3 + a' * veluXShort a b S x + b' := by
  dsimp only
  set S : Finset L := S₀.image xc
  set a' : L := a - 5 * ∑ xQ ∈ S, 2 * (3 * xQ ^ 2 + a)
  set b' : L := b - 7 * ∑ xQ ∈ S, (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a)))
  have : (shortWC a b).IsElliptic := shortWC_isElliptic_of_Δ_ne_zero hΔ
  set Kx := FractionRing L[X]
  set f : L[X] := X ^ 3 + C a * X + C b
  set p : Kx[X] := X ^ 2 - C (algebraMap L[X] Kx f)
  have : Fact (Irreducible p) := ⟨irred_curve_poly a b⟩
  let F := AdjoinRoot p
  let xK : Kx := algebraMap L[X] Kx X
  let xF : F := algebraMap Kx F xK
  let yF : F := AdjoinRoot.root p
  have hyF : yF ^ 2 = xF ^ 3 + algebraMap L F a * xF + algebraMap L F b := by
    have hrt : p.eval₂ (algebraMap Kx F) yF = 0 := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] at hrt
    rw [hrt]
    change algebraMap Kx F (algebraMap L[X] Kx (X ^ 3 + C a * X + C b)) = _
    simp only [map_add, map_mul, map_pow]
    rw [show algebraMap L[X] Kx (C a) = algebraMap L Kx a from
          (IsScalarTower.algebraMap_apply L L[X] Kx a).symm,
        show algebraMap L[X] Kx (C b) = algebraMap L Kx b from
          (IsScalarTower.algebraMap_apply L L[X] Kx b).symm,
        ← IsScalarTower.algebraMap_apply L Kx F a,
        ← IsScalarTower.algebraMap_apply L Kx F b]
  have hPF_eq : ((shortWC a b).baseChange F).toAffine.Equation xF yF := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [shortWC, baseChange_a, map_zero, zero_mul, add_zero]
    exact hyF
  let PF : Pt (shortWC a b) F := .some xF yF (Affine.equation_iff_nonsingular.1 hPF_eq)
  have htrans : Transcendental L xF := by
    intro ⟨q, hq_ne, hq_ev⟩
    have hqK : Polynomial.aeval xK q = 0 := by
      apply (algebraMap Kx F).injective
      rw [map_zero]
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom L Kx F) xK q).symm.trans hq_ev
    have hqL : q = 0 := by
      apply IsFractionRing.injective L[X] Kx
      rw [map_zero]
      have heval : ∀ r : L[X], algebraMap L[X] Kx r = Polynomial.aeval xK r := by
        intro r
        induction r using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_mul,
            Polynomial.aeval_C, Polynomial.aeval_X_pow]
          rw [show algebraMap L[X] Kx (C c) = algebraMap L Kx c from
            (IsScalarTower.algebraMap_apply L L[X] Kx c).symm]
      exact (heval q).trans hqK
    exact hq_ne hqL
  have hvelu_F := Map.velu_equation hS hG (P := PF) htrans
  rw [veluCurve_short_eq hodd hS] at hvelu_F
  rw [WeierstrassCurve.Affine.equation_iff] at hvelu_F
  simp only [shortWC, baseChange_a, map_zero, zero_mul, add_zero] at hvelu_F
  change veluY S₀ xF yF ^ 2 =
    veluX S₀ xF ^ 3 + algebraMap L F a' * veluX S₀ xF + algebraMap L F b' at hvelu_F
  rw [veluX_eq_veluXShort (F := F) hodd hS xF, veluY_eq_veluYShort (F := F) hodd hS xF yF]
    at hvelu_F
  have hmap_S : (S.image (algebraMap L Kx)).image (algebraMap Kx F) = S.image (algebraMap L F) :=
    finset_image_comp_ringHom S (algebraMap L Kx) (algebraMap Kx F) (algebraMap L F)
      (fun z => (IsScalarTower.algebraMap_apply L Kx F z).symm)
  have hveluX_lift : veluXShort (algebraMap L F a) (algebraMap L F b)
      (S.image (algebraMap L F)) xF =
      algebraMap Kx F (veluXShort (algebraMap L Kx a) (algebraMap L Kx b)
        (S.image (algebraMap L Kx)) xK) := by
    rw [map_veluXShort (algebraMap Kx F), hmap_S,
      ← IsScalarTower.algebraMap_apply L Kx F a, ← IsScalarTower.algebraMap_apply L Kx F b]
  have hveluYFac_lift : veluYFactor (algebraMap L F a) (algebraMap L F b)
      (S.image (algebraMap L F)) xF =
      algebraMap Kx F (veluYFactor (algebraMap L Kx a) (algebraMap L Kx b)
        (S.image (algebraMap L Kx)) xK) := by
    rw [map_veluYFactor (algebraMap Kx F), hmap_S,
      ← IsScalarTower.algebraMap_apply L Kx F a, ← IsScalarTower.algebraMap_apply L Kx F b]
  have hid_K :
      (xK ^ 3 + algebraMap L Kx a * xK + algebraMap L Kx b) *
        veluYFactor (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK ^ 2 =
      veluXShort (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK ^ 3 +
        algebraMap L Kx a' *
          veluXShort (algebraMap L Kx a) (algebraMap L Kx b) (S.image (algebraMap L Kx)) xK +
        algebraMap L Kx b' := by
    apply (algebraMap Kx F).injective
    rw [map_mul, map_pow, map_add, map_add, map_pow, map_mul,
      map_add, map_add, map_pow, map_mul,
      ← IsScalarTower.algebraMap_apply L Kx F a, ← IsScalarTower.algebraMap_apply L Kx F b,
      ← IsScalarTower.algebraMap_apply L Kx F a', ← IsScalarTower.algebraMap_apply L Kx F b']
    rw [← hveluYFac_lift, ← hveluX_lift]
    change (xF ^ 3 + algebraMap L F a * xF + algebraMap L F b) * _ ^ 2 = _
    rw [← hyF, ← mul_pow]
    exact hvelu_F
  exact veluShort_specialize a b a' b' S hid_K hxy havoid

/-! ## Section 2: Half-Set Existence, 2-Torsion Avoidance, Unconditional `hinj` on `E[2]`,
and Galois Descent of Vélu Codomain Coefficients -/

/-- Codomain short-Weierstrass coefficient `a'` of Vélu's isogeny for kernel `x`-set `S`. -/
noncomputable def veluA' {L : Type*} [Field L] (a : L) (S : Finset L) : L :=
  a - 5 * ∑ xQ ∈ S, 2 * (3 * xQ ^ 2 + a)

/-- Codomain short-Weierstrass coefficient `b'` of Vélu's isogeny for kernel `x`-set `S`. -/
noncomputable def veluB' {L : Type*} [Field L] (a b : L) (S : Finset L) : L :=
  b - 7 * ∑ xQ ∈ S, (4 * (xQ ^ 3 + a * xQ + b) + xQ * (2 * (3 * xQ ^ 2 + a)))

/-- Canonical set of nonzero kernel `x`-coordinates of a finite subgroup `G ⊂ E(L)`. -/
noncomputable def kernelXCoords {L : Type*} [Field L] {a b : L}
    (G : AddSubgroup (shortWC a b).toAffine.Point) [Finite G] : Finset L :=
  (((Set.finite_coe_iff.mp ‹Finite G›).toFinset).erase 0).image xc

/-- Smoothness `-16 * (4 a³ + 27 b²) ≠ 0` implies `2 ≠ 0` in `L`. -/
lemma two_ne_zero_of_shortDelta_ne_zero {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0) : (2 : L) ≠ 0 := by
  intro h2
  apply hΔ
  have h16 : (-16 : L) = -(2 ^ 4) := by norm_num
  rw [h16, h2]
  ring

/-- On a short Weierstrass curve with `2 ≠ 0`, a nonzero point `P` is 2-torsion iff `yc P = 0`. -/
lemma two_nsmul_eq_zero_iff_yc_eq_zero {L : Type*} [Field L] {a b : L}
    (h2 : (2 : L) ≠ 0) {P : (shortWC a b).toAffine.Point} (hP : P ≠ 0) :
    2 • P = 0 ↔ yc P = 0 := by
  rw [← veluGy_eq_zero_iff hP]
  simp only [veluGy, shortWC, zero_mul, sub_zero]
  constructor
  · intro h
    have hmul : (-2 : L) * yc P = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr h2)
  · intro hy
    rw [hy]
    ring

/-- Construct the nonzero 2-torsion affine point `(x, 0)` on a smooth short Weierstrass curve
from a root `x³ + a x + b = 0`. -/
noncomputable def mkTwoTorsionPt {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {x : L} (hx : x ^ 3 + a * x + b = 0) : (shortWC a b).toAffine.Point :=
  haveI : (shortWC a b).IsElliptic := shortWC_isElliptic_of_Δ_ne_zero hΔ
  .some x 0 (Affine.equation_iff_nonsingular.1 (by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact hx.symm))

lemma mkTwoTorsionPt_ne_zero {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    mkTwoTorsionPt hΔ hx ≠ 0 := by
  simp [mkTwoTorsionPt]

lemma xc_mkTwoTorsionPt {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    xc (mkTwoTorsionPt hΔ hx) = x := rfl

lemma yc_mkTwoTorsionPt {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    yc (mkTwoTorsionPt hΔ hx) = 0 := rfl

lemma two_nsmul_mkTwoTorsionPt {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    2 • mkTwoTorsionPt hΔ hx = 0 :=
  (two_nsmul_eq_zero_iff_yc_eq_zero (two_ne_zero_of_shortDelta_ne_zero hΔ)
    (mkTwoTorsionPt_ne_zero hΔ hx)).2 (yc_mkTwoTorsionPt hΔ hx)

lemma mkTwoTorsionPt_not_mem_odd_subgroup {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    mkTwoTorsionPt hΔ hx ∉ G := by
  intro hmem
  exact two_nsmul_ne_zero_of_odd_card hodd hmem (mkTwoTorsionPt_ne_zero hΔ hx)
    (two_nsmul_mkTwoTorsionPt hΔ hx)

/-- Every 2-torsion root `x` (`x³ + a x + b = 0`) automatically avoids every `xQ ∈ S₀.image xc`
for any odd-order finite subgroup `G ⊂ E(L)`. -/
lemma veluXShort_two_torsion_avoids_kernel {L : Type*} [Field L] {a b : L}
    (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    ∀ xQ ∈ S₀.image xc, x ≠ xQ := by
  intro xQ hxQ heq
  rcases Finset.mem_image.mp hxQ with ⟨Q, hQ, rfl⟩
  have hP := mkTwoTorsionPt_ne_zero hΔ hx
  have hPnotG := mkTwoTorsionPt_not_mem_odd_subgroup hΔ hodd hx
  rcases eq_or_eq_neg hP (hS Q hQ).2.1 heq with h | h
  · exact hPnotG (h ▸ (hS Q hQ).1)
  · exact hPnotG (h ▸ neg_mem (hS Q hQ).1)

/-- Every finite odd-order subgroup `G ⊂ E(L)` admits a half-set `S₀` whose `x`-coordinate image
equals the canonical set `kernelXCoords G = (G \ {0}).image xc`. -/
theorem exists_halfSet_of_odd_subgroup {L : Type*} [Field L] {a b : L}
    (G : AddSubgroup (shortWC a b).toAffine.Point) [Finite G] :
    ∃ S₀ : Finset (shortWC a b).toAffine.Point,
      (∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q)) ∧
      (∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀) ∧
      S₀.image xc = kernelXCoords G := by
  have hGfin : (G : Set (shortWC a b).toAffine.Point).Finite := Set.finite_coe_iff.mp ‹Finite G›
  let G₀ : Finset (shortWC a b).toAffine.Point :=
    hGfin.toFinset.erase 0
  let pairOf : (shortWC a b).toAffine.Point → Finset (shortWC a b).toAffine.Point :=
    fun Q => {Q, -Q}
  let rep : Finset (shortWC a b).toAffine.Point → (shortWC a b).toAffine.Point :=
    fun p => if h : p.Nonempty then h.choose else 0
  let S₀ : Finset (shortWC a b).toAffine.Point := (G₀.image pairOf).image rep
  have hpair_eq : ∀ Q R : (shortWC a b).toAffine.Point, R ∈ pairOf Q → pairOf R = pairOf Q := by
    intro Q R hR
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · rfl
    · ext z
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      tauto
  have hrep_mem : ∀ Q : (shortWC a b).toAffine.Point, rep (pairOf Q) ∈ pairOf Q := by
    intro Q
    have hne : (pairOf Q).Nonempty := ⟨Q, by simp [pairOf]⟩
    simp only [rep, dite_eq_left, hne]
    exact hne.choose_spec
  have hS_rep : ∀ R ∈ S₀, rep (pairOf R) = R := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨Q, _, rfl⟩
    rw [hpair_eq Q (rep (pairOf Q)) (hrep_mem Q)]
  refine ⟨S₀, ?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨Q, hQ, rfl⟩
    have hQmem : Q ∈ G ∧ Q ≠ 0 := by
      have hQ' : Q ≠ 0 ∧ Q ∈ hGfin.toFinset := Finset.mem_erase.mp hQ
      exact ⟨hGfin.mem_toFinset.mp hQ'.2, hQ'.1⟩
    have hRmem := hrep_mem Q
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hRmem
    refine ⟨?_, ?_, ?_⟩
    · rcases hRmem with h | h
      · rw [h]; exact hQmem.1
      · rw [h]; exact neg_mem hQmem.1
    · rcases hRmem with h | h
      · rw [h]; exact hQmem.2
      · rw [h]; exact neg_ne_zero.mpr hQmem.2
    · intro hneg
      have h1 : rep (pairOf (rep (pairOf Q))) = rep (pairOf Q) := hS_rep _ hR
      have h2 : rep (pairOf (-(rep (pairOf Q)))) = -(rep (pairOf Q)) := hS_rep _ hneg
      have hpeq : pairOf (-(rep (pairOf Q))) = pairOf (rep (pairOf Q)) :=
        hpair_eq _ _ (by simp [pairOf])
      rw [← h2, hpeq, h1]
  · intro Q hQ hQ0
    have hQ_G₀ : Q ∈ G₀ := Finset.mem_erase.mpr ⟨hQ0, hGfin.mem_toFinset.mpr hQ⟩
    have hrep_S₀ : rep (pairOf Q) ∈ S₀ :=
      Finset.mem_image.mpr ⟨pairOf Q, Finset.mem_image.mpr ⟨Q, hQ_G₀, rfl⟩, rfl⟩
    have hrm := hrep_mem Q
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hrm
    rcases hrm with h | h
    · left; rwa [← h]
    · right; rwa [← h]
  · ext x
    simp only [Finset.mem_image, kernelXCoords]
    constructor
    · rintro ⟨R, hR, rfl⟩
      rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨Q, hQ, rfl⟩
      have hrm := hrep_mem Q
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hrm
      refine ⟨Q, hQ, ?_⟩
      rcases hrm with h | h
      · exact congrArg xc h.symm
      · rw [h, xCoord_neg₆]
    · rintro ⟨Q, hQ, rfl⟩
      have hrep_S₀ : rep (pairOf Q) ∈ S₀ :=
        Finset.mem_image.mpr ⟨pairOf Q, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩, rfl⟩
      refine ⟨rep (pairOf Q), hrep_S₀, ?_⟩
      have hrm := hrep_mem Q
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hrm
      rcases hrm with h | h
      · exact congrArg xc h
      · rw [h, xCoord_neg₆]

/-- Specialization of `veluXShort_curve_eq_of_odd_subgroup` to any 2-torsion root `x`
(`x³ + a x + b = 0`): avoidance of `S` is proved automatically from `Odd (Nat.card G)`. -/
theorem veluXShort_two_torsion_curve_eq {L : Type*} [Field L]
    {a b : L} (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    {x : L} (hx : x ^ 3 + a * x + b = 0) :
    let S := S₀.image xc
    veluYShort a b S x 0 ^ 2 =
      veluXShort a b S x ^ 3 + veluA' a S * veluXShort a b S x + veluB' a b S := by
  dsimp only [veluA', veluB']
  exact veluXShort_curve_eq_of_odd_subgroup hΔ hodd hS hG
    (by rw [hx]; ring)
    (veluXShort_two_torsion_avoids_kernel hΔ hodd hS hx)

/-- Denominator polynomial `D(X) = ∏_{xQ ∈ S} (X - xQ)` for the Vélu rational map. -/
noncomputable def veluDenom {L : Type*} [Field L] (S : Finset L) : L[X] :=
  ∏ xQ ∈ S, (X - C xQ)

/-- Numerator polynomial `qX(X) = D(X)² · veluXShort(X)` in `L[X]`. -/
noncomputable def veluNumX {L : Type*} [Field L] (a b : L) (S : Finset L) : L[X] :=
  let D := veluDenom S
  D ^ 2 * X + ∑ xQ ∈ S,
    (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
     C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)

/-- Numerator polynomial `qY(X) = D(X)³ · veluYFactor(X)` in `L[X]`. -/
noncomputable def veluNumY {L : Type*} [Field L] (a b : L) (S : Finset L) : L[X] :=
  let D := veluDenom S
  D ^ 3 - ∑ xQ ∈ S,
    (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) ^ 2 * D +
     C (8 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 3)

lemma veluDenom_monic {L : Type*} [Field L] (S : Finset L) : (veluDenom S).Monic :=
  Polynomial.monic_prod_of_monic S _ fun xQ _ => Polynomial.monic_X_sub_C xQ

lemma veluDenom_natDegree {L : Type*} [Field L] (S : Finset L) :
    (veluDenom S).natDegree = S.card := by
  unfold veluDenom
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun xQ _ => Polynomial.monic_X_sub_C xQ)]
  simp

lemma veluDenom_mul_div {L : Type*} [Field L] (S : Finset L) {xQ : L} (hxQ : xQ ∈ S) :
    (X - C xQ) * (veluDenom S /ₘ (X - C xQ)) = veluDenom S := by
  have hdvd : (X - C xQ) ∣ veluDenom S := Finset.dvd_prod_of_mem _ hxQ
  have hmod : veluDenom S %ₘ (X - C xQ) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C xQ)).2 hdvd
  have h := Polynomial.modByMonic_add_div (veluDenom S) (X - C xQ)
  rw [hmod, zero_add] at h
  exact h

lemma veluDenom_eval_ne_zero {L : Type*} [Field L] (S : Finset L) {x : L}
    (havoid : ∀ xQ ∈ S, x ≠ xQ) : (veluDenom S).eval x ≠ 0 := by
  unfold veluDenom
  rw [Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun xQ hxQ => by
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 (havoid xQ hxQ)

lemma veluNumX_eval {L : Type*} [Field L] (a b : L) (S : Finset L) {x : L}
    (havoid : ∀ xQ ∈ S, x ≠ xQ) :
    (veluNumX a b S).eval x = (veluDenom S).eval x ^ 2 * veluXShort a b S x := by
  unfold veluNumX veluXShort
  dsimp only
  rw [mul_add, Finset.mul_sum]
  simp only [eval_add, eval_mul, eval_pow, eval_X]
  rw [show eval x (∑ xQ ∈ S, _) = ∑ xQ ∈ S, eval x _ from map_sum (evalRingHom x) _ S]
  congr 1
  refine Finset.sum_congr rfl fun xQ hxQ => ?_
  have hne := sub_ne_zero.2 (havoid xQ hxQ)
  have hdm : (veluDenom S /ₘ (X - C xQ)).eval x * (x - xQ) = (veluDenom S).eval x := by
    have h := congrArg (Polynomial.eval x) (veluDenom_mul_div S hxQ)
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_comm] at h
    exact h
  simp only [eval_add, eval_mul, eval_pow, eval_C]
  field_simp [hne]
  rw [← hdm]
  ring

lemma veluNumY_eval {L : Type*} [Field L] (a b : L) (S : Finset L) {x : L}
    (havoid : ∀ xQ ∈ S, x ≠ xQ) :
    (veluNumY a b S).eval x = (veluDenom S).eval x ^ 3 * veluYFactor a b S x := by
  unfold veluNumY veluYFactor
  dsimp only
  rw [mul_sub, mul_one, Finset.mul_sum]
  simp only [eval_sub, eval_pow]
  rw [show eval x (∑ xQ ∈ S, _) = ∑ xQ ∈ S, eval x _ from map_sum (evalRingHom x) _ S]
  congr 1
  refine Finset.sum_congr rfl fun xQ hxQ => ?_
  have hne := sub_ne_zero.2 (havoid xQ hxQ)
  have hdm : (veluDenom S /ₘ (X - C xQ)).eval x * (x - xQ) = (veluDenom S).eval x := by
    have h := congrArg (Polynomial.eval x) (veluDenom_mul_div S hxQ)
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_comm] at h
    exact h
  simp only [eval_add, eval_mul, eval_pow, eval_C]
  field_simp [hne]
  rw [← hdm]
  ring

/-- For every `c : L`, the fiber polynomial `P_c(X) = veluNumX(X) - c · D(X)²` is monic of
degree `2 * S.card + 1`. -/
lemma veluFiberPoly_monic_and_natDegree {L : Type*} [Field L] (a b : L) (S : Finset L) (c : L) :
    let P := veluNumX a b S - C c * veluDenom S ^ 2
    P.Monic ∧ P.natDegree = 2 * S.card + 1 := by
  dsimp only
  set D := veluDenom S
  have hDm : D.Monic := veluDenom_monic S
  have hDd : D.natDegree = S.card := veluDenom_natDegree S
  have hlead_m : (D ^ 2 * X).Monic := (hDm.pow 2).mul Polynomial.monic_X
  have hlead_d : (D ^ 2 * X).natDegree = 2 * S.card + 1 := by
    rw [Polynomial.Monic.natDegree_mul (hDm.pow 2) Polynomial.monic_X,
      Polynomial.Monic.natDegree_pow hDm 2, hDd, Polynomial.natDegree_X]
  set R : L[X] :=
    (∑ xQ ∈ S,
      (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
       C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)) - C c * D ^ 2
  have hP_eq : veluNumX a b S - C c * D ^ 2 = D ^ 2 * X + R := by
    unfold veluNumX; dsimp only; ring
  have hR_deg : R.natDegree ≤ 2 * S.card := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sum_le S _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun xQ _ => ?_⟩
      have hqd : (D /ₘ (X - C xQ)).natDegree ≤ S.card := by
        rw [Polynomial.natDegree_divByMonic D (Polynomial.monic_X_sub_C xQ), hDd]
        omega
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ))).natDegree ≤ S.card :=
          (Polynomial.natDegree_C_mul_le _ _).trans hqd
        omega
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have h2 : ((D /ₘ (X - C xQ)) ^ 2).natDegree ≤ 2 * (D /ₘ (X - C xQ)).natDegree :=
          Polynomial.natDegree_pow_le
        omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.Monic.natDegree_pow hDm 2, hDd]
  have hlt : R.degree < (D ^ 2 * X).degree := by
    rw [Polynomial.degree_eq_natDegree hlead_m.ne_zero, hlead_d]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hR0]
      exact WithBot.coe_lt_coe.mpr (show R.natDegree < 2 * S.card + 1 by omega)
  rw [hP_eq]
  refine ⟨hlead_m.add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hlead_d]

/-- **Characteristic-free polynomial derivative identity for Vélu's rational map**:
for `P_c(X) = veluNumX(X) - c · D(X)²`,
`P_c'(X) · D(X) - 2 · P_c(X) · D'(X) = veluNumY(X)` holds identically in `L[X]`
over EVERY field `L` (in any characteristic, including `char L ∣ ℓ`). -/
lemma veluFiberPoly_deriv_identity {L : Type*} [Field L] (a b : L) (S : Finset L) (c : L) :
    let D := veluDenom S
    let P := veluNumX a b S - C c * D ^ 2
    P.derivative * D - 2 * P * D.derivative = veluNumY a b S := by
  dsimp only
  set D := veluDenom S
  have hterm1 : ∀ xQ ∈ S,
      let Q := D /ₘ (X - C xQ)
      (Q * D).derivative * D - 2 * (Q * D) * D.derivative = -(Q ^ 2 * D) := by
    intro xQ hxQ
    dsimp only
    set Q := D /ₘ (X - C xQ)
    have hdiv : (X - C xQ) * Q = D := veluDenom_mul_div S hxQ
    have hdiv' : Q + (X - C xQ) * Q.derivative = D.derivative := by
      have h := congrArg Polynomial.derivative hdiv
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at h
      exact h
    apply mul_left_cancel₀ (Polynomial.monic_X_sub_C xQ).ne_zero
    simp only [Polynomial.derivative_mul]
    linear_combination (D ^ 2) * hdiv' + (Q * D - D * D.derivative) * hdiv
  have hterm2 : ∀ xQ ∈ S,
      let Q := D /ₘ (X - C xQ)
      (Q ^ 2).derivative * D - 2 * (Q ^ 2) * D.derivative = -(2 * Q ^ 3) := by
    intro xQ hxQ
    dsimp only
    set Q := D /ₘ (X - C xQ)
    have hdiv : (X - C xQ) * Q = D := veluDenom_mul_div S hxQ
    have hdiv' : Q + (X - C xQ) * Q.derivative = D.derivative := by
      have h := congrArg Polynomial.derivative hdiv
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at h
      exact h
    apply mul_left_cancel₀ (Polynomial.monic_X_sub_C xQ).ne_zero
    simp only [Polynomial.derivative_pow, Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (2 * Q * D) * hdiv' + (2 * Q ^ 2 - 2 * Q * D.derivative) * hdiv
  have hsum_id :
      (∑ xQ ∈ S,
        (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
         C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)).derivative * D -
      2 * (∑ xQ ∈ S,
        (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
         C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)) * D.derivative =
      -(∑ xQ ∈ S,
        (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) ^ 2 * D +
         C (8 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 3)) := by
    rw [Polynomial.derivative_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun xQ hxQ => ?_
    set v : L[X] := C (2 * (3 * xQ ^ 2 + a))
    set u : L[X] := C (4 * (xQ ^ 3 + a * xQ + b))
    set Q : L[X] := D /ₘ (X - C xQ)
    have hu2 : C (8 * (xQ ^ 3 + a * xQ + b)) = 2 * u := by
      rw [show (2 : L[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]; congr 1; ring
    rw [hu2]
    have h1 := hterm1 xQ hxQ
    have h2 := hterm2 xQ hxQ
    have hd : (v * Q * D + u * Q ^ 2).derivative =
        v * (Q * D).derivative + u * (Q ^ 2).derivative := by
      rw [mul_assoc v Q D, Polynomial.derivative_add, Polynomial.derivative_mul (f := v),
        Polynomial.derivative_mul (f := u)]
      simp only [v, u, Polynomial.derivative_C, zero_mul, zero_add]
    rw [hd]
    linear_combination v * h1 + u * h2
  unfold veluNumX veluNumY
  dsimp only
  set Ssum := ∑ xQ ∈ S,
    (C (2 * (3 * xQ ^ 2 + a)) * (D /ₘ (X - C xQ)) * D +
     C (4 * (xQ ^ 3 + a * xQ + b)) * (D /ₘ (X - C xQ)) ^ 2)
  have hd_main : (D ^ 2 * X + Ssum - C c * D ^ 2).derivative =
      (2 * D * D.derivative * X + D ^ 2) + Ssum.derivative - 2 * C c * D * D.derivative := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
      Polynomial.derivative_X]
    simp only [Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, zero_add, mul_one]
    ring
  rw [hd_main]
  linear_combination hsum_id

/-- If `p(t) = 0` and `p'(t) = 0` in `L[X]` (any characteristic), then `(X - C t)² ∣ p`. -/
lemma sq_sub_C_dvd_of_eval_and_deriv_eq_zero {L : Type*} [Field L] (p : L[X]) (t : L)
    (h0 : p.eval t = 0) (h1 : p.derivative.eval t = 0) : (X - C t) ^ 2 ∣ p := by
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hd : p.derivative = r + (X - C t) * r.derivative := by
    rw [hr, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hr0 : r.eval t = 0 := by
    have := congrArg (Polynomial.eval t) hd
    simp only [h1, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
    exact this.symm
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
  refine ⟨s, ?_⟩
  rw [hr, hs]
  ring

/-- Distinct linear factors `X - C a` and `X - C b` are coprime in `L[X]`. -/
lemma isCoprime_X_sub_C {L : Type*} [Field L] {a b : L} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  calc C (b - a)⁻¹ * (X - C a) + (-C (b - a)⁻¹) * (X - C b)
      = C (b - a)⁻¹ * (C b - C a) := by ring
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

/-- **Unconditional Injectivity of `veluXShort` on `E[2]` for ALL odd-order subgroups `G`**:
Directly from `Map.velu_add`, `Odd (Nat.card G)`, and the characteristic-free derivative
identity `P_c' · D - 2 · P_c · D' = qY`: if `x₁, x₂` are roots of `x³ + a x + b = 0` with
`veluXShort a b S x₁ = veluXShort a b S x₂`, then `x₁ = x₂`!

Proof idea: for `P₁ = (x₁, 0)` and `c = veluXShort(x₁)`, `Map.velu_add` shows every coset point
`P₁ + Q` (`Q ∈ S₀`) satisfies `veluXShort(x(P₁ + Q)) = c` and `veluYShort(P₁ + Q) = 0`, while
`yc(P₁ + Q) ≠ 0` (since `2 • (P₁ + Q) = 2 • Q ≠ 0`). Thus `veluYFactor(x(P₁ + Q)) = 0`, making
each of the `m = |S|` distinct coset coordinates `x(P₁ + Q)` a double root of the degree-`2m + 1`
monic polynomial `P_c(X) = veluNumX(X) - c · D(X)²`. If `x₂ ≠ x₁` also satisfied `veluXShort(x₂) = c`,
then `(X - x₁)(X - x₂) ∏_{Q ∈ S₀} (X - x(P₁ + Q))²` of degree `2m + 2` would divide `P_c` of
degree `2m + 1`, contradiction. -/
theorem veluXShort_injOn_two_torsion {L : Type*} [Field L]
    {a b : L} (hΔ : -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0)
    {G : AddSubgroup (shortWC a b).toAffine.Point} [Finite G] (hodd : Odd (Nat.card G))
    {S₀ : Finset (shortWC a b).toAffine.Point}
    (hS : ∀ Q ∈ S₀, Q ∈ G ∧ Q ≠ 0 ∧ (-Q ∈ S₀ → -Q = Q))
    (hG : ∀ Q ∈ G, Q ≠ 0 → Q ∈ S₀ ∨ -Q ∈ S₀)
    {x₁ x₂ : L}
    (hx₁ : x₁ ^ 3 + a * x₁ + b = 0) (hx₂ : x₂ ^ 3 + a * x₂ + b = 0)
    (heq : veluXShort a b (S₀.image xc) x₁ = veluXShort a b (S₀.image xc) x₂) :
    x₁ = x₂ := by
  by_contra hne
  have h2 : (2 : L) ≠ 0 := two_ne_zero_of_shortDelta_ne_zero hΔ
  have : (shortWC a b).IsElliptic := shortWC_isElliptic_of_Δ_ne_zero hΔ
  set S : Finset L := S₀.image xc
  set c : L := veluXShort a b S x₁
  set P₁ : (shortWC a b).toAffine.Point := mkTwoTorsionPt hΔ hx₁
  set P₂ : (shortWC a b).toAffine.Point := mkTwoTorsionPt hΔ hx₂
  have hP₁_ne : P₁ ≠ 0 := mkTwoTorsionPt_ne_zero hΔ hx₁
  have hP₂_ne : P₂ ≠ 0 := mkTwoTorsionPt_ne_zero hΔ hx₂
  have h2P₁ : 2 • P₁ = 0 := two_nsmul_mkTwoTorsionPt hΔ hx₁
  have h2P₂ : 2 • P₂ = 0 := two_nsmul_mkTwoTorsionPt hΔ hx₂
  have hP₁_notG : P₁ ∉ G := mkTwoTorsionPt_not_mem_odd_subgroup hΔ hodd hx₁
  have hnegP₁ : -P₁ = P₁ := by
    rw [two_nsmul] at h2P₁
    exact neg_eq_iff_add_eq_zero.mpr h2P₁
  -- Each P₁ + Q (Q ∈ S₀) is nonzero, not 2-torsion, avoids S, and satisfies velu_add
  have hPQ_ne : ∀ Q ∈ S₀, P₁ + Q ≠ 0 := by
    intro Q hQ h0
    apply hP₁_notG
    have : P₁ = -Q := eq_neg_of_add_eq_zero_left h0
    exact this ▸ neg_mem (hS Q hQ).1
  have hPQ_yc_ne : ∀ Q ∈ S₀, yc (P₁ + Q) ≠ 0 := by
    intro Q hQ hy0
    have h2PQ : 2 • (P₁ + Q) = 0 :=
      (two_nsmul_eq_zero_iff_yc_eq_zero h2 (hPQ_ne Q hQ)).2 hy0
    rw [smul_add, h2P₁, zero_add] at h2PQ
    exact two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1 h2PQ
  have hPQ_avoids_S : ∀ Q ∈ S₀, ∀ xR ∈ S, xc (P₁ + Q) ≠ xR := by
    intro Q hQ xR hxR hxc
    rcases Finset.mem_image.mp hxR with ⟨R, hR, rfl⟩
    rcases eq_or_eq_neg (hPQ_ne Q hQ) (hS R hR).2.1 hxc with h | h
    · apply hP₁_notG
      have : P₁ = R - Q := eq_sub_of_add_eq h
      exact this ▸ sub_mem (hS R hR).1 (hS Q hQ).1
    · apply hP₁_notG
      have : P₁ = -R - Q := eq_sub_of_add_eq h
      exact this ▸ sub_mem (neg_mem (hS R hR).1) (hS Q hQ).1
  have hvelu_PQ : ∀ Q ∈ S₀,
      veluXShort a b S (xc (P₁ + Q)) = c ∧ veluYFactor a b S (xc (P₁ + Q)) = 0 := by
    intro Q hQ
    have hP₁_not_map : incl L (shortWC a b) P₁ ∉ G.map (incl L (shortWC a b)) := by
      rintro ⟨R, hR, hmap⟩
      exact hP₁_notG (ptMap_injective _ hmap ▸ hR)
    have hQ_map : incl L (shortWC a b) Q ∈ G.map (incl L (shortWC a b)) :=
      ⟨Q, (hS Q hQ).1, rfl⟩
    have hadd := Map.velu_add (F := L) hS hG hP₁_not_map hQ_map
    rw [← map_add, xCoord_incl, yCoord_incl, xCoord_incl, yCoord_incl] at hadd
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hadd
    have hSim : (S₀.image xc).image (RingHom.id L) = S := by
      simp [S]
    rw [veluX_eq_veluXShort (F := L) hodd hS, veluX_eq_veluXShort (F := L) hodd hS,
      veluY_eq_veluYShort (F := L) hodd hS, veluY_eq_veluYShort (F := L) hodd hS] at hadd
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hadd
    rw [hSim] at hadd
    have hx_eq : veluXShort a b S (xc (P₁ + Q)) = c := by
      simpa [c, P₁, xc_mkTwoTorsionPt] using hadd.1
    have hy_eq : veluYShort a b S (xc (P₁ + Q)) (yc (P₁ + Q)) = 0 := by
      have hy0 : veluYShort a b S (xc P₁) (yc P₁) = 0 := by
        simp [veluYShort, P₁, yc_mkTwoTorsionPt]
      exact hadd.2.trans hy0
    rw [veluYShort_eq_mul_factor] at hy_eq
    exact ⟨hx_eq, (mul_eq_zero.mp hy_eq).resolve_left (hPQ_yc_ne Q hQ)⟩
  -- Coset x-coordinates T = {xc (P₁ + Q) | Q ∈ S₀}
  set T : Finset L := S₀.image (fun Q => xc (P₁ + Q))
  have hT_inj : Set.InjOn (fun Q => xc (P₁ + Q)) S₀ := by
    intro Q₁ hQ₁ Q₂ hQ₂ hxc
    rcases eq_or_eq_neg (hPQ_ne Q₁ hQ₁) (hPQ_ne Q₂ hQ₂) hxc with h | h
    · exact add_left_cancel h
    · rw [neg_add, hnegP₁] at h
      have hQ12 : Q₁ = -Q₂ := add_left_cancel h
      have hnegQ2 : -Q₂ ∈ S₀ := hQ12 ▸ hQ₁
      have h2Q2 : 2 • Q₂ = 0 := by
        rw [two_nsmul, add_eq_zero_iff_eq_neg]
        exact ((hS Q₂ hQ₂).2.2 hnegQ2).symm
      exact (two_nsmul_ne_zero_of_odd_card hodd (hS Q₂ hQ₂).1 (hS Q₂ hQ₂).2.1 h2Q2).elim
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injOn hT_inj,
      Finset.card_image_of_injOn (xc_injOn_halfSet hodd hS)]
  -- Neither x₁ nor x₂ lies in T
  have hnot_mem_T : ∀ {P : (shortWC a b).toAffine.Point}, P ≠ 0 → 2 • P = 0 → xc P ∉ T := by
    intro P hP h2P hmem
    rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hxc⟩
    rcases eq_or_eq_neg (hPQ_ne Q hQ) hP hxc with h | h
    · have h2Q : 2 • Q = 0 := by
        have := congrArg (fun R => 2 • R) h
        rw [smul_add, h2P₁, zero_add, h2P] at this
        exact this
      exact two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1 h2Q
    · have h2Q : 2 • Q = 0 := by
        have := congrArg (fun R => 2 • R) h
        rw [smul_add, h2P₁, zero_add, smul_neg, h2P, neg_zero] at this
        exact this
      exact two_nsmul_ne_zero_of_odd_card hodd (hS Q hQ).1 (hS Q hQ).2.1 h2Q
  have hx₁_notT : x₁ ∉ T := by
    simpa [P₁, xc_mkTwoTorsionPt] using hnot_mem_T hP₁_ne h2P₁
  have hx₂_notT : x₂ ∉ T := by
    simpa [P₂, xc_mkTwoTorsionPt] using hnot_mem_T hP₂_ne h2P₂
  -- Fiber polynomial P_c(X) = veluNumX(X) - c · D(X)²
  set D : L[X] := veluDenom S
  set Pc : L[X] := veluNumX a b S - C c * D ^ 2
  have hPc_md := veluFiberPoly_monic_and_natDegree a b S c
  have hPc_x₁ : (X - C x₁) ∣ Pc := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hav := veluXShort_two_torsion_avoids_kernel hΔ hodd hS hx₁
    simp only [Pc, eval_sub, eval_mul, eval_C, eval_pow, veluNumX_eval a b S hav]
    dsimp only [c, D]
    ring
  have hPc_x₂ : (X - C x₂) ∣ Pc := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hav := veluXShort_two_torsion_avoids_kernel hΔ hodd hS hx₂
    simp only [Pc, eval_sub, eval_mul, eval_C, eval_pow, veluNumX_eval a b S hav]
    rw [← heq]
    dsimp only [c, D]
    ring
  have hPc_T : ∀ t ∈ T, (X - C t) ^ 2 ∣ Pc := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨Q, hQ, rfl⟩
    have hav := hPQ_avoids_S Q hQ
    have hDne : D.eval (xc (P₁ + Q)) ≠ 0 := veluDenom_eval_ne_zero S hav
    have ⟨hvx, hvy⟩ := hvelu_PQ Q hQ
    have hPc0 : Pc.eval (xc (P₁ + Q)) = 0 := by
      simp only [Pc, eval_sub, eval_mul, eval_C, eval_pow, veluNumX_eval a b S hav, hvx]
      dsimp only [D]
      ring
    have hqY0 : (veluNumY a b S).eval (xc (P₁ + Q)) = 0 := by
      rw [veluNumY_eval a b S hav, hvy, mul_zero]
    have hPc'0 : Pc.derivative.eval (xc (P₁ + Q)) = 0 := by
      have hid0 : Pc.derivative * D - 2 * Pc * D.derivative = veluNumY a b S :=
        veluFiberPoly_deriv_identity a b S c
      have hid := congrArg (Polynomial.eval (xc (P₁ + Q))) hid0
      simp only [eval_sub, eval_mul, eval_ofNat] at hid
      rw [hPc0, hqY0] at hid
      have hmul : Pc.derivative.eval (xc (P₁ + Q)) * D.eval (xc (P₁ + Q)) = 0 := by
        linear_combination hid
      exact (mul_eq_zero.mp hmul).resolve_right hDne
    exact sq_sub_C_dvd_of_eval_and_deriv_eq_zero Pc _ hPc0 hPc'0
  have hprod_dvd : ∏ t ∈ T, (X - C t) ^ 2 ∣ Pc := by
    refine Finset.prod_dvd_of_coprime ?_ hPc_T
    intro t₁ _ t₂ _ h12
    exact ((isCoprime_X_sub_C h12).pow_left).pow_right
  have hcop₁ : IsCoprime (X - C x₁) (∏ t ∈ T, (X - C t) ^ 2) :=
    IsCoprime.prod_right fun t ht =>
      (isCoprime_X_sub_C (fun h => hx₁_notT (by rwa [h]))).pow_right
  have hcop₂ : IsCoprime (X - C x₂) (∏ t ∈ T, (X - C t) ^ 2) :=
    IsCoprime.prod_right fun t ht =>
      (isCoprime_X_sub_C (fun h => hx₂_notT (by rwa [h]))).pow_right
  have hcop₁₂ : IsCoprime (X - C x₁) (X - C x₂) := isCoprime_X_sub_C hne
  have hfull_dvd : ((X - C x₁) * (X - C x₂)) * (∏ t ∈ T, (X - C t) ^ 2) ∣ Pc := by
    have h12_dvd : (X - C x₁) * (X - C x₂) ∣ Pc := hcop₁₂.mul_dvd hPc_x₁ hPc_x₂
    exact (hcop₁.mul_left hcop₂).mul_dvd h12_dvd hprod_dvd
  have hprod_monic : (∏ t ∈ T, (X - C t) ^ 2).Monic :=
    Polynomial.monic_prod_of_monic T _ fun t _ => (Polynomial.monic_X_sub_C t).pow 2
  have hlhs_monic : (((X - C x₁) * (X - C x₂)) * (∏ t ∈ T, (X - C t) ^ 2)).Monic :=
    ((Polynomial.monic_X_sub_C x₁).mul (Polynomial.monic_X_sub_C x₂)).mul hprod_monic
  have hlhs_deg : (((X - C x₁) * (X - C x₂)) * (∏ t ∈ T, (X - C t) ^ 2)).natDegree =
      2 * S.card + 2 := by
    rw [Polynomial.Monic.natDegree_mul
        ((Polynomial.monic_X_sub_C x₁).mul (Polynomial.monic_X_sub_C x₂)) hprod_monic,
      Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C x₁) (Polynomial.monic_X_sub_C x₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ (fun t _ => (Polynomial.monic_X_sub_C t).pow 2)]
    have hsum2 : (∑ t ∈ T, ((X - C t) ^ 2).natDegree) = 2 * T.card := by
      have : ∀ t ∈ T, ((X - C t) ^ 2).natDegree = 2 := fun t _ => by
        rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C t) 2,
          Polynomial.natDegree_X_sub_C, mul_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum2, hT_card]
    omega
  have hle := hlhs_monic.natDegree_le_of_dvd hPc_md.1.ne_zero hfull_dvd
  rw [hlhs_deg, hPc_md.2] at hle
  omega

/-- Galois invariance of `veluA'` under any `K`-automorphism stabilizing `S`. -/
lemma veluA'_fixed_of_stable {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a : K) (S : Finset L) (hS : S.image σ = S) :
    σ (veluA' (algebraMap K L a) S) = veluA' (algebraMap K L a) S := by
  unfold veluA'
  rw [map_sub, map_mul, map_ofNat, AlgEquiv.commutes, map_sum]
  congr 2
  conv_rhs => rw [← hS]
  rw [Finset.sum_image (fun u _ v _ h => σ.injective h)]
  refine Finset.sum_congr rfl fun xQ _ => ?_
  simp only [map_mul, map_add, map_pow, map_ofNat, AlgEquiv.commutes]

/-- Galois invariance of `veluB'` under any `K`-automorphism stabilizing `S`. -/
lemma veluB'_fixed_of_stable {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a b : K) (S : Finset L) (hS : S.image σ = S) :
    σ (veluB' (algebraMap K L a) (algebraMap K L b) S) =
      veluB' (algebraMap K L a) (algebraMap K L b) S := by
  unfold veluB'
  rw [map_sub, map_mul, map_ofNat, AlgEquiv.commutes, map_sum]
  congr 2
  conv_rhs => rw [← hS]
  rw [Finset.sum_image (fun u _ v _ h => σ.injective h)]
  refine Finset.sum_congr rfl fun xQ _ => ?_
  simp only [map_mul, map_add, map_pow, map_ofNat, AlgEquiv.commutes]

/-- Galois descent of Vélu's codomain coefficients `(a', b')` from any Galois extension `L/K`
whenever the kernel `x`-coordinate set `S` is `Gal(L/K)`-stable. -/
theorem veluCoeffs_galois_descent {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (a b : K) (S : Finset L) (hS_stable : ∀ σ : L ≃ₐ[K] L, S.image σ = S) :
    (∃! a' : K, algebraMap K L a' = veluA' (algebraMap K L a) S) ∧
    (∃! b' : K, algebraMap K L b' = veluB' (algebraMap K L a) (algebraMap K L b) S) := by
  have ha_mem : veluA' (algebraMap K L a) S ∈ (⊥ : IntermediateField K L) :=
    (InfiniteGalois.mem_bot_iff_fixed _).mpr (fun σ => veluA'_fixed_of_stable σ a S (hS_stable σ))
  have hb_mem : veluB' (algebraMap K L a) (algebraMap K L b) S ∈ (⊥ : IntermediateField K L) :=
    (InfiniteGalois.mem_bot_iff_fixed _).mpr
      (fun σ => veluB'_fixed_of_stable σ a b S (hS_stable σ))
  obtain ⟨a', ha'⟩ := IntermediateField.mem_bot.mp ha_mem
  obtain ⟨b', hb'⟩ := IntermediateField.mem_bot.mp hb_mem
  exact ⟨⟨a', ha', fun x hx => (algebraMap K L).injective (hx.trans ha'.symm)⟩,
         ⟨b', hb', fun y hy => (algebraMap K L).injective (hy.trans hb'.symm)⟩⟩

/-- Base change equality `(shortWC a b).baseChange L = shortWC (algebraMap K L a) (algebraMap K L b)`. -/
lemma shortWC_baseChange_eq (K L : Type*) [Field K] [Field L] [Algebra K L] (a b : K) :
    (shortWC a b).baseChange L = shortWC (algebraMap K L a) (algebraMap K L b) := by
  ext <;> simp [shortWC]

/-- Additive equivalence of affine point groups induced by an equality of Weierstrass curves. -/
noncomputable def pointAddEquivOfEq {L : Type*} [Field L] {W₁ W₂ : WeierstrassCurve L}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

/-- Injective group homomorphism pushing `K`-rational points of `shortWC a b` into
`shortWC (algebraMap K L a) (algebraMap K L b)`. -/
noncomputable def shortWCIncl (K L : Type*) [Field K] [Field L] [Algebra K L] (a b : K) :
    (shortWC a b).toAffine.Point →+
      (shortWC (algebraMap K L a) (algebraMap K L b)).toAffine.Point :=
  (pointAddEquivOfEq (shortWC_baseChange_eq K L a b)).toAddMonoidHom.comp
    (Map.incl L (shortWC a b))

lemma shortWCIncl_injective (K L : Type*) [Field K] [Field L] [Algebra K L] (a b : K) :
    Function.Injective (shortWCIncl K L a b) :=
  (pointAddEquivOfEq (shortWC_baseChange_eq K L a b)).injective.comp (Map.ptMap_injective _)

lemma xc_pointAddEquivOfEq {L : Type*} [Field L] {W₁ W₂ : WeierstrassCurve L}
    (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    xc (pointAddEquivOfEq h P) = xc P := by
  subst h
  rfl

lemma xc_shortWCIncl (K L : Type*) [Field K] [Field L] [Algebra K L] (a b : K)
    (P : (shortWC a b).toAffine.Point) :
    xc (shortWCIncl K L a b P) = algebraMap K L (xc P) := by
  change xc (pointAddEquivOfEq (shortWC_baseChange_eq K L a b) (Map.incl L (shortWC a b) P)) = _
  rw [xc_pointAddEquivOfEq, xCoord_incl]

lemma map_veluA' {K L : Type*} [Field K] [Field L] (φ : K →+* L) (a : K) (S : Finset K) :
    φ (veluA' a S) = veluA' (φ a) (S.image φ) := by
  unfold veluA'
  rw [map_sub, map_mul, map_ofNat, map_sum, Finset.sum_image (fun u _ v _ h => φ.injective h)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_mul, map_add, map_pow, map_ofNat]

lemma map_veluB' {K L : Type*} [Field K] [Field L] (φ : K →+* L) (a b : K) (S : Finset K) :
    φ (veluB' a b S) = veluB' (φ a) (φ b) (S.image φ) := by
  unfold veluB'
  rw [map_sub, map_mul, map_ofNat, map_sum, Finset.sum_image (fun u _ v _ h => φ.injective h)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_mul, map_add, map_pow, map_ofNat]

end GlnVeluBridge
