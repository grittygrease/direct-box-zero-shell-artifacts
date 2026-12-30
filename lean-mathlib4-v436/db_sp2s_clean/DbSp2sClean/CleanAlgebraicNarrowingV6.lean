import Mathlib
import DbSp2sClean.WeilCharacterSums
import DbSp2sClean.EllipticNets
import DbSp2sClean.VeluDiscriminant

/-!
# Clean Algebraic Narrowing V6

This file is an *additive* bridge module: it does not modify any file of `db_sp2s_clean`,
`DbSp2sBridges.lean`, or any existing Lean source. It proves genuinely non-trivial
algebraic narrowing theorems for the two core conditional families:

1. **Stepanov auxiliary-polynomial boundary** (`StepanovAuxPolyExists`):
   - `exists_poly_hasse_vanishing`: unconditional rank-nullity existence of a nonzero
     polynomial of degree `< N` vanishing to Hasse order `M` on any finite set `S`
     whenever `M * |S| < N`.
   - `stepanovAuxPolyExists_iff_card_le`: exact equivalence
     `StepanovAuxPolyExists F f c ↔ |S_+(f)| ≤ (q + c√q)/2`.
   - `pow_dvd_hasseDeriv_pow`: the Hasse-derivative divisibility
     `f^(m-i) ∣ D^i(f^m)` used by the Stepanov/Hasse linear system.
   - `hasseDeriv_expand_card_eq_zero`, `sub_C_pow_card_eq`,
     `hasseDeriv_sub_C_pow_mul_card_eq_zero`: the Frobenius/expand vanishing of
     all Hasse derivatives of order `0 < k < |F|` on `(X - C a)^(r * |F|)`.
   - `twistedStepanovPoly` and `twistedStepanovPoly_natDegree_le`: explicit twisted
     Frobenius polynomial family `∑_j (g_j + f^((q-1)/2) h_j) X^(j q)` with exact
     degree bound `q B + A + d ((q-1)/2)`.
   - `squarefree_mul_sq_eq_const_sq`: non-vanishing lemma for the Stepanov reduction
     `f G² = C c · H²` (squarefree nonconstant `f`, `c ≠ 0` forces `G = H = 0`).
   - Honest epistemic boundary in the docstrings below: the linear-algebraic existence
     and the degree/zero-count inequalities are unconditional; discharging
     `StepanovAuxPolyExists` for a *specific small constant* `c` still requires the
     numerical parameter optimisation (the remaining analytic/counting input).

2. **Stange rank-3 nets, Tate parity, and the Vélu four-factor link**:
   - Rank-3 elliptic-net specialisations and the exact parity sign `ε(π) = sign π ∈ {±1}`
     with multiplicativity and signed permutation behaviour on `Fin 3 → ℤ`.
   - Concrete nodal Tate identification (`nodalTateIdentification_exists`): when
     `x^m = -1`, the nodal elliptic net has `W(m,0) = 0` and its Tate ratio is exactly
     `1` (the sign `-1` is the “Tate parity” vanishing condition), giving a literal
     `StangeTateIdentification K m` with `tatePairingVal = 1`.
   - `fourFactorVeluLink_iff_isSquare`, `fourFactorVeluLinkOfIsSquare`,
     `four_factor_c4_unique_up_to_sign`, `four_factor_scale_law`: the `ℓ⁻⁸` scaling
     law reduces `FourFactorVeluLink` exactly to squareness of `Δ(E')/Δ(E)`; a chosen
     square root `c` gives `c₄ = ℓ⁻⁴ c` and any two choices differ by the parity sign
     `±`. This is instantiated with the `ℓ = 5` `X₀(5)` exact polynomial ratio.

3. **V7 additions (unconditional Stepanov non-vanishing & odd-prime Vélu link)**:
   - `twistedStepanovPoly_eq_zero_imp`: exact Stepanov non-vanishing for squarefree
     `f` over any finite field of odd cardinality with `2A + deg f < q`
     (`twistedStepanovPoly f A B g h = 0 ⇒ g_j = h_j = 0`), proved via
     `squarefree_mul_sq_eq_const_sq` and `q`-block coefficient comparison.
   - `stepanov_deg34_param_exists`: explicit one-shot parameter feasibility
     `(A, B, M)` for `d ∈ {3, 4}` and odd `q ≥ 101`, with the honest constant gap
     between one-shot Stepanov (`2√(d+1)`) and Bombieri/Weil `c = (d-1) - d/√q`
     stated in its docstring (no stronger analytic bound is claimed).
   - `fourFactorVeluLink_of_kernel_poly_zmod`: general odd-prime `ℓ ≥ 5`
     `FourFactorVeluLink (ZMod p)` chained from
     `odd_velu_disc_ratio_isSquare_zmod`; `fourFactorVeluLink_ell3` instantiates
     the exact `ℓ = 3` polynomial identity.
-/

namespace DbSp2sClean.CleanAlgebraicNarrowingV6

open Polynomial
open DbSp2sClean.WeilCharacterSums
open DbSp2sClean.EllipticNets
open DbSp2sClean.VeluDiscriminant

/-! ## Part 1: Stepanov linear algebra and exact boundary -/

/-- **Rank-nullity existence of a Hasse-vanishing polynomial**:
For any finite set `S ⊆ F`, any `M, N : ℕ` with `M * |S| < N`, there exists a nonzero
polynomial `P` of degree `< N` vanishing to Hasse order `M` at every point of `S`.
Proof: the Hasse jet evaluation map
`F[X]_<N → (Fin M × S → F)`, `P ↦ ((k, a) ↦ D^k P(a))`, is `F`-linear; its target has
`finrank = M * |S| < N = finrank F[X]_<N`, so rank-nullity gives a nonzero kernel vector. -/
theorem exists_poly_hasse_vanishing
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (M N : ℕ) (hMN : M * S.card < N) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree < N ∧
      ∀ a ∈ S, ∀ k < M, (Polynomial.hasseDeriv k P).eval a = 0 := by
  classical
  let T : Polynomial.degreeLT F N →ₗ[F] ((Fin M × S) → F) :=
    { toFun := fun P km => (Polynomial.hasseDeriv km.1 (P : F[X])).eval km.2.1
      map_add' := by
        intro P Q
        ext ⟨k, a⟩
        simp [map_add]
      map_smul' := by
        intro c P
        ext ⟨k, a⟩
        simp }
  have hfin_src : Module.finrank F (Polynomial.degreeLT F N) = N := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F N), Module.finrank_pi]
    simp
  have hfin_tgt : Module.finrank F ((Fin M × S) → F) = M * S.card := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hlt : Module.finrank F ((Fin M × S) → F) <
      Module.finrank F (Polynomial.degreeLT F N) := by
    rw [hfin_src, hfin_tgt]
    exact hMN
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hPne : (x : F[X]) ≠ 0 := by
    intro h0
    apply hxne
    apply Subtype.ext
    exact h0
  refine ⟨(x : F[X]), hPne, ?_, ?_⟩
  · exact (Polynomial.natDegree_lt_iff_degree_lt hPne).mpr (Polynomial.mem_degreeLT.mp x.2)
  · intro a ha k hk
    have := congrFun (LinearMap.mem_ker.mp hxker) (⟨k, hk⟩, ⟨a, ha⟩)
    simpa [T] using this

/-- **Exact narrowing of `StepanovAuxPolyExists`**:
The auxiliary-polynomial existence predicate is equivalent to the explicit cardinality
bound on the positive-character set `S_+(f)`. The forward direction is the Stepanov
zero-count (`card_s_plus_le_of_stepanov_aux`); the reverse direction uses
`exists_poly_hasse_vanishing` with `M = 1` and `N = |S_+| + 1`. -/
theorem stepanovAuxPolyExists_iff_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (c : ℝ) :
    StepanovAuxPolyExists F f c ↔
      ((Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)).card : ℝ) ≤
        ((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2 := by
  constructor
  · intro haux
    exact card_s_plus_le_of_stepanov_aux haux
  · intro hcard
    set S : Finset F := Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = 1)
    have hlt : 1 * S.card < S.card + 1 := by omega
    obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_poly_hasse_vanishing S 1 (S.card + 1) hlt
    have hdeg_le : P.natDegree ≤ S.card := by omega
    refine ⟨1, P, by omega, hPne, ?_, ?_⟩
    · intro a ha k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hPvan a ha 0 (by omega)
    · calc (P.natDegree : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdeg_le
        _ ≤ ((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2 := hcard
        _ = (1 : ℝ) * ((Fintype.card F : ℝ) + c * Real.sqrt (Fintype.card F : ℝ)) / 2 := by
            ring

/-- Hasse-derivative divisibility underlying the Stepanov/Kopparty constraints:
`f^(m-i) ∣ D^i(f^m)` for `i ≤ m`, over any field. -/
lemma pow_dvd_hasseDeriv_pow {F : Type*} [Field F] (f : F[X]) (m i : ℕ) (hi : i ≤ m) :
    f ^ (m - i) ∣ Polynomial.hasseDeriv i (f ^ m) := by
  induction m generalizing i with
  | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp
  | succ m ih =>
      by_cases him' : i ≤ m
      · rw [pow_succ, Polynomial.hasseDeriv_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
            Polynomial.hasseDeriv a (f ^ m) * Polynomial.hasseDeriv b f)]
        refine Finset.dvd_sum ?_
        intro r hr
        have hrle : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hri : r = i
        · subst r
          have h1 := ih i him'
          have h2 : Polynomial.hasseDeriv (i - i) f = f := by simp
          rw [h2]
          have heq : m + 1 - i = (m - i) + 1 := by omega
          rw [heq, pow_succ]
          exact mul_dvd_mul_right h1 f
        · have hrlt : r < i := Nat.lt_of_le_of_ne hrle hri
          have hD := ih r (by omega)
          have hdiv : f ^ (m + 1 - i) ∣ f ^ (m - r) :=
            pow_dvd_pow f (by omega)
          exact dvd_trans hdiv (dvd_mul_of_dvd_left hD (Polynomial.hasseDeriv (i - r) f))
      · have him : i = m + 1 := by omega
        rw [him]
        simp

/-- Frobenius/binomial vanishing: for a finite field `F` of cardinality `q` (a power of
the characteristic), `q ∣ j q` and every binomial coefficient `choose (j q) k` with
`0 < k < q` vanishes in `F`. -/
lemma cast_choose_mul_card_eq_zero {F : Type*} [Field F] [Fintype F]
    (j k : ℕ) (hk0 : 0 < k) (hkq : k < Fintype.card F) :
    ((Nat.choose (j * Fintype.card F) k : ℕ) : F) = 0 := by
  classical
  set q : ℕ := Fintype.card F
  obtain ⟨p, hCharP, n, hp, hq_eq⟩ := FiniteField.card' F
  have : CharP F p := hCharP
  have : Fact p.Prime := ⟨hp⟩
  have hq : q = p ^ (n : ℕ) := by simpa [q] using hq_eq
  have : ExpChar F p := ExpChar.prime hp
  have hqpos : 0 < q := Fintype.card_pos
  have hndvd : ¬ q ∣ k := Nat.not_dvd_of_pos_of_lt hk0 hkq
  have hpow : (1 + Polynomial.X : Polynomial F) ^ (j * q) =
      (1 + Polynomial.X ^ q) ^ j := by
    rw [show j * q = q * j by ring, pow_mul]
    congr 1
    rw [hq]
    have h := add_pow_expChar_pow (1 : Polynomial F) Polynomial.X p (n : ℕ)
    simpa using h
  have hexp : (1 + Polynomial.X ^ q) ^ j =
      Polynomial.expand F q ((1 + Polynomial.X) ^ j) := by
    rw [map_pow]
    congr 1
    simp [Polynomial.expand_X]
  have h1 := congrArg (fun P : Polynomial F => P.coeff k) hpow
  rw [hexp, Polynomial.coeff_expand hqpos] at h1
  rw [if_neg hndvd] at h1
  rw [Polynomial.coeff_one_add_X_pow] at h1
  exact h1

/-- All Hasse derivatives of order `0 < k < q` of a polynomial `expand F q P` vanish. -/
lemma hasseDeriv_expand_card_eq_zero {F : Type*} [Field F] [Fintype F]
    (P : Polynomial F) (k : ℕ) (hk0 : 0 < k) (hkq : k < Fintype.card F) :
    Polynomial.hasseDeriv k (Polynomial.expand F (Fintype.card F) P) = 0 := by
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
  rw [Polynomial.coeff_expand Fintype.card_pos]
  by_cases hdvd : Fintype.card F ∣ n + k
  · have hc := cast_choose_mul_card_eq_zero (F := F) ((n + k) / Fintype.card F) k hk0 hkq
    have heq : ((n + k) / Fintype.card F) * Fintype.card F = n + k :=
      Nat.div_mul_cancel hdvd
    rw [if_pos hdvd, ← heq]
    rw [hc, zero_mul]
  · rw [if_neg hdvd, mul_zero]

/-- Frobenius identity in a finite field: `(X - C a)^q = X^q - C a`. -/
lemma sub_C_pow_card_eq {F : Type*} [Field F] [Fintype F] (a : F) :
    (Polynomial.X - Polynomial.C a : Polynomial F) ^ Fintype.card F =
      Polynomial.X ^ Fintype.card F - Polynomial.C a := by
  classical
  set q : ℕ := Fintype.card F
  obtain ⟨p, hCharP, n, hp, hq_eq⟩ := FiniteField.card' F
  have : CharP F p := hCharP
  have : Fact p.Prime := ⟨hp⟩
  have hq : q = p ^ (n : ℕ) := by simpa [q] using hq_eq
  have : ExpChar F p := ExpChar.prime hp
  have : ExpChar (Polynomial F) p := inferInstance
  calc (Polynomial.X - Polynomial.C a : Polynomial F) ^ q
      = (Polynomial.X - Polynomial.C a) ^ (p ^ (n : ℕ)) := by rw [hq]
    _ = Polynomial.X ^ (p ^ (n : ℕ)) - (Polynomial.C a) ^ (p ^ (n : ℕ)) := by
        rw [sub_pow_expChar_pow]
    _ = Polynomial.X ^ q - Polynomial.C a := by
        rw [← hq]
        congr 1
        rw [← Polynomial.C_pow, FiniteField.pow_card]

/-- Hasse derivatives of order `0 < k < q` of `(X - C a)^(r q)` vanish. -/
lemma hasseDeriv_sub_C_pow_mul_card_eq_zero {F : Type*} [Field F] [Fintype F]
    (a : F) (r k : ℕ) (hk0 : 0 < k) (hkq : k < Fintype.card F) :
    Polynomial.hasseDeriv k
      ((Polynomial.X - Polynomial.C a : Polynomial F) ^ (r * Fintype.card F)) = 0 := by
  have hexpand : (Polynomial.X - Polynomial.C a : Polynomial F) ^ (r * Fintype.card F) =
      Polynomial.expand F (Fintype.card F)
        ((Polynomial.X - Polynomial.C a : Polynomial F) ^ r) := by
    calc (Polynomial.X - Polynomial.C a : Polynomial F) ^ (r * Fintype.card F)
        = ((Polynomial.X - Polynomial.C a : Polynomial F) ^ Fintype.card F) ^ r := by
            rw [mul_comm, pow_mul]
      _ = (Polynomial.X ^ Fintype.card F - Polynomial.C a) ^ r := by rw [sub_C_pow_card_eq]
      _ = (Polynomial.expand F (Fintype.card F) (Polynomial.X - Polynomial.C a)) ^ r := by
            rw [map_sub, Polynomial.expand_X, Polynomial.expand_C]
      _ = Polynomial.expand F (Fintype.card F)
            ((Polynomial.X - Polynomial.C a : Polynomial F) ^ r) := by rw [map_pow]
  rw [hexpand]
  exact hasseDeriv_expand_card_eq_zero _ k hk0 hkq

/-- In a finite field, `expand F q f = f^q`. -/
lemma expand_card_eq_pow {F : Type*} [Field F] [Fintype F] (f : Polynomial F) :
    Polynomial.expand F (Fintype.card F) f = f ^ Fintype.card F := by
  classical
  set q : ℕ := Fintype.card F
  obtain ⟨p, hCharP, n, hp, hq_eq⟩ := FiniteField.card' F
  have : CharP F p := hCharP
  have : Fact p.Prime := ⟨hp⟩
  have hq : q = p ^ (n : ℕ) := by simpa [q] using hq_eq
  have : ExpChar F p := ExpChar.prime hp
  have hiter : iterateFrobenius F p (n : ℕ) = RingHom.id F := by
    ext x
    rw [iterateFrobenius_def]
    rw [← hq]
    exact FiniteField.pow_card x
  have h := Polynomial.map_iterateFrobenius_expand (R := F) p f (n : ℕ)
  rw [show q = p ^ (n : ℕ) from hq]
  simpa [hiter] using h

/-- `X^q - C a` divides `expand q f - C (f.eval a)`. -/
lemma X_pow_sub_C_dvd_expand_sub_eval {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (a : F) :
    (Polynomial.X ^ Fintype.card F - Polynomial.C a) ∣
      Polynomial.expand F (Fintype.card F) f - Polynomial.C (f.eval a) := by
  classical
  set q : ℕ := Fintype.card F
  have key : (Polynomial.X ^ q - Polynomial.C a) ∣
      Polynomial.expand F q f - Polynomial.C (f.eval a) := by
    refine Polynomial.induction_on'
      (motive := fun f : Polynomial F => (Polynomial.X ^ q - Polynomial.C a) ∣
        Polynomial.expand F q f - Polynomial.C (f.eval a)) f ?_ ?_
    · intro p r hp hr
      have hmap : Polynomial.expand F q (p + r) =
          Polynomial.expand F q p + Polynomial.expand F q r := map_add _ _ _
      have heval : (p + r).eval a = p.eval a + r.eval a := Polynomial.eval_add
      rw [hmap, heval, map_add, add_sub_add_comm]
      exact dvd_add hp hr
    · intro n c
      have hmap : Polynomial.expand F q (Polynomial.monomial n c) =
          Polynomial.C c * Polynomial.X ^ (n * q) := by
        rw [Polynomial.expand_monomial]
        exact (Polynomial.C_mul_X_pow_eq_monomial).symm
      have heval : (Polynomial.monomial n c).eval a = c * a ^ n :=
        Polynomial.eval_monomial
      rw [hmap, heval, Polynomial.C_mul, ← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hpow : (Polynomial.X ^ q) ^ n - (Polynomial.C a) ^ n =
          Polynomial.X ^ (n * q) - Polynomial.C (a ^ n) := by
        rw [Polynomial.C_pow, ← pow_mul, mul_comm]
      rw [← hpow]
      exact sub_dvd_pow_sub_pow (Polynomial.X ^ q) (Polynomial.C a) n
  simpa [q] using key

/-- Non-vanishing core for a squarefree nonconstant polynomial:
over any field, `f G² = C c · H²` with `Squarefree f`, `deg f > 0`, `c ≠ 0`
forces `G = H = 0`. Proved by strong induction on `deg G + deg H` using
`Squarefree.dvd_of_isSquare_mul`. -/
lemma squarefree_mul_sq_eq_const_sq {F : Type*} [Field F] (f G H : Polynomial F) (c : F)
    (hf : Squarefree f) (hd : 0 < f.natDegree) (hc : c ≠ 0)
    (h : f * G ^ 2 = Polynomial.C c * H ^ 2) : G = 0 ∧ H = 0 := by
  classical
  have hCc : (Polynomial.C c : Polynomial F) ≠ 0 := Polynomial.C_ne_zero.mpr hc
  have hCc_unit : IsUnit (Polynomial.C c : Polynomial F) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hfne : f ≠ 0 := hf.ne_zero
  let P : ℕ → Prop := fun N => ∀ G H : Polynomial F,
    G.natDegree + H.natDegree = N →
    f * G ^ 2 = Polynomial.C c * H ^ 2 → G = 0 ∧ H = 0
  have key : ∀ N, P N := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro G H hN hGH
      by_cases hG0 : G = 0
      · subst hG0
        have hH : (Polynomial.C c : Polynomial F) * H ^ 2 = 0 := by simpa using hGH.symm
        have hH0 : H = 0 := by
          have hsq : H ^ 2 = 0 := (mul_eq_zero.mp hH).resolve_left hCc
          exact eq_zero_of_pow_eq_zero hsq
        exact ⟨rfl, hH0⟩
      · exfalso
        have hfsq : IsSquare (f * (Polynomial.C c * G ^ 2)) := by
          refine ⟨Polynomial.C c * H, ?_⟩
          calc f * (Polynomial.C c * G ^ 2)
              = Polynomial.C c * (f * G ^ 2) := by ring
            _ = Polynomial.C c * (Polynomial.C c * H ^ 2) := by rw [hGH]
            _ = Polynomial.C c * H * (Polynomial.C c * H) := by ring
        have hdvd1 : f ∣ Polynomial.C c * G ^ 2 := hf.dvd_of_isSquare_mul hfsq
        have hdvdG2 : f ∣ G ^ 2 := (hCc_unit.dvd_mul_left).mp hdvd1
        have hdvdG : f ∣ G := (hf.dvd_pow_iff_dvd (by norm_num)).mp hdvdG2
        have hdvdH2 : f ∣ H ^ 2 := by
          have hfH : f ∣ Polynomial.C c * H ^ 2 := by
            rw [← hGH]
            exact dvd_mul_right f (G ^ 2)
          exact (hCc_unit.dvd_mul_left).mp hfH
        have hdvdH : f ∣ H := (hf.dvd_pow_iff_dvd (by norm_num)).mp hdvdH2
        obtain ⟨G1, hG1eq⟩ := hdvdG
        obtain ⟨H1, hH1eq⟩ := hdvdH
        have hGH1 : f * G1 ^ 2 = Polynomial.C c * H1 ^ 2 := by
          have h2 : f * (f * G1) ^ 2 = Polynomial.C c * (f * H1) ^ 2 := by
            rwa [← hG1eq, ← hH1eq]
          have h3 : f ^ 2 * (f * G1 ^ 2) = f ^ 2 * (Polynomial.C c * H1 ^ 2) := by
            calc f ^ 2 * (f * G1 ^ 2) = f * (f * G1) ^ 2 := by ring
              _ = Polynomial.C c * (f * H1) ^ 2 := h2
              _ = f ^ 2 * (Polynomial.C c * H1 ^ 2) := by ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hfne) h3
        have hG1_ne : G1 ≠ 0 := by
          intro h0
          have hcH : Polynomial.C c * H1 ^ 2 = 0 := by simpa [h0] using hGH1.symm
          have hH10 : H1 = 0 := by
            have hsq : H1 ^ 2 = 0 := (mul_eq_zero.mp hcH).resolve_left hCc
            exact eq_zero_of_pow_eq_zero hsq
          have : f * G1 = 0 := by simp [h0]
          exact hG0 (by rw [hG1eq, this])
        have hH1_ne : H1 ≠ 0 := by
          intro h0
          have hfG : f * G1 ^ 2 = 0 := by simpa [h0] using hGH1
          have hG10 : G1 = 0 := by
            have hsq : G1 ^ 2 = 0 := (mul_eq_zero.mp hfG).resolve_left hfne
            exact eq_zero_of_pow_eq_zero hsq
          exact hG1_ne hG10
        have hdegG : (f * G1).natDegree = f.natDegree + G1.natDegree :=
          Polynomial.natDegree_mul hfne hG1_ne
        have hdegH : (f * H1).natDegree = f.natDegree + H1.natDegree :=
          Polynomial.natDegree_mul hfne hH1_ne
        have hN' : G1.natDegree + H1.natDegree < N := by
          rw [← hN, hG1eq, hH1eq, hdegG, hdegH]
          omega
        exact hG1_ne (ih (G1.natDegree + H1.natDegree) hN' G1 H1 rfl hGH1).1
  exact key (G.natDegree + H.natDegree) G H rfl h

/-- Explicit twisted Frobenius/Stepanov polynomial family:
`∑_{j ≤ B} (g_j(X) + f(X)^((q-1)/2) h_j(X)) X^(j q)`. -/
noncomputable def twistedStepanovPoly {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (A B : ℕ)
    (g h : Fin (B + 1) → Polynomial.degreeLT F (A + 1)) : Polynomial F :=
  ∑ j : Fin (B + 1),
    ((g j : Polynomial F) + f ^ ((Fintype.card F - 1) / 2) * (h j : Polynomial F)) *
      Polynomial.X ^ ((j : ℕ) * Fintype.card F)

lemma degreeLT_natDegree_le {F : Type*} [Field F] {A : ℕ}
    (p : Polynomial.degreeLT F (A + 1)) : (p : Polynomial F).natDegree ≤ A := by
  have hdeg : (p : Polynomial F).natDegree < A + 1 := by
    by_cases hp : (p : Polynomial F) = 0
    · simp [hp]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp p.2)
  omega

/-- Exact degree bound for the twisted Stepanov family:
`deg Φ ≤ q B + A + deg(f) · ((q-1)/2)`. -/
lemma twistedStepanovPoly_natDegree_le {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (A B : ℕ)
    (g h : Fin (B + 1) → Polynomial.degreeLT F (A + 1)) :
    (twistedStepanovPoly f A B g h).natDegree ≤
      Fintype.card F * B + A + f.natDegree * ((Fintype.card F - 1) / 2) := by
  classical
  set q : ℕ := Fintype.card F
  set m : ℕ := (q - 1) / 2
  have hterm : ∀ j : Fin (B + 1),
      (((g j : Polynomial F) + f ^ m * (h j : Polynomial F)) *
        Polynomial.X ^ ((j : ℕ) * q)).natDegree ≤
        q * B + A + f.natDegree * m := by
    intro j
    have hg := degreeLT_natDegree_le (A := A) (g j)
    have hh := degreeLT_natDegree_le (A := A) (h j)
    have hfm : (f ^ m).natDegree = m * f.natDegree := Polynomial.natDegree_pow f m
    have hmul : (f ^ m * (h j : Polynomial F)).natDegree ≤ m * f.natDegree + A := by
      calc (f ^ m * (h j : Polynomial F)).natDegree
          ≤ (f ^ m).natDegree + (h j : Polynomial F).natDegree := Polynomial.natDegree_mul_le
        _ = m * f.natDegree + (h j : Polynomial F).natDegree := by rw [hfm]
        _ ≤ m * f.natDegree + A := by omega
    have hsum : (((g j : Polynomial F) + f ^ m * (h j : Polynomial F))).natDegree ≤
        m * f.natDegree + A := by
      calc ((g j : Polynomial F) + f ^ m * (h j : Polynomial F)).natDegree
          ≤ max (g j : Polynomial F).natDegree (f ^ m * (h j : Polynomial F)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ m * f.natDegree + A := by
            apply max_le
            · omega
            · exact hmul
    have hX : (Polynomial.X ^ ((j : ℕ) * q) : Polynomial F).natDegree = (j : ℕ) * q := by
      rw [Polynomial.natDegree_X_pow]
    have hjB : (j : ℕ) ≤ B := Nat.lt_succ_iff.mp j.2
    calc (((g j : Polynomial F) + f ^ m * (h j : Polynomial F)) *
          Polynomial.X ^ ((j : ℕ) * q)).natDegree
        ≤ (((g j : Polynomial F) + f ^ m * (h j : Polynomial F)).natDegree) +
            (Polynomial.X ^ ((j : ℕ) * q) : Polynomial F).natDegree :=
          Polynomial.natDegree_mul_le
      _ = ((g j : Polynomial F) + f ^ m * (h j : Polynomial F)).natDegree +
            (j : ℕ) * q := by rw [hX]
      _ ≤ (m * f.natDegree + A) + B * q := by
          have : (j : ℕ) * q ≤ B * q := Nat.mul_le_mul_right q hjB
          omega
      _ = q * B + A + f.natDegree * m := by ring
  exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun j => (((g j : Polynomial F) + f ^ m * (h j : Polynomial F)) *
      Polynomial.X ^ ((j : ℕ) * q))) (fun j _ => hterm j)


/-! ### V7 additions: Stepanov non-vanishing and odd-prime Vélu link -/

private lemma coeff_sum_shifted_block {F : Type*} [Field F] {ι : Type*} {q : ℕ}
    (s : Finset ι) (P : ι → Polynomial F) (e : ι → ℕ)
    (hdeg : ∀ i ∈ s, (P i).natDegree < q)
    (t r : ℕ) (hr : r < q) :
    (∑ i ∈ s, P i * Polynomial.X ^ (e i * q)).coeff (t * q + r) =
      ∑ i ∈ s, if e i = t then (P i).coeff r else 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Polynomial.coeff_mul_X_pow']
  by_cases heq : e i = t
  · rw [ite_eq_left heq, ite_eq_left]
    · have hsub : t * q + r - e i * q = r := by rw [heq]; omega
      rw [hsub]
    · rw [heq]; exact Nat.le_add_right _ _
  · rw [ite_eq_right heq]
    by_cases hle : e i * q ≤ t * q + r
    · rw [ite_eq_left hle]
      have hlt : e i < t := by
        by_contra hge
        have hgt : t < e i := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm heq)
        have h1 : (t + 1) * q ≤ e i * q := Nat.mul_le_mul_right q hgt
        rw [Nat.succ_mul] at h1
        omega
      have h3 : (e i + 1) * q ≤ t * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
      have h4 : (e i + 1) * q = e i * q + q := by ring
      have hdiff : q ≤ t * q + r - e i * q := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hdeg i hi) hdiff)
    · rw [ite_eq_right hle]

private lemma expand_eq_sum_fin {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) :
    Polynomial.expand F (Fintype.card F) f =
      ∑ i : Fin (f.natDegree + 1),
        Polynomial.C (f.coeff i) * Polynomial.X ^ ((i : ℕ) * Fintype.card F) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
  rw [map_sum]
  have hsum : (∑ i ∈ Finset.range (f.natDegree + 1),
      Polynomial.expand F (Fintype.card F) (Polynomial.C (f.coeff i) * Polynomial.X ^ i)) =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (f.coeff i) * Polynomial.X ^ (i * Fintype.card F) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    conv_lhs => rw [map_mul, map_pow, Polynomial.expand_C, Polynomial.expand_X]
    congr 1
    conv_lhs => rw [← pow_mul]
    rw [mul_comm]
  rw [hsum]
  exact (Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (f.coeff i) *
    Polynomial.X ^ (i * Fintype.card F)) (f.natDegree + 1)).symm

private lemma sum_shifted_sq_eq {F : Type*} [CommSemiring F] {q n : ℕ}
    (P : Fin n → Polynomial F) :
    (∑ j : Fin n, P j * Polynomial.X ^ ((j : ℕ) * q)) ^ 2 =
      ∑ p : Fin n × Fin n,
        (P p.1 * P p.2) * Polynomial.X ^ (((p.1 : ℕ) + (p.2 : ℕ)) * q) := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [show (∑ j : Fin n, ∑ k : Fin n,
      (P j * Polynomial.X ^ ((j : ℕ) * q)) *
        (P k * Polynomial.X ^ ((k : ℕ) * q))) =
    ∑ p : Fin n × Fin n,
      (P p.1 * Polynomial.X ^ ((p.1 : ℕ) * q)) *
        (P p.2 * Polynomial.X ^ ((p.2 : ℕ) * q)) from
    (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
      (P p.1 * Polynomial.X ^ ((p.1 : ℕ) * q)) *
        (P p.2 * Polynomial.X ^ ((p.2 : ℕ) * q)))).symm]
  refine Finset.sum_congr rfl ?_
  intro p hp
  ring

private lemma expand_mul_sum_shifted_sq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : Polynomial F) (P : Fin n → Polynomial F) :
    Polynomial.expand F (Fintype.card F) f *
      (∑ j : Fin n, P j * Polynomial.X ^ ((j : ℕ) * Fintype.card F)) ^ 2 =
      ∑ p : Fin (f.natDegree + 1) × (Fin n × Fin n),
        (Polynomial.C (f.coeff p.1) * (P p.2.1 * P p.2.2)) *
          Polynomial.X ^ (((p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ))) * Fintype.card F) := by
  rw [sum_shifted_sq_eq]
  rw [expand_eq_sum_fin]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [show (∑ i : Fin (f.natDegree + 1), ∑ p : Fin n × Fin n,
      (Polynomial.C (f.coeff i) * Polynomial.X ^ ((i : ℕ) * Fintype.card F)) *
        ((P p.1 * P p.2) * Polynomial.X ^ (((p.1 : ℕ) + (p.2 : ℕ)) * Fintype.card F))) =
    ∑ q3 : Fin (f.natDegree + 1) × (Fin n × Fin n),
      (Polynomial.C (f.coeff q3.1) * Polynomial.X ^ ((q3.1 : ℕ) * Fintype.card F)) *
        ((P q3.2.1 * P q3.2.2) *
          Polynomial.X ^ (((q3.2.1 : ℕ) + (q3.2.2 : ℕ)) * Fintype.card F)) from
    (Fintype.sum_prod_type (fun q3 : Fin (f.natDegree + 1) × (Fin n × Fin n) =>
      (Polynomial.C (f.coeff q3.1) * Polynomial.X ^ ((q3.1 : ℕ) * Fintype.card F)) *
        ((P q3.2.1 * P q3.2.2) *
          Polynomial.X ^ (((q3.2.1 : ℕ) + (q3.2.2 : ℕ)) * Fintype.card F)))).symm]
  refine Finset.sum_congr rfl ?_
  intro p hp
  ring

theorem twistedStepanovPoly_eq_zero_imp {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (hf : Squarefree f) (hd : 0 < f.natDegree)
    (hodd : Odd (Fintype.card F))
    (A B : ℕ) (hdegq : 2 * A + f.natDegree < Fintype.card F)
    (g h : Fin (B + 1) → Polynomial.degreeLT F (A + 1))
    (hzero : twistedStepanovPoly f A B g h = 0) :
    ∀ j, g j = 0 ∧ h j = 0 := by
  classical
  let q : ℕ := Fintype.card F
  let m : ℕ := (q - 1) / 2
  have hqpos : 0 < q := by dsimp only [q]; exact Fintype.card_pos
  have hqodd : Odd q := by dsimp only [q]; exact hodd
  have hm2 : 2 * m = q - 1 := by
    dsimp only [m]
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hAmain : 2 * A + f.natDegree < q := by dsimp only [q]; exact hdegq
  have hAle : A < q := by omega
  have hgdeg : ∀ j, (g j : Polynomial F).natDegree ≤ A := fun j => degreeLT_natDegree_le (A := A) (g j)
  have hhdeg : ∀ j, (h j : Polynomial F).natDegree ≤ A := fun j => degreeLT_natDegree_le (A := A) (h j)
  let G : Polynomial F := ∑ j : Fin (B + 1), (g j : Polynomial F) * Polynomial.X ^ ((j : ℕ) * q)
  let H : Polynomial F := ∑ j : Fin (B + 1), (h j : Polynomial F) * Polynomial.X ^ ((j : ℕ) * q)
  have hGH : G + f ^ m * H = 0 := by
    rw [← hzero]
    unfold twistedStepanovPoly
    dsimp only [G, H, q, m]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hG_eq : G = -(f ^ m * H) := eq_neg_of_add_eq_zero_left hGH
  have hGsq : G ^ 2 = f ^ (q - 1) * H ^ 2 := by
    calc G ^ 2 = (-(f ^ m * H)) ^ 2 := by rw [hG_eq]
      _ = (f ^ m) ^ 2 * H ^ 2 := by ring
      _ = f ^ (m * 2) * H ^ 2 := by rw [← pow_mul]
      _ = f ^ (q - 1) * H ^ 2 := by rw [mul_comm m 2, hm2]
  have hmul : f * G ^ 2 = Polynomial.expand F q f * H ^ 2 := by
    have hfpow : f * f ^ (q - 1) = f ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hexp : Polynomial.expand F q f = f ^ q := by
      dsimp only [q]; exact expand_card_eq_pow f
    rw [hGsq, hexp, ← hfpow, ← mul_assoc]
  have hGsq_expand : G ^ 2 =
      ∑ p : Fin (B + 1) × Fin (B + 1),
        ((g p.1 : Polynomial F) * (g p.2 : Polynomial F)) *
          Polynomial.X ^ (((p.1 : ℕ) + (p.2 : ℕ)) * q) := by
    dsimp only [G, q]
    exact sum_shifted_sq_eq (fun j : Fin (B + 1) => (g j : Polynomial F))
  have hHsq_expand : H ^ 2 =
      ∑ p : Fin (B + 1) × Fin (B + 1),
        ((h p.1 : Polynomial F) * (h p.2 : Polynomial F)) *
          Polynomial.X ^ (((p.1 : ℕ) + (p.2 : ℕ)) * q) := by
    dsimp only [H, q]
    exact sum_shifted_sq_eq (fun j : Fin (B + 1) => (h j : Polynomial F))
  have hLformula : f * G ^ 2 =
      ∑ p : Fin (B + 1) × Fin (B + 1),
        f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F)) *
          Polynomial.X ^ (((p.1 : ℕ) + (p.2 : ℕ)) * q) := by
    rw [hGsq_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    ring
  have hRHSformula : Polynomial.expand F q f * H ^ 2 =
      ∑ p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)),
        Polynomial.C (f.coeff p.1) *
            ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F)) *
          Polynomial.X ^ (((p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ))) * q) := by
    dsimp only [H, q]
    exact expand_mul_sum_shifted_sq f (fun j : Fin (B + 1) => (h j : Polynomial F))
  have hLdeg : ∀ p : Fin (B + 1) × Fin (B + 1),
      (f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F))).natDegree < q := by
    intro p
    have hm1 : (f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F))).natDegree ≤
        f.natDegree + ((g p.1 : Polynomial F) * (g p.2 : Polynomial F)).natDegree :=
      Polynomial.natDegree_mul_le
    have hm2 : ((g p.1 : Polynomial F) * (g p.2 : Polynomial F)).natDegree ≤
        (g p.1 : Polynomial F).natDegree + (g p.2 : Polynomial F).natDegree :=
      Polynomial.natDegree_mul_le
    have h2 := hgdeg p.1
    have h3 := hgdeg p.2
    omega
  have hRdeg : ∀ p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)),
      (Polynomial.C (f.coeff p.1) *
        ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F))).natDegree < q := by
    intro p
    have hm1 : (Polynomial.C (f.coeff p.1) *
        ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F))).natDegree ≤
        ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F)).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    have hm2 : ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F)).natDegree ≤
        (h p.2.1 : Polynomial F).natDegree + (h p.2.2 : Polynomial F).natDegree :=
      Polynomial.natDegree_mul_le
    have h3 := hhdeg p.2.1
    have h4 := hhdeg p.2.2
    omega
  have hLcoeff : ∀ (t n : ℕ), n < q →
      (f * G ^ 2).coeff (t * q + n) =
        ∑ p : Fin (B + 1) × Fin (B + 1),
          if (p.1 : ℕ) + (p.2 : ℕ) = t then
            (f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F))).coeff n
          else 0 := by
    intro t n hn
    rw [hLformula]
    exact coeff_sum_shifted_block Finset.univ
      (fun p : Fin (B + 1) × Fin (B + 1) =>
        f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F)))
      (fun p => (p.1 : ℕ) + (p.2 : ℕ)) (fun p _ => hLdeg p) t n hn
  have hRcoeff : ∀ (t n : ℕ), n < q →
      (Polynomial.expand F q f * H ^ 2).coeff (t * q + n) =
        ∑ p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)),
          if (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ)) = t then
            (Polynomial.C (f.coeff p.1) *
              ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F))).coeff n
          else 0 := by
    intro t n hn
    rw [hRHSformula]
    exact coeff_sum_shifted_block Finset.univ
      (fun p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)) =>
        Polynomial.C (f.coeff p.1) *
          ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F)))
      (fun p => (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ))) (fun p _ => hRdeg p) t n hn
  by_contra hnotall
  have hex : ∃ j : Fin (B + 1), g j ≠ 0 ∨ h j ≠ 0 := by
    by_contra hnone
    apply hnotall
    intro j
    have h1 : ¬ (g j ≠ 0) ∧ ¬ (h j ≠ 0) := by
      constructor
      · intro hg; exact hnone ⟨j, Or.inl hg⟩
      · intro hh; exact hnone ⟨j, Or.inr hh⟩
    exact ⟨not_not.mp h1.1, not_not.mp h1.2⟩
  obtain ⟨j_bad, hbad⟩ := hex
  have hbad' : (g j_bad : Polynomial F) ≠ 0 ∨ (h j_bad : Polynomial F) ≠ 0 := by
    rcases hbad with hg | hh
    · left; intro h0; exact hg (Subtype.ext h0)
    · right; intro h0; exact hh (Subtype.ext h0)
  let S : Finset (Fin (B + 1)) :=
    Finset.univ.filter (fun j : Fin (B + 1) =>
      (g j : Polynomial F) ≠ 0 ∨ (h j : Polynomial F) ≠ 0)
  have hSne : S.Nonempty := by
    refine ⟨j_bad, ?_⟩
    dsimp only [S]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hbad'⟩
  let j0 : Fin (B + 1) := S.min' hSne
  have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
  have hj0_ne : (g j0 : Polynomial F) ≠ 0 ∨ (h j0 : Polynomial F) ≠ 0 :=
    (Finset.mem_filter.mp hj0_mem).2
  have hbefore : ∀ j : Fin (B + 1), j < j0 →
      (g j : Polynomial F) = 0 ∧ (h j : Polynomial F) = 0 := by
    intro j hjlt
    have hnot : j ∉ S := fun hmem => not_lt_of_ge (Finset.min'_le S j hmem) hjlt
    have hnotcond : ¬ ((g j : Polynomial F) ≠ 0 ∨ (h j : Polynomial F) ≠ 0) := by
      intro hcond
      apply hnot
      dsimp only [S]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcond⟩
    have h1 : ¬ ((g j : Polynomial F) ≠ 0) ∧ ¬ ((h j : Polynomial F) ≠ 0) :=
      not_or.mp hnotcond
    exact ⟨not_not.mp h1.1, not_not.mp h1.2⟩
  have hblock0 : f * (g j0 : Polynomial F) ^ 2 =
      Polynomial.C (f.coeff 0) * (h j0 : Polynomial F) ^ 2 := by
    ext n
    by_cases hn : n < q
    · have hEq : (f * G ^ 2).coeff ((2 * (j0 : ℕ)) * q + n) =
          (Polynomial.expand F q f * H ^ 2).coeff ((2 * (j0 : ℕ)) * q + n) := by
        rw [hmul]
      rw [hLcoeff (2 * (j0 : ℕ)) n hn, hRcoeff (2 * (j0 : ℕ)) n hn] at hEq
      have hLsum : (∑ p : Fin (B + 1) × Fin (B + 1),
          if (p.1 : ℕ) + (p.2 : ℕ) = 2 * (j0 : ℕ) then
            (f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F))).coeff n
          else 0) =
          (f * (g j0 : Polynomial F) ^ 2).coeff n := by
        rw [Finset.sum_eq_single (j0, j0)]
        · rw [ite_eq_left]
          · rw [sq]
          · dsimp
            ring
        · intro p hp hne
          by_cases heq : (p.1 : ℕ) + (p.2 : ℕ) = 2 * (j0 : ℕ)
          · rw [ite_eq_left heq]
            have hlt : p.1 < j0 ∨ p.2 < j0 := by
              by_contra h
              have hnot := not_or.mp h
              have h1 : (j0 : ℕ) ≤ (p.1 : ℕ) := not_lt.mp hnot.1
              have h2 : (j0 : ℕ) ≤ (p.2 : ℕ) := not_lt.mp hnot.2
              have h1' : (p.1 : ℕ) = (j0 : ℕ) := by omega
              have h2' : (p.2 : ℕ) = (j0 : ℕ) := by omega
              exact hne (Prod.ext (Fin.ext h1') (Fin.ext h2'))
            rcases hlt with hlt | hlt
            · have hz := (hbefore p.1 hlt).1
              simp [hz]
            · have hz := (hbefore p.2 hlt).1
              simp [hz]
          · rw [ite_eq_right heq]
        · intro hnotmem
          exact absurd (Finset.mem_univ _) hnotmem
      have hRsum : (∑ p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)),
          if (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ)) = 2 * (j0 : ℕ) then
            (Polynomial.C (f.coeff p.1) *
              ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F))).coeff n
          else 0) =
          (Polynomial.C (f.coeff 0) * (h j0 : Polynomial F) ^ 2).coeff n := by
        let i0 : Fin (f.natDegree + 1) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single (i0, (j0, j0))]
        · rw [ite_eq_left]
          · simp only [i0]
            rw [sq]
          · show (i0 : ℕ) + ((j0 : ℕ) + (j0 : ℕ)) = 2 * (j0 : ℕ)
            simp only [i0]
            omega
        · intro p hp hne
          by_cases heq : (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ)) = 2 * (j0 : ℕ)
          · rw [ite_eq_left heq]
            by_cases hjl : (p.2.1 : ℕ) < (j0 : ℕ)
            · have hz := (hbefore p.2.1 (Fin.lt_def.mpr hjl)).2
              simp [hz]
            · by_cases hkl : (p.2.2 : ℕ) < (j0 : ℕ)
              · have hz := (hbefore p.2.2 (Fin.lt_def.mpr hkl)).2
                simp [hz]
              · have hc0 : (p.1 : ℕ) = 0 := by omega
                have hcj : (p.2.1 : ℕ) = (j0 : ℕ) := by omega
                have hck : (p.2.2 : ℕ) = (j0 : ℕ) := by omega
                have hp1 : p.1 = i0 := Fin.ext hc0
                have hp2 : p.2 = (j0, j0) := Prod.ext (Fin.ext hcj) (Fin.ext hck)
                exact absurd (Prod.ext hp1 hp2) hne
          · rw [ite_eq_right heq]
        · intro hnotmem
          exact absurd (Finset.mem_univ _) hnotmem
      rw [hLsum, hRsum] at hEq
      exact hEq
    · have hL0 : (f * (g j0 : Polynomial F) ^ 2).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hm1 : (f * (g j0 : Polynomial F) ^ 2).natDegree ≤
            f.natDegree + ((g j0 : Polynomial F) ^ 2).natDegree := Polynomial.natDegree_mul_le
        have hm2 : ((g j0 : Polynomial F) ^ 2).natDegree = 2 * (g j0 : Polynomial F).natDegree :=
          Polynomial.natDegree_pow _ 2
        have h2 := hgdeg j0
        omega
      have hR0 : (Polynomial.C (f.coeff 0) * (h j0 : Polynomial F) ^ 2).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hm1 : (Polynomial.C (f.coeff 0) * (h j0 : Polynomial F) ^ 2).natDegree ≤
            ((h j0 : Polynomial F) ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
        have hm2 : ((h j0 : Polynomial F) ^ 2).natDegree = 2 * (h j0 : Polynomial F).natDegree :=
          Polynomial.natDegree_pow _ 2
        have h2 := hhdeg j0
        omega
      rw [hL0, hR0]
  have hf0_eq : f.coeff 0 = f.eval 0 := Polynomial.coeff_zero_eq_eval_zero f
  by_cases hf0 : f.eval 0 = 0
  · have hf0_coeff : f.coeff 0 = 0 := by rw [hf0_eq, hf0]
    have hg0 : (g j0 : Polynomial F) = 0 := by
      have h1 : f * (g j0 : Polynomial F) ^ 2 = 0 := by
        rw [hblock0, hf0_coeff, map_zero, zero_mul]
      have h2 : (g j0 : Polynomial F) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hf.ne_zero
      exact sq_eq_zero_iff.mp h2
    have hgle : ∀ j : Fin (B + 1), (j : ℕ) ≤ (j0 : ℕ) → (g j : Polynomial F) = 0 := by
      intro j hjle
      rcases lt_or_eq_of_le hjle with hlt | heq
      · exact (hbefore j (Fin.lt_def.mpr hlt)).1
      · have hjeq : j = j0 := Fin.ext heq
        rw [hjeq, hg0]
    have hblock1 : Polynomial.C (f.coeff 1) * (h j0 : Polynomial F) ^ 2 = 0 := by
      ext n
      rw [Polynomial.coeff_zero]
      by_cases hn : n < q
      · have hEq : (f * G ^ 2).coeff ((2 * (j0 : ℕ) + 1) * q + n) =
            (Polynomial.expand F q f * H ^ 2).coeff ((2 * (j0 : ℕ) + 1) * q + n) := by
          rw [hmul]
        rw [hLcoeff (2 * (j0 : ℕ) + 1) n hn, hRcoeff (2 * (j0 : ℕ) + 1) n hn] at hEq
        have hLsum0 : (∑ p : Fin (B + 1) × Fin (B + 1),
            if (p.1 : ℕ) + (p.2 : ℕ) = 2 * (j0 : ℕ) + 1 then
              (f * ((g p.1 : Polynomial F) * (g p.2 : Polynomial F))).coeff n
            else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hp
          by_cases heq : (p.1 : ℕ) + (p.2 : ℕ) = 2 * (j0 : ℕ) + 1
          · rw [ite_eq_left heq]
            have hle : (p.1 : ℕ) ≤ (j0 : ℕ) ∨ (p.2 : ℕ) ≤ (j0 : ℕ) := by omega
            rcases hle with h1 | h2
            · have hz := hgle p.1 h1
              simp [hz]
            · have hz := hgle p.2 h2
              simp [hz]
          · rw [ite_eq_right heq]
        have hRsum1 : (∑ p : Fin (f.natDegree + 1) × (Fin (B + 1) × Fin (B + 1)),
            if (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ)) = 2 * (j0 : ℕ) + 1 then
              (Polynomial.C (f.coeff p.1) *
                ((h p.2.1 : Polynomial F) * (h p.2.2 : Polynomial F))).coeff n
            else 0) =
            (Polynomial.C (f.coeff 1) * (h j0 : Polynomial F) ^ 2).coeff n := by
          let i1 : Fin (f.natDegree + 1) := ⟨1, by omega⟩
          rw [Finset.sum_eq_single (i1, (j0, j0))]
          · rw [ite_eq_left]
            · simp only [i1]
              rw [sq]
            · show (i1 : ℕ) + ((j0 : ℕ) + (j0 : ℕ)) = 2 * (j0 : ℕ) + 1
              simp only [i1]
              omega
          · intro p hp hne
            by_cases heq : (p.1 : ℕ) + ((p.2.1 : ℕ) + (p.2.2 : ℕ)) = 2 * (j0 : ℕ) + 1
            · rw [ite_eq_left heq]
              by_cases hi0 : (p.1 : ℕ) = 0
              · have hc : f.coeff (p.1 : ℕ) = 0 := by
                  rw [hi0]; exact hf0_coeff
                rw [hc]
                simp
              · by_cases hjl : (p.2.1 : ℕ) < (j0 : ℕ)
                · have hz := (hbefore p.2.1 (Fin.lt_def.mpr hjl)).2
                  simp [hz]
                · by_cases hkl : (p.2.2 : ℕ) < (j0 : ℕ)
                  · have hz := (hbefore p.2.2 (Fin.lt_def.mpr hkl)).2
                    simp [hz]
                  · have hi1 : (p.1 : ℕ) = 1 := by omega
                    have hcj : (p.2.1 : ℕ) = (j0 : ℕ) := by omega
                    have hck : (p.2.2 : ℕ) = (j0 : ℕ) := by omega
                    have hp1 : p.1 = i1 := Fin.ext hi1
                    have hp2 : p.2 = (j0, j0) := Prod.ext (Fin.ext hcj) (Fin.ext hck)
                    exact absurd (Prod.ext hp1 hp2) hne
            · rw [ite_eq_right heq]
          · intro hnotmem
            exact absurd (Finset.mem_univ _) hnotmem
        rw [hLsum0, hRsum1] at hEq
        exact hEq.symm
      · have hdeg1 : (Polynomial.C (f.coeff 1) * (h j0 : Polynomial F) ^ 2).natDegree < q := by
          have hm1 : (Polynomial.C (f.coeff 1) * (h j0 : Polynomial F) ^ 2).natDegree ≤
              ((h j0 : Polynomial F) ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
          have hm2 : ((h j0 : Polynomial F) ^ 2).natDegree = 2 * (h j0 : Polynomial F).natDegree :=
            Polynomial.natDegree_pow _ 2
          have h2 := hhdeg j0
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg1 (by omega : q ≤ n))
    have hf1_ne : f.coeff 1 ≠ 0 := by
      intro h1
      have hX2 : Polynomial.X ^ 2 ∣ f := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · exact hf0_coeff
        · exact h1
      have hunit : IsUnit (Polynomial.X : Polynomial F) :=
        hf Polynomial.X (by simpa [sq] using hX2)
      exact Polynomial.not_isUnit_X hunit
    have hh0 : (h j0 : Polynomial F) = 0 := by
      have hsq : (h j0 : Polynomial F) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hblock1 with hc | hsq
        · exact absurd (Polynomial.C_eq_zero.mp hc) hf1_ne
        · exact hsq
      exact sq_eq_zero_iff.mp hsq
    rcases hj0_ne with hg | hh
    · exact hg hg0
    · exact hh hh0
  · rw [hf0_eq] at hblock0
    obtain ⟨hg0, hh0⟩ := squarefree_mul_sq_eq_const_sq f (g j0 : Polynomial F)
      (h j0 : Polynomial F) (f.eval 0) hf hd hf0 hblock0
    rcases hj0_ne with hg | hh
    · exact hg hg0
    · exact hh hh0


/-- **One-shot Stepanov parameter feasibility for `d = 3, 4`**:
For odd `q ≥ 101` and `d ∈ {3, 4}`, the explicit parameters
`A = q / 2 - d - 1`, `B = M = Nat.sqrt q` satisfy the constraint-count inequality
`2AB > M(A + B) + d M(M - 1)/2`, `B ≤ q`, and `2A + d < q`.

Honest constant gap: this one-shot Stepanov feasibility only supports the classical
one-shot Stepanov constant `2√(d+1)` (in the `(q + c√q)/2` normalization), whereas the
sharp Bombieri/Weil target used by `StepanovAuxPolyExists` is `c = (d - 1) - d/√q`
(for `d = 3`: `4` vs `2 - 3/√q`; for `d = 4`: `2√5 ≈ 4.472` vs `3 - 4/√q`).
This lemma proves only the arithmetic feasibility of `(A, B, M)`; it does NOT assert
either character-sum bound without a separate analytic proof. -/
theorem stepanov_deg34_param_exists (d : ℕ) (hd : d = 3 ∨ d = 4) (q : ℕ)
    (hq : 101 ≤ q) (hodd : Odd q) :
    ∃ A B M : ℕ,
      2 * A * B > M * (A + B) + d * M * (M - 1) / 2 ∧
      B ≤ q ∧ 2 * A + d < q := by
  refine ⟨q / 2 - d - 1, Nat.sqrt q, Nat.sqrt q, ?_, ?_, ?_⟩
  · let A : ℕ := q / 2 - d - 1
    let r : ℕ := Nat.sqrt q
    change 2 * A * r > r * (A + r) + d * r * (r - 1) / 2
    have hr10 : 10 ≤ r := by
      dsimp only [r]
      rw [Nat.le_sqrt]
      norm_num
      omega
    have hr2 : r * r ≤ q := by
      have h : r ^ 2 ≤ q := by dsimp only [r]; exact Nat.sqrt_le' q
      simpa [pow_two] using h
    have h10rq : 10 * r ≤ q := by
      have h1 : 10 * r ≤ r * r := Nat.mul_le_mul_right r hr10
      omega
    have hdiv2 : 2 * (q / 2) + 1 = q := by
      have h := Nat.div_add_mod q 2
      rw [Nat.odd_iff.mp hodd] at h
      omega
    have hAle : d + 1 ≤ q / 2 := by
      rcases hd with rfl | rfl <;> omega
    have h2A : 2 * A = q - (2 * d + 3) := by
      dsimp only [A]
      have hsub : q / 2 - d - 1 = q / 2 - (d + 1) := by omega
      rw [hsub, Nat.mul_sub_left_distrib]
      omega
    have hkey : 2 * A > 2 * r + d * (r - 1) := by
      rcases hd with rfl | rfl <;> omega
    have hrpos : 0 < r := by omega
    have hEven : Even (d * r * (r - 1)) := by
      have h0 : Even (r * (r - 1)) := Nat.even_mul_pred_self r
      have h1 : Even (d * (r * (r - 1))) := Even.mul_left h0 d
      simpa [mul_assoc] using h1
    obtain ⟨t, ht⟩ := hEven
    have ht2 : d * r * (r - 1) = 2 * t := by omega
    have hdivt : d * r * (r - 1) / 2 = t := by
      rw [ht2, Nat.mul_div_right t (by norm_num)]
    rw [hdivt]
    have hmul := Nat.mul_lt_mul_of_pos_right hkey hrpos
    nlinarith [hmul, ht2]
  · dsimp only [Nat.sqrt]
    exact Nat.sqrt_le_self q
  · have hdiv2 : 2 * (q / 2) + 1 = q := by
      have h := Nat.div_add_mod q 2
      rw [Nat.odd_iff.mp hodd] at h
      omega
    have hAle : d + 1 ≤ q / 2 := by
      rcases hd with rfl | rfl <;> omega
    have hsub : q / 2 - d - 1 = q / 2 - (d + 1) := by omega
    rw [hsub]
    have := Nat.mul_sub_left_distrib 2 (q / 2) (d + 1)
    omega

/-! ## Part 2A: Rank-3 Stange nets, parity sign, and nodal Tate identification -/

/-- Rank-3 additive elliptic net: `W(v) = v 0 + v 1 + v 2` over `Fin 3 → ℤ`. -/
def sum3 : (Fin 3 → ℤ) →+ ℤ where
  toFun v := v 0 + v 1 + v 2
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

/-- Unconditional rank-3 additive elliptic net. -/
theorem isEllipticNet_rank3_additive {R : Type*} [CommRing R] :
    IsEllipticNet (fun v : Fin 3 → ℤ => (sum3 v : R)) := by
  let L : (Fin 3 → ℤ) →+ R :=
    { toFun := fun v => (sum3 v : R)
      map_zero' := by simp [sum3]
      map_add' x y := by simp [sum3]; ring }
  exact isEllipticNet_of_addMonoidHom L

/-- Unconditional rank-3 nodal elliptic net over any commutative ring `R`, from any
multiplicative character `u : (Fin 3 → ℤ) → Rˣ`. -/
theorem isEllipticNet_rank3_nodal {R : Type*} [CommRing R]
    (u : (Fin 3 → ℤ) → Rˣ) (hadd : ∀ x y, u (x + y) = u x * u y) :
    IsEllipticNet (fun v : Fin 3 → ℤ => (u v : R) - ((u v)⁻¹ : Rˣ)) :=
  isEllipticNet_nodal u hadd

/-- Explicit rank-3 Stange recurrence instance (the defining 4-term Ward identity). -/
theorem stangeExpr_rank3_eq_zero {R : Type*} [CommRing R]
    (W : (Fin 3 → ℤ) → R) (hW : IsEllipticNet W) (p q r s : Fin 3 → ℤ) :
    W (p + q + s) * W (p - q) * W (r + s) * W r +
    W (q + r + s) * W (q - r) * W (p + s) * W p +
    W (r + p + s) * W (r - p) * W (q + s) * W q = 0 := by
  simpa [stangeExpr] using hW.recurrence p q r s

/-- Signed permutation parity sign `ε(π) = sign π ∈ {1, -1}` on `Fin 3`. -/
def epsilonPerm3 (π : Equiv.Perm (Fin 3)) : ℤ := (Equiv.Perm.sign π : ℤ)

theorem epsilonPerm3_mem_pm_one (π : Equiv.Perm (Fin 3)) :
    epsilonPerm3 π = 1 ∨ epsilonPerm3 π = -1 := by
  unfold epsilonPerm3
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

theorem epsilonPerm3_mul (π σ : Equiv.Perm (Fin 3)) :
    epsilonPerm3 (π * σ) = epsilonPerm3 π * epsilonPerm3 σ := by
  unfold epsilonPerm3
  simp only [map_mul, Units.val_mul]

theorem epsilonPerm3_one : epsilonPerm3 1 = 1 := by
  simp [epsilonPerm3]

/-- Signed-permutation parity on `Fin 3` with coordinate signs `s i ∈ {±1}`:
`ε(π, s) = sign(π) · ∏ s_i ∈ {1, -1}` (the parity sign of the signed permutation
matrix in `GL_3(ℤ)`). -/
def epsilonSigned3 (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) : ℤ :=
  epsilonPerm3 π * ∏ i, s i

theorem epsilonSigned3_mul (π σ : Equiv.Perm (Fin 3)) (s t : Fin 3 → ℤ) :
    epsilonSigned3 (π * σ) (fun i => s i * t i) =
      epsilonSigned3 π s * epsilonSigned3 σ t := by
  unfold epsilonSigned3
  rw [epsilonPerm3_mul, Finset.prod_mul_distrib]
  ring

theorem epsilonSigned3_one (s : Fin 3 → ℤ) :
    epsilonSigned3 1 (fun i => s i * 1) = epsilonSigned3 1 s := by
  simp

/-- The parity sign of the 3-point Vandermonde/determinant under a permutation:
`δ(r ∘ π) = ε(π) · δ(r)` (exact permutation parity sign over any commutative ring). -/
theorem vandermonde_parity_sign3 {R : Type*} [CommRing R]
    (r : Fin 3 → R) (π : Equiv.Perm (Fin 3)) :
    cubicVand (r ∘ π) = (epsilonPerm3 π : R) * cubicVand r := by
  simpa [epsilonPerm3] using cubicVand_comp_perm r π

/-- Global sign change of a net is invisible to the Stange Tate ratio (the parity sign
cancels between numerator and denominator). -/
theorem stangeTateRatio_neg_sign {K : Type*} [Field K]
    (W : ℤ × ℤ → K) (m : ℤ) :
    stangeTateRatio (fun v => -W v) m = stangeTateRatio W m := by
  unfold stangeTateRatio
  simp only [neg_mul_neg]

/-- Every `StangeTateIdentification` can be built from a net with order vanishing by
taking the Tate ratio itself as the pairing value (constructive narrowing). -/
theorem stangeTateIdentification_of_order_vanish {K : Type*} [Field K] {m : ℕ}
    (W : ℤ × ℤ → K) (hnet : IsEllipticNet W) (hvanish : W (m, 0) = 0) :
    ∃ h : StangeTateIdentification K m,
      h.W = W ∧ h.tatePairingVal = stangeTateRatio W m := by
  exact ⟨⟨W, hnet, hvanish, stangeTateRatio W m, rfl⟩, rfl, rfl⟩

/-- **Concrete nodal Tate identification with parity sign `-1`**:
Let `x, y : K` be nonzero with `x ^ m = -1` and `W(1,0) ≠ 0`, `W(1,1) ≠ 0`. Then the
nodal elliptic net `W(a,b) = x^a y^b - (x^a y^b)⁻¹` has `W(m,0) = 0` (because the
character takes the parity value `-1`), and its Tate ratio is exactly `1`. This gives a
literal `StangeTateIdentification K m` with `tatePairingVal = 1`. -/
theorem nodalTateIdentification_exists {K : Type*} [Field K] (m : ℕ)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hxm : x ^ m = -1)
    (h10 : x - x⁻¹ ≠ 0) (h11 : x * y - (x * y)⁻¹ ≠ 0) :
    ∃ h : StangeTateIdentification K m,
      h.tatePairingVal = 1 := by
  classical
  let u : ℤ × ℤ → Kˣ := fun v =>
    Units.mk0 (x ^ v.1 * y ^ v.2)
      (mul_ne_zero (zpow_ne_zero v.1 hx) (zpow_ne_zero v.2 hy))
  have hu_val : ∀ v : ℤ × ℤ, (u v : K) = x ^ v.1 * y ^ v.2 := fun v => rfl
  have hadd : ∀ v w : ℤ × ℤ, u (v + w) = u v * u w := by
    intro v w
    apply Units.ext
    simp only [u, Units.val_mul, Units.val_mk0, Prod.fst_add, Prod.snd_add]
    rw [zpow_add₀ hx, zpow_add₀ hy]
    ring
  let W : ℤ × ℤ → K := fun v => (u v : K) - ((u v)⁻¹ : K)
  have hnet : IsEllipticNet W := isEllipticNet_nodal u hadd
  have h0 : W (m, 0) = 0 := by
    simp only [W, hu_val, zpow_zero, mul_one]
    rw [zpow_natCast, hxm]
    norm_num
  have hW10 : W (1, 0) = x - x⁻¹ := by
    simp only [W, hu_val, zpow_one, zpow_zero, mul_one]
  have hW11 : W (1, 1) = x * y - (x * y)⁻¹ := by
    simp only [W, hu_val, zpow_one]
  have hxm1 : x ^ ((m : ℤ) + 1) = -x := by
    rw [zpow_add₀ hx, zpow_one, zpow_natCast, hxm]
    ring
  have hWm10 : W ((m : ℤ) + 1, 0) = -W (1, 0) := by
    rw [hW10]
    simp only [W, hu_val, zpow_zero, mul_one]
    rw [hxm1, inv_neg]; ring
  have hWm11 : W ((m : ℤ) + 1, 1) = -W (1, 1) := by
    rw [hW11]
    simp only [W, hu_val, zpow_one]
    rw [hxm1]
    have hnegxy : (-x) * y = -(x * y) := by ring
    rw [hnegxy, inv_neg]; ring
  have hratio : stangeTateRatio W (m : ℤ) = 1 := by
    unfold stangeTateRatio
    rw [hWm10, hWm11, hW10, hW11]
    have hA : (x - x⁻¹) * (x * y - (x * y)⁻¹) ≠ 0 := mul_ne_zero h10 h11
    have hnum : (-(x * y - (x * y)⁻¹)) * (x - x⁻¹) =
        -((x - x⁻¹) * (x * y - (x * y)⁻¹)) := by ring
    have hden : (-(x - x⁻¹)) * (x * y - (x * y)⁻¹) =
        -((x - x⁻¹) * (x * y - (x * y)⁻¹)) := by ring
    rw [hnum, hden]
    exact div_self (neg_ne_zero.mpr hA)
  refine ⟨⟨W, hnet, by simpa using h0, 1, hratio⟩, rfl⟩

/-! ## Part 2B: Vélu four-factor `ℓ⁻⁸` scaling and squareness link -/

/-- The `ℓ⁻⁸` scaling law: replacing `ℓ` by `u ℓ` rescales the four-factor root `c₄` by
`u⁻⁴`. Pure field identity, valid over any field and independent of characteristic. -/
theorem four_factor_scale_law {K : Type*} [Field K]
    (ell c4 u r : K) (hu : u ≠ 0) (h : c4 ^ 2 = ell⁻¹ ^ 8 * r) :
    ((u⁻¹) ^ 4 * c4) ^ 2 = (u * ell)⁻¹ ^ 8 * r := by
  calc ((u⁻¹) ^ 4 * c4) ^ 2 = (u⁻¹) ^ 8 * c4 ^ 2 := by ring
    _ = (u⁻¹) ^ 8 * (ell⁻¹ ^ 8 * r) := by rw [h]
    _ = (u * ell)⁻¹ ^ 8 * r := by field_simp [hu]

/-- **Exact reduction of `FourFactorVeluLink` to squareness**:
Given smooth `E, E'` and `ℓ ≠ 0`, existence of a `c₄` satisfying
`c₄² = ℓ⁻⁸ · Δ(E')/Δ(E)` is equivalent to `Δ(E')/Δ(E)` being a square in `K`.
This isolates the `ℓ⁻⁸` factor as the manifest square `(ℓ⁻⁴)²`. -/
theorem fourFactorVeluLink_c4_iff_isSquare {K : Type*} [Field K]
    (a b a' b' ell : K) (hs : shortDelta a b ≠ 0) (he : ell ≠ 0) :
    (∃ c4 : K, c4 ^ 2 = ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) ↔
      IsSquare (shortDelta a' b' / shortDelta a b) := by
  constructor
  · rintro ⟨c4, hc4⟩
    refine ⟨ell ^ 4 * c4, ?_⟩
    have hinv : ell ^ 8 * ell⁻¹ ^ 8 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ he, one_pow]
    calc shortDelta a' b' / shortDelta a b
        = 1 * (shortDelta a' b' / shortDelta a b) := by ring
      _ = (ell ^ 8 * ell⁻¹ ^ 8) * (shortDelta a' b' / shortDelta a b) := by rw [hinv]
      _ = ell ^ 8 * (ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) := by ring
      _ = ell ^ 8 * c4 ^ 2 := by rw [hc4]
      _ = (ell ^ 4 * c4) * (ell ^ 4 * c4) := by ring
  · rintro ⟨c, hc⟩
    refine ⟨ell⁻¹ ^ 4 * c, ?_⟩
    have hr : shortDelta a' b' / shortDelta a b = c ^ 2 := by
      rw [hc]; field_simp [hs]
    rw [hr]
    ring

/-- Construct a `FourFactorVeluLink` from a square root `c` of the discriminant ratio,
with the forced value `c₄ = ℓ⁻⁴ c`. -/
def fourFactorVeluLinkOfIsSquare {K : Type*} [Field K]
    (a b a' b' ell c : K)
    (hs : shortDelta a b ≠ 0) (hs' : shortDelta a' b' ≠ 0) (he : ell ≠ 0)
    (hc : shortDelta a' b' = c ^ 2 * shortDelta a b) : FourFactorVeluLink K where
  a := a
  b := b
  a' := a'
  b' := b'
  ell := ell
  c4 := ell⁻¹ ^ 4 * c
  smooth_E := hs
  smooth_E' := hs'
  ell_ne_zero := he
  c4_sq_eq := by
    have hr : shortDelta a' b' / shortDelta a b = c ^ 2 := by
      rw [hc]; field_simp [hs]
    rw [hr]
    ring

/-- Any two valid four-factor roots differ by at most the parity sign `±1`. -/
theorem four_factor_c4_eq_or_neg {K : Type*} [Field K]
    (a b a' b' ell c1 c2 : K)
    (h1 : c1 ^ 2 = ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b))
    (h2 : c2 ^ 2 = ell⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b)) :
    c2 = c1 ∨ c2 = -c1 := by
  have hsq : c2 ^ 2 = c1 ^ 2 := by rw [h1, h2]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- **Galois-descent narrowing of `FourFactorVeluLink`**:
Whenever the Vandermonde/Galois descent produces `c : K` with
`Δ(E') = c² Δ(E)` (the output of `odd_velu_disc_ratio_isSquare_galois` and its
Vélu/prime-field corollaries), and `E, E'` are smooth with `ℓ ≠ 0`, a
`FourFactorVeluLink` exists explicitly with `c₄ = ℓ⁻⁴ c`. This removes `c₄_sq_eq`
as an independent geometric hypothesis, leaving only the minimal Galois descent. -/
theorem fourFactorVeluLink_of_descended_square {K : Type*} [Field K]
    (a b a' b' ell c : K)
    (hs : shortDelta a b ≠ 0) (hs' : shortDelta a' b' ≠ 0) (he : ell ≠ 0)
    (hdesc : shortDelta a' b' = c ^ 2 * shortDelta a b) :
    ∃ h : FourFactorVeluLink K,
      h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = ell ∧
      h.c4 = ell⁻¹ ^ 4 * c := by
  refine ⟨fourFactorVeluLinkOfIsSquare a b a' b' ell c hs hs' he hdesc, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit `ℓ = 5` `X₀(5)` instance: the exact polynomial discriminant identity
`5⁻⁸ Δ(E')/Δ(E) = ((4a - 7s² + 40q)² / (625 (s² - 4q)²))²` constructs a literal
`FourFactorVeluLink K` with `ℓ = 5` and the four-factor root `c₄` displayed explicitly. -/
theorem fourFactorVeluLink_ell5 {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (a b s q : K) (hdh : s ^ 2 - 4 * q ≠ 0)
    (heq_b : 2 * a * s + 4 * b + 6 * q * s - s ^ 3 = 0)
    (heq_a : a ^ 2 - 2 * a * q + 2 * a * s ^ 2 + 5 * q ^ 2 + 5 * q * s ^ 2 - s ^ 4 = 0)
    (hsmooth : shortDelta a b ≠ 0) :
    let v5 := 2 * (3 * (s ^ 2 - 2 * q) + 2 * a)
    let w5 := 10 * (s ^ 3 - 3 * s * q) + 6 * a * s + 8 * b
    let a' := a - 5 * v5
    let b' := b - 7 * w5
    let num := 4 * a - 7 * s ^ 2 + 40 * q
    let den := (s ^ 2 - 4 * q) ^ 2
    ∃ h : FourFactorVeluLink K,
      h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = 5 ∧
      h.c4 = num ^ 2 / (625 * den) := by
  intro v5 w5 a' b' num den
  have hres := velu_ell5_kernel_poly_discriminant_ratio h2 a b s q hdh heq_b heq_a hsmooth
  have hscaled := velu_ell5_kernel_poly_scaled_ratio h2 h5 a b s q hdh heq_b heq_a hsmooth
  have hD : shortDelta a b = num * (s ^ 2 - 4 * q) ^ 2 := by
    simpa [v5, w5, a', b', num, den] using hres.1
  have hnum_ne : num ≠ 0 := by
    intro h0
    apply hsmooth
    rw [hD, h0]
    ring
  have hDp : shortDelta a' b' = num ^ 5 / (s ^ 2 - 4 * q) ^ 2 := by
    simpa [v5, w5, a', b', num, den] using hres.2.1
  have hDp_ne : shortDelta a' b' ≠ 0 := by
    rw [hDp]
    exact div_ne_zero (pow_ne_zero 5 hnum_ne) (pow_ne_zero 2 hdh)
  have hsq : (num ^ 2 / (625 * den)) ^ 2 =
      5⁻¹ ^ 8 * (shortDelta a' b' / shortDelta a b) := by
    have hs := hscaled
    simpa [v5, w5, a', b', num, den] using hs.symm
  exact ⟨⟨a, b, a', b', 5, num ^ 2 / (625 * den), hsmooth, hDp_ne, h5, hsq⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- **General odd-prime `ℓ ≥ 5` four-factor Vélu link over `ZMod p`**:
For any prime `p ≥ 5`, any odd prime `ell` with `(ell : ZMod p) ≠ 0`, smooth short
Weierstrass curves `E, E'` over `𝔽_p`, and an `𝔽_p`-rational kernel polynomial `hker`
whose literal Vélu `x`-map transports the three splitting-field `2`-torsion roots of `E`
to those of `E'`, the discriminant ratio `Δ(E') / Δ(E)` is a square in `ZMod p`, and the
explicit `FourFactorVeluLink (ZMod p)` with `h.ell = (ell : ZMod p)` is constructed
unconditionally from `odd_velu_disc_ratio_isSquare_zmod`. -/
theorem fourFactorVeluLink_of_kernel_poly_zmod {p : ℕ} [Fact p.Prime] (_hp5 : 5 ≤ p)
    (ell : ℕ) (_hell : ell.Prime) (_hellodd : ell ≠ 2) (_hellp : ell ≠ p)
    (hell0 : (ell : ZMod p) ≠ 0)
    (a b a' b' : ZMod p) [DecidableEq (cubicPoly a b).SplittingField]
    (hsmooth : shortDelta a b ≠ 0) (hsmooth' : shortDelta a' b' ≠ 0)
    (hker : (ZMod p)[X])
    (S : Finset (cubicPoly a b).SplittingField)
    (hS : ∀ x, x ∈ S ↔
      (hker.map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)).eval x = 0)
    (r : Fin 3 → (cubicPoly a b).SplittingField)
    (hr_fac : (cubicPoly a b).map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)
      = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)))
    (hr'_fac : (cubicPoly a' b').map (algebraMap (ZMod p) (cubicPoly a b).SplittingField)
      = (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 0))) *
        (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 1))) *
        (X - C (veluXMap (algebraMap (ZMod p) _ a) (algebraMap (ZMod p) _ b) S (r 2)))) :
    IsSquare (shortDelta a' b' / shortDelta a b) ∧
    ∃ h : FourFactorVeluLink (ZMod p),
      h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = (ell : ZMod p) := by
  have hres := odd_velu_disc_ratio_isSquare_zmod a b a' b' hsmooth hker S hS r hr_fac hr'_fac
  obtain ⟨c4, hc4⟩ := hres.2 (ell : ZMod p)
  refine ⟨hres.1, ?_⟩
  refine ⟨⟨a, b, a', b', (ell : ZMod p), c4,
      hsmooth, hsmooth', hell0, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  rw [sq]
  exact hc4.symm

/-- **Explicit `ℓ = 3` Vélu four-factor instantiation**:
The exact `ℓ = 3` polynomial discriminant identity
`3⁻⁸ Δ(E')/Δ(E) = ((3a + x₀²) / (9(a + 3x₀²)))²` produces a literal
`FourFactorVeluLink K` with `h.ell = 3` and `c₄ = (3a + x₀²)/(9(a + 3x₀²))`. -/
theorem fourFactorVeluLink_ell3 {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b x₀ y₀ : K) (hx₀ : x₀ ≠ 0)
    (hpsi3 : 3 * x₀ ^ 4 + 6 * a * x₀ ^ 2 + 12 * b * x₀ - a ^ 2 = 0)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b)
    (hsmooth : shortDelta a b ≠ 0) :
    let gx := 3 * x₀ ^ 2 + a
    let a' := a - 5 * (2 * gx)
    let b' := b - 7 * (4 * y₀ ^ 2 + x₀ * (2 * gx))
    ∃ h : FourFactorVeluLink K,
      h.a = a ∧ h.b = b ∧ h.a' = a' ∧ h.b' = b' ∧ h.ell = 3 ∧
      h.c4 = (3 * a + x₀ ^ 2) / (9 * (a + 3 * x₀ ^ 2)) := by
  intro gx a' b'
  have hres := velu_ell3_exact_discriminant_ratio h2 h3 a b x₀ y₀ hx₀ hpsi3 hcurve hsmooth
  dsimp only at hres
  have hD := hres.1
  have hratio := hres.2.2.1
  have hscaled := hres.2.2.2
  have hfac1 : a + 3 * x₀ ^ 2 ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have hfac2 : 3 * a + x₀ ^ 2 ≠ 0 := by
    intro h0; apply hsmooth; rw [hD, h0]; ring
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have hc_ne : 9 * (3 * a + x₀ ^ 2) / (a + 3 * x₀ ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero h9 hfac2) hfac1
  have hratio_ne : shortDelta a' b' / shortDelta a b ≠ 0 := by
    rw [hratio]; exact pow_ne_zero 2 hc_ne
  have hDp_ne : shortDelta a' b' ≠ 0 := by
    intro h0; apply hratio_ne; rw [h0, zero_div]
  refine ⟨⟨a, b, a', b', 3, (3 * a + x₀ ^ 2) / (9 * (a + 3 * x₀ ^ 2)),
      hsmooth, hDp_ne, h3, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hscaled.symm

end DbSp2sClean.CleanAlgebraicNarrowingV6
