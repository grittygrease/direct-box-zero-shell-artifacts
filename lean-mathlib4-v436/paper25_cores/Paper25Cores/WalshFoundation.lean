import Mathlib

/-!
# Paper 25 Foundation: General-`a` Boolean Walsh–Hadamard Transform

Wrapper-free Mathlib4 formalization of the general-`a` (`a : ℕ`, NOT restricted to `a = 4`!)
Walsh–Hadamard transform over `Fin a → Bool`:
- Sign character `χ(u, x) = ∏_{i : Fin a} (if u i && x i then -1 else 1) ∈ {±1}`
- Exact character multiplicativity: `χ(u, x ⊕ y) = χ(u, x) * χ(u, y)`
- Exact character orthogonality over `𝔽₂^a`: `∑_x χ(u, x) * χ(v, x) = if u = v then 2^a else 0`
- Exact involution: `W(W(f)) = 2^a • f` over ANY `CommRing R`
- Exact Parseval / Plancherel identity: `∑_u W(f)(u) * W(g)(u) = 2^a * ∑_x f(x) * g(x)`
- Exact XOR-convolution diagonalization: `W(f ⋆ g)(u) = W(f)(u) * W(g)(u)`

**Scope / Audit Note:**
This is the general-`a` algebraic core over `Fin a → Bool` (replaces any `a = 4`-only cap).
Once Paper 25's exact `general-a Walsh` theorem statement (e.g., specific Sylvester `H_{2^a}`
or spectral-norm/rank/weight formulation) is pasted, add it directly on top of these theorems.
-/

namespace Paper25Cores.WalshFoundation

/-- Sign character `χ(u, x) = (-1)^{⟨u, x⟩}` on `Fin a → Bool`, valued in any `CommRing R`. -/
def chi {R : Type*} [CommRing R] {a : ℕ} (u x : Fin a → Bool) : R :=
  ∏ i : Fin a, if u i && x i then (-1 : R) else 1

/-- Bitwise XOR on `Fin a → Bool`. -/
def bxor {a : ℕ} (x y : Fin a → Bool) : Fin a → Bool :=
  fun i => Bool.xor (x i) (y i)

/-- Character symmetry: `χ(u, x) = χ(x, u)`. -/
theorem chi_comm {R : Type*} [CommRing R] {a : ℕ} (u x : Fin a → Bool) :
    chi (R := R) u x = chi x u := by
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

/-- Character takes values `±1`, so `χ(u, x)² = 1`. -/
theorem chi_sq {R : Type*} [CommRing R] {a : ℕ} (u x : Fin a → Bool) :
    chi (R := R) u x * chi u x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases u i <;> cases x i <;> simp

/-- Exact character multiplicativity in the first argument: `χ(u ⊕ v, x) = χ(u, x) χ(v, x)`. -/
theorem chi_bxor_left {R : Type*} [CommRing R] {a : ℕ} (u v x : Fin a → Bool) :
    chi (R := R) (bxor u v) x = chi u x * chi v x := by
  unfold chi bxor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases u i <;> cases v i <;> cases x i <;> simp

/-- Exact character multiplicativity in the second argument: `χ(u, x ⊕ y) = χ(u, x) χ(u, y)`. -/
theorem chi_bxor_right {R : Type*} [CommRing R] {a : ℕ} (u x y : Fin a → Bool) :
    chi (R := R) u (bxor x y) = chi u x * chi u y := by
  rw [chi_comm, chi_bxor_left, chi_comm u x, chi_comm u y]

/-- Exact sum of a single character over `Fin a → Bool`: `∑_x χ(u, x) = 2^a` if `u = 0`, else `0`. -/
theorem sum_chi {R : Type*} [CommRing R] {a : ℕ} (u : Fin a → Bool) :
    (∑ x : Fin a → Bool, chi (R := R) u x)
      = if u = fun _ => false then (2 : R) ^ a else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun i b => if u i && b then (-1 : R) else 1)]
  by_cases hu : u = fun _ => false
  · subst hu
    simp
  · simp only [hu, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j, u j ≠ false := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases h : u j
    · exact absurd h hj
    · simp

/-- **Exact character orthogonality over `Fin a → Bool` (for ALL `a : ℕ`!)**:
`∑_x χ(u, x) χ(v, x) = if u = v then 2^a else 0`. -/
theorem chi_orthogonality {R : Type*} [CommRing R] {a : ℕ} (u v : Fin a → Bool) :
    (∑ x : Fin a → Bool, chi (R := R) u x * chi v x)
      = if u = v then (2 : R) ^ a else 0 := by
  have hmul : ∀ x, chi (R := R) u x * chi v x = chi (bxor u v) x :=
    fun x => (chi_bxor_left u v x).symm
  simp_rw [hmul, sum_chi]
  congr 1
  ext
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    dsimp [bxor] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl
    ext i
    simp [bxor]

/-- General-`a` unnormalized Walsh–Hadamard transform over any `CommRing R`. -/
def walsh {R : Type*} [CommRing R] {a : ℕ} (f : (Fin a → Bool) → R) : (Fin a → Bool) → R :=
  fun u => ∑ x : Fin a → Bool, chi u x * f x

/-- **Exact Walsh–Hadamard involution for ALL `a : ℕ` and ANY `CommRing R`:**
`W(W(f))(x) = 2^a · f(x)`. -/
theorem walsh_involutive {R : Type*} [CommRing R] {a : ℕ} (f : (Fin a → Bool) → R)
    (x : Fin a → Bool) :
    walsh (walsh f) x = (2 : R) ^ a * f x := by
  unfold walsh
  calc ∑ u : Fin a → Bool, chi x u * ∑ y : Fin a → Bool, chi u y * f y
      = ∑ u : Fin a → Bool, ∑ y : Fin a → Bool, (chi x u * chi y u) * f y := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [chi_comm u y]; ring
    _ = ∑ y : Fin a → Bool, (∑ u : Fin a → Bool, chi x u * chi y u) * f y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ y : Fin a → Bool, (if x = y then (2 : R) ^ a else 0) * f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [chi_orthogonality]
    _ = (2 : R) ^ a * f x := by simp

/-- **Exact Plancherel / Parseval identity for ALL `a : ℕ` and ANY `CommRing R`:**
`∑_u W(f)(u) · W(g)(u) = 2^a · ∑_x f(x) · g(x)`. -/
theorem walsh_plancherel {R : Type*} [CommRing R] {a : ℕ} (f g : (Fin a → Bool) → R) :
    (∑ u : Fin a → Bool, walsh f u * walsh g u)
      = (2 : R) ^ a * ∑ x : Fin a → Bool, f x * g x := by
  unfold walsh
  calc ∑ u : Fin a → Bool, (∑ x, chi u x * f x) * (∑ y, chi u y * g y)
      = ∑ u, ∑ x, ∑ y, (chi x u * chi y u) * (f x * g y) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [chi_comm u x, chi_comm u y]; ring
    _ = ∑ x, ∑ y, (∑ u, chi x u * chi y u) * (f x * g y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ x, (2 : R) ^ a * (f x * g x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [chi_orthogonality]
          simp
    _ = (2 : R) ^ a * ∑ x, f x * g x := by rw [← Finset.mul_sum]

/-- XOR convolution on `Fin a → Bool`. -/
def xorConv {R : Type*} [CommRing R] {a : ℕ}
    (f g : (Fin a → Bool) → R) : (Fin a → Bool) → R :=
  fun z => ∑ x : Fin a → Bool, f x * g (bxor x z)

/-- **Exact XOR-convolution diagonalization for ALL `a : ℕ` and ANY `CommRing R`:**
`W(f ⋆ g)(u) = W(f)(u) · W(g)(u)`. -/
theorem walsh_xorConv {R : Type*} [CommRing R] {a : ℕ}
    (f g : (Fin a → Bool) → R) (u : Fin a → Bool) :
    walsh (xorConv f g) u = walsh f u * walsh g u := by
  simp only [walsh, xorConv]
  calc ∑ z : Fin a → Bool, chi u z * ∑ x : Fin a → Bool, f x * g (bxor x z)
      = ∑ z : Fin a → Bool, ∑ x : Fin a → Bool, chi u z * (f x * g (bxor x z)) := by
          refine Finset.sum_congr rfl fun z _ => Finset.mul_sum ..
    _ = ∑ x : Fin a → Bool, (chi u x * f x) *
          ∑ z : Fin a → Bool, chi u (bxor x z) * g (bxor x z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [chi_bxor_right]
          calc chi u z * (f x * g (bxor x z))
              = (chi u x * chi u x) * (chi u z * (f x * g (bxor x z))) := by rw [chi_sq, one_mul]
            _ = (chi u x * f x) * (chi u x * chi u z * g (bxor x z)) := by ring
    _ = (∑ x : Fin a → Bool, chi u x * f x) * (∑ y : Fin a → Bool, chi u y * g y) := by
          have hbij : ∀ x : Fin a → Bool,
              ∑ z : Fin a → Bool, chi u (bxor x z) * g (bxor x z)
                = ∑ y : Fin a → Bool, chi u y * g y := by
            intro x
            refine Equiv.sum_comp (Equiv.ofBijective (bxor x) ?_) (fun y => chi u y * g y)
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
            intro z₁ z₂ h
            ext i
            have hi := congr_fun h i
            dsimp [bxor] at hi
            cases hx : x i <;> cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all
          simp_rw [hbij, ← Finset.sum_mul]

/-- Exact Sylvester matrix representation: `H_a(u, x) = χ(u, x)` satisfies `H_a * H_aᵀ = 2^a • I`. -/
theorem hadamard_mul_transpose {R : Type*} [CommRing R] (a : ℕ) :
    let H : Matrix (Fin a → Bool) (Fin a → Bool) R := Matrix.of chi
    H * Matrix.transpose H = (2 : R) ^ a • (1 : Matrix (Fin a → Bool) (Fin a → Bool) R) := by
  intro H
  ext u v
  simp [H, Matrix.mul_apply, Matrix.one_apply, chi_orthogonality]

end Paper25Cores.WalshFoundation
