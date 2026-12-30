import BklnwAntPrimeBridge

#print axioms BklnwAntPrimeBridge.primeSum_eq_antPrimeWeil
#print axioms BklnwAntPrimeBridge.primeSumUpper_eq_antPrimeWeil
#print axioms BklnwAntPrimeBridge.sumPrimesLe_eq_bklnwPrimeSum
#print axioms BklnwAntPrimeBridge.sumPrimesEnv_eq_bklnwPrimeSumUpper
#print axioms BklnwAntPrimeBridge.primeSumCert2Pow22_proved
#print axioms BklnwAntPrimeBridge.primeSum_le_upper_of_ieantn
#print axioms BklnwAntPrimeBridge.sumPrimesLe_le_sumPrimesEnv_of_ieantn
#print axioms BklnwAntPrimeBridge.sumPrimesLe_nat_le_sumPrimesEnv_of_ieantn
#print axioms BklnwAntPrimeBridge.theta_abs_sub_le_small_of_ieantn
#print axioms BklnwAntPrimeBridge.rosser_schoenfeld_tails_of_ieantn

-- Confirm literal target types with zero Dusart2018Thm42k2 hypothesis:
example
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14)
    {x : ℝ} (hx : (2 : ℝ) ^ 22 ≤ x) :
    DbSp2sClean.ExplicitPNT.sumPrimesLe ⌊x⌋₊ ≤ DbSp2sClean.ExplicitPNT.sumPrimesEnv x :=
  BklnwAntPrimeBridge.sumPrimesLe_le_sumPrimesEnv_of_ieantn hB15 hB17 hT8 hFKS2 hx

example
    (hB15 : BklnwPrimeSum.ButheTheorem2_1_5)
    (hB17 : BklnwPrimeSum.ButheTheorem2_1_7)
    (hT8 : BklnwPrimeSum.BKLNWTable8Row40)
    (hFKS2 : BklnwPrimeSum.FKS2Corollary14) :
    (∀ x : ℝ, 3594641 ≤ x → Chebyshev.theta x < 1.01624 * x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.84 * x < Chebyshev.theta x) ∧
    (∀ x : ℝ, 3594641 ≤ x → 0.93 * x < Chebyshev.theta x) :=
  BklnwAntPrimeBridge.rosser_schoenfeld_tails_of_ieantn hB15 hB17 hT8 hFKS2
