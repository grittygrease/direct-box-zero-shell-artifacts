import VoronoiHalving6sFullLean4.RationalEpsBitComplexity
import Mathlib.Tactic.GCongr

/-!
# Full concrete bit-complexity model for `Λ / 4Λ` lexicographic halving

This module extends `RationalEpsBitComplexity.lean` from the synthetic
`relaxBitOps` proxy to a concrete transition-model bit-complexity bound
covering all stages of the batched mod-2 / mod-4 algorithm:

* **Step 1** (`step1DijkstraBitOpsModel`): indexed binary heap + direct-indexed
  working table over `V3 s` (`3^s` slots), with executable step-counted
  operations `heapSiftUp`, `heapSiftDown`, `heapExtractMin`,
  `heapDecreaseKey`, `tableLookup`, `relaxTransition`.
* **Micciancio–Voulgaris construction** (`mvTotalBitOpsModel`,
  `MVVoronoiConstruction`): `s` iterative levels over `2^s` coset candidates
  and `4^s` pairwise parity-halving / Gram inner-product evaluations.
* **Step 2** (`step2AnchorBitOpsModel`): anchor coset-minimum pass scanning all
  `3^s` mod-3 table entries.
* **Step 3** (`step3Mod2BitOpsModel`): mod-2 pass over the
  `(6^s + 2^s)/2` `pairLeLex`-pruned pairs.
* **Step 4** (`step4Mod4BitOpsModel`): mod-4 pass populating all `4^s` mod-4
  coset minima over the same `(6^s + 2^s)/2` pruned pairs.
-/

namespace VoronoiHalving6sFullLean4
open scoped BigOperators
open Matrix
open ShiftCVP

noncomputable section

/-! ## Primitive bit-operation accounting and multiplication models -/

/-- Exact primitive bit-operation counter (`Nat`). -/
abbrev BitOpCounter : Type := ℕ

/-- Exact step cost (`Nat`) of a concrete transition. -/
abbrev StepCost : Type := ℕ

/-- Bit cost of adding two `w`-bit integers (ripple-carry). -/
def costAdd (w : ℕ) : ℕ := w + 1

/-- Bit cost of comparing two `w`-bit signed integers. -/
def costCompare (w : ℕ) : ℕ := w

/-- Bit cost of reading or writing one `w`-bit cell. -/
def costCell (w : ℕ) : ℕ := w + 1

/-- Bit cost of swapping two `w`-bit cells through one temporary register. -/
def costSwap (w : ℕ) : ℕ := 3 * (w + 1)

/-- Bit cost of multiplying a `w`-bit integer by a small constant `c` by repeated
addition (`≤ c + 1` additions of `w`-bit words). -/
def costMulConst (w c : ℕ) : ℕ := (c + 1) * (w + 1)

lemma costAdd_mono {a b : ℕ} (h : a ≤ b) : costAdd a ≤ costAdd b := by
  unfold costAdd; omega

lemma costCompare_mono {a b : ℕ} (h : a ≤ b) : costCompare a ≤ costCompare b := h

lemma costCell_mono {a b : ℕ} (h : a ≤ b) : costCell a ≤ costCell b := by
  unfold costCell; omega

lemma costSwap_mono {a b : ℕ} (h : a ≤ b) : costSwap a ≤ costSwap b := by
  unfold costSwap; omega

/-- Abstract multiplication cost model: `M b` is the bit cost of multiplying
two integers of at most `b` bits. -/
structure MulCostModel where
  /-- Multiplication bit-cost function. -/
  M : ℕ → ℕ
  /-- Monotonicity in operand width. -/
  mono : ∀ {a b : ℕ}, a ≤ b → M a ≤ M b
  /-- At least linear in operand width. -/
  ge_self : ∀ b : ℕ, b ≤ M b

/-- Cost of multiplying an `a`-bit integer by a `b`-bit integer in model `MD`
(padding both operands to `a + b + 1` bits). -/
def mulCost (MD : MulCostModel) (a b : ℕ) : ℕ :=
  MD.M (a + b + 1)

lemma mulCost_mono {MD : MulCostModel} {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    mulCost MD a b ≤ mulCost MD a' b' :=
  MD.mono (by omega)

/-- Schoolbook multiplication model: `M(b) = b^2`. -/
def schoolbookMulModel : MulCostModel where
  M b := b ^ 2
  mono := by
    intro a b h
    exact Nat.pow_le_pow_left h 2
  ge_self := by
    intro b
    cases b with
    | zero => simp
    | succ k =>
        have h1 : 1 ≤ k + 1 := by omega
        calc k + 1 = (k + 1) * 1 := (mul_one (k + 1)).symm
          _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) h1
          _ = (k + 1) ^ 2 := (pow_two (k + 1)).symm

/-- Quasi-linear FFT multiplication model: `M(b) = b * (log2 b + 1)^2`. -/
def quasiLinearMulModel : MulCostModel where
  M b := b * (Nat.log2 b + 1) ^ 2
  mono := by
    intro a b h
    have hlog : Nat.log2 a ≤ Nat.log2 b := nat_log2_mono h
    have hsq : (Nat.log2 a + 1) ^ 2 ≤ (Nat.log2 b + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) 2
    exact Nat.mul_le_mul h hsq
  ge_self := by
    intro b
    have h1 : 1 ≤ (Nat.log2 b + 1) ^ 2 := by
      calc 1 = 1 ^ 2 := by norm_num
        _ ≤ (Nat.log2 b + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega : 1 ≤ Nat.log2 b + 1) 2
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * (Nat.log2 b + 1) ^ 2 := Nat.mul_le_mul_left b h1

/-! ## Heap index widths and base-3 address arithmetic -/

/-- Number of bits for a heap/table index in `{0, ..., 3^s - 1}` (`2*s + 1` bits). -/
def heapIndexWidth (s : ℕ) : ℕ := 2 * s + 1

lemma three_pow_lt_two_pow_two_mul {s : ℕ} (hs : 1 ≤ s) :
    3 ^ s < 2 ^ (2 * s) := by
  have hpow : 3 ^ s < 4 ^ s :=
    Nat.pow_lt_pow_left (by norm_num : (3 : ℕ) < 4) (by omega : s ≠ 0)
  have h4 : (4 : ℕ) ^ s = 2 ^ (2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rwa [h4] at hpow

lemma three_pow_lt_two_pow_indexWidth {s : ℕ} (hs : 1 ≤ s) :
    3 ^ s < 2 ^ (heapIndexWidth s) := by
  have h1 := three_pow_lt_two_pow_two_mul hs
  have h2 : 2 ^ (2 * s) < 2 ^ (2 * s + 1) :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 2 * s < 2 * s + 1)
  unfold heapIndexWidth
  exact lt_trans h1 h2

lemma log2_three_pow_add_one_le {s : ℕ} (hs : 1 ≤ s) :
    Nat.log2 (3 ^ s) + 1 ≤ heapIndexWidth s := by
  have hle : 3 ^ s ≤ 2 ^ (2 * s) := le_of_lt (three_pow_lt_two_pow_two_mul hs)
  have hlog : Nat.log2 (3 ^ s) ≤ 2 * s := nat_log2_le_of_le_two_pow hle
  unfold heapIndexWidth
  omega

lemma lt_two_pow_indexWidth {s n : ℕ} (hs : 1 ≤ s) (hn : n < 3 ^ s) :
    n < 2 ^ (heapIndexWidth s) :=
  lt_of_lt_of_le hn (le_of_lt (three_pow_lt_two_pow_indexWidth hs))

/-- Base-3 encoding of `c : V3 s` into `[0, 3^s)`. -/
def encodeV3 : {s : ℕ} → V3 s → ℕ
  | 0, _ => 0
  | s + 1, c => (c 0).val + 3 * encodeV3 (fun i : Fin s => c (Fin.succ i))

lemma encodeV3_lt : ∀ {s : ℕ} (c : V3 s), encodeV3 c < 3 ^ s
  | 0, _ => by simp [encodeV3]
  | s + 1, c => by
      have ih := encodeV3_lt (fun i : Fin s => c (Fin.succ i))
      have h0 : (c 0).val < 3 := ZMod.val_lt (c 0)
      have hpow : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by
        rw [pow_succ']
      simp only [encodeV3]
      omega

lemma encodeV3_injective : ∀ {s : ℕ}, Function.Injective (@encodeV3 s)
  | 0, a, b, _ => by
      funext i
      exact Fin.elim0 i
  | s + 1, a, b, h => by
      have ha0 : (a 0).val < 3 := ZMod.val_lt (a 0)
      have hb0 : (b 0).val < 3 := ZMod.val_lt (b 0)
      simp only [encodeV3] at h
      have htail : encodeV3 (fun i : Fin s => a (Fin.succ i)) =
          encodeV3 (fun i : Fin s => b (Fin.succ i)) := by omega
      have h0 : (a 0).val = (b 0).val := by omega
      have h0eq : a 0 = b 0 := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) h0
        simpa [ZMod.natCast_zmod_val] using hcast
      have hfun : (fun i : Fin s => a (Fin.succ i)) = fun i : Fin s => b (Fin.succ i) :=
        encodeV3_injective htail
      funext j
      refine Fin.cases ?_ ?_ j
      · exact h0eq
      · intro i
        exact congrFun hfun i

lemma encodeV3_lt_two_pow_indexWidth {s : ℕ} (hs : 1 ≤ s) (c : V3 s) :
    encodeV3 c < 2 ^ (heapIndexWidth s) :=
  lt_two_pow_indexWidth hs (encodeV3_lt c)

/-- Bit cost of computing the base-3 address `encodeV3 c`. -/
def encodeV3Cost (s : ℕ) : ℕ :=
  s * (costMulConst (heapIndexWidth s) 3 + costAdd (heapIndexWidth s))

/-- 1-bit settled flag check. -/
def settledCheckCost : ℕ := 1

/-- 1-bit valid/present flag check. -/
def presentCheckCost : ℕ := 1

/-- Bit cost of a direct table lookup: base-3 address arithmetic plus settled and
present flag checks. -/
def tableLookupCost (s : ℕ) : ℕ :=
  encodeV3Cost s + settledCheckCost + presentCheckCost

lemma encodeV3Cost_le (s : ℕ) :
    encodeV3Cost s ≤ 10 * (s + 1) ^ 2 := by
  have hEq : encodeV3Cost s = 10 * s * (s + 1) := by
    unfold encodeV3Cost costMulConst costAdd heapIndexWidth
    ring
  rw [hEq]
  have hle : s * (s + 1) ≤ (s + 1) * (s + 1) :=
    Nat.mul_le_mul_right (s + 1) (Nat.le_succ s)
  calc 10 * s * (s + 1) = 10 * (s * (s + 1)) := by ring
    _ ≤ 10 * ((s + 1) * (s + 1)) := Nat.mul_le_mul_left 10 hle
    _ = 10 * (s + 1) ^ 2 := by ring

lemma tableLookupCost_le (s : ℕ) :
    tableLookupCost s ≤ 12 * (s + 1) ^ 2 := by
  unfold tableLookupCost settledCheckCost presentCheckCost
  have h := encodeV3Cost_le s
  have hpos : 0 < (s + 1) ^ 2 := by positivity
  omega

/-! ## Indexed binary-heap + direct-indexed working-table state -/

/-- Direct-indexed working-table slot for one coset `c : V3 s`. -/
structure HeapSlot (s : ℕ) where
  /-- Coordinate vector (`s` integers of width `wc`). -/
  coord : ZVec s
  /-- Primary integer key (width `wp`). -/
  primKey : ℤ
  /-- Secondary tie-break key (width `ws`). -/
  secKey : ℤ
  /-- 1-bit settled flag. -/
  settled : Bool
  /-- Heap-position index (`heapIndexWidth s = 2*s+1` bits). -/
  heapPos : ℕ
  /-- 1-bit valid/present flag. -/
  present : Bool

/-- Empty working-table slot. -/
def emptyHeapSlot (s : ℕ) : HeapSlot s :=
  { coord := 0, primKey := 0, secKey := 0, settled := false, heapPos := 0, present := false }

/-- Explicit indexed binary heap + direct-indexed working-table machine state. -/
structure IndexedHeapState (s : ℕ) where
  /-- Direct-indexed table over `V3 s` (cardinality `3^s`). -/
  tab : V3 s → HeapSlot s
  /-- Binary min-heap array of cosets (index `0` is the minimum). -/
  heap : List (V3 s)

lemma card_V3_indexedHeapState (s : ℕ) : Fintype.card (V3 s) = 3 ^ s := card_V3 s

/-- Exact per-slot table width: `s` coordinates, primary key, secondary key,
settled bit, present bit, and heap-position index. -/
def slotBits (s wc wp ws : ℕ) : ℕ :=
  s * wc + wp + ws + 1 + 1 + heapIndexWidth s

/-- Full working-memory bit-width: `3^s` table slots plus a heap array of
`3^s` entries (each `2*s+1` bits) plus the heap-size counter. -/
def indexedHeapMemoryBits (s wc wp ws : ℕ) : ℕ :=
  3 ^ s * (slotBits s wc wp ws + heapIndexWidth s) + heapIndexWidth s

lemma indexedHeapMemoryBits_eq (s wc wp ws : ℕ) :
    indexedHeapMemoryBits s wc wp ws =
      3 ^ s * (s * wc + wp + ws + 1 + 1 + 2 * heapIndexWidth s) + heapIndexWidth s := by
  unfold indexedHeapMemoryBits slotBits
  ring

/-- Total working-memory bit-width: the `3^s`-slot indexed-heap Dijkstra table
and heap array, the `4^s`-slot mod-4 output table, and the global `denEps`
scalar register of width `we`. -/
def totalWorkingMemoryBits (s wc wp ws we : ℕ) : ℕ :=
  indexedHeapMemoryBits s wc wp ws + 4 ^ s * slotBits s wc wp ws + we

lemma totalWorkingMemoryBits_mono {s wc wc' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    totalWorkingMemoryBits s wc wp ws we ≤
      totalWorkingMemoryBits s wc' wp' ws' we' := by
  unfold totalWorkingMemoryBits
  have h1 : indexedHeapMemoryBits s wc wp ws ≤ indexedHeapMemoryBits s wc' wp' ws' := by
    unfold indexedHeapMemoryBits
    gcongr
    unfold slotBits
    have hsw : s * wc ≤ s * wc' := Nat.mul_le_mul_left s hc
    omega
  have h2 : slotBits s wc wp ws ≤ slotBits s wc' wp' ws' := by
    unfold slotBits
    have hsw : s * wc ≤ s * wc' := Nat.mul_le_mul_left s hc
    omega
  have h3 : 4 ^ s * slotBits s wc wp ws ≤ 4 ^ s * slotBits s wc' wp' ws' :=
    Nat.mul_le_mul_left _ h2
  omega

lemma totalWorkingMemoryBits_ge_indexedHeap (s wc wp ws we : ℕ) :
    indexedHeapMemoryBits s wc wp ws ≤ totalWorkingMemoryBits s wc wp ws we := by
  unfold totalWorkingMemoryBits
  omega

lemma indexedHeapMemoryBits_ge_prim_early (s wc wp ws : ℕ) :
    3 ^ s * wp ≤ indexedHeapMemoryBits s wc wp ws := by
  have hEq : indexedHeapMemoryBits s wc wp ws =
      3 ^ s * (s * wc + wp + ws + 1 + 1 + 2 * heapIndexWidth s) + heapIndexWidth s := by
    unfold indexedHeapMemoryBits slotBits
    ring
  rw [hEq]
  have h1 : wp ≤ s * wc + wp + ws + 1 + 1 + 2 * heapIndexWidth s := by
    omega
  exact le_trans (Nat.mul_le_mul_left (3 ^ s) h1) (Nat.le_add_right _ _)

lemma totalWorkingMemoryBits_ge_prim (s wc wp ws we : ℕ) :
    3 ^ s * wp ≤ totalWorkingMemoryBits s wc wp ws we :=
  le_trans (indexedHeapMemoryBits_ge_prim_early s wc wp ws)
    (totalWorkingMemoryBits_ge_indexedHeap s wc wp ws we)

/-- Combined integer heap key `den * primKey + secKey`, where `den` is the
actual positive denominator `denEps GZ q` (not the bit-width parameter `we`). -/
def combinedHeapKey {s : ℕ} (den : ℕ) (sl : HeapSlot s) : ℤ :=
  (den : ℤ) * sl.primKey + sl.secKey

/-- Combined-key order on heap slots. -/
def heapKeyLe {s : ℕ} (den : ℕ) (a b : HeapSlot s) : Bool :=
  decide (combinedHeapKey den a ≤ combinedHeapKey den b)

/-- Combined-key strict order on heap slots. -/
def heapKeyLt {s : ℕ} (den : ℕ) (a b : HeapSlot s) : Bool :=
  decide (combinedHeapKey den a < combinedHeapKey den b)

lemma heapKeyLe_true_iff {s : ℕ} (den : ℕ) (a b : HeapSlot s) :
    heapKeyLe den a b = true ↔ combinedHeapKey den a ≤ combinedHeapKey den b := by
  simp [heapKeyLe]

lemma heapKeyLt_true_iff {s : ℕ} (den : ℕ) (a b : HeapSlot s) :
    heapKeyLt den a b = true ↔ combinedHeapKey den a < combinedHeapKey den b := by
  simp [heapKeyLt]

lemma combinedHeapKey_eq_combinedIntKey {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (q : ℕ) (x : ZVec s) (sl : HeapSlot s)
    (hp : sl.primKey = qZi GZ x)
    (hs : sl.secKey = qZi (D2 s (shiftMQ GZ q)) x) :
    combinedHeapKey (denEps GZ q) sl = combinedIntKey GZ q x := by
  unfold combinedHeapKey combinedIntKey
  rw [hp, hs]

lemma combinedHeapKey_lt_iff_qZ_Hrat_lt {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) (x y : ZVec s)
    (slx sly : HeapSlot s)
    (hpx : slx.primKey = qZi GZ x)
    (hsx : slx.secKey = qZi (D2 s (shiftMQ GZ q)) x)
    (hpy : sly.primKey = qZi GZ y)
    (hsy : sly.secKey = qZi (D2 s (shiftMQ GZ q)) y) :
    combinedHeapKey (denEps GZ q) slx < combinedHeapKey (denEps GZ q) sly ↔
      qZ (Hrat GZ q) x < qZ (Hrat GZ q) y := by
  rw [combinedHeapKey_eq_combinedIntKey GZ q x slx hpx hsx,
      combinedHeapKey_eq_combinedIntKey GZ q y sly hpy hsy,
      qZ_Hrat_lt_iff_combinedIntKey GZ hG q x y]

lemma combinedHeapKey_le_iff_qZ_Hrat_le {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ)
    (hG : (matZtoR GZ).PosDef) (q : ℕ) (x y : ZVec s)
    (slx sly : HeapSlot s)
    (hpx : slx.primKey = qZi GZ x)
    (hsx : slx.secKey = qZi (D2 s (shiftMQ GZ q)) x)
    (hpy : sly.primKey = qZi GZ y)
    (hsy : sly.secKey = qZi (D2 s (shiftMQ GZ q)) y) :
    combinedHeapKey (denEps GZ q) slx ≤ combinedHeapKey (denEps GZ q) sly ↔
      qZ (Hrat GZ q) x ≤ qZ (Hrat GZ q) y := by
  rw [combinedHeapKey_eq_combinedIntKey GZ q x slx hpx hsx,
      combinedHeapKey_eq_combinedIntKey GZ q y sly hpy hsy]
  constructor
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((qZ_Hrat_lt_iff_combinedIntKey GZ hG q x y).mpr hlt)
    · exact le_of_eq ((qZ_Hrat_eq_iff_combinedIntKey GZ hG q x y).mpr heq)
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((qZ_Hrat_lt_iff_combinedIntKey GZ hG q x y).mp hlt)
    · exact le_of_eq ((qZ_Hrat_eq_iff_combinedIntKey GZ hG q x y).mp heq)

/-- Cost of comparing combined integer keys of widths `wp`, `ws`, `we`
(`wp + ws + we` bits). -/
def heapKeyCompareCost (wp ws we : ℕ) : ℕ := wp + ws + we

/-- Cost of swapping two heap indices and updating both heap-position fields
(indices of width `2*s+1` bits). -/
def heapSwapCost (s : ℕ) : ℕ :=
  4 * costCell (heapIndexWidth s) + costSwap (heapIndexWidth s)

/-- Cost of one sift-up level: key comparison plus heap-index swap. -/
def heapLevelCost (s wp ws we : ℕ) : ℕ :=
  heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) + heapSwapCost s

/-- Maximum cost of one sift-down level (two key comparisons, two index reads,
and at most one heap-index swap). -/
def heapDownLevelMaxCost (s wp ws we : ℕ) : ℕ :=
  2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) + heapSwapCost s

lemma combKeyBits_le_heapKeyCompareCost {s Lq Lκ LG : ℕ} (hs : 1 ≤ s) :
    combKeyBits s Lq Lκ LG ≤
      heapKeyCompareCost (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) (denBitBound s Lq Lκ) := by
  unfold combKeyBits heapKeyCompareCost
  have hd : 1 ≤ denBitBound s Lq Lκ := by
    unfold denBitBound matAbsSumD2Bits d2EntryBits; omega
  have hp : 1 ≤ primKeyBits s Lq Lκ LG := by unfold primKeyBits; omega
  have hs1 : 1 ≤ secKeyBits s Lq Lκ := by unfold secKeyBits d2EntryBits; omega
  have hmax :
      max (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) + 1
        ≤ primKeyBits s Lq Lκ LG + secKeyBits s Lq Lκ + denBitBound s Lq Lκ := by
    rcases le_total (denBitBound s Lq Lκ + primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  exact hmax

/-- Heap depth (number of parent steps to the root) of heap index `i`. -/
def heapDepth : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + heapDepth (i / 2)

lemma heapDepth_parent {i : ℕ} (hi : 0 < i) :
    heapDepth i = 1 + heapDepth ((i - 1) / 2) := by
  cases i with
  | zero => omega
  | succ k =>
      simp only [heapDepth]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]

lemma heapDepth_le_of_lt_two_pow {H i : ℕ} (hi : i < 2 ^ H) :
    heapDepth i ≤ H := by
  induction H generalizing i with
  | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp [heapDepth]
  | succ H ih =>
      cases i with
      | zero => simp [heapDepth]
      | succ j =>
          simp only [heapDepth]
          have hj : j / 2 < 2 ^ H := by
            have hlt : j + 1 < 2 * 2 ^ H := by
              simpa [pow_succ'] using hi
            omega
          have h := ih hj
          omega

lemma heapDepth_le_two_s {s i : ℕ} (hs : 1 ≤ s) (hi : i < 3 ^ s) :
    heapDepth i ≤ 2 * s := by
  have h1 : i < 2 ^ (2 * s) := lt_of_lt_of_le hi (le_of_lt (three_pow_lt_two_pow_two_mul hs))
  exact heapDepth_le_of_lt_two_pow (H := 2 * s) h1

lemma heapDepth_le_indexWidth {s i : ℕ} (hs : 1 ≤ s) (hi : i ≤ 3 ^ s) :
    heapDepth i ≤ heapIndexWidth s := by
  have hlt : i < 2 ^ (heapIndexWidth s) := by
    have h := three_pow_lt_two_pow_indexWidth hs
    unfold heapIndexWidth at h ⊢
    omega
  simpa [heapIndexWidth] using heapDepth_le_of_lt_two_pow (H := heapIndexWidth s) hlt

/-- Get the coset at heap position `i` (default `0` when out of bounds). -/
def getHeapCoset {s : ℕ} (st : IndexedHeapState s) (i : ℕ) : V3 s :=
  st.heap.getD i 0

/-- Swap the heap entries at positions `i` and `j`, updating both heap-position
fields in the direct-indexed table. -/
def swapHeapEntries {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) : IndexedHeapState s :=
  let ci := getHeapCoset st i
  let cj := getHeapCoset st j
  let heap' := (st.heap.set i cj).set j ci
  let tab1 := Function.update st.tab ci { st.tab ci with heapPos := j }
  let tab2 := Function.update tab1 cj { tab1 cj with heapPos := i }
  { tab := tab2, heap := heap' }

/-- Concrete step-counted sift-up from heap position `i`. -/
def heapSiftUp {s : ℕ} (den wp ws we : ℕ) (st : IndexedHeapState s) (i : ℕ) :
    IndexedHeapState s × ℕ × StepCost :=
  if hi : i = 0 then
    (st, 0, 0)
  else
    let p := (i - 1) / 2
    let ci := getHeapCoset st i
    let cp := getHeapCoset st p
    if heapKeyLe den (st.tab cp) (st.tab ci) then
      (st, 0, heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s))
    else
      let st' := swapHeapEntries st i p
      let res := heapSiftUp den wp ws we st' p
      (res.1, res.2.1 + 1,
        heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
          heapSwapCost s + res.2.2)
termination_by i
decreasing_by
  have hp : (i - 1) / 2 < i := by
    have h1 : (i - 1) / 2 ≤ i - 1 := Nat.div_le_self _ _
    omega
  exact hp

/-- Choose the smaller child of heap position `i` (left child if no right child). -/
def chooseChild {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (i : ℕ) : ℕ :=
  let l := 2 * i + 1
  let r := 2 * i + 2
  if r < st.heap.length then
    if heapKeyLe den (st.tab (getHeapCoset st r)) (st.tab (getHeapCoset st l)) then r else l
  else l

/-- Concrete step-counted sift-down from heap position `i` with fuel `fuel`. -/
def heapSiftDownAux {s : ℕ} (den wp ws we : ℕ) :
    (fuel : ℕ) → IndexedHeapState s → ℕ → IndexedHeapState s × ℕ × StepCost
  | 0, st, _ => (st, 0, 0)
  | fuel + 1, st, i =>
      let l := 2 * i + 1
      if _hl : l < st.heap.length then
        let best := chooseChild den st i
        let cbest := getHeapCoset st best
        let ci := getHeapCoset st i
        if heapKeyLe den (st.tab ci) (st.tab cbest) then
          (st, 0, 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s))
        else
          let st' := swapHeapEntries st i best
          let res := heapSiftDownAux den wp ws we fuel st' best
          (res.1, res.2.1 + 1,
            2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
              heapSwapCost s + res.2.2)
      else
        (st, 0, 0)

lemma heapSiftUp_bound {s : ℕ} (den wp ws we : ℕ) :
    ∀ (i : ℕ) (st : IndexedHeapState s),
      (heapSiftUp den wp ws we st i).2.1 ≤ heapDepth i ∧
      (heapSiftUp den wp ws we st i).2.2 ≤
        heapDepth i * heapLevelCost s wp ws we + 2 * costCell (heapIndexWidth s) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro st
      rw [heapSiftUp]
      by_cases hi : i = 0
      · subst hi
        simp
      · simp only [dite_eq_right hi]
        by_cases hle :
            heapKeyLe den (st.tab (getHeapCoset st ((i - 1) / 2))) (st.tab (getHeapCoset st i)) = true
        · -- stopping at i > 0
          simp only [ite_eq_left hle]
          change (0 ≤ heapDepth i) ∧
            heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) ≤
              heapDepth i * heapLevelCost s wp ws we + 2 * costCell (heapIndexWidth s)
          have hd : 1 ≤ heapDepth i := by
            have hpd := heapDepth_parent (i := i) (by omega)
            omega
          constructor
          · exact Nat.zero_le _
          · have hcost : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
                ≤ heapLevelCost s wp ws we := by
              unfold heapLevelCost
              omega
            have hle2 : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
                ≤ heapDepth i * heapLevelCost s wp ws we := by
              calc heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
                  ≤ heapLevelCost s wp ws we := hcost
                _ = 1 * heapLevelCost s wp ws we := by rw [one_mul]
                _ ≤ heapDepth i * heapLevelCost s wp ws we :=
                    Nat.mul_le_mul_right _ hd
            exact le_trans hle2 (Nat.le_add_right _ _)
        · -- swap branch: recursive call on p = (i-1)/2 < i
          simp only [ite_eq_right hle]
          change
            (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2)) ((i - 1) / 2)).2.1 + 1
                ≤ heapDepth i ∧
            heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                heapSwapCost s +
                (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2))
                  ((i - 1) / 2)).2.2
              ≤ heapDepth i * heapLevelCost s wp ws we +
                  2 * costCell (heapIndexWidth s)
          have hi0 : 0 < i := by omega
          have hp : (i - 1) / 2 < i := by
            have h1 : (i - 1) / 2 ≤ i - 1 := Nat.div_le_self _ _
            omega
          have hrec := ih ((i - 1) / 2) hp (swapHeapEntries st i ((i - 1) / 2))
          have hdepth : heapDepth i = 1 + heapDepth ((i - 1) / 2) := heapDepth_parent hi0
          constructor
          · calc (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2))
                    ((i - 1) / 2)).2.1 + 1
                ≤ heapDepth ((i - 1) / 2) + 1 := Nat.succ_le_succ hrec.1
              _ = 1 + heapDepth ((i - 1) / 2) := by rw [add_comm]
              _ = heapDepth i := hdepth.symm
          · have hcost : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                  heapSwapCost s = heapLevelCost s wp ws we := by
              unfold heapLevelCost
              omega
            calc heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                    heapSwapCost s +
                    (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2)) ((i - 1) / 2)).2.2
                ≤ heapLevelCost s wp ws we +
                    (heapDepth ((i - 1) / 2) * heapLevelCost s wp ws we +
                      2 * costCell (heapIndexWidth s)) := by
                  rw [hcost]
                  exact Nat.add_le_add_left hrec.2 _
              _ = (1 + heapDepth ((i - 1) / 2)) * heapLevelCost s wp ws we +
                    2 * costCell (heapIndexWidth s) := by ring
              _ = heapDepth i * heapLevelCost s wp ws we +
                    2 * costCell (heapIndexWidth s) := by
                    rw [← hdepth]

lemma heapSiftDownAux_bound {s : ℕ} (den wp ws we : ℕ) :
    ∀ (fuel : ℕ) (st : IndexedHeapState s) (i : ℕ),
      (heapSiftDownAux den wp ws we fuel st i).2.1 ≤ fuel ∧
      (heapSiftDownAux den wp ws we fuel st i).2.2 ≤
        fuel * heapDownLevelMaxCost s wp ws we := by
  intro fuel
  induction fuel with
  | zero =>
      intro st i
      simp [heapSiftDownAux]
  | succ fuel ih =>
      intro st i
      rw [heapSiftDownAux]
      by_cases hl : 2 * i + 1 < st.heap.length
      · simp only [dite_eq_left hl]
        by_cases hle :
            heapKeyLe den (st.tab (getHeapCoset st i)) (st.tab (getHeapCoset st (chooseChild den st i))) = true
        · -- no swap: cost ≤ max level
          simp only [ite_eq_left hle]
          change (0 ≤ fuel + 1) ∧
            2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
              ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we
          constructor
          · exact Nat.zero_le _
          · have hc : 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
                ≤ heapDownLevelMaxCost s wp ws we := by
              unfold heapDownLevelMaxCost
              omega
            have hle : heapDownLevelMaxCost s wp ws we
                ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we := by
              calc heapDownLevelMaxCost s wp ws we
                  = 1 * heapDownLevelMaxCost s wp ws we := by rw [one_mul]
                _ ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we :=
                    Nat.mul_le_mul_right _ (by omega : 1 ≤ fuel + 1)
            exact le_trans hc hle
        · -- swap to smaller child and recurse
          simp only [ite_eq_right hle]
          change
            (heapSiftDownAux den wp ws we fuel
                (swapHeapEntries st i (chooseChild den st i))
                (chooseChild den st i)).2.1 + 1 ≤ fuel + 1 ∧
            (2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                heapSwapCost s +
                (heapSiftDownAux den wp ws we fuel
                  (swapHeapEntries st i (chooseChild den st i))
                  (chooseChild den st i)).2.2
              ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we)
          have hrec := ih (swapHeapEntries st i (chooseChild den st i)) (chooseChild den st i)
          constructor
          · exact Nat.succ_le_succ hrec.1
          · have hper : 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                  heapSwapCost s = heapDownLevelMaxCost s wp ws we := by
              unfold heapDownLevelMaxCost
              omega
            calc 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                    heapSwapCost s +
                    (heapSiftDownAux den wp ws we fuel
                      (swapHeapEntries st i (chooseChild den st i))
                      (chooseChild den st i)).2.2
                ≤ heapDownLevelMaxCost s wp ws we +
                    fuel * heapDownLevelMaxCost s wp ws we := by
                  rw [hper]
                  exact Nat.add_le_add_left hrec.2 _
              _ = (fuel + 1) * heapDownLevelMaxCost s wp ws we := by ring
      · simp only [dite_eq_right hl]
        change (0 ≤ fuel + 1) ∧
          0 ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we
        constructor
        · exact Nat.zero_le _
        · exact Nat.zero_le _

/-- Concrete sift-down with enough fuel for any heap of size `≤ 3^s`
(`fuel = 2*s+1`). -/
def heapSiftDown {s : ℕ} (den wp ws we : ℕ) (st : IndexedHeapState s) (i : ℕ) :
    IndexedHeapState s × ℕ × StepCost :=
  heapSiftDownAux den wp ws we (heapIndexWidth s) st i

lemma heapSiftDown_levels_le {s den wp ws we : ℕ} (st : IndexedHeapState s) (i : ℕ) :
    (heapSiftDown den wp ws we st i).2.1 ≤ 2 * s + 1 := by
  have h := (heapSiftDownAux_bound den wp ws we (heapIndexWidth s) st i).1
  simpa [heapSiftDown, heapIndexWidth] using h

lemma heapSiftDown_cost_le {s den wp ws we : ℕ} (st : IndexedHeapState s) (i : ℕ) :
    (heapSiftDown den wp ws we st i).2.2 ≤
      (2 * s + 1) * heapDownLevelMaxCost s wp ws we := by
  have h := (heapSiftDownAux_bound den wp ws we (heapIndexWidth s) st i).2
  simpa [heapSiftDown, heapIndexWidth] using h

/-- Fixed cost of extract-min (root slot read/write, settled bit write, and
last-to-root heap move). -/
def heapExtractMinFixedCost (s wc wp ws : ℕ) : ℕ :=
  2 * costCell (slotBits s wc wp ws) + 1 + 3 * costCell (heapIndexWidth s)

/-- Full cost bound of extracting a minimum coset: direct table lookup plus
fixed extraction cost plus sift-down. -/
def heapExtractMinBoundCost (s wc wp ws we : ℕ) : ℕ :=
  tableLookupCost s + heapExtractMinFixedCost s wc wp ws +
    heapIndexWidth s * heapDownLevelMaxCost s wp ws we

/-- Cost of inserting the initial root label (table lookup, slot write, heap write). -/
def heapRootInsertCost (s wc wp ws : ℕ) : ℕ :=
  tableLookupCost s + costCell (slotBits s wc wp ws) + costCell (heapIndexWidth s)

/-- Concrete step-counted extract-min from the indexed binary heap. -/
def markSettled {s : ℕ} (st : IndexedHeapState s) (c : V3 s) : IndexedHeapState s :=
  { st with
    tab := Function.update st.tab c { st.tab c with settled := true, heapPos := 0 } }

/-- Move the last heap entry to the root and drop the last position. -/
def moveLastToRoot {s : ℕ} (st : IndexedHeapState s) (clast : V3 s) : IndexedHeapState s :=
  { tab := Function.update st.tab clast { st.tab clast with heapPos := 0 },
    heap := (st.heap.set 0 clast).dropLast }

def heapExtractMin {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s) :
    V3 s × IndexedHeapState s × ℕ × StepCost :=
  let n := st.heap.length
  let c0 := st.heap.getD 0 0
  let base := markSettled st c0
  if n = 0 then
    (0, st, 0, 0)
  else if n = 1 then
    (c0, { base with heap := [] }, 0, heapExtractMinFixedCost s wc wp ws)
  else
    let clast := getHeapCoset st (n - 1)
    let moved := moveLastToRoot base clast
    let res := heapSiftDown den wp ws we moved 0
    (c0, res.1, res.2.1, heapExtractMinFixedCost s wc wp ws + res.2.2)

lemma heapExtractMin_bound {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s) :
    (heapExtractMin den wc wp ws we st).2.2.1 ≤ heapIndexWidth s ∧
    (heapExtractMin den wc wp ws we st).2.2.2 ≤
      heapExtractMinFixedCost s wc wp ws +
        heapIndexWidth s * heapDownLevelMaxCost s wp ws we := by
  unfold heapExtractMin
  dsimp only
  by_cases h0 : st.heap.length = 0
  · simp only [ite_eq_left h0]
    change (0 ≤ heapIndexWidth s) ∧
      (0 ≤ heapExtractMinFixedCost s wc wp ws +
        heapIndexWidth s * heapDownLevelMaxCost s wp ws we)
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simp only [ite_eq_right h0]
    by_cases h1 : st.heap.length = 1
    · simp only [ite_eq_left h1]
      change (0 ≤ heapIndexWidth s) ∧
        (heapExtractMinFixedCost s wc wp ws ≤
          heapExtractMinFixedCost s wc wp ws +
            heapIndexWidth s * heapDownLevelMaxCost s wp ws we)
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    · simp only [ite_eq_right h1]
      let moved : IndexedHeapState s :=
        moveLastToRoot (markSettled st (st.heap.getD 0 0))
          (getHeapCoset st (st.heap.length - 1))
      change (heapSiftDown den wp ws we moved 0).2.1 ≤ heapIndexWidth s ∧
        heapExtractMinFixedCost s wc wp ws + (heapSiftDown den wp ws we moved 0).2.2 ≤
          heapExtractMinFixedCost s wc wp ws +
            heapIndexWidth s * heapDownLevelMaxCost s wp ws we
      exact ⟨heapSiftDown_levels_le (den := den) (we := we) (wp := wp) (ws := ws) moved 0,
        Nat.add_le_add_left
          (heapSiftDown_cost_le (den := den) (we := we) (wp := wp) (ws := ws) moved 0) _⟩

lemma heapExtractMin_levels_le {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s) :
    (heapExtractMin den wc wp ws we st).2.2.1 ≤ 2 * s + 1 := by
  simpa [heapIndexWidth] using (heapExtractMin_bound den wc wp ws we st).1

/-- Fixed cost of decrease-key / insertion (direct lookup, slot update,
key comparison, heap-entry update). -/
def heapDecreaseKeyFixedCost (s wc wp ws we : ℕ) : ℕ :=
  tableLookupCost s + costCell (slotBits s wc wp ws) +
    heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)

/-- Explicit worst-case bit cost bound for `heapDecreaseKey`. -/
def heapDecreaseKeyCostBound (s wc wp ws we : ℕ) : ℕ :=
  heapDecreaseKeyFixedCost s wc wp ws we + 2 * costCell (heapIndexWidth s) +
    heapIndexWidth s * heapLevelCost s wp ws we

/-- Update one table slot. -/
def updateTableSlot {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (sl : HeapSlot s) :
    IndexedHeapState s :=
  { st with tab := Function.update st.tab c sl }

/-- Updated slot with new coordinate and key fields. -/
def updatedSlotKeys {s : ℕ} (sl : HeapSlot s) (x : ZVec s) (pk sk : ℤ) : HeapSlot s :=
  { sl with coord := x, primKey := pk, secKey := sk }

/-- Newly inserted slot with valid flag set and heap position `pos`. -/
def insertedSlot {s : ℕ} (sl : HeapSlot s) (x : ZVec s) (pk sk : ℤ) (pos : ℕ) : HeapSlot s :=
  { sl with coord := x, primKey := pk, secKey := sk,
            present := true, settled := false, heapPos := pos }

/-- Insert a new labeled coset into the heap (assumes it is not present). -/
def insertState {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    IndexedHeapState s :=
  { tab := Function.update st.tab c (insertedSlot (st.tab c) x pk sk st.heap.length),
    heap := st.heap ++ [c] }

/-- Concrete step-counted decrease-key / insert operation followed by sift-up.
When the slot is already present, the update is guarded by a strict combined-key
decrease `combinedHeapKey den newSlot < combinedHeapKey den oldSlot`; otherwise
the state is left unchanged (and only lookup/comparison cost is charged). -/
def heapDecreaseKey {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    IndexedHeapState s × ℕ × StepCost :=
  let sl := st.tab c
  let newSl := updatedSlotKeys sl x pk sk
  if sl.settled then
    (st, 0, tableLookupCost s + settledCheckCost)
  else if sl.present then
    if combinedHeapKey den newSl < combinedHeapKey den sl then
      let st1 := updateTableSlot st c newSl
      let res := heapSiftUp den wp ws we st1 sl.heapPos
      (res.1, res.2.1,
        tableLookupCost s + costCell (slotBits s wc wp ws) +
          heapKeyCompareCost wp ws we + res.2.2)
    else
      (st, 0, tableLookupCost s + costCell (slotBits s wc wp ws) +
          heapKeyCompareCost wp ws we)
  else
    let st1 := insertState st c x pk sk
    let res := heapSiftUp den wp ws we st1 st.heap.length
    (res.1, res.2.1,
      tableLookupCost s + costCell (slotBits s wc wp ws) +
        costCell (heapIndexWidth s) + res.2.2)

lemma heapDecreaseKey_levels_le {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) (hs : 1 ≤ s)
    (hpos : (st.tab c).heapPos ≤ 3 ^ s) (hlen : st.heap.length ≤ 3 ^ s) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.1 ≤ 2 * s + 1 := by
  unfold heapDecreaseKey
  dsimp only
  by_cases hsettled : (st.tab c).settled = true
  · simp only [ite_eq_left hsettled]
    exact Nat.zero_le _
  · simp only [ite_eq_right hsettled]
    by_cases hpresent : (st.tab c).present = true
    · simp only [ite_eq_left hpresent]
      by_cases hdec : combinedHeapKey den (updatedSlotKeys (st.tab c) x pk sk) <
          combinedHeapKey den (st.tab c)
      · simp only [ite_eq_left hdec]
        have hup := (heapSiftUp_bound den wp ws we (st.tab c).heapPos
            (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))).1
        have hd := heapDepth_le_indexWidth (s := s) hs hpos
        exact le_trans hup (by simpa [heapIndexWidth] using hd)
      · simp only [ite_eq_right hdec]
        exact Nat.zero_le _
    · simp only [ite_eq_right hpresent]
      have hup := (heapSiftUp_bound den wp ws we st.heap.length
          (insertState st c x pk sk)).1
      have hd := heapDepth_le_indexWidth (s := s) hs hlen
      exact le_trans hup (by simpa [heapIndexWidth] using hd)

lemma heapDecreaseKey_cost_le {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) (hs : 1 ≤ s)
    (hpos : (st.tab c).heapPos ≤ 3 ^ s) (hlen : st.heap.length ≤ 3 ^ s) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 ≤
      heapDecreaseKeyCostBound s wc wp ws we := by
  unfold heapDecreaseKey
  dsimp only
  by_cases hsettled : (st.tab c).settled = true
  · simp only [ite_eq_left hsettled]
    change tableLookupCost s + settledCheckCost ≤
      heapDecreaseKeyCostBound s wc wp ws we
    unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
    have hc1 : settledCheckCost ≤ costCell (slotBits s wc wp ws) := by
      unfold settledCheckCost costCell; omega
    have hprod : 0 ≤ heapIndexWidth s * heapLevelCost s wp ws we := Nat.zero_le _
    have hcmp : 0 ≤ heapKeyCompareCost wp ws we := Nat.zero_le _
    have hcw : 0 ≤ costCell (heapIndexWidth s) := Nat.zero_le _
    omega
  · simp only [ite_eq_right hsettled]
    by_cases hpresent : (st.tab c).present = true
    · simp only [ite_eq_left hpresent]
      by_cases hdec : combinedHeapKey den (updatedSlotKeys (st.tab c) x pk sk) <
          combinedHeapKey den (st.tab c)
      · simp only [ite_eq_left hdec]
        change tableLookupCost s + costCell (slotBits s wc wp ws) +
            heapKeyCompareCost wp ws we +
            (heapSiftUp den wp ws we
              (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
              (st.tab c).heapPos).2.2 ≤
          heapDecreaseKeyCostBound s wc wp ws we
        have hup := (heapSiftUp_bound den wp ws we (st.tab c).heapPos
            (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))).2
        have hd := heapDepth_le_indexWidth (s := s) hs hpos
        have hmul : heapDepth (st.tab c).heapPos * heapLevelCost s wp ws we ≤
            heapIndexWidth s * heapLevelCost s wp ws we :=
          Nat.mul_le_mul_right _ hd
        have hup' : (heapSiftUp den wp ws we
              (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
              (st.tab c).heapPos).2.2 ≤
            heapIndexWidth s * heapLevelCost s wp ws we +
              2 * costCell (heapIndexWidth s) :=
          le_trans hup (Nat.add_le_add_right hmul _)
        unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
        have hcw : 0 ≤ costCell (heapIndexWidth s) := Nat.zero_le _
        calc
          tableLookupCost s + costCell (slotBits s wc wp ws) +
              heapKeyCompareCost wp ws we +
              (heapSiftUp den wp ws we
                (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
                (st.tab c).heapPos).2.2
            ≤ tableLookupCost s + costCell (slotBits s wc wp ws) +
                heapKeyCompareCost wp ws we +
                (heapIndexWidth s * heapLevelCost s wp ws we +
                  2 * costCell (heapIndexWidth s)) :=
                Nat.add_le_add_left hup' _
          _ ≤ (tableLookupCost s + costCell (slotBits s wc wp ws) +
                heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)) +
                2 * costCell (heapIndexWidth s) +
                heapIndexWidth s * heapLevelCost s wp ws we := by omega
      · simp only [ite_eq_right hdec]
        change tableLookupCost s + costCell (slotBits s wc wp ws) +
            heapKeyCompareCost wp ws we ≤
          heapDecreaseKeyCostBound s wc wp ws we
        unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
        have hprod : 0 ≤ heapIndexWidth s * heapLevelCost s wp ws we := Nat.zero_le _
        have hcw : 0 ≤ costCell (heapIndexWidth s) := Nat.zero_le _
        omega
    · simp only [ite_eq_right hpresent]
      change tableLookupCost s + costCell (slotBits s wc wp ws) +
          costCell (heapIndexWidth s) +
          (heapSiftUp den wp ws we (insertState st c x pk sk)
            st.heap.length).2.2 ≤
        heapDecreaseKeyCostBound s wc wp ws we
      have hup := (heapSiftUp_bound den wp ws we st.heap.length
          (insertState st c x pk sk)).2
      have hd := heapDepth_le_indexWidth (s := s) hs hlen
      have hmul : heapDepth st.heap.length * heapLevelCost s wp ws we ≤
          heapIndexWidth s * heapLevelCost s wp ws we :=
        Nat.mul_le_mul_right _ hd
      have hup' : (heapSiftUp den wp ws we (insertState st c x pk sk)
          st.heap.length).2.2 ≤
          heapIndexWidth s * heapLevelCost s wp ws we +
            2 * costCell (heapIndexWidth s) :=
        le_trans hup (Nat.add_le_add_right hmul _)
      unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
      have hcw : 0 ≤ costCell (heapIndexWidth s) := Nat.zero_le _
      calc
        tableLookupCost s + costCell (slotBits s wc wp ws) +
            costCell (heapIndexWidth s) +
            (heapSiftUp den wp ws we (insertState st c x pk sk)
              st.heap.length).2.2
          ≤ tableLookupCost s + costCell (slotBits s wc wp ws) +
              costCell (heapIndexWidth s) +
              (heapIndexWidth s * heapLevelCost s wp ws we +
                2 * costCell (heapIndexWidth s)) :=
              Nat.add_le_add_left hup' _
        _ ≤ (tableLookupCost s + costCell (slotBits s wc wp ws) +
              heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)) +
              2 * costCell (heapIndexWidth s) +
              heapIndexWidth s * heapLevelCost s wp ws we := by omega

/-- Direct-indexed table lookup returning slot, base-3 address, and exact cost. -/
def tableLookup {s : ℕ} (st : IndexedHeapState s) (c : V3 s) :
    HeapSlot s × ℕ × StepCost :=
  (st.tab c, encodeV3 c, tableLookupCost s)

lemma tableLookup_address_lt {s : ℕ} (st : IndexedHeapState s) (c : V3 s) :
    (tableLookup st c).2.1 < 3 ^ s :=
  encodeV3_lt c

lemma tableLookup_address_lt_two_pow {s : ℕ} (hs : 1 ≤ s)
    (st : IndexedHeapState s) (c : V3 s) :
    (tableLookup st c).2.1 < 2 ^ (heapIndexWidth s) :=
  encodeV3_lt_two_pow_indexWidth hs c

lemma tableLookup_cost_eq {s : ℕ} (st : IndexedHeapState s) (c : V3 s) :
    (tableLookup st c).2.2 = tableLookupCost s := rfl

lemma tableLookup_settled_check :
    settledCheckCost = 1 ∧ presentCheckCost = 1 := ⟨rfl, rfl⟩

/-! ## Integer quadratic-form, key, and stage cost models -/

/-- Bit cost of evaluating `xᵀ H x` for an `s`-dimensional integer vector of
coordinate width `wc` and matrix entry width `wH` in multiplication model `MD`. -/
def quadFormCost (MD : MulCostModel) (s wc wH : ℕ) : ℕ :=
  s ^ 2 * (mulCost MD wc wH + mulCost MD (wc + wH) wc + costAdd (2 * wc + wH))

/-- Bit cost of evaluating an integer inner product `xᵀ H y`. -/
def innerProductCost (MD : MulCostModel) (s wc1 wc2 wH : ℕ) : ℕ :=
  s ^ 2 * (mulCost MD wc1 wH + mulCost MD (wc1 + wH) wc2 +
    costAdd (wc1 + wc2 + wH))

/-- Bit cost of combining `primKey`, `secKey`, and denominator width `we` into
a combined integer key. -/
def keyCombineCost (MD : MulCostModel) (wp ws we : ℕ) : ℕ :=
  mulCost MD we wp + costAdd (we + wp + ws)

/-- Bit cost of evaluating a relaxation candidate: vector addition, both
quadratic forms, combined-key computation, and key comparison. -/
def relaxEvalCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  s * (costAdd wc + costCell wc) +
    quadFormCost MD s wc wG +
    quadFormCost MD s wc wD +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we

/-- Step 1 total bit-operation model for the indexed-heap Dijkstra stage over
`3^s` settled vertices and `3^s * cardR` relaxations. -/
def step1DijkstraBitOpsModel (MD : MulCostModel)
    (s wc wG wD wp ws we cardR : ℕ) : ℕ :=
  heapRootInsertCost s wc wp ws +
    3 ^ s * heapExtractMinBoundCost s wc wp ws we +
    (3 ^ s * cardR) * (tableLookupCost s +
      relaxEvalCost MD s wc wG wD wp ws we +
      heapDecreaseKeyCostBound s wc wp ws we)

/-- Total priority-queue heap operations over all `3^s` settled vertices:
`3^s` extract-mins, each performing at most `1 + (2*s+1)` heap levels. -/
def step1PriorityQueueHeapOps (s : ℕ) : ℕ :=
  3 ^ s * (1 + heapIndexWidth s)

/-- Concrete interface for the iterative Micciancio–Voulgaris Voronoi-relevant
vector construction over `V2 s` parity cosets. -/
structure MVVoronoiConstruction (s : ℕ) where
  /-- Number of iterative levels. -/
  levels : ℕ
  /-- Number of coset candidates evaluated per level. -/
  candidatesPerLevel : ℕ
  /-- Number of pairwise parity-halving / Gram inner-product checks per level. -/
  pairChecksPerLevel : ℕ
  /-- Upper bound on the number of relevant vectors output. -/
  outputVectorBound : ℕ

/-- Concrete `s`-level MV construction parameters: `2^s` candidates and
`4^s` pairwise checks per level, outputting at most `2*(2^s - 1)` relevant vectors. -/
def mvConcrete (s : ℕ) : MVVoronoiConstruction s :=
  { levels := s
    candidatesPerLevel := 2 ^ s
    pairChecksPerLevel := 4 ^ s
    outputVectorBound := 2 * (2 ^ s - 1) }

/-- Exact integer CVP-oracle evaluation of one candidate: both integer quadratic
forms `qZi GZ x` and `qZi DZ x`. -/
def mvCandidateEval {s : ℕ} (GZ DZ : Matrix (Fin s) (Fin s) ℤ) (x : ZVec s) :
    ℤ × ℤ :=
  (qZi GZ x, qZi DZ x)

/-- Exact integer pairwise parity-halving / Gram inner-product evaluation:
`ipZi GZ x y` and `ipZi DZ x y`. -/
def mvPairEval {s : ℕ} (GZ DZ : Matrix (Fin s) (Fin s) ℤ) (x y : ZVec s) :
    ℤ × ℤ :=
  (ipZi GZ x y, ipZi DZ x y)

/-- Cost of one MV candidate evaluation (lookup, two quadratic forms, combined
key, key comparison, and `lexNonneg` scan). -/
def mvCandidateCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  tableLookupCost s +
    quadFormCost MD s wc wG +
    quadFormCost MD s wc wD +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we +
    s * costCompare wc

/-- Cost of one MV pairwise parity-halving / Gram inner-product evaluation. -/
def mvPairCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  innerProductCost MD s wc wc wG +
    innerProductCost MD s wc wc wD +
    s * (costCompare wc + costAdd wc) +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we

/-- Bit-operation cost of one MV iterative level. -/
def mvLevelCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  2 ^ s * mvCandidateCost MD s wc wG wD wp ws we +
    4 ^ s * mvPairCost MD s wc wG wD wp ws we

/-- Total bit-operation cost of the `s`-level Micciancio–Voulgaris construction. -/
def mvTotalBitOpsModel (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  s * mvLevelCost MD s wc wG wD wp ws we

/-- Cost of scanning one mod-3 table entry in the Step 2 anchor pass. -/
def anchorEntryCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  tableLookupCost s +
    s * costCell wc +
    quadFormCost MD s wc wG +
    quadFormCost MD s wc wD +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we +
    s * costCompare wc +
    costCell (slotBits s wc wp ws)

/-- Step 2 total bit cost: scan all `3^s` mod-3 table entries. -/
def step2AnchorBitOpsModel (MD : MulCostModel)
    (s wc wG wD wp ws we : ℕ) : ℕ :=
  3 ^ s * anchorEntryCost MD s wc wG wD wp ws we

/-- Number of `pairLeLex`-pruned pairs: `(6^s + 2^s) / 2`. -/
def prunedPairCount (s : ℕ) : ℕ :=
  (6 ^ s + 2 ^ s) / 2

/-- Cost of one pruned pair `(v, u)` in the mod-2 / mod-4 passes: vector sum
`v + (2*q) • u`, two quadratic forms, combined key, comparison, lookup, update. -/
def prunedPairCost (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ) : ℕ :=
  s * (mulCost MD wc (Lq + 2) + costAdd (wc + Lq + 2)) +
    quadFormCost MD s (wc + Lq + 2) wG +
    quadFormCost MD s (wc + Lq + 2) wD +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we +
    tableLookupCost s +
    costCell (slotBits s wc wp ws)

/-- Step 3 (mod-2 pass) total bit cost over `(6^s + 2^s)/2` pruned pairs. -/
def step3Mod2BitOpsModel (MD : MulCostModel)
    (s wc wG wD wp ws we Lq : ℕ) : ℕ :=
  prunedPairCount s * prunedPairCost MD s wc wG wD wp ws we Lq

/-- Step 4 (mod-4 pass) total bit cost: `(6^s + 2^s)/2` pruned pairs plus
initialization/writes of the `4^s` mod-4 coset-minimum table. -/
def step4Mod4BitOpsModel (MD : MulCostModel)
    (s wc wG wD wp ws we Lq : ℕ) : ℕ :=
  prunedPairCount s * prunedPairCost MD s wc wG wD wp ws we Lq +
    4 ^ s * costCell (slotBits s wc wp ws)

lemma foldl_add_const_init {α : Type*} (k : ℕ) :
    ∀ (l : List α) (init : ℕ),
      l.foldl (fun acc _ => acc + k) init = init + l.length * k
  | [], init => by simp
  | a :: l, init => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_add_const_init k l (init + k)]
      ring

/-- Exact StepCost of one Step-2 anchor scan entry (depends only on the widths,
but is parameterized by the accessed slot so the pass is a concrete fold). -/
def anchorEntryStepCost (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (_sl : HeapSlot s) : StepCost :=
  tableLookupCost s +
    s * costCell wc +
    quadFormCost MD s wc wG +
    quadFormCost MD s wc wD +
    keyCombineCost MD wp ws we +
    heapKeyCompareCost wp ws we +
    s * costCompare wc +
    costCell (slotBits s wc wp ws)

lemma anchorEntryStepCost_eq (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (sl : HeapSlot s) :
    anchorEntryStepCost MD s wc wG wD wp ws we sl =
      anchorEntryCost MD s wc wG wD wp ws we := rfl

/-- Concrete step-counted fold of the Step-2 anchor scan over any finite set of
mod-3 cosets (in particular `Finset.univ`). -/
def step2AnchorPass (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (st : IndexedHeapState s) (S : Finset (V3 s)) : StepCost :=
  S.toList.foldl
    (fun acc c => acc + anchorEntryStepCost MD s wc wG wD wp ws we (st.tab c)) 0

lemma step2AnchorPass_eq (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (st : IndexedHeapState s) (S : Finset (V3 s)) :
    step2AnchorPass MD s wc wG wD wp ws we st S =
      S.card * anchorEntryCost MD s wc wG wD wp ws we := by
  unfold step2AnchorPass
  simp only [anchorEntryStepCost_eq]
  rw [foldl_add_const_init]
  simp

lemma step2AnchorPass_le (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (st : IndexedHeapState s) (S : Finset (V3 s)) (hcard : S.card ≤ 3 ^ s) :
    step2AnchorPass MD s wc wG wD wp ws we st S ≤
      step2AnchorBitOpsModel MD s wc wG wD wp ws we := by
  rw [step2AnchorPass_eq]
  unfold step2AnchorBitOpsModel
  exact Nat.mul_le_mul_right _ hcard

lemma step2AnchorPass_univ_le (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (st : IndexedHeapState s) :
    step2AnchorPass MD s wc wG wD wp ws we st Finset.univ ≤
      step2AnchorBitOpsModel MD s wc wG wD wp ws we := by
  refine step2AnchorPass_le MD s wc wG wD wp ws we st Finset.univ ?_
  rw [Finset.card_univ, card_V3]

/-- Exact StepCost of one pruned-pair evaluation in the Step-3 / Step-4 passes. -/
def prunedPairStepCost (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (_p : ZVec s × ZVec s) : StepCost :=
  prunedPairCost MD s wc wG wD wp ws we Lq

lemma prunedPairStepCost_eq (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (p : ZVec s × ZVec s) :
    prunedPairStepCost MD s wc wG wD wp ws we Lq p =
      prunedPairCost MD s wc wG wD wp ws we Lq := rfl

/-- Concrete step-counted fold of the Step-3 mod-2 pass over a finite set of
pruned pairs. -/
def step3Mod2Pass (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (S : Finset (ZVec s × ZVec s)) : StepCost :=
  S.toList.foldl
    (fun acc p => acc + prunedPairStepCost MD s wc wG wD wp ws we Lq p) 0

lemma step3Mod2Pass_eq (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (S : Finset (ZVec s × ZVec s)) :
    step3Mod2Pass MD s wc wG wD wp ws we Lq S =
      S.card * prunedPairCost MD s wc wG wD wp ws we Lq := by
  unfold step3Mod2Pass
  simp only [prunedPairStepCost_eq]
  rw [foldl_add_const_init]
  simp

lemma step3Mod2Pass_le (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (S : Finset (ZVec s × ZVec s)) (hcard : S.card ≤ prunedPairCount s) :
    step3Mod2Pass MD s wc wG wD wp ws we Lq S ≤
      step3Mod2BitOpsModel MD s wc wG wD wp ws we Lq := by
  rw [step3Mod2Pass_eq]
  unfold step3Mod2BitOpsModel
  exact Nat.mul_le_mul_right _ hcard

/-- Concrete step-counted fold of the Step-4 mod-4 pass over a finite set of
pruned pairs, including initialization/writes of the `4^s` mod-4 table. -/
def step4Mod4Pass (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (S : Finset (ZVec s × ZVec s)) : StepCost :=
  4 ^ s * costCell (slotBits s wc wp ws) +
    step3Mod2Pass MD s wc wG wD wp ws we Lq S

lemma step4Mod4Pass_le (MD : MulCostModel) (s wc wG wD wp ws we Lq : ℕ)
    (S : Finset (ZVec s × ZVec s)) (hcard : S.card ≤ prunedPairCount s) :
    step4Mod4Pass MD s wc wG wD wp ws we Lq S ≤
      step4Mod4BitOpsModel MD s wc wG wD wp ws we Lq := by
  unfold step4Mod4Pass step4Mod4BitOpsModel
  have hpass := step3Mod2Pass_le MD s wc wG wD wp ws we Lq S hcard
  exact le_trans (Nat.add_le_add_left hpass _) (le_of_eq (Nat.add_comm _ _))

/-- Nominal combined bit-width parameter `W` (matching `relaxBitOpsPoly`). -/
def nominalW (s Lq Lκ LG : ℕ) : ℕ :=
  coordBits Lq Lκ + LG + d2EntryBits s Lq Lκ +
    primKeyBits s Lq Lκ LG + secKeyBits s Lq Lκ + denBitBound s Lq Lκ + 1

/-- Total actual bit-operation count of all stages for instance `(GZ, q)` and
multiplication model `MD`: MV Voronoi construction + Step 1 indexed-heap
Dijkstra + Step 2 anchor pass + Step 3 mod-2 pass + Step 4 mod-4 pass. -/
def actualTotalBitOps (MD : MulCostModel) {s : ℕ}
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q Lq : ℕ) : ℕ :=
  let wc := actualCoordWidth GZ q
  let wG := actualGWidth GZ
  let wD := actualD2Width GZ q
  let wp := actualPrimKeyWidth GZ q
  let ws := actualSecKeyWidth GZ q
  let we := actualEpsWidth GZ q
  mvTotalBitOpsModel MD s wc wG wD wp ws we +
  step1DijkstraBitOpsModel MD s wc wG wD wp ws we
    (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card +
  step2AnchorBitOpsModel MD s wc wG wD wp ws we +
  step3Mod2BitOpsModel MD s wc wG wD wp ws we Lq +
  step4Mod4BitOpsModel MD s wc wG wD wp ws we Lq

/-! ## Monotonicity of all cost components in operand widths -/

lemma heapKeyCompareCost_mono {wp ws we wp' ws' we' : ℕ}
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapKeyCompareCost wp ws we ≤ heapKeyCompareCost wp' ws' we' := by
  unfold heapKeyCompareCost; omega

lemma slotBits_mono {s wc wp ws wc' wp' ws' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') :
    slotBits s wc wp ws ≤ slotBits s wc' wp' ws' := by
  unfold slotBits
  gcongr

lemma quadFormCost_mono (MD : MulCostModel) {s wc wc' wH wH' : ℕ}
    (hc : wc ≤ wc') (hh : wH ≤ wH') :
    quadFormCost MD s wc wH ≤ quadFormCost MD s wc' wH' := by
  unfold quadFormCost
  have h1 : mulCost MD wc wH ≤ mulCost MD wc' wH' := mulCost_mono (MD := MD) hc hh
  have h2 : mulCost MD (wc + wH) wc ≤ mulCost MD (wc' + wH') wc' :=
    mulCost_mono (MD := MD) (show wc + wH ≤ wc' + wH' by omega) hc
  have h3 : costAdd (2 * wc + wH) ≤ costAdd (2 * wc' + wH') :=
    costAdd_mono (show 2 * wc + wH ≤ 2 * wc' + wH' by omega)
  exact Nat.mul_le_mul_left (s ^ 2) (by omega)

lemma innerProductCost_mono (MD : MulCostModel) {s wc1 wc1' wc2 wc2' wH wH' : ℕ}
    (h1 : wc1 ≤ wc1') (h2 : wc2 ≤ wc2') (hh : wH ≤ wH') :
    innerProductCost MD s wc1 wc2 wH ≤ innerProductCost MD s wc1' wc2' wH' := by
  unfold innerProductCost
  have a : mulCost MD wc1 wH ≤ mulCost MD wc1' wH' := mulCost_mono (MD := MD) h1 hh
  have b : mulCost MD (wc1 + wH) wc2 ≤ mulCost MD (wc1' + wH') wc2' :=
    mulCost_mono (MD := MD) (show wc1 + wH ≤ wc1' + wH' by omega) h2
  have c : costAdd (wc1 + wc2 + wH) ≤ costAdd (wc1' + wc2' + wH') :=
    costAdd_mono (show wc1 + wc2 + wH ≤ wc1' + wc2' + wH' by omega)
  exact Nat.mul_le_mul_left (s ^ 2) (by omega)

lemma keyCombineCost_mono (MD : MulCostModel) {wp ws we wp' ws' we' : ℕ}
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    keyCombineCost MD wp ws we ≤ keyCombineCost MD wp' ws' we' := by
  unfold keyCombineCost
  have a : mulCost MD we wp ≤ mulCost MD we' wp' := mulCost_mono (MD := MD) he hp
  have b : costAdd (we + wp + ws) ≤ costAdd (we' + wp' + ws') :=
    costAdd_mono (show we + wp + ws ≤ we' + wp' + ws' by omega)
  exact Nat.add_le_add a b

lemma relaxEvalCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    relaxEvalCost MD s wc wG wD wp ws we ≤
      relaxEvalCost MD s wc' wG' wD' wp' ws' we' := by
  unfold relaxEvalCost
  have h1 : s * (costAdd wc + costCell wc) ≤ s * (costAdd wc' + costCell wc') :=
    Nat.mul_le_mul_left s (Nat.add_le_add (costAdd_mono hc) (costCell_mono hc))
  have h2 := quadFormCost_mono MD (s := s) hc hg
  have h3 := quadFormCost_mono MD (s := s) hc hd
  have h4 := keyCombineCost_mono MD hp hs he
  have h5 := heapKeyCompareCost_mono hp hs he
  omega

lemma heapExtractMinFixedCost_mono {s wc wp ws wc' wp' ws' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') :
    heapExtractMinFixedCost s wc wp ws ≤ heapExtractMinFixedCost s wc' wp' ws' := by
  unfold heapExtractMinFixedCost
  have h : costCell (slotBits s wc wp ws) ≤ costCell (slotBits s wc' wp' ws') :=
    costCell_mono (slotBits_mono (s := s) hc hp hs)
  omega

lemma heapDownLevelMaxCost_mono {s wp ws we wp' ws' we' : ℕ}
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapDownLevelMaxCost s wp ws we ≤ heapDownLevelMaxCost s wp' ws' we' := by
  unfold heapDownLevelMaxCost
  have h := heapKeyCompareCost_mono hp hs he
  omega

lemma heapLevelCost_mono {s wp ws we wp' ws' we' : ℕ}
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapLevelCost s wp ws we ≤ heapLevelCost s wp' ws' we' := by
  unfold heapLevelCost
  have h := heapKeyCompareCost_mono hp hs he
  omega

lemma heapDecreaseKeyFixedCost_mono {s wc wp ws we wc' wp' ws' we' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapDecreaseKeyFixedCost s wc wp ws we ≤
      heapDecreaseKeyFixedCost s wc' wp' ws' we' := by
  unfold heapDecreaseKeyFixedCost
  have h1 : costCell (slotBits s wc wp ws) ≤ costCell (slotBits s wc' wp' ws') :=
    costCell_mono (slotBits_mono (s := s) hc hp hs)
  have h2 := heapKeyCompareCost_mono hp hs he
  omega

lemma heapDecreaseKeyCostBound_mono {s wc wp ws we wc' wp' ws' we' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapDecreaseKeyCostBound s wc wp ws we ≤
      heapDecreaseKeyCostBound s wc' wp' ws' we' := by
  unfold heapDecreaseKeyCostBound
  have h1 := heapDecreaseKeyFixedCost_mono (s := s) hc hp hs he
  have h2 := heapLevelCost_mono (s := s) hp hs he
  exact Nat.add_le_add (Nat.add_le_add h1 (le_refl _)) (Nat.mul_le_mul_left _ h2)

lemma heapRootInsertCost_mono {s wc wp ws wc' wp' ws' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') :
    heapRootInsertCost s wc wp ws ≤ heapRootInsertCost s wc' wp' ws' := by
  unfold heapRootInsertCost
  have h1 : costCell (slotBits s wc wp ws) ≤ costCell (slotBits s wc' wp' ws') :=
    costCell_mono (slotBits_mono (s := s) hc hp hs)
  omega

lemma heapExtractMinBoundCost_mono {s wc wp ws we wc' wp' ws' we' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    heapExtractMinBoundCost s wc wp ws we ≤
      heapExtractMinBoundCost s wc' wp' ws' we' := by
  unfold heapExtractMinBoundCost
  have h1 := heapExtractMinFixedCost_mono (s := s) hc hp hs
  have h2 := heapDownLevelMaxCost_mono (s := s) hp hs he
  have hmul : heapIndexWidth s * heapDownLevelMaxCost s wp ws we ≤
      heapIndexWidth s * heapDownLevelMaxCost s wp' ws' we' :=
    Nat.mul_le_mul_left _ h2
  omega

lemma step1DijkstraBitOpsModel_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' cardR : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    step1DijkstraBitOpsModel MD s wc wG wD wp ws we cardR ≤
      step1DijkstraBitOpsModel MD s wc' wG' wD' wp' ws' we' cardR := by
  unfold step1DijkstraBitOpsModel
  have h0 := heapRootInsertCost_mono (s := s) hc hp hs
  have hE := heapExtractMinBoundCost_mono (s := s) hc hp hs he
  have hR : tableLookupCost s + relaxEvalCost MD s wc wG wD wp ws we +
        heapDecreaseKeyCostBound s wc wp ws we ≤
      tableLookupCost s + relaxEvalCost MD s wc' wG' wD' wp' ws' we' +
        heapDecreaseKeyCostBound s wc' wp' ws' we' := by
    have h1 := relaxEvalCost_mono MD (s := s) hc hg hd hp hs he
    have h2 := heapDecreaseKeyCostBound_mono (s := s) hc hp hs he
    omega
  exact Nat.add_le_add (Nat.add_le_add h0 (Nat.mul_le_mul_left _ hE))
    (Nat.mul_le_mul_left _ hR)

lemma mvCandidateCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    mvCandidateCost MD s wc wG wD wp ws we ≤
      mvCandidateCost MD s wc' wG' wD' wp' ws' we' := by
  unfold mvCandidateCost
  have h1 := quadFormCost_mono MD (s := s) hc hg
  have h2 := quadFormCost_mono MD (s := s) hc hd
  have h3 := keyCombineCost_mono MD hp hs he
  have h4 := heapKeyCompareCost_mono hp hs he
  have h5 : s * costCompare wc ≤ s * costCompare wc' :=
    Nat.mul_le_mul_left s (costCompare_mono hc)
  omega

lemma mvPairCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    mvPairCost MD s wc wG wD wp ws we ≤
      mvPairCost MD s wc' wG' wD' wp' ws' we' := by
  unfold mvPairCost
  have h1 := innerProductCost_mono MD (s := s) hc hc hg
  have h2 := innerProductCost_mono MD (s := s) hc hc hd
  have h3 : s * (costCompare wc + costAdd wc) ≤
      s * (costCompare wc' + costAdd wc') :=
    Nat.mul_le_mul_left s (Nat.add_le_add (costCompare_mono hc) (costAdd_mono hc))
  have h4 := keyCombineCost_mono MD hp hs he
  have h5 := heapKeyCompareCost_mono hp hs he
  omega

lemma mvLevelCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    mvLevelCost MD s wc wG wD wp ws we ≤
      mvLevelCost MD s wc' wG' wD' wp' ws' we' := by
  unfold mvLevelCost
  have h1 := mvCandidateCost_mono MD (s := s) hc hg hd hp hs he
  have h2 := mvPairCost_mono MD (s := s) hc hg hd hp hs he
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

lemma mvTotalBitOpsModel_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    mvTotalBitOpsModel MD s wc wG wD wp ws we ≤
      mvTotalBitOpsModel MD s wc' wG' wD' wp' ws' we' := by
  unfold mvTotalBitOpsModel
  exact Nat.mul_le_mul_left s (mvLevelCost_mono MD (s := s) hc hg hd hp hs he)

lemma anchorEntryCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    anchorEntryCost MD s wc wG wD wp ws we ≤
      anchorEntryCost MD s wc' wG' wD' wp' ws' we' := by
  unfold anchorEntryCost
  have h0 : costCell (slotBits s wc wp ws) ≤ costCell (slotBits s wc' wp' ws') :=
    costCell_mono (slotBits_mono (s := s) hc hp hs)
  have h1 : s * costCell wc ≤ s * costCell wc' :=
    Nat.mul_le_mul_left s (costCell_mono hc)
  have h2 := quadFormCost_mono MD (s := s) hc hg
  have h3 := quadFormCost_mono MD (s := s) hc hd
  have h4 := keyCombineCost_mono MD hp hs he
  have h5 := heapKeyCompareCost_mono hp hs he
  have h6 : s * costCompare wc ≤ s * costCompare wc' :=
    Nat.mul_le_mul_left s (costCompare_mono hc)
  omega

lemma step2AnchorBitOpsModel_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    step2AnchorBitOpsModel MD s wc wG wD wp ws we ≤
      step2AnchorBitOpsModel MD s wc' wG' wD' wp' ws' we' := by
  unfold step2AnchorBitOpsModel
  exact Nat.mul_le_mul_left _ (anchorEntryCost_mono MD (s := s) hc hg hd hp hs he)

lemma prunedPairCost_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' Lq : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    prunedPairCost MD s wc wG wD wp ws we Lq ≤
      prunedPairCost MD s wc' wG' wD' wp' ws' we' Lq := by
  unfold prunedPairCost
  have h1 : s * (mulCost MD wc (Lq + 2) + costAdd (wc + Lq + 2)) ≤
      s * (mulCost MD wc' (Lq + 2) + costAdd (wc' + Lq + 2)) := by
    have a : mulCost MD wc (Lq + 2) ≤ mulCost MD wc' (Lq + 2) :=
      mulCost_mono (MD := MD) hc (le_refl _)
    have b : costAdd (wc + Lq + 2) ≤ costAdd (wc' + Lq + 2) :=
      costAdd_mono (by omega)
    exact Nat.mul_le_mul_left s (Nat.add_le_add a b)
  have h2 := quadFormCost_mono MD (s := s)
    (show wc + Lq + 2 ≤ wc' + Lq + 2 by omega) hg
  have h3 := quadFormCost_mono MD (s := s)
    (show wc + Lq + 2 ≤ wc' + Lq + 2 by omega) hd
  have h4 := keyCombineCost_mono MD hp hs he
  have h5 := heapKeyCompareCost_mono hp hs he
  have h6 : costCell (slotBits s wc wp ws) ≤ costCell (slotBits s wc' wp' ws') :=
    costCell_mono (slotBits_mono (s := s) hc hp hs)
  omega

lemma step3Mod2BitOpsModel_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' Lq : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    step3Mod2BitOpsModel MD s wc wG wD wp ws we Lq ≤
      step3Mod2BitOpsModel MD s wc' wG' wD' wp' ws' we' Lq := by
  unfold step3Mod2BitOpsModel
  exact Nat.mul_le_mul_left _ (prunedPairCost_mono MD (s := s) (Lq := Lq) hc hg hd hp hs he)

lemma step4Mod4BitOpsModel_mono (MD : MulCostModel)
    {s wc wc' wG wG' wD wD' wp wp' ws ws' we we' Lq : ℕ}
    (hc : wc ≤ wc') (hg : wG ≤ wG') (hd : wD ≤ wD')
    (hp : wp ≤ wp') (hs : ws ≤ ws') (he : we ≤ we') :
    step4Mod4BitOpsModel MD s wc wG wD wp ws we Lq ≤
      step4Mod4BitOpsModel MD s wc' wG' wD' wp' ws' we' Lq := by
  unfold step4Mod4BitOpsModel
  have h1 := prunedPairCost_mono MD (s := s) (Lq := Lq) hc hg hd hp hs he
  have h2 := costCell_mono (slotBits_mono (s := s) hc hp hs)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-! ## Uniform bit-cost budgets -/

/-- Unit bit budget `(s+1)^2 * M(16*W+8)`. -/
def unitBudget (MD : MulCostModel) (s W : ℕ) : ℕ :=
  (s + 1) ^ 2 * MD.M (16 * W + 8)

/-- Stage bit budget `256 * (s+1)^2 * M(16*W+8)`. -/
def stageBudget (MD : MulCostModel) (s W : ℕ) : ℕ :=
  256 * unitBudget MD s W

lemma MW_ge_one (MD : MulCostModel) (W : ℕ) : 1 ≤ MD.M (16 * W + 8) :=
  le_trans (by omega : 1 ≤ 16 * W + 8) (MD.ge_self (16 * W + 8))

lemma W_le_MW (MD : MulCostModel) (W : ℕ) : W ≤ MD.M (16 * W + 8) :=
  le_trans (by omega : W ≤ 16 * W + 8) (MD.ge_self (16 * W + 8))

lemma MW_le_unitBudget (MD : MulCostModel) (s W : ℕ) :
    MD.M (16 * W + 8) ≤ unitBudget MD s W := by
  unfold unitBudget
  have hsq : 1 ≤ (s + 1) ^ 2 := by
    have hpos : 0 < (s + 1) ^ 2 := by positivity
    omega
  simpa using Nat.mul_le_mul_right (MD.M (16 * W + 8)) hsq

lemma unitBudget_ge_one (MD : MulCostModel) (s W : ℕ) :
    1 ≤ unitBudget MD s W :=
  le_trans (MW_ge_one MD W) (MW_le_unitBudget MD s W)

lemma succ_le_unitBudget (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    s + 1 ≤ unitBudget MD s W :=
  le_trans hsW (le_trans (W_le_MW MD W) (MW_le_unitBudget MD s W))

lemma succ_mul_W_le_unitBudget (MD : MulCostModel) (s W : ℕ) :
    (s + 1) * W ≤ unitBudget MD s W := by
  unfold unitBudget
  have h1 : (s + 1) * W ≤ (s + 1) * MD.M (16 * W + 8) :=
    Nat.mul_le_mul_left (s + 1) (W_le_MW MD W)
  have hle : s + 1 ≤ (s + 1) ^ 2 := by
    calc s + 1 = (s + 1) * 1 := (mul_one _).symm
      _ ≤ (s + 1) * (s + 1) :=
          Nat.mul_le_mul_left (s + 1) (Nat.succ_le_succ (Nat.zero_le s))
      _ = (s + 1) ^ 2 := by ring
  have h2 : (s + 1) * MD.M (16 * W + 8) ≤
      (s + 1) ^ 2 * MD.M (16 * W + 8) :=
    Nat.mul_le_mul_right (MD.M (16 * W + 8)) hle
  exact le_trans h1 h2

lemma succ_mul_MW_le_unitBudget (MD : MulCostModel) (s W : ℕ) :
    (s + 1) * MD.M (16 * W + 8) ≤ unitBudget MD s W := by
  unfold unitBudget
  have hle : s + 1 ≤ (s + 1) ^ 2 := by
    calc s + 1 = (s + 1) * 1 := (mul_one _).symm
      _ ≤ (s + 1) * (s + 1) :=
          Nat.mul_le_mul_left (s + 1) (Nat.succ_le_succ (Nat.zero_le s))
      _ = (s + 1) ^ 2 := by ring
  exact Nat.mul_le_mul_right (MD.M (16 * W + 8)) hle

lemma tableLookupCost_le_unitBudget (MD : MulCostModel) (s W : ℕ) :
    tableLookupCost s ≤ 12 * unitBudget MD s W := by
  calc tableLookupCost s ≤ 12 * (s + 1) ^ 2 := tableLookupCost_le s
    _ = 12 * ((s + 1) ^ 2 * 1) := by ring
    _ ≤ 12 * ((s + 1) ^ 2 * MD.M (16 * W + 8)) :=
        Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left ((s + 1) ^ 2) (MW_ge_one MD W))
    _ = 12 * unitBudget MD s W := by unfold unitBudget; ring

lemma quadFormCost_uniform_le (MD : MulCostModel) (s W : ℕ) :
    quadFormCost MD s W W ≤ 3 * unitBudget MD s W := by
  unfold quadFormCost
  have h1 : mulCost MD W W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h2 : mulCost MD (W + W) W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h3 : costAdd (2 * W + W) ≤ MD.M (16 * W + 8) :=
    le_trans (by unfold costAdd; omega) (MD.ge_self _)
  have hsum : mulCost MD W W + mulCost MD (W + W) W + costAdd (2 * W + W)
      ≤ 3 * MD.M (16 * W + 8) := by omega
  have hs2 : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ s) 2
  calc s ^ 2 * (mulCost MD W W + mulCost MD (W + W) W + costAdd (2 * W + W))
      ≤ s ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (s + 1) ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_right _ hs2
    _ = 3 * unitBudget MD s W := by unfold unitBudget; ring

lemma quadFormCost_shifted_uniform_le (MD : MulCostModel) (s W Lq : ℕ) (hLq : Lq ≤ W) :
    quadFormCost MD s (W + Lq + 2) W ≤ 3 * unitBudget MD s W := by
  unfold quadFormCost
  have h1 : mulCost MD (W + Lq + 2) W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h2 : mulCost MD ((W + Lq + 2) + W) (W + Lq + 2) ≤ MD.M (16 * W + 8) :=
    MD.mono (by omega)
  have h3 : costAdd (2 * (W + Lq + 2) + W) ≤ MD.M (16 * W + 8) :=
    le_trans (by unfold costAdd; omega) (MD.ge_self _)
  have hsum : mulCost MD (W + Lq + 2) W +
      mulCost MD ((W + Lq + 2) + W) (W + Lq + 2) +
      costAdd (2 * (W + Lq + 2) + W) ≤ 3 * MD.M (16 * W + 8) := by omega
  have hs2 : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ s) 2
  calc s ^ 2 * (mulCost MD (W + Lq + 2) W +
        mulCost MD ((W + Lq + 2) + W) (W + Lq + 2) +
        costAdd (2 * (W + Lq + 2) + W))
      ≤ s ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (s + 1) ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_right _ hs2
    _ = 3 * unitBudget MD s W := by unfold unitBudget; ring

lemma innerProductCost_uniform_le (MD : MulCostModel) (s W : ℕ) :
    innerProductCost MD s W W W ≤ 3 * unitBudget MD s W := by
  unfold innerProductCost
  have h1 : mulCost MD W W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h2 : mulCost MD (W + W) W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h3 : costAdd (W + W + W) ≤ MD.M (16 * W + 8) :=
    le_trans (by unfold costAdd; omega) (MD.ge_self _)
  have hsum : mulCost MD W W + mulCost MD (W + W) W + costAdd (W + W + W)
      ≤ 3 * MD.M (16 * W + 8) := by omega
  have hs2 : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ s) 2
  calc s ^ 2 * (mulCost MD W W + mulCost MD (W + W) W + costAdd (W + W + W))
      ≤ s ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (s + 1) ^ 2 * (3 * MD.M (16 * W + 8)) := Nat.mul_le_mul_right _ hs2
    _ = 3 * unitBudget MD s W := by unfold unitBudget; ring

lemma keyCombineCost_uniform_le (MD : MulCostModel) (s W : ℕ) :
    keyCombineCost MD W W W ≤ 2 * unitBudget MD s W := by
  unfold keyCombineCost
  have h1 : mulCost MD W W ≤ MD.M (16 * W + 8) := MD.mono (by omega)
  have h2 : costAdd (W + W + W) ≤ MD.M (16 * W + 8) :=
    le_trans (by unfold costAdd; omega) (MD.ge_self _)
  calc mulCost MD W W + costAdd (W + W + W)
      ≤ 2 * MD.M (16 * W + 8) := by omega
    _ ≤ 2 * unitBudget MD s W := Nat.mul_le_mul_left 2 (MW_le_unitBudget MD s W)

lemma heapKeyCompareCost_uniform_le_MW (MD : MulCostModel) (W : ℕ) :
    heapKeyCompareCost W W W ≤ 3 * MD.M (16 * W + 8) := by
  unfold heapKeyCompareCost
  calc W + W + W = 3 * W := by ring
    _ ≤ 3 * MD.M (16 * W + 8) := Nat.mul_le_mul_left 3 (W_le_MW MD W)

lemma heapSwapCost_eq (s : ℕ) : heapSwapCost s = 14 * (s + 1) := by
  unfold heapSwapCost costCell costSwap heapIndexWidth
  ring

lemma heapSwapCost_uniform_le_MW (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    heapSwapCost s ≤ 14 * MD.M (16 * W + 8) := by
  rw [heapSwapCost_eq]
  calc 14 * (s + 1) ≤ 14 * W := Nat.mul_le_mul_left 14 hsW
    _ ≤ 14 * MD.M (16 * W + 8) := Nat.mul_le_mul_left 14 (W_le_MW MD W)

lemma costCell_heapIndexWidth_eq (s : ℕ) :
    costCell (heapIndexWidth s) = 2 * (s + 1) := by
  unfold costCell heapIndexWidth
  ring

lemma heapLevelCost_uniform_le_MW (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    heapLevelCost s W W W ≤ 21 * MD.M (16 * W + 8) := by
  unfold heapLevelCost
  have h1 : heapKeyCompareCost W W W ≤ 3 * MD.M (16 * W + 8) :=
    heapKeyCompareCost_uniform_le_MW MD W
  have h2 : 2 * costCell (heapIndexWidth s) ≤ 4 * MD.M (16 * W + 8) := by
    rw [costCell_heapIndexWidth_eq]
    calc 2 * (2 * (s + 1)) = 4 * (s + 1) := by ring
      _ ≤ 4 * W := Nat.mul_le_mul_left 4 hsW
      _ ≤ 4 * MD.M (16 * W + 8) := Nat.mul_le_mul_left 4 (W_le_MW MD W)
  have h3 : heapSwapCost s ≤ 14 * MD.M (16 * W + 8) :=
    heapSwapCost_uniform_le_MW MD s W hsW
  omega

lemma heapDownLevelMaxCost_uniform_le_MW (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    heapDownLevelMaxCost s W W W ≤ 24 * MD.M (16 * W + 8) := by
  unfold heapDownLevelMaxCost
  have h1 : 2 * heapKeyCompareCost W W W ≤ 6 * MD.M (16 * W + 8) := by
    have := heapKeyCompareCost_uniform_le_MW MD W
    omega
  have h2 : 2 * costCell (heapIndexWidth s) ≤ 4 * MD.M (16 * W + 8) := by
    rw [costCell_heapIndexWidth_eq]
    calc 2 * (2 * (s + 1)) = 4 * (s + 1) := by ring
      _ ≤ 4 * W := Nat.mul_le_mul_left 4 hsW
      _ ≤ 4 * MD.M (16 * W + 8) := Nat.mul_le_mul_left 4 (W_le_MW MD W)
  have h3 : heapSwapCost s ≤ 14 * MD.M (16 * W + 8) :=
    heapSwapCost_uniform_le_MW MD s W hsW
  omega

lemma add_five_le_six_succ_sq (s : ℕ) : s + 5 ≤ 6 * (s + 1) ^ 2 := by
  have hpos : 0 < (s + 1) ^ 2 := by positivity
  have h1 : s + 1 ≤ (s + 1) ^ 2 := by
    calc s + 1 = (s + 1) * 1 := (mul_one _).symm
      _ ≤ (s + 1) * (s + 1) :=
          Nat.mul_le_mul_left (s + 1) (Nat.succ_le_succ (Nat.zero_le s))
      _ = (s + 1) ^ 2 := by ring
  omega

lemma slotBits_uniform_le_MW (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    slotBits s W W W ≤ 6 * unitBudget MD s W := by
  unfold slotBits
  have hlin : 2 * s + 3 ≤ 3 * W := by
    have h1 : 2 * s + 3 ≤ 3 * (s + 1) := by omega
    have h2 : 3 * (s + 1) ≤ 3 * W := Nat.mul_le_mul_left 3 hsW
    omega
  have hmain : s * W + W + W + 1 + 1 + (2 * s + 1) ≤ (s + 5) * W := by
    have hEq : s * W + W + W + 1 + 1 + (2 * s + 1) = s * W + 2 * W + (2 * s + 3) := by
      ring
    rw [hEq]
    calc s * W + 2 * W + (2 * s + 3)
        ≤ s * W + 2 * W + 3 * W := Nat.add_le_add_left hlin _
      _ = (s + 5) * W := by ring
  have h5 : (s + 5) * W ≤ (6 * (s + 1) ^ 2) * W :=
    Nat.mul_le_mul_right W (add_five_le_six_succ_sq s)
  have h6 : (6 * (s + 1) ^ 2) * W ≤ (6 * (s + 1) ^ 2) * MD.M (16 * W + 8) :=
    Nat.mul_le_mul_left _ (W_le_MW MD W)
  calc s * W + W + W + 1 + 1 + (2 * s + 1)
      ≤ (s + 5) * W := hmain
    _ ≤ (6 * (s + 1) ^ 2) * W := h5
    _ ≤ (6 * (s + 1) ^ 2) * MD.M (16 * W + 8) := h6
    _ = 6 * unitBudget MD s W := by unfold unitBudget; ring

lemma costCell_slotBits_uniform_le (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    costCell (slotBits s W W W) ≤ 7 * unitBudget MD s W := by
  have h := slotBits_uniform_le_MW MD s W hsW
  have hB := unitBudget_ge_one MD s W
  unfold costCell
  calc slotBits s W W W + 1 ≤ 6 * unitBudget MD s W + 1 := Nat.add_le_add_right h 1
    _ ≤ 6 * unitBudget MD s W + unitBudget MD s W := Nat.add_le_add_left hB _
    _ = 7 * unitBudget MD s W := by ring

lemma heapExtractMinFixedCost_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    heapExtractMinFixedCost s W W W ≤ 21 * unitBudget MD s W := by
  unfold heapExtractMinFixedCost
  have h1 := costCell_slotBits_uniform_le MD s W hsW
  have hB := unitBudget_ge_one MD s W
  have h2 : 3 * costCell (heapIndexWidth s) ≤ 6 * unitBudget MD s W := by
    rw [costCell_heapIndexWidth_eq]
    calc 3 * (2 * (s + 1)) = 6 * (s + 1) := by ring
      _ ≤ 6 * unitBudget MD s W := Nat.mul_le_mul_left 6 (succ_le_unitBudget MD s W hsW)
  omega

lemma heapExtractMinBoundCost_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    heapExtractMinBoundCost s W W W W ≤ 81 * unitBudget MD s W := by
  unfold heapExtractMinBoundCost
  have htab := tableLookupCost_le_unitBudget MD s W
  have hfix := heapExtractMinFixedCost_uniform_le MD s W hsW
  have hdown := heapDownLevelMaxCost_uniform_le_MW MD s W hsW
  have hmul : heapIndexWidth s * heapDownLevelMaxCost s W W W
      ≤ 48 * unitBudget MD s W := by
    unfold heapIndexWidth
    calc (2 * s + 1) * heapDownLevelMaxCost s W W W
        ≤ (2 * (s + 1)) * (24 * MD.M (16 * W + 8)) :=
          Nat.mul_le_mul (by omega) hdown
      _ = 48 * ((s + 1) * MD.M (16 * W + 8)) := by ring
      _ ≤ 48 * unitBudget MD s W := Nat.mul_le_mul_left 48 (succ_mul_MW_le_unitBudget MD s W)
  omega

lemma heapRootInsertCost_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    heapRootInsertCost s W W W ≤ 21 * unitBudget MD s W := by
  unfold heapRootInsertCost
  have htab := tableLookupCost_le_unitBudget MD s W
  have hcell := costCell_slotBits_uniform_le MD s W hsW
  have hcw : costCell (heapIndexWidth s) ≤ 2 * unitBudget MD s W := by
    rw [costCell_heapIndexWidth_eq]
    calc 2 * (s + 1) = 1 * (2 * (s + 1)) := by rw [one_mul]
      _ ≤ 2 * (s + 1) := by rw [one_mul]
      _ ≤ 2 * unitBudget MD s W := Nat.mul_le_mul_left 2 (succ_le_unitBudget MD s W hsW)
  omega

lemma heapDecreaseKeyCostBound_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    heapDecreaseKeyCostBound s W W W W ≤ 72 * unitBudget MD s W := by
  unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
  have htab := tableLookupCost_le_unitBudget MD s W
  have hcell := costCell_slotBits_uniform_le MD s W hsW
  have hkeyMW := heapKeyCompareCost_uniform_le_MW MD W
  have hkey : heapKeyCompareCost W W W ≤ 3 * unitBudget MD s W :=
    le_trans hkeyMW (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  have hcell2 : 2 * costCell (heapIndexWidth s) ≤ 4 * unitBudget MD s W := by
    rw [costCell_heapIndexWidth_eq]
    calc 2 * (2 * (s + 1)) = 4 * (s + 1) := by ring
      _ ≤ 4 * unitBudget MD s W := Nat.mul_le_mul_left 4 (succ_le_unitBudget MD s W hsW)
  have hlevMW := heapLevelCost_uniform_le_MW MD s W hsW
  have hmul : heapIndexWidth s * heapLevelCost s W W W ≤ 42 * unitBudget MD s W := by
    unfold heapIndexWidth
    calc (2 * s + 1) * heapLevelCost s W W W
        ≤ (2 * (s + 1)) * (21 * MD.M (16 * W + 8)) :=
          Nat.mul_le_mul (by omega) hlevMW
      _ = 42 * ((s + 1) * MD.M (16 * W + 8)) := by ring
      _ ≤ 42 * unitBudget MD s W := Nat.mul_le_mul_left 42 (succ_mul_MW_le_unitBudget MD s W)
  omega

lemma relaxEvalCost_uniform_le (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    relaxEvalCost MD s W W W W W W ≤ 15 * unitBudget MD s W := by
  unfold relaxEvalCost
  have hv : s * (costAdd W + costCell W) ≤ 4 * unitBudget MD s W := by
    have hEq : costAdd W + costCell W = 2 * W + 2 := by
      unfold costAdd costCell; ring
    rw [hEq]
    have hEq2 : s * (2 * W + 2) = 2 * (s * W) + 2 * s := by ring
    rw [hEq2]
    have hsw : s * W ≤ unitBudget MD s W :=
      le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
        (succ_mul_W_le_unitBudget MD s W)
    have hsB : s ≤ unitBudget MD s W :=
      le_trans (Nat.le_succ s) (succ_le_unitBudget MD s W hsW)
    omega
  have hq1 := quadFormCost_uniform_le MD s W
  have hq2 := quadFormCost_uniform_le MD s W
  have hk := keyCombineCost_uniform_le MD s W
  have hcmp := le_trans (heapKeyCompareCost_uniform_le_MW MD W)
    (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  omega

lemma anchorEntryCost_uniform_le (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    anchorEntryCost MD s W W W W W W ≤ 48 * unitBudget MD s W := by
  unfold anchorEntryCost
  have htab := tableLookupCost_le_unitBudget MD s W
  have htabB : tableLookupCost s ≤ 12 * unitBudget MD s W := htab
  have h1 : s * costCell W ≤ 2 * unitBudget MD s W := by
    have hEq : costCell W = W + 1 := rfl
    rw [hEq]
    have hEq2 : s * (W + 1) = s * W + s := by ring
    rw [hEq2]
    have hsw : s * W ≤ unitBudget MD s W :=
      le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
        (succ_mul_W_le_unitBudget MD s W)
    have hsB : s ≤ unitBudget MD s W :=
      le_trans (Nat.le_succ s) (succ_le_unitBudget MD s W hsW)
    omega
  have hq1 := quadFormCost_uniform_le MD s W
  have hq2 := quadFormCost_uniform_le MD s W
  have hk := keyCombineCost_uniform_le MD s W
  have hcmp := le_trans (heapKeyCompareCost_uniform_le_MW MD W)
    (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  have hlex : s * costCompare W ≤ unitBudget MD s W := by
    unfold costCompare
    exact le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
      (succ_mul_W_le_unitBudget MD s W)
  have hwrite := costCell_slotBits_uniform_le MD s W hsW
  omega

lemma prunedPairCost_uniform_le (MD : MulCostModel) (s W Lq : ℕ)
    (hsW : s + 1 ≤ W) (hLq : Lq ≤ W) (hW1 : 1 ≤ W) :
    prunedPairCost MD s W W W W W W Lq ≤ 48 * unitBudget MD s W := by
  unfold prunedPairCost
  have hmul : mulCost MD W (Lq + 2) ≤ MD.M (16 * W + 8) :=
    MD.mono (by omega)
  have hadd : costAdd (W + Lq + 2) ≤ 5 * W := by
    unfold costAdd
    omega
  have hv1 : s * mulCost MD W (Lq + 2) ≤ unitBudget MD s W := by
    calc s * mulCost MD W (Lq + 2)
        ≤ s * MD.M (16 * W + 8) := Nat.mul_le_mul_left s hmul
      _ ≤ (s + 1) * MD.M (16 * W + 8) :=
          Nat.mul_le_mul_right _ (Nat.le_succ s)
      _ ≤ unitBudget MD s W := succ_mul_MW_le_unitBudget MD s W
  have hv2 : s * costAdd (W + Lq + 2) ≤ 5 * unitBudget MD s W := by
    calc s * costAdd (W + Lq + 2)
        ≤ s * (5 * W) := Nat.mul_le_mul_left s hadd
      _ = 5 * (s * W) := by ring
      _ ≤ 5 * unitBudget MD s W :=
          Nat.mul_le_mul_left 5 (le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
            (succ_mul_W_le_unitBudget MD s W))
  have hq1 := quadFormCost_shifted_uniform_le MD s W Lq hLq
  have hq2 := quadFormCost_shifted_uniform_le MD s W Lq hLq
  have hk := keyCombineCost_uniform_le MD s W
  have hcmp := le_trans (heapKeyCompareCost_uniform_le_MW MD W)
    (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  have htab := tableLookupCost_le_unitBudget MD s W
  have hwrite := costCell_slotBits_uniform_le MD s W hsW
  have hdist : s * (mulCost MD W (Lq + 2) + costAdd (W + Lq + 2)) =
      s * mulCost MD W (Lq + 2) + s * costAdd (W + Lq + 2) :=
    Nat.mul_add _ _ _
  rw [hdist]
  omega

lemma mvCandidateCost_uniform_le (MD : MulCostModel) (s W : ℕ) :
    mvCandidateCost MD s W W W W W W ≤ 32 * unitBudget MD s W := by
  unfold mvCandidateCost
  have htab := tableLookupCost_le_unitBudget MD s W
  have hq1 := quadFormCost_uniform_le MD s W
  have hq2 := quadFormCost_uniform_le MD s W
  have hk := keyCombineCost_uniform_le MD s W
  have hcmp := le_trans (heapKeyCompareCost_uniform_le_MW MD W)
    (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  have hlex : s * costCompare W ≤ unitBudget MD s W := by
    unfold costCompare
    exact le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
      (succ_mul_W_le_unitBudget MD s W)
  omega

lemma mvPairCost_uniform_le (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    mvPairCost MD s W W W W W W ≤ 20 * unitBudget MD s W := by
  unfold mvPairCost
  have h1 := innerProductCost_uniform_le MD s W
  have h2 := innerProductCost_uniform_le MD s W
  have hvec : s * (costCompare W + costAdd W) ≤ 3 * unitBudget MD s W := by
    have hEq : costCompare W + costAdd W = 2 * W + 1 := by
      unfold costCompare costAdd; ring
    rw [hEq]
    have hEq2 : s * (2 * W + 1) = 2 * (s * W) + s := by ring
    rw [hEq2]
    have hsw : s * W ≤ unitBudget MD s W :=
      le_trans (Nat.mul_le_mul_right W (Nat.le_succ s))
        (succ_mul_W_le_unitBudget MD s W)
    have hsB : s ≤ unitBudget MD s W :=
      le_trans (Nat.le_succ s) (succ_le_unitBudget MD s W hsW)
    omega
  have hk := keyCombineCost_uniform_le MD s W
  have hcmp := le_trans (heapKeyCompareCost_uniform_le_MW MD W)
    (Nat.mul_le_mul_left 3 (MW_le_unitBudget MD s W))
  omega

/-! ## Exponential domination and pruned-pair counts -/

lemma two_mul_two_pow_le_three_pow (k : ℕ) :
    2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hpow2 : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, mul_comm]
      have hpow3 : (3 : ℕ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, mul_comm]
      calc 2 * 2 ^ (k + 1 + 2)
          = 2 * (2 * 2 ^ (k + 2)) := by rw [hpow2]
        _ ≤ 2 * 3 ^ (k + 2) := Nat.mul_le_mul_left 2 ih
        _ ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 3 ^ (k + 1 + 2) := hpow3.symm

lemma mul_two_pow_le_three_pow (k : ℕ) :
    (k + 2) * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have htwo := two_mul_two_pow_le_three_pow k
      have hpow2 : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, mul_comm]
      have hpow3 : (3 : ℕ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, mul_comm]
      calc (k + 1 + 2) * 2 ^ (k + 1 + 2)
          = 2 * ((k + 2) * 2 ^ (k + 2)) + 2 * 2 ^ (k + 2) := by
              rw [hpow2]; ring
        _ ≤ 2 * 3 ^ (k + 2) + 3 ^ (k + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 ih) htwo
        _ = 3 * 3 ^ (k + 2) := by ring
        _ = 3 ^ (k + 1 + 2) := hpow3.symm

lemma mul_two_pow_le_three_pow_all (s : ℕ) : s * 2 ^ s ≤ 3 ^ s := by
  rcases s with _ | _ | k
  · norm_num
  · norm_num
  · exact mul_two_pow_le_three_pow k

lemma mul_four_pow_le_six_pow (s : ℕ) : s * 4 ^ s ≤ 6 ^ s := by
  have h4 : (4 : ℕ) ^ s = 2 ^ s * 2 ^ s := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have h6 : (6 : ℕ) ^ s = 2 ^ s * 3 ^ s := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  rw [h4, h6]
  calc s * (2 ^ s * 2 ^ s) = (s * 2 ^ s) * 2 ^ s := by ring
    _ ≤ 3 ^ s * 2 ^ s :=
        Nat.mul_le_mul_right (2 ^ s) (mul_two_pow_le_three_pow_all s)
    _ = 2 ^ s * 3 ^ s := by ring

lemma three_pow_le_six_pow (s : ℕ) : 3 ^ s ≤ 6 ^ s :=
  Nat.pow_le_pow_left (by norm_num : (3 : ℕ) ≤ 6) s

lemma four_pow_le_six_pow (s : ℕ) : 4 ^ s ≤ 6 ^ s :=
  Nat.pow_le_pow_left (by norm_num : (4 : ℕ) ≤ 6) s

lemma prunedPairCount_le_six_pow (s : ℕ) : prunedPairCount s ≤ 6 ^ s := by
  unfold prunedPairCount
  have h26 : 2 ^ s ≤ 6 ^ s := Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 6) s
  have hsum : 6 ^ s + 2 ^ s ≤ 6 ^ s + 6 ^ s := Nat.add_le_add_left h26 _
  have hdiv : (6 ^ s + 2 ^ s) / 2 ≤ (6 ^ s + 6 ^ s) / 2 :=
    Nat.div_le_div_right hsum
  have hEq : (6 ^ s + 6 ^ s) / 2 = 6 ^ s := by
    have h2 : 6 ^ s + 6 ^ s = 2 * 6 ^ s := by ring
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  omega

/-! ## Uniform stage bounds -/

lemma mvLevelCost_uniform_le (MD : MulCostModel) (s W : ℕ) (hsW : s + 1 ≤ W) :
    mvLevelCost MD s W W W W W W ≤ 52 * 4 ^ s * unitBudget MD s W := by
  unfold mvLevelCost
  have hcand := mvCandidateCost_uniform_le MD s W
  have hpair := mvPairCost_uniform_le MD s W hsW
  have h2 : 2 ^ s * mvCandidateCost MD s W W W W W W
      ≤ 4 ^ s * (32 * unitBudget MD s W) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 4) s) hcand
  have h4 : 4 ^ s * mvPairCost MD s W W W W W W
      ≤ 4 ^ s * (20 * unitBudget MD s W) :=
    Nat.mul_le_mul_left (4 ^ s) hpair
  calc 2 ^ s * mvCandidateCost MD s W W W W W W +
        4 ^ s * mvPairCost MD s W W W W W W
      ≤ 4 ^ s * (32 * unitBudget MD s W) +
          4 ^ s * (20 * unitBudget MD s W) := Nat.add_le_add h2 h4
    _ = 52 * 4 ^ s * unitBudget MD s W := by ring

lemma mvTotalBitOpsModel_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    mvTotalBitOpsModel MD s W W W W W W ≤ 52 * 6 ^ s * unitBudget MD s W := by
  unfold mvTotalBitOpsModel
  have hlev := mvLevelCost_uniform_le MD s W hsW
  calc s * mvLevelCost MD s W W W W W W
      ≤ s * (52 * 4 ^ s * unitBudget MD s W) := Nat.mul_le_mul_left s hlev
    _ = 52 * (s * 4 ^ s) * unitBudget MD s W := by ring
    _ ≤ 52 * 6 ^ s * unitBudget MD s W := by
        have h := mul_four_pow_le_six_pow s
        gcongr

lemma step1DijkstraBitOpsModel_uniform_le (MD : MulCostModel) (s W cardR : ℕ)
    (hsW : s + 1 ≤ W) (hcard : 3 ^ s * cardR < 2 * 6 ^ s) :
    step1DijkstraBitOpsModel MD s W W W W W W cardR
      ≤ 300 * 6 ^ s * unitBudget MD s W := by
  unfold step1DijkstraBitOpsModel
  have hroot := heapRootInsertCost_uniform_le MD s W hsW
  have hE := heapExtractMinBoundCost_uniform_le MD s W hsW
  have htab := tableLookupCost_le_unitBudget MD s W
  have hrelax := relaxEvalCost_uniform_le MD s W hsW
  have hdec := heapDecreaseKeyCostBound_uniform_le MD s W hsW
  have hR : tableLookupCost s + relaxEvalCost MD s W W W W W W +
      heapDecreaseKeyCostBound s W W W W ≤ 99 * unitBudget MD s W := by
    omega
  have h0 : heapRootInsertCost s W W W ≤ 21 * 6 ^ s * unitBudget MD s W := by
    calc heapRootInsertCost s W W W
        ≤ 21 * unitBudget MD s W := hroot
      _ = 21 * 1 * unitBudget MD s W := by ring
      _ ≤ 21 * 6 ^ s * unitBudget MD s W := by
          have hpow : 1 ≤ 6 ^ s := Nat.one_le_pow s 6 (by norm_num)
          gcongr
  have h1 : 3 ^ s * heapExtractMinBoundCost s W W W W
      ≤ 81 * 6 ^ s * unitBudget MD s W := by
    calc 3 ^ s * heapExtractMinBoundCost s W W W W
        ≤ 3 ^ s * (81 * unitBudget MD s W) := Nat.mul_le_mul_left _ hE
      _ = 81 * 3 ^ s * unitBudget MD s W := by ring
      _ ≤ 81 * 6 ^ s * unitBudget MD s W := by
          have h := three_pow_le_six_pow s
          gcongr
  have h2 : (3 ^ s * cardR) * (tableLookupCost s +
        relaxEvalCost MD s W W W W W W +
        heapDecreaseKeyCostBound s W W W W)
      ≤ 198 * 6 ^ s * unitBudget MD s W := by
    calc (3 ^ s * cardR) * (tableLookupCost s +
            relaxEvalCost MD s W W W W W W +
            heapDecreaseKeyCostBound s W W W W)
        ≤ (3 ^ s * cardR) * (99 * unitBudget MD s W) :=
          Nat.mul_le_mul_left _ hR
      _ = 99 * (3 ^ s * cardR) * unitBudget MD s W := by ring
      _ ≤ 99 * (2 * 6 ^ s) * unitBudget MD s W := by gcongr
      _ = 198 * 6 ^ s * unitBudget MD s W := by ring
  calc heapRootInsertCost s W W W +
        3 ^ s * heapExtractMinBoundCost s W W W W +
        (3 ^ s * cardR) * (tableLookupCost s +
          relaxEvalCost MD s W W W W W W +
          heapDecreaseKeyCostBound s W W W W)
      ≤ 21 * 6 ^ s * unitBudget MD s W +
          81 * 6 ^ s * unitBudget MD s W +
          198 * 6 ^ s * unitBudget MD s W :=
        Nat.add_le_add (Nat.add_le_add h0 h1) h2
    _ = 300 * 6 ^ s * unitBudget MD s W := by ring

lemma step2AnchorBitOpsModel_uniform_le (MD : MulCostModel) (s W : ℕ)
    (hsW : s + 1 ≤ W) :
    step2AnchorBitOpsModel MD s W W W W W W ≤ 48 * 6 ^ s * unitBudget MD s W := by
  unfold step2AnchorBitOpsModel
  have h := anchorEntryCost_uniform_le MD s W hsW
  calc 3 ^ s * anchorEntryCost MD s W W W W W W
      ≤ 3 ^ s * (48 * unitBudget MD s W) := Nat.mul_le_mul_left _ h
    _ = 48 * 3 ^ s * unitBudget MD s W := by ring
    _ ≤ 48 * 6 ^ s * unitBudget MD s W := by
        have h36 := three_pow_le_six_pow s
        gcongr

lemma step3Mod2BitOpsModel_uniform_le (MD : MulCostModel) (s W Lq : ℕ)
    (hsW : s + 1 ≤ W) (hLq : Lq ≤ W) (hW1 : 1 ≤ W) :
    step3Mod2BitOpsModel MD s W W W W W W Lq
      ≤ 48 * 6 ^ s * unitBudget MD s W := by
  unfold step3Mod2BitOpsModel
  have hpair := prunedPairCost_uniform_le MD s W Lq hsW hLq hW1
  have hpc := prunedPairCount_le_six_pow s
  calc prunedPairCount s * prunedPairCost MD s W W W W W W Lq
      ≤ 6 ^ s * (48 * unitBudget MD s W) :=
        Nat.mul_le_mul hpc hpair
    _ = 48 * 6 ^ s * unitBudget MD s W := by ring

lemma step4Mod4BitOpsModel_uniform_le (MD : MulCostModel) (s W Lq : ℕ)
    (hsW : s + 1 ≤ W) (hLq : Lq ≤ W) (hW1 : 1 ≤ W) :
    step4Mod4BitOpsModel MD s W W W W W W Lq
      ≤ 55 * 6 ^ s * unitBudget MD s W := by
  unfold step4Mod4BitOpsModel
  have hpair := prunedPairCost_uniform_le MD s W Lq hsW hLq hW1
  have hpc := prunedPairCount_le_six_pow s
  have h1 : prunedPairCount s * prunedPairCost MD s W W W W W W Lq
      ≤ 48 * 6 ^ s * unitBudget MD s W := by
    calc prunedPairCount s * prunedPairCost MD s W W W W W W Lq
        ≤ 6 ^ s * (48 * unitBudget MD s W) := Nat.mul_le_mul hpc hpair
      _ = 48 * 6 ^ s * unitBudget MD s W := by ring
  have hcell := costCell_slotBits_uniform_le MD s W hsW
  have h2 : 4 ^ s * costCell (slotBits s W W W)
      ≤ 7 * 6 ^ s * unitBudget MD s W := by
    calc 4 ^ s * costCell (slotBits s W W W)
        ≤ 4 ^ s * (7 * unitBudget MD s W) := Nat.mul_le_mul_left _ hcell
      _ = 7 * 4 ^ s * unitBudget MD s W := by ring
      _ ≤ 7 * 6 ^ s * unitBudget MD s W := by
          have h46 := four_pow_le_six_pow s
          gcongr
  calc prunedPairCount s * prunedPairCost MD s W W W W W W Lq +
        4 ^ s * costCell (slotBits s W W W)
      ≤ 48 * 6 ^ s * unitBudget MD s W +
          7 * 6 ^ s * unitBudget MD s W := Nat.add_le_add h1 h2
    _ = 55 * 6 ^ s * unitBudget MD s W := by ring

/-! ## Width parameter polynomial bounds -/

lemma le_sq_self : ∀ n : ℕ, n ≤ n ^ 2
  | 0 => by norm_num
  | n + 1 => by
      calc n + 1 = (n + 1) * 1 := (mul_one _).symm
        _ ≤ (n + 1) * (n + 1) :=
            Nat.mul_le_mul_left (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        _ = (n + 1) ^ 2 := by ring

lemma Npairs_add_one_le_two_succ_sq (s : ℕ) :
    Npairs s + 1 ≤ 2 * (s + 1) ^ 2 := by
  unfold Npairs
  have hdiv : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ 2
  have hmul : s * (s + 1) ≤ (s + 1) * (s + 1) :=
    Nat.mul_le_mul_right (s + 1) (Nat.le_succ s)
  have hsq : (s + 1) * (s + 1) = (s + 1) ^ 2 := by ring
  have hpos : 0 < (s + 1) ^ 2 := by positivity
  omega

lemma two_mul_add_six_add_three_le (Lq Lκ : ℕ) :
    2 * (Lq + Lκ + 6) + 3 ≤ 15 * (Lq + Lκ + 1) := by omega

lemma le_mul_succ_sq (s X : ℕ) : X ≤ (s + 1) ^ 2 * X := by
  rw [mul_comm]
  exact Nat.le_mul_of_pos_right X (by positivity)

lemma coordBits_le_poly (s Lq Lκ : ℕ) :
    coordBits Lq Lκ ≤ 16 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  unfold coordBits
  have h1 : Lq + Lκ + 9 ≤ 16 * (Lq + Lκ + 1) := by omega
  have h2 : Lq + Lκ + 1 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_mul_succ_sq s (Lq + Lκ + 1)
  have h3 : 16 * (Lq + Lκ + 1) ≤ 16 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) :=
    Nat.mul_le_mul_left 16 h2
  calc Lq + Lκ + 9 ≤ 16 * (Lq + Lκ + 1) := h1
    _ ≤ 16 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := h3
    _ = 16 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma d2EntryBits_le_poly (s Lq Lκ : ℕ) :
    d2EntryBits s Lq Lκ ≤ 33 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  unfold d2EntryBits
  have hN := Npairs_add_one_le_two_succ_sq s
  have hK := two_mul_add_six_add_three_le Lq Lκ
  have hprod : (Npairs s + 1) * (2 * (Lq + Lκ + 6) + 3) ≤
      (2 * (s + 1) ^ 2) * (15 * (Lq + Lκ + 1)) :=
    Nat.mul_le_mul hN hK
  have hS : s + 2 ≤ 3 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
    have hsq : s + 1 ≤ (s + 1) ^ 2 := le_sq_self (s + 1)
    have hmul : (s + 1) ^ 2 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
      Nat.le_mul_of_pos_right ((s + 1) ^ 2) (by omega : 0 < Lq + Lκ + 1)
    calc s + 2 ≤ 3 * (s + 1) := by omega
      _ ≤ 3 * (s + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
      _ ≤ 3 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := Nat.mul_le_mul_left 3 hmul
      _ = 3 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring
  calc (Npairs s + 1) * (2 * (Lq + Lκ + 6) + 3) + s + 2
      = ((Npairs s + 1) * (2 * (Lq + Lκ + 6) + 3)) + (s + 2) := by ring
    _ ≤ (2 * (s + 1) ^ 2) * (15 * (Lq + Lκ + 1)) +
          3 * (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.add_le_add hprod hS
    _ = 33 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma two_mul_s_le_poly (s Lq Lκ : ℕ) :
    2 * s ≤ 2 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  have hsq : s + 1 ≤ (s + 1) ^ 2 := le_sq_self (s + 1)
  have hmul : (s + 1) ^ 2 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    Nat.le_mul_of_pos_right ((s + 1) ^ 2) (by omega : 0 < Lq + Lκ + 1)
  calc 2 * s ≤ 2 * (s + 1) := by omega
    _ ≤ 2 * (s + 1) ^ 2 := Nat.mul_le_mul_left 2 hsq
    _ ≤ 2 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := Nat.mul_le_mul_left 2 hmul
    _ = 2 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma matAbsSumD2Bits_le_poly (s Lq Lκ : ℕ) :
    matAbsSumD2Bits s Lq Lκ ≤ 35 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  unfold matAbsSumD2Bits
  have hd2 := d2EntryBits_le_poly s Lq Lκ
  have hS := two_mul_s_le_poly s Lq Lκ
  calc 2 * s + d2EntryBits s Lq Lκ
      ≤ 2 * (s + 1) ^ 2 * (Lq + Lκ + 1) +
          33 * (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.add_le_add hS hd2
    _ = 35 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma denBitBound_le_poly (s Lq Lκ : ℕ) :
    denBitBound s Lq Lκ ≤ 51 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  unfold denBitBound
  have hA := matAbsSumD2Bits_le_poly s Lq Lκ
  have hK : 2 * (Lq + Lκ + 6) + 4 ≤ 16 * (Lq + Lκ + 1) := by omega
  have hK2 : Lq + Lκ + 1 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_mul_succ_sq s (Lq + Lκ + 1)
  have hK3 : 16 * (Lq + Lκ + 1) ≤ 16 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) :=
    Nat.mul_le_mul_left 16 hK2
  have htail : 2 * (Lq + Lκ + 6) + 4 ≤ 16 * (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_trans hK (by simpa [mul_assoc] using hK3)
  calc matAbsSumD2Bits s Lq Lκ + (2 * (Lq + Lκ + 6) + 4)
      ≤ 35 * (s + 1) ^ 2 * (Lq + Lκ + 1) +
          16 * (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.add_le_add hA htail
    _ = 51 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma secKeyBits_le_poly (s Lq Lκ : ℕ) :
    secKeyBits s Lq Lκ ≤ 49 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by
  unfold secKeyBits
  have hd2 := d2EntryBits_le_poly s Lq Lκ
  have hS := two_mul_s_le_poly s Lq Lκ
  have hK : 2 * (Lq + Lκ + 6) + 2 ≤ 14 * (Lq + Lκ + 1) := by omega
  have hK2 : Lq + Lκ + 1 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_mul_succ_sq s (Lq + Lκ + 1)
  have hK3 : 14 * (Lq + Lκ + 1) ≤ 14 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) :=
    Nat.mul_le_mul_left 14 hK2
  have htail : 2 * (Lq + Lκ + 6) + 2 ≤ 14 * (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_trans hK (by simpa [mul_assoc] using hK3)
  calc 2 * s + d2EntryBits s Lq Lκ + (2 * (Lq + Lκ + 6) + 2)
      ≤ (2 * (s + 1) ^ 2 * (Lq + Lκ + 1) +
          33 * (s + 1) ^ 2 * (Lq + Lκ + 1)) +
          14 * (s + 1) ^ 2 * (Lq + Lκ + 1) :=
        Nat.add_le_add (Nat.add_le_add hS hd2) htail
    _ = 49 * (s + 1) ^ 2 * (Lq + Lκ + 1) := by ring

lemma primKeyBits_le_poly (s Lq Lκ LG : ℕ) :
    primKeyBits s Lq Lκ LG ≤ 16 * (s + 1) ^ 2 * (Lq + Lκ + 1) + LG := by
  unfold primKeyBits
  have hS := two_mul_s_le_poly s Lq Lκ
  have hK : 2 * (Lq + Lκ + 6) + 2 ≤ 14 * (Lq + Lκ + 1) := by omega
  have hK2 : Lq + Lκ + 1 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_mul_succ_sq s (Lq + Lκ + 1)
  have hK3 : 14 * (Lq + Lκ + 1) ≤ 14 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) :=
    Nat.mul_le_mul_left 14 hK2
  have htail : 2 * (Lq + Lκ + 6) + 2 ≤ 14 * (s + 1) ^ 2 * (Lq + Lκ + 1) :=
    le_trans hK (by simpa [mul_assoc] using hK3)
  calc 2 * s + (2 * (Lq + Lκ + 6) + 2) + LG
      ≤ (2 * (s + 1) ^ 2 * (Lq + Lκ + 1) +
          14 * (s + 1) ^ 2 * (Lq + Lκ + 1)) + LG :=
        Nat.add_le_add (Nat.add_le_add hS htail) (le_refl LG)
    _ = 16 * (s + 1) ^ 2 * (Lq + Lκ + 1) + LG := by ring

lemma nominalW_pos (s Lq Lκ LG : ℕ) : 1 ≤ nominalW s Lq Lκ LG := by
  unfold nominalW; omega

lemma nominalW_ge_succ (s Lq Lκ LG : ℕ) : s + 1 ≤ nominalW s Lq Lκ LG := by
  unfold nominalW d2EntryBits
  omega

lemma nominalW_ge_Lq (s Lq Lκ LG : ℕ) : Lq ≤ nominalW s Lq Lκ LG := by
  unfold nominalW coordBits
  omega

lemma nominalW_le_poly (s Lq Lκ LG : ℕ) :
    nominalW s Lq Lκ LG ≤ 256 * (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) := by
  have hc : coordBits Lq Lκ ≤ 16 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := by
    simpa [mul_assoc] using coordBits_le_poly s Lq Lκ
  have hd2 : d2EntryBits s Lq Lκ ≤ 33 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := by
    simpa [mul_assoc] using d2EntryBits_le_poly s Lq Lκ
  have hden : denBitBound s Lq Lκ ≤ 51 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := by
    simpa [mul_assoc] using denBitBound_le_poly s Lq Lκ
  have hsec : secKeyBits s Lq Lκ ≤ 49 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) := by
    simpa [mul_assoc] using secKeyBits_le_poly s Lq Lκ
  have hprim : primKeyBits s Lq Lκ LG ≤ 16 * ((s + 1) ^ 2 * (Lq + Lκ + 1)) + LG := by
    simpa [mul_assoc] using primKeyBits_le_poly s Lq Lκ LG
  have hS2K : 1 ≤ (s + 1) ^ 2 * (Lq + Lκ + 1) := by
    have h1 : 0 < (s + 1) ^ 2 := by positivity
    have h2 : 0 < Lq + Lκ + 1 := by omega
    exact Nat.mul_pos h1 h2
  unfold nominalW
  omega

/-! ## Actual widths, uniform totals, and combinatorial counts -/

def uniformTotalBitOps (MD : MulCostModel) (s W Lq cardR : ℕ) : ℕ :=
  mvTotalBitOpsModel MD s W W W W W W +
  step1DijkstraBitOpsModel MD s W W W W W W cardR +
  step2AnchorBitOpsModel MD s W W W W W W +
  step3Mod2BitOpsModel MD s W W W W W W Lq +
  step4Mod4BitOpsModel MD s W W W W W W Lq

lemma actual_widths_le_nominalW {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) {q Lq Lκ LG : ℕ}
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualCoordWidth GZ q ≤ nominalW s Lq Lκ LG ∧
    actualGWidth GZ ≤ nominalW s Lq Lκ LG ∧
    actualD2Width GZ q ≤ nominalW s Lq Lκ LG ∧
    actualPrimKeyWidth GZ q ≤ nominalW s Lq Lκ LG ∧
    actualSecKeyWidth GZ q ≤ nominalW s Lq Lκ LG ∧
    actualEpsWidth GZ q ≤ nominalW s Lq Lκ LG := by
  obtain ⟨hc, hg, hd, he, hp, hsec⟩ :=
    actualWidths_le_nominal hG hs hqpow hκ hLG
  exact ⟨by unfold nominalW; omega,
    by unfold nominalW; omega,
    by unfold nominalW; omega,
    by unfold nominalW; omega,
    by unfold nominalW; omega,
    by unfold nominalW; omega⟩

lemma actualTotalBitOps_le_uniform (MD : MulCostModel) {s : ℕ}
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q Lq Lκ LG : ℕ)
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualTotalBitOps MD GZ q Lq ≤
      uniformTotalBitOps MD s (nominalW s Lq Lκ LG) Lq
        (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card := by
  obtain ⟨hc, hg, hd, hp, hsec, he⟩ :=
    actual_widths_le_nominalW hG hs hqpow hκ hLG
  unfold actualTotalBitOps uniformTotalBitOps
  dsimp only
  have hmv := mvTotalBitOpsModel_mono MD (s := s) hc hg hd hp hsec he
  have h1 := step1DijkstraBitOpsModel_mono MD (s := s)
    (cardR := (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card) hc hg hd hp hsec he
  have h2 := step2AnchorBitOpsModel_mono MD (s := s) hc hg hd hp hsec he
  have h3 := step3Mod2BitOpsModel_mono MD (s := s) (Lq := Lq) hc hg hd hp hsec he
  have h4 := step4Mod4BitOpsModel_mono MD (s := s) (Lq := Lq) hc hg hd hp hsec he
  omega

lemma hrat_cardR_transitions_lt {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    3 ^ s * (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card < 2 * 6 ^ s := by
  obtain ⟨_, hR⟩ := flat_dijkstra_mod3_rat (s := s) (GZ := GZ) hG hq
  have h : 3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card < 2 * 6 ^ s :=
    hR.2.2.2.1
  have hM : shiftM (matZtoR GZ) q = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  rwa [hM] at h

theorem step1_transitions_bound {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ}
    (hG : (matZtoR GZ).PosDef) {q : ℕ} (hq : 1 ≤ q) :
    ∃ _ : U3Rep (Hrat GZ q),
      3 ^ s * (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card < 2 * 6 ^ s := by
  obtain ⟨R, hR⟩ := flat_dijkstra_mod3_rat (s := s) (GZ := GZ) hG hq
  refine ⟨R, ?_⟩
  have h : 3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card < 2 * 6 ^ s :=
    hR.2.2.2.1
  have hM : shiftM (matZtoR GZ) q = shiftMQ GZ q := (shiftMQ_eq GZ hG q).symm
  rwa [hM] at h

lemma step1PriorityQueueHeapOps_le (s : ℕ) :
    step1PriorityQueueHeapOps s ≤ 2 * (s + 1) * 3 ^ s := by
  unfold step1PriorityQueueHeapOps heapIndexWidth
  rw [show 1 + (2 * s + 1) = 2 * (s + 1) by ring]
  exact le_of_eq (by ring)

lemma Rfinset_card_le_mvConcrete {s : ℕ} {G : Matrix (Fin s) (Fin s) ℝ}
    (hG : G.PosDef) {M : ℕ} (hnotie : NoTiesOnBox G M) :
    (Rfinset G M).card ≤ (mvConcrete s).outputVectorBound ∧
      (Rfinset G M).card < 2 * 2 ^ s := by
  have h := card_Rfinset_le hG hnotie
  constructor
  · simpa [mvConcrete] using h
  · have hsub : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt (by positivity) (by norm_num)
    calc (Rfinset G M).card ≤ 2 * (2 ^ s - 1) := h
      _ < 2 * 2 ^ s := Nat.mul_lt_mul_of_pos_left hsub (by norm_num)

theorem step2_anchor_counts {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q) {α : ZVec s}
    (hα : ¬ InQcoset q 0 α) :
    (L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q)).card = 2 ^ s ∧
    (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).card = 3 ^ s ∧
    ((U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)).filter
      lexNonneg).card = (3 ^ s + 1) / 2 ∧
    Fintype.card (V3 s) = 3 ^ s ∧
    Fintype.card (Fin s) = s ∧
    (L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q)).card ≤ 3 ^ s := by
  refine ⟨card_L2Shift_final (s := s) hG hq hα,
    card_U3_final (s := s) hG hq,
    card_U3Plus_final (s := s) hG hq,
    card_V3 s, by simp, ?_⟩
  rw [card_L2Shift_final (s := s) hG hq hα]
  exact Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 3) s

theorem step3_step4_pruned_pair_count {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q) {α : ZVec s}
    (hα : ¬ InQcoset q 0 α) :
    (((L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q)).product
        (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q))).filter
          (fun p => pairLeLex (matZtoR GZ) (D2R s (shiftM (matZtoR GZ) q)) p.1 p.2)).card
      = prunedPairCount s ∧
    (((L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q)).product
        (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q))).filter
          (fun p => pairLeLex (matZtoR GZ) (D2R s (shiftM (matZtoR GZ) q)) p.1 p.2)).card
      = (6 ^ s + 2 ^ s) / 2 := by
  have h := card_pairLeLex_final (s := s) (G := matZtoR GZ) hG hq hα
  exact ⟨by simpa [prunedPairCount] using h, h⟩

theorem step3_mod2_coverage {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    {α r : ZVec s} (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hrα : InQcoset q α r) (hrmin : IsMinMod (Hfinal (matZtoR GZ) q) q r) :
    L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q) ⊆
      shiftTripleSum r (L2Shift (Hfinal (matZtoR GZ) q) q 0 (shiftM (matZtoR GZ) q))
        (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)) (2 * q) :=
  L2Shift_subset_shiftTripleSum_final (s := s) (G := matZtoR GZ) hG hq hrα hrmin

theorem step4_mod4_coverage {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    {α : ZVec s} (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hα : ¬ InQcoset q 0 α) :
    U4Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q) ⊆
      prunedPairSum (matZtoR GZ) (D2R s (shiftM (matZtoR GZ) q))
        (L2Shift (Hfinal (matZtoR GZ) q) q α (shiftM (matZtoR GZ) q))
        (U3Finset (Hfinal (matZtoR GZ) q) (shiftM (matZtoR GZ) q)) (2 * q) :=
  U4Shift_subset_pruned_final (s := s) (GZ := GZ) hG hq hα

abbrev V4 (s : ℕ) := Fin s → ZMod 4

lemma card_V4 (s : ℕ) : Fintype.card (V4 s) = 4 ^ s := by
  rw [Fintype.card_fun, ZMod.card]
  simp

/-! ## Main general end-to-end theorem -/

theorem full_batched_mod2_mod4_bit_complexity_model
    (MD : MulCostModel) {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualTotalBitOps MD GZ q Lq
      ≤ 512 * 6 ^ s * (s + 1) ^ 2 * MD.M (16 * nominalW s Lq Lκ LG + 8) := by
  let W := nominalW s Lq Lκ LG
  let B := unitBudget MD s W
  have hW1 := nominalW_pos s Lq Lκ LG
  have hsW := nominalW_ge_succ s Lq Lκ LG
  have hLqW := nominalW_ge_Lq s Lq Lκ LG
  have hcard := hrat_cardR_transitions_lt (s := s) hG hq
  have hle := actualTotalBitOps_le_uniform MD GZ q Lq Lκ LG hG hs hqpow hκ hLG
  have hmv := mvTotalBitOpsModel_uniform_le MD s W hsW
  have h1 := step1DijkstraBitOpsModel_uniform_le MD s W
    (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card hsW hcard
  have h2 := step2AnchorBitOpsModel_uniform_le MD s W hsW
  have h3 := step3Mod2BitOpsModel_uniform_le MD s W Lq hsW hLqW hW1
  have h4 := step4Mod4BitOpsModel_uniform_le MD s W Lq hsW hLqW hW1
  have hsum : uniformTotalBitOps MD s W Lq
        (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card
      ≤ (52 + 300 + 48 + 48 + 55) * 6 ^ s * B := by
    unfold uniformTotalBitOps
    have h := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmv h1) h2) h3) h4
    calc mvTotalBitOpsModel MD s W W W W W W +
          step1DijkstraBitOpsModel MD s W W W W W W
            (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card +
          step2AnchorBitOpsModel MD s W W W W W W +
          step3Mod2BitOpsModel MD s W W W W W W Lq +
          step4Mod4BitOpsModel MD s W W W W W W Lq
        ≤ 52 * 6 ^ s * B + 300 * 6 ^ s * B + 48 * 6 ^ s * B +
            48 * 6 ^ s * B + 55 * 6 ^ s * B := h
      _ = (52 + 300 + 48 + 48 + 55) * 6 ^ s * B := by ring
  have h503 : (52 + 300 + 48 + 48 + 55 : ℕ) ≤ 512 := by norm_num
  calc actualTotalBitOps MD GZ q Lq
      ≤ uniformTotalBitOps MD s W Lq
          (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card := hle
    _ ≤ (52 + 300 + 48 + 48 + 55) * 6 ^ s * B := hsum
    _ ≤ 512 * 6 ^ s * B := by
        have hb := Nat.mul_le_mul_right (6 ^ s * B) h503
        simpa [mul_assoc, mul_comm, mul_left_comm] using hb
    _ = 512 * 6 ^ s * (s + 1) ^ 2 * MD.M (16 * W + 8) := by
        unfold B unitBudget
        ring

/-! ## Schoolbook and quasi-linear instantiations -/

lemma log2_two_pow (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  have hne : 2 ^ k ≠ 0 := by positivity
  apply le_antisymm
  · have hlt : 2 ^ k < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self k)
    have h := (Nat.log2_lt hne).mpr hlt
    omega
  · exact (Nat.le_log2 hne).mpr le_rfl

lemma log2_mul_pow_two (k X : ℕ) (hX : X ≠ 0) :
    Nat.log2 (2 ^ k * X) = Nat.log2 X + k := by
  have hne : 2 ^ k * X ≠ 0 := by positivity
  apply le_antisymm
  · have hlt : 2 ^ k * X < 2 ^ (Nat.log2 X + 1 + k) := by
      calc 2 ^ k * X < 2 ^ k * 2 ^ (Nat.log2 X + 1) :=
            Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by norm_num))
        _ = 2 ^ (k + (Nat.log2 X + 1)) := (pow_add 2 k (Nat.log2 X + 1)).symm
        _ = 2 ^ (Nat.log2 X + 1 + k) := by congr 1; omega
    have h := (Nat.log2_lt hne).mpr hlt
    omega
  · have hle : 2 ^ (Nat.log2 X + k) ≤ 2 ^ k * X := by
      calc 2 ^ (Nat.log2 X + k) = 2 ^ k * 2 ^ (Nat.log2 X) := by
            rw [add_comm, pow_add]
        _ ≤ 2 ^ k * X := Nat.mul_le_mul_left _ (Nat.log2_self_le hX)
    exact (Nat.le_log2 hne).mpr hle

theorem full_batched_mod2_mod4_bit_complexity_schoolbook
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualTotalBitOps schoolbookMulModel GZ q Lq
      ≤ 512 * 8192 ^ 2 * 6 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := by
  let X := LG + (s + 1) ^ 2 * (Lq + Lκ + 1)
  have hX1 : 1 ≤ X := by
    have h1 : 0 < (s + 1) ^ 2 := by positivity
    have h2 : 0 < Lq + Lκ + 1 := by omega
    have h3 : 0 < (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.mul_pos h1 h2
    dsimp only [X]
    omega
  have hW := nominalW_le_poly s Lq Lκ LG
  change nominalW s Lq Lκ LG ≤ 256 * X at hW
  have harg : 16 * nominalW s Lq Lκ LG + 8 ≤ 8192 * X := by omega
  have hgen := full_batched_mod2_mod4_bit_complexity_model
    schoolbookMulModel hs hG hq hqpow hκ hLG
  have hM : schoolbookMulModel.M (16 * nominalW s Lq Lκ LG + 8)
      ≤ (8192 * X) ^ 2 := by
    unfold schoolbookMulModel
    exact Nat.pow_le_pow_left harg 2
  calc actualTotalBitOps schoolbookMulModel GZ q Lq
      ≤ 512 * 6 ^ s * (s + 1) ^ 2 *
          schoolbookMulModel.M (16 * nominalW s Lq Lκ LG + 8) := hgen
    _ ≤ 512 * 6 ^ s * (s + 1) ^ 2 * (8192 * X) ^ 2 := by gcongr
    _ = 512 * 8192 ^ 2 * 6 ^ s * (s + 1) ^ 2 * X ^ 2 := by ring

theorem full_batched_mod2_mod4_bit_complexity_quasilinear
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualTotalBitOps quasiLinearMulModel GZ q Lq
      ≤ 512 * 8192 * 196 * 6 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) *
          (Nat.log2 (LG + (s + 1) ^ 2 * (Lq + Lκ + 1) + 2) + 1) ^ 2 := by
  let X := LG + (s + 1) ^ 2 * (Lq + Lκ + 1)
  have hX1 : 1 ≤ X := by
    have h1 : 0 < (s + 1) ^ 2 := by positivity
    have h2 : 0 < Lq + Lκ + 1 := by omega
    have h3 : 0 < (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.mul_pos h1 h2
    dsimp only [X]
    omega
  have hXne : X ≠ 0 := by omega
  have hW := nominalW_le_poly s Lq Lκ LG
  change nominalW s Lq Lκ LG ≤ 256 * X at hW
  have harg : 16 * nominalW s Lq Lκ LG + 8 ≤ 8192 * X := by omega
  have hgen := full_batched_mod2_mod4_bit_complexity_model
    quasiLinearMulModel hs hG hq hqpow hκ hLG
  have hlog : Nat.log2 (8192 * X) = Nat.log2 X + 13 := by
    have h8192 : (8192 : ℕ) = 2 ^ 13 := by norm_num
    rw [h8192]
    exact log2_mul_pow_two 13 X hXne
  have hM : quasiLinearMulModel.M (16 * nominalW s Lq Lκ LG + 8)
      ≤ 8192 * X * (196 * (Nat.log2 (X + 2) + 1) ^ 2) := by
    unfold quasiLinearMulModel
    have hlogmono : Nat.log2 (16 * nominalW s Lq Lκ LG + 8) + 1 ≤
        Nat.log2 (8192 * X) + 1 :=
      Nat.add_le_add_right (nat_log2_mono harg) 1
    have hmono : (16 * nominalW s Lq Lκ LG + 8) *
          (Nat.log2 (16 * nominalW s Lq Lκ LG + 8) + 1) ^ 2
        ≤ (8192 * X) * (Nat.log2 (8192 * X) + 1) ^ 2 :=
      Nat.mul_le_mul harg (Nat.pow_le_pow_left hlogmono 2)
    refine le_trans hmono ?_
    have hlog2 : Nat.log2 (8192 * X) + 1 = Nat.log2 X + 14 := by omega
    have hm := nat_log2_mono (show X ≤ X + 2 by omega)
    have hbound : Nat.log2 X + 14 ≤ 14 * (Nat.log2 (X + 2) + 1) := by omega
    have hsq : (Nat.log2 (8192 * X) + 1) ^ 2 ≤
        (14 * (Nat.log2 (X + 2) + 1)) ^ 2 := by
      rw [hlog2]
      exact Nat.pow_le_pow_left hbound 2
    have hsq2 : (14 * (Nat.log2 (X + 2) + 1)) ^ 2 =
        196 * (Nat.log2 (X + 2) + 1) ^ 2 := by ring
    calc (8192 * X) * (Nat.log2 (8192 * X) + 1) ^ 2
        ≤ (8192 * X) * (14 * (Nat.log2 (X + 2) + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ hsq
      _ = 8192 * X * (196 * (Nat.log2 (X + 2) + 1) ^ 2) := by rw [hsq2]
  calc actualTotalBitOps quasiLinearMulModel GZ q Lq
      ≤ 512 * 6 ^ s * (s + 1) ^ 2 *
          quasiLinearMulModel.M (16 * nominalW s Lq Lκ LG + 8) := hgen
    _ ≤ 512 * 6 ^ s * (s + 1) ^ 2 *
          (8192 * X * (196 * (Nat.log2 (X + 2) + 1) ^ 2)) := by gcongr
    _ = 512 * 8192 * 196 * 6 ^ s * (s + 1) ^ 2 * X *
          (Nat.log2 (X + 2) + 1) ^ 2 := by ring

/-! ## Working-memory bit-width and `LG` retention -/

lemma indexedHeapMemoryBits_mono {s wc wc' wp wp' ws ws' : ℕ}
    (hc : wc ≤ wc') (hp : wp ≤ wp') (hs : ws ≤ ws') :
    indexedHeapMemoryBits s wc wp ws ≤ indexedHeapMemoryBits s wc' wp' ws' := by
  unfold indexedHeapMemoryBits
  gcongr
  exact slotBits_mono (s := s) hc hp hs

lemma add_six_le_seven_succ_sq (s : ℕ) : s + 6 ≤ 7 * (s + 1) ^ 2 := by
  have hsq : s + 1 ≤ (s + 1) ^ 2 := le_sq_self (s + 1)
  omega

lemma indexedHeapMemoryBits_uniform_le (s W : ℕ) (hsW : s + 1 ≤ W) :
    indexedHeapMemoryBits s W W W ≤ 9 * 3 ^ s * (s + 1) ^ 2 * W := by
  unfold indexedHeapMemoryBits slotBits heapIndexWidth
  have hEq : (s * W + W + W + 1 + 1 + (2 * s + 1) + (2 * s + 1)) =
      s * W + 2 * W + 4 * s + 4 := by ring
  rw [hEq]
  have h1 : 4 * s + 4 = 4 * (s + 1) := by ring
  have h2 : 4 * (s + 1) ≤ 4 * W := Nat.mul_le_mul_left 4 hsW
  have hinner : s * W + 2 * W + 4 * s + 4 ≤ (s + 6) * W := by
    have hEq2 : s * W + 2 * W + 4 * s + 4 = s * W + 2 * W + 4 * (s + 1) := by ring
    rw [hEq2]
    calc s * W + 2 * W + 4 * (s + 1)
        ≤ s * W + 2 * W + 4 * W := Nat.add_le_add_left h2 _
      _ = (s + 6) * W := by ring
  have h3 : (s + 6) * W ≤ (7 * (s + 1) ^ 2) * W :=
    Nat.mul_le_mul_right W (add_six_le_seven_succ_sq s)
  have htail : 2 * s + 1 ≤ 2 * 3 ^ s * (s + 1) ^ 2 * W := by
    have hs1 : s + 1 ≤ W := hsW
    have h2s : 2 * s + 1 ≤ 2 * (s + 1) := by omega
    have h2sW : 2 * (s + 1) ≤ 2 * W := Nat.mul_le_mul_left 2 hs1
    have hWsq : W ≤ (s + 1) ^ 2 * W := le_mul_succ_sq s W
    have h2 : 2 * W ≤ 2 * ((s + 1) ^ 2 * W) := Nat.mul_le_mul_left 2 hWsq
    have h3pow : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by norm_num)
    have hX : (s + 1) ^ 2 * W ≤ 3 ^ s * ((s + 1) ^ 2 * W) := by
      simpa using Nat.mul_le_mul_right ((s + 1) ^ 2 * W) h3pow
    calc 2 * s + 1 ≤ 2 * (s + 1) := h2s
      _ ≤ 2 * W := h2sW
      _ ≤ 2 * ((s + 1) ^ 2 * W) := h2
      _ ≤ 2 * (3 ^ s * ((s + 1) ^ 2 * W)) := Nat.mul_le_mul_left 2 hX
      _ = 2 * 3 ^ s * (s + 1) ^ 2 * W := by ring
  have hmain : s * W + 2 * W + 4 * s + 4 ≤ (7 * (s + 1) ^ 2) * W := by
    exact le_trans hinner h3
  calc 3 ^ s * (s * W + 2 * W + 4 * s + 4) + (2 * s + 1)
      ≤ 3 ^ s * ((7 * (s + 1) ^ 2) * W) + 2 * 3 ^ s * (s + 1) ^ 2 * W :=
        Nat.add_le_add (Nat.mul_le_mul_left (3 ^ s) hmain) htail
    _ = 9 * 3 ^ s * (s + 1) ^ 2 * W := by ring

lemma indexedHeapMemoryBits_ge_prim (s wc wp ws : ℕ) :
    3 ^ s * wp ≤ indexedHeapMemoryBits s wc wp ws := by
  unfold indexedHeapMemoryBits slotBits
  have h1 : wp ≤ s * wc + wp + ws + 1 + 1 + heapIndexWidth s + heapIndexWidth s := by
    omega
  calc 3 ^ s * wp
      ≤ 3 ^ s * (s * wc + wp + ws + 1 + 1 + heapIndexWidth s + heapIndexWidth s) :=
        Nat.mul_le_mul_left (3 ^ s) h1
    _ ≤ indexedHeapMemoryBits s wc wp ws := by
        unfold indexedHeapMemoryBits slotBits
        omega

lemma slotBits_direct_le_six (s W : ℕ) (hsW : s + 1 ≤ W) :
    slotBits s W W W ≤ 6 * (s + 1) ^ 2 * W := by
  unfold slotBits
  have hlin : 2 * s + 3 ≤ 3 * W := by
    have h1 : 2 * s + 3 ≤ 3 * (s + 1) := by omega
    have h2 : 3 * (s + 1) ≤ 3 * W := Nat.mul_le_mul_left 3 hsW
    omega
  have hmain : s * W + W + W + 1 + 1 + (2 * s + 1) ≤ (s + 5) * W := by
    have hEq : s * W + W + W + 1 + 1 + (2 * s + 1) = s * W + 2 * W + (2 * s + 3) := by
      ring
    rw [hEq]
    calc s * W + 2 * W + (2 * s + 3)
        ≤ s * W + 2 * W + 3 * W := Nat.add_le_add_left hlin _
      _ = (s + 5) * W := by ring
  calc s * W + W + W + 1 + 1 + (2 * s + 1)
      ≤ (s + 5) * W := hmain
    _ ≤ (6 * (s + 1) ^ 2) * W := Nat.mul_le_mul_right W (add_five_le_six_succ_sq s)
    _ = 6 * (s + 1) ^ 2 * W := by ring

lemma totalWorkingMemoryBits_uniform_le (s W : ℕ) (hsW : s + 1 ≤ W) :
    totalWorkingMemoryBits s W W W W ≤ 16 * 4 ^ s * (s + 1) ^ 2 * W := by
  unfold totalWorkingMemoryBits
  have hheap := indexedHeapMemoryBits_uniform_le s W hsW
  have hslot := slotBits_direct_le_six s W hsW
  have h34 : 3 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num : (3 : ℕ) ≤ 4) s
  have hheap4 : indexedHeapMemoryBits s W W W ≤ 9 * 4 ^ s * (s + 1) ^ 2 * W := by
    calc indexedHeapMemoryBits s W W W
        ≤ 9 * 3 ^ s * (s + 1) ^ 2 * W := hheap
      _ ≤ 9 * 4 ^ s * (s + 1) ^ 2 * W := by gcongr
  have htable4 : 4 ^ s * slotBits s W W W ≤ 6 * 4 ^ s * (s + 1) ^ 2 * W := by
    calc 4 ^ s * slotBits s W W W
        ≤ 4 ^ s * (6 * (s + 1) ^ 2 * W) := Nat.mul_le_mul_left _ hslot
      _ = 6 * 4 ^ s * (s + 1) ^ 2 * W := by ring
  have hwe : W ≤ 4 ^ s * (s + 1) ^ 2 * W := by
    have h4 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by norm_num)
    have hs2 : 1 ≤ (s + 1) ^ 2 := by
      have : 0 < (s + 1) ^ 2 := by positivity
      omega
    calc W = 1 * 1 * W := by ring
      _ ≤ 4 ^ s * (s + 1) ^ 2 * W := Nat.mul_le_mul (Nat.mul_le_mul h4 hs2) le_rfl
  calc indexedHeapMemoryBits s W W W + 4 ^ s * slotBits s W W W + W
      ≤ 9 * 4 ^ s * (s + 1) ^ 2 * W +
          6 * 4 ^ s * (s + 1) ^ 2 * W +
          4 ^ s * (s + 1) ^ 2 * W :=
        Nat.add_le_add (Nat.add_le_add hheap4 htable4) hwe
    _ = 16 * 4 ^ s * (s + 1) ^ 2 * W := by ring

lemma workingMemory_retains_LG_nominal (s Lq Lκ LG : ℕ) :
    3 ^ s * LG ≤ indexedHeapMemoryBits s (coordBits Lq Lκ)
      (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) := by
  have hprim : LG ≤ primKeyBits s Lq Lκ LG := by unfold primKeyBits; omega
  calc 3 ^ s * LG ≤ 3 ^ s * primKeyBits s Lq Lκ LG :=
        Nat.mul_le_mul_left (3 ^ s) hprim
    _ ≤ indexedHeapMemoryBits s (coordBits Lq Lκ)
          (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) :=
        indexedHeapMemoryBits_ge_prim _ _ _ _

theorem full_batched_mod2_mod4_working_memory_bound
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (_hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    indexedHeapMemoryBits s (actualCoordWidth GZ q) (actualPrimKeyWidth GZ q)
        (actualSecKeyWidth GZ q)
      ≤ 2304 * 3 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) := by
  let W := nominalW s Lq Lκ LG
  let X := LG + (s + 1) ^ 2 * (Lq + Lκ + 1)
  have hW := nominalW_le_poly s Lq Lκ LG
  change W ≤ 256 * X at hW
  have hsW : s + 1 ≤ W := nominalW_ge_succ s Lq Lκ LG
  obtain ⟨hc, hg, hd, hp, hsec, he⟩ :=
    actual_widths_le_nominalW hG hs hqpow hκ hLG
  have hmem := indexedHeapMemoryBits_mono (s := s) hc hp hsec
  have hunif := indexedHeapMemoryBits_uniform_le s W hsW
  have hWle : 9 * 3 ^ s * (s + 1) ^ 2 * W ≤
      2304 * 3 ^ s * (s + 1) ^ 2 * X := by
    have h1 : 9 * 3 ^ s * (s + 1) ^ 2 * W ≤
        9 * 3 ^ s * (s + 1) ^ 2 * (256 * X) :=
      Nat.mul_le_mul_left _ hW
    calc 9 * 3 ^ s * (s + 1) ^ 2 * W
        ≤ 9 * 3 ^ s * (s + 1) ^ 2 * (256 * X) := h1
      _ = 2304 * 3 ^ s * (s + 1) ^ 2 * X := by ring
  exact le_trans (le_trans hmem hunif) hWle

theorem full_batched_mod2_mod4_total_working_memory_bound
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (_hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    totalWorkingMemoryBits s (actualCoordWidth GZ q) (actualPrimKeyWidth GZ q)
        (actualSecKeyWidth GZ q) (actualEpsWidth GZ q)
      ≤ 4096 * 4 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) := by
  let W := nominalW s Lq Lκ LG
  let X := LG + (s + 1) ^ 2 * (Lq + Lκ + 1)
  have hW := nominalW_le_poly s Lq Lκ LG
  change W ≤ 256 * X at hW
  have hsW : s + 1 ≤ W := nominalW_ge_succ s Lq Lκ LG
  obtain ⟨hc, hg, hd, hp, hsec, he⟩ :=
    actual_widths_le_nominalW hG hs hqpow hκ hLG
  have hmem := totalWorkingMemoryBits_mono (s := s) hc hp hsec he
  have hunif := totalWorkingMemoryBits_uniform_le s W hsW
  have hWle : 16 * 4 ^ s * (s + 1) ^ 2 * W ≤
      4096 * 4 ^ s * (s + 1) ^ 2 * X := by
    have h1 : 16 * 4 ^ s * (s + 1) ^ 2 * W ≤
        16 * 4 ^ s * (s + 1) ^ 2 * (256 * X) :=
      Nat.mul_le_mul_left _ hW
    calc 16 * 4 ^ s * (s + 1) ^ 2 * W
        ≤ 16 * 4 ^ s * (s + 1) ^ 2 * (256 * X) := h1
      _ = 4096 * 4 ^ s * (s + 1) ^ 2 * X := by ring
  exact le_trans (le_trans hmem hunif) hWle

lemma workingMemory_total_retains_LG_nominal (s Lq Lκ LG : ℕ) :
    3 ^ s * LG ≤ totalWorkingMemoryBits s (coordBits Lq Lκ)
      (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) (denBitBound s Lq Lκ) := by
  have hprim : LG ≤ primKeyBits s Lq Lκ LG := by unfold primKeyBits; omega
  calc 3 ^ s * LG ≤ 3 ^ s * primKeyBits s Lq Lκ LG :=
        Nat.mul_le_mul_left (3 ^ s) hprim
    _ ≤ totalWorkingMemoryBits s (coordBits Lq Lκ)
          (primKeyBits s Lq Lκ LG) (secKeyBits s Lq Lκ) (denBitBound s Lq Lκ) :=
        totalWorkingMemoryBits_ge_prim _ _ _ _ _

lemma sup_abs_scaledIdentity (s c : ℕ) (hs : 1 ≤ s) :
    Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i j).natAbs)) = c := by
  classical
  let i0 : Fin s := ⟨0, by omega⟩
  have hentry : ∀ i j : Fin s, (scaledIdentity s c i j).natAbs ≤ c := by
    intro i j
    unfold scaledIdentity
    by_cases h : i = j
    · subst h
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, h]
  have hle : Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i j).natAbs)) ≤ c := by
    refine Finset.sup_le fun i _ => ?_
    exact Finset.sup_le fun j _ => hentry i j
  have hge : c ≤ Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i j).natAbs)) := by
    have h1 : (scaledIdentity s c i0 i0).natAbs ≤
        Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i0 j).natAbs) :=
      Finset.le_sup (f := fun j : Fin s => (scaledIdentity s c i0 j).natAbs)
        (Finset.mem_univ i0)
    have h2 : (Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i0 j).natAbs)) ≤
        Finset.univ.sup (fun i : Fin s =>
          Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i j).natAbs)) :=
      Finset.le_sup (f := fun i : Fin s =>
        Finset.univ.sup (fun j : Fin s => (scaledIdentity s c i j).natAbs))
        (Finset.mem_univ i0)
    have hdiag : (scaledIdentity s c i0 i0).natAbs = c := by
      unfold scaledIdentity
      simp [Matrix.smul_apply]
    omega
  exact le_antisymm hle hge

lemma actualGWidth_scaledIdentity (s c : ℕ) (hs : 1 ≤ s) :
    actualGWidth (scaledIdentity s c) = Nat.log2 c + 1 := by
  unfold actualGWidth
  rw [sup_abs_scaledIdentity s c hs]

lemma boxRadiusQ_scaledIdentity_ge_one (s LG : ℕ) (hs : 1 ≤ s) :
    1 ≤ boxRadiusQ (scaledIdentity s (2 ^ LG)) := by
  let GZ := scaledIdentity s (2 ^ LG)
  have hGpos : (matZtoR GZ).PosDef :=
    (condG_scale_invariance_key_unbounded hs (Nat.one_le_two_pow (n := LG))).1
  have hI : 0 ≤ invDiagSumQ GZ := by
    have hcast := invDiagSumQ_cast GZ hGpos
    have hnonneg : 0 ≤ invDiagSum (matZtoR GZ) := invDiagSum_nonneg hGpos
    have hR : (0 : ℝ) ≤ ((invDiagSumQ GZ : ℚ) : ℝ) := by
      rw [hcast]
      exact hnonneg
    exact Rat.cast_nonneg.mp hR
  have hS : 0 ≤ (matAbsSumNat GZ : ℚ) := by positivity
  have hmul : 0 ≤ (matAbsSumNat GZ : ℚ) * invDiagSumQ GZ := mul_nonneg hS hI
  have harg : (16 : ℚ) ≤ 16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) := by
    nlinarith
  have hceil : (16 : ℚ) ≤ (boxRadiusQ GZ : ℚ) := by
    calc (16 : ℚ) ≤ 16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1) := harg
      _ ≤ (Nat.ceil (16 * ((matAbsSumNat GZ : ℚ) * invDiagSumQ GZ + 1)) : ℚ) :=
          Nat.le_ceil _
  have h1 : (1 : ℚ) ≤ (boxRadiusQ GZ : ℚ) := by linarith
  exact_mod_cast h1

lemma actualPrimKeyWidth_scaledIdentity_ge {s LG q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) :
    LG + 1 ≤ actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q := by
  let GZ := scaledIdentity s (2 ^ LG)
  have hsup : Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs)) = 2 ^ LG :=
    sup_abs_scaledIdentity s (2 ^ LG) hs
  have hbox : 1 ≤ boxRadiusQ GZ := boxRadiusQ_scaledIdentity_ge_one s LG hs
  have hM : 1 ≤ shiftMQ GZ q := by
    unfold shiftMQ
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < boxRadiusQ GZ))
  have hs2 : 1 ≤ s ^ 2 := by
    calc 1 = 1 * 1 := by norm_num
      _ ≤ s * s := Nat.mul_le_mul hs hs
      _ = s ^ 2 := by ring
  have h2M : 1 ≤ (2 * shiftMQ GZ q) ^ 2 := by
    have h2 : 1 ≤ 2 * shiftMQ GZ q := by omega
    calc 1 = 1 * 1 := by norm_num
      _ ≤ (2 * shiftMQ GZ q) * (2 * shiftMQ GZ q) := Nat.mul_le_mul h2 h2
      _ = (2 * shiftMQ GZ q) ^ 2 := by ring
  have hprod_ge : 1 ≤ s ^ 2 * (2 * shiftMQ GZ q) ^ 2 := by
    calc 1 = 1 * 1 := by norm_num
      _ ≤ s ^ 2 * (2 * shiftMQ GZ q) ^ 2 := Nat.mul_le_mul hs2 h2M
  have hNge : 2 ^ LG ≤ s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2 := by
    have hEq : s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2 =
        (s ^ 2 * (2 * shiftMQ GZ q) ^ 2) * 2 ^ LG := by ring
    rw [hEq]
    have h := Nat.mul_le_mul_right (2 ^ LG) hprod_ge
    simpa using h
  have hNpos : s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2 ≠ 0 := by
    have : 0 < s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2 := by
      have h1 : 0 < s ^ 2 := by positivity
      have h2 : 0 < 2 ^ LG := by positivity
      have h3 : 0 < (2 * shiftMQ GZ q) ^ 2 := by positivity
      positivity
    omega
  have hlog : LG ≤ Nat.log2 (s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2) :=
    (Nat.le_log2 hNpos).mpr hNge
  unfold actualPrimKeyWidth
  rw [hsup]
  change LG + 1 ≤ Nat.log2 (s ^ 2 * (2 ^ LG) * (2 * shiftMQ GZ q) ^ 2) + 1
  omega

theorem condG_scale_invariance_memory_retains_LG
    (s LG q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    (matZtoR (scaledIdentity s (2 ^ LG))).PosDef ∧
    condG (matZtoR (scaledIdentity s (2 ^ LG))) = (s : ℝ) ^ 2 ∧
    actualGWidth (scaledIdentity s (2 ^ LG)) = LG + 1 ∧
    LG + 1 ≤ actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q ∧
    3 ^ s * (LG + 1) ≤ indexedHeapMemoryBits s
      (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
      (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
      (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q) := by
  have hbase := condG_scale_invariance_key_unbounded hs (Nat.one_le_two_pow (n := LG))
  have hprim := actualPrimKeyWidth_scaledIdentity_ge (s := s) (LG := LG) (q := q) hs hq
  have hmem := indexedHeapMemoryBits_ge_prim s
    (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
    (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
    (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q)
  refine ⟨hbase.1, hbase.2.1, ?_, hprim, ?_⟩
  · rw [actualGWidth_scaledIdentity s (2 ^ LG) hs, log2_two_pow]
  · calc 3 ^ s * (LG + 1)
        ≤ 3 ^ s * actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q :=
          Nat.mul_le_mul_left _ hprim
      _ ≤ indexedHeapMemoryBits s
            (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
            (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
            (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q) := hmem

theorem condG_scale_invariance_total_memory_retains_LG
    (s LG q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    (matZtoR (scaledIdentity s (2 ^ LG))).PosDef ∧
    condG (matZtoR (scaledIdentity s (2 ^ LG))) = (s : ℝ) ^ 2 ∧
    actualGWidth (scaledIdentity s (2 ^ LG)) = LG + 1 ∧
    LG + 1 ≤ actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q ∧
    3 ^ s * (LG + 1) ≤ totalWorkingMemoryBits s
      (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
      (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
      (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q)
      (actualEpsWidth (scaledIdentity s (2 ^ LG)) q) := by
  have hbase := condG_scale_invariance_key_unbounded hs (Nat.one_le_two_pow (n := LG))
  have hprim := actualPrimKeyWidth_scaledIdentity_ge (s := s) (LG := LG) (q := q) hs hq
  have hmem := totalWorkingMemoryBits_ge_prim s
    (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
    (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
    (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q)
    (actualEpsWidth (scaledIdentity s (2 ^ LG)) q)
  refine ⟨hbase.1, hbase.2.1, ?_, hprim, ?_⟩
  · rw [actualGWidth_scaledIdentity s (2 ^ LG) hs, log2_two_pow]
  · calc 3 ^ s * (LG + 1)
        ≤ 3 ^ s * actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q :=
          Nat.mul_le_mul_left _ hprim
      _ ≤ totalWorkingMemoryBits s
            (actualCoordWidth (scaledIdentity s (2 ^ LG)) q)
            (actualPrimKeyWidth (scaledIdentity s (2 ^ LG)) q)
            (actualSecKeyWidth (scaledIdentity s (2 ^ LG)) q)
            (actualEpsWidth (scaledIdentity s (2 ^ LG)) q) := hmem


/-! ## MV construction bound and domination by `6^s` -/

theorem mvTotalBitOps_model_bound
    (MD : MulCostModel) {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (_hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    mvTotalBitOpsModel MD s (actualCoordWidth GZ q) (actualGWidth GZ)
        (actualD2Width GZ q) (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q)
        (actualEpsWidth GZ q)
      ≤ 52 * 6 ^ s * (s + 1) ^ 2 * MD.M (16 * nominalW s Lq Lκ LG + 8) := by
  obtain ⟨hc, hg, hd, hp, hsec, he⟩ :=
    actual_widths_le_nominalW hG hs hqpow hκ hLG
  have h1 := mvTotalBitOpsModel_mono MD (s := s) hc hg hd hp hsec he
  have h2 := mvTotalBitOpsModel_uniform_le MD s (nominalW s Lq Lκ LG)
    (nominalW_ge_succ s Lq Lκ LG)
  have h2' : mvTotalBitOpsModel MD s (nominalW s Lq Lκ LG) (nominalW s Lq Lκ LG)
      (nominalW s Lq Lκ LG) (nominalW s Lq Lκ LG) (nominalW s Lq Lκ LG)
      (nominalW s Lq Lκ LG)
      ≤ 52 * 6 ^ s * (s + 1) ^ 2 * MD.M (16 * nominalW s Lq Lκ LG + 8) := by
    simpa [unitBudget, mul_assoc] using h2
  exact le_trans h1 h2'

theorem mvTotalBitOps_schoolbook_le_four_pow
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (_hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    mvTotalBitOpsModel schoolbookMulModel s (actualCoordWidth GZ q) (actualGWidth GZ)
        (actualD2Width GZ q) (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q)
        (actualEpsWidth GZ q)
      ≤ 52 * 8192 ^ 2 * 4 ^ s * (s * (s + 1) ^ 2) *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := by
  let W := nominalW s Lq Lκ LG
  let X := LG + (s + 1) ^ 2 * (Lq + Lκ + 1)
  have hW0 := nominalW_le_poly s Lq Lκ LG
  change W ≤ 256 * X at hW0
  have hX1 : 1 ≤ X := by
    have h1 : 0 < (s + 1) ^ 2 := by positivity
    have h2 : 0 < Lq + Lκ + 1 := by omega
    have h3 : 0 < (s + 1) ^ 2 * (Lq + Lκ + 1) := Nat.mul_pos h1 h2
    dsimp only [X]
    omega
  have harg : 16 * W + 8 ≤ 8192 * X := by omega
  obtain ⟨hc, hg, hd, hp, hsec, he⟩ :=
    actual_widths_le_nominalW hG hs hqpow hκ hLG
  have hmono := mvTotalBitOpsModel_mono schoolbookMulModel (s := s) hc hg hd hp hsec he
  have hlev := mvLevelCost_uniform_le schoolbookMulModel s W (nominalW_ge_succ s Lq Lκ LG)
  have h4 : mvTotalBitOpsModel schoolbookMulModel s W W W W W W
      ≤ 52 * s * 4 ^ s * unitBudget schoolbookMulModel s W := by
    unfold mvTotalBitOpsModel
    calc s * mvLevelCost schoolbookMulModel s W W W W W W
        ≤ s * (52 * 4 ^ s * unitBudget schoolbookMulModel s W) :=
          Nat.mul_le_mul_left s hlev
      _ = 52 * s * 4 ^ s * unitBudget schoolbookMulModel s W := by ring
  have hM : schoolbookMulModel.M (16 * W + 8) ≤ 8192 ^ 2 * X ^ 2 := by
    unfold schoolbookMulModel
    have := Nat.pow_le_pow_left harg 2
    calc (16 * W + 8) ^ 2 ≤ (8192 * X) ^ 2 := this
      _ = 8192 ^ 2 * X ^ 2 := by ring
  calc mvTotalBitOpsModel schoolbookMulModel s (actualCoordWidth GZ q) (actualGWidth GZ)
          (actualD2Width GZ q) (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q)
          (actualEpsWidth GZ q)
      ≤ mvTotalBitOpsModel schoolbookMulModel s W W W W W W := hmono
    _ ≤ 52 * s * 4 ^ s * unitBudget schoolbookMulModel s W := h4
    _ = 52 * s * 4 ^ s * ((s + 1) ^ 2 * schoolbookMulModel.M (16 * W + 8)) := by
        unfold unitBudget; ring
    _ ≤ 52 * s * 4 ^ s * ((s + 1) ^ 2 * (8192 ^ 2 * X ^ 2)) := by gcongr
    _ = 52 * 8192 ^ 2 * 4 ^ s * (s * (s + 1) ^ 2) * X ^ 2 := by ring

theorem mvTotalBitOps_dominated_by_six_pow
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    mvTotalBitOpsModel schoolbookMulModel s (actualCoordWidth GZ q) (actualGWidth GZ)
        (actualD2Width GZ q) (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q)
        (actualEpsWidth GZ q)
      ≤ 52 * 8192 ^ 2 * 6 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := by
  have h := mvTotalBitOps_schoolbook_le_four_pow hs hG hq hqpow hκ hLG
  have hmul := mul_four_pow_le_six_pow s
  calc mvTotalBitOpsModel schoolbookMulModel s (actualCoordWidth GZ q) (actualGWidth GZ)
          (actualD2Width GZ q) (actualPrimKeyWidth GZ q) (actualSecKeyWidth GZ q)
          (actualEpsWidth GZ q)
      ≤ 52 * 8192 ^ 2 * 4 ^ s * (s * (s + 1) ^ 2) *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := h
    _ ≤ 52 * 8192 ^ 2 * 6 ^ s * (s + 1) ^ 2 *
          (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := by
        have h1 : 4 ^ s * s ≤ 6 ^ s := by
          rw [mul_comm]
          exact mul_four_pow_le_six_pow s
        have h2 : 4 ^ s * (s * (s + 1) ^ 2) ≤ 6 ^ s * (s + 1) ^ 2 := by
          calc 4 ^ s * (s * (s + 1) ^ 2) = (4 ^ s * s) * (s + 1) ^ 2 := by ring
            _ ≤ 6 ^ s * (s + 1) ^ 2 := Nat.mul_le_mul_right _ h1
        have h3 := Nat.mul_le_mul_right
          ((LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2) h2
        calc 52 * 8192 ^ 2 * 4 ^ s * (s * (s + 1) ^ 2) *
              (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2
            = 52 * 8192 ^ 2 * (4 ^ s * (s * (s + 1) ^ 2) *
                (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2) := by ring
          _ ≤ 52 * 8192 ^ 2 * (6 ^ s * (s + 1) ^ 2 *
                (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2) :=
              Nat.mul_le_mul_left _ h3
          _ = 52 * 8192 ^ 2 * 6 ^ s * (s + 1) ^ 2 *
                (LG + (s + 1) ^ 2 * (Lq + Lκ + 1)) ^ 2 := by ring

/-! ## Bridge from the synthetic `relaxBitOps` proxy -/

lemma relaxBitOpsPoly_le_unitBudget_schoolbook (s Lq Lκ LG : ℕ) :
    relaxBitOpsPoly s Lq Lκ LG ≤
      256 * unitBudget schoolbookMulModel s (nominalW s Lq Lκ LG) := by
  have hEq : relaxBitOpsPoly s Lq Lκ LG =
      64 * ((s + 1) ^ 2 * (nominalW s Lq Lκ LG) ^ 2) := by
    unfold relaxBitOpsPoly nominalW
    dsimp only
  rw [hEq]
  unfold unitBudget schoolbookMulModel
  have hW : nominalW s Lq Lκ LG ≤ 16 * nominalW s Lq Lκ LG + 8 := by omega
  have hsq := Nat.pow_le_pow_left hW 2
  have h1 : (s + 1) ^ 2 * (nominalW s Lq Lκ LG) ^ 2 ≤
      (s + 1) ^ 2 * (16 * nominalW s Lq Lκ LG + 8) ^ 2 :=
    Nat.mul_le_mul_left _ hsq
  calc 64 * ((s + 1) ^ 2 * (nominalW s Lq Lκ LG) ^ 2)
      ≤ 64 * ((s + 1) ^ 2 * (16 * nominalW s Lq Lκ LG + 8) ^ 2) :=
        Nat.mul_le_mul_left 64 h1
    _ ≤ 256 * ((s + 1) ^ 2 * (16 * nominalW s Lq Lκ LG + 8) ^ 2) :=
        Nat.mul_le_mul_right _ (by norm_num : 64 ≤ 256)

theorem old_dijkstra_proxy_le_new_budget_schoolbook
    {s Lq Lκ LG : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hs : 1 ≤ s) (hG : (matZtoR GZ).PosDef) (hq : 1 ≤ q)
    (hqpow : q ≤ 2 ^ Lq) (hκ : condG (matZtoR GZ) ≤ (2 : ℝ) ^ Lκ)
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    (3 ^ s * (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card) * actualStepCost GZ q
      ≤ 512 * 6 ^ s * (s + 1) ^ 2 *
          schoolbookMulModel.M (16 * nominalW s Lq Lκ LG + 8) := by
  have hold := (dijkstra_total_bit_ops_bound (s := s) hG hs hq hqpow hκ hLG).2
  rw [← shiftMQ_eq GZ hG q] at hold
  have hpoly := relaxBitOpsPoly_le_unitBudget_schoolbook s Lq Lκ LG
  calc (3 ^ s * (Rfinset (Hrat GZ q) (shiftMQ GZ q)).card) * actualStepCost GZ q
      ≤ 2 * 6 ^ s * relaxBitOpsPoly s Lq Lκ LG := le_of_lt hold
    _ ≤ 2 * 6 ^ s *
          (256 * unitBudget schoolbookMulModel s (nominalW s Lq Lκ LG)) :=
        Nat.mul_le_mul_left (2 * 6 ^ s) hpoly
    _ = 512 * 6 ^ s * (s + 1) ^ 2 *
          schoolbookMulModel.M (16 * nominalW s Lq Lκ LG + 8) := by
        unfold unitBudget schoolbookMulModel
        ring

/-! ## `LG` versus `log D_G` and the explicit `s^2` factor

`LG` is an explicit upper bound for `log₂ D_G`, where
`D_G = max_{i,j} |G_{ij}|`: `D_G ≤ 2^{LG}` (`DG_le_two_pow_LG`) and
`log₂ D_G ≤ LG` (`log2_DG_le_LG`).  The quadratic-form evaluation cost
`quadFormCost` carries an explicit `s^2` factor, giving the reading
`O~(6^s * poly(s) * (log D_G + s^2 * (log q + log κ(G))))`:
the `s^2` multiplies the bit-width of the coordinate/Gram data
`log D_G + log q + log κ(G)`. -/

lemma DG_le_two_pow_LG {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {LG : ℕ}
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs)) ≤ 2 ^ LG :=
  sup_abs_entry_GZ_le_two_pow hLG

lemma log2_DG_le_LG {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {LG : ℕ}
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    Nat.log2 (Finset.univ.sup (fun i : Fin s =>
      Finset.univ.sup (fun j : Fin s => (GZ i j).natAbs))) ≤ LG :=
  nat_log2_le_of_le_two_pow (DG_le_two_pow_LG hLG)

lemma actualGWidth_le_LG_succ {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {LG : ℕ}
    (hLG : ∀ i j : Fin s, (GZ i j).natAbs ≤ 2 ^ LG) :
    actualGWidth GZ ≤ LG + 1 :=
  actualGWidth_le hLG
end

end VoronoiHalving6sFullLean4

#print axioms VoronoiHalving6sFullLean4.heapSiftUp_bound
#print axioms VoronoiHalving6sFullLean4.heapSiftDown_levels_le
#print axioms VoronoiHalving6sFullLean4.heapExtractMin_levels_le
#print axioms VoronoiHalving6sFullLean4.heapDecreaseKey_levels_le
#print axioms VoronoiHalving6sFullLean4.step1PriorityQueueHeapOps_le
#print axioms VoronoiHalving6sFullLean4.step1_transitions_bound
#print axioms VoronoiHalving6sFullLean4.step2_anchor_counts
#print axioms VoronoiHalving6sFullLean4.step3_step4_pruned_pair_count
#print axioms VoronoiHalving6sFullLean4.step3_mod2_coverage
#print axioms VoronoiHalving6sFullLean4.step4_mod4_coverage
#print axioms VoronoiHalving6sFullLean4.mvTotalBitOps_model_bound
#print axioms VoronoiHalving6sFullLean4.mvTotalBitOps_schoolbook_le_four_pow
#print axioms VoronoiHalving6sFullLean4.mvTotalBitOps_dominated_by_six_pow
#print axioms VoronoiHalving6sFullLean4.full_batched_mod2_mod4_bit_complexity_model
#print axioms VoronoiHalving6sFullLean4.full_batched_mod2_mod4_bit_complexity_schoolbook
#print axioms VoronoiHalving6sFullLean4.full_batched_mod2_mod4_bit_complexity_quasilinear
#print axioms VoronoiHalving6sFullLean4.full_batched_mod2_mod4_working_memory_bound
#print axioms VoronoiHalving6sFullLean4.workingMemory_retains_LG_nominal
#print axioms VoronoiHalving6sFullLean4.condG_scale_invariance_memory_retains_LG
#print axioms VoronoiHalving6sFullLean4.relaxBitOpsPoly_le_unitBudget_schoolbook
#print axioms VoronoiHalving6sFullLean4.old_dijkstra_proxy_le_new_budget_schoolbook

#print axioms VoronoiHalving6sFullLean4.DG_le_two_pow_LG
#print axioms VoronoiHalving6sFullLean4.log2_DG_le_LG
#print axioms VoronoiHalving6sFullLean4.actualGWidth_le_LG_succ
