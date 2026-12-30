import VoronoiHalving6sFullLean4.FullBitComplexityModel
import Mathlib.Tactic.GCongr

namespace VoronoiHalving6sFullLean4
open scoped BigOperators
open Matrix
open ShiftCVP

noncomputable section

def heapKeyAt {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (i : ℕ) : ℤ :=
  combinedHeapKey den (st.tab (getHeapCoset st i))


def EdgeLe {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (j : ℕ) : Prop :=
  heapKeyAt den st ((j - 1) / 2) ≤ heapKeyAt den st j


def MinHeapInv {s : ℕ} (den : ℕ) (st : IndexedHeapState s) : Prop :=
  ∀ j : ℕ, 0 < j → j < st.heap.length → EdgeLe den st j


def HeapPosInv {s : ℕ} (st : IndexedHeapState s) : Prop :=
  (∀ i : ℕ, i < st.heap.length →
      (st.tab (getHeapCoset st i)).present = true ∧
      (st.tab (getHeapCoset st i)).settled = false ∧
      (st.tab (getHeapCoset st i)).heapPos = i) ∧
  (∀ c : V3 s, (st.tab c).present = true → (st.tab c).settled = false →
      (st.tab c).heapPos < st.heap.length ∧
        getHeapCoset st (st.tab c).heapPos = c)


def SiftUpInv {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (i : ℕ) : Prop :=
  (∀ j : ℕ, 0 < j → j < st.heap.length → j ≠ i → EdgeLe den st j) ∧
  (0 < i → i < st.heap.length →
      ∀ j : ℕ, 0 < j → j < st.heap.length → (j - 1) / 2 = i →
        heapKeyAt den st ((i - 1) / 2) ≤ heapKeyAt den st j)


def SiftDownInv {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (i : ℕ) : Prop :=
  (∀ j : ℕ, 0 < j → j < st.heap.length → j ≠ 2 * i + 1 → j ≠ 2 * i + 2 →
      EdgeLe den st j) ∧
  (0 < i → i < st.heap.length →
      ∀ j : ℕ, j < st.heap.length → (j = i ∨ j = 2 * i + 1 ∨ j = 2 * i + 2) →
        heapKeyAt den st ((i - 1) / 2) ≤ heapKeyAt den st j)


lemma MinHeapInv.root_le {s : ℕ} {den : ℕ} {st : IndexedHeapState s}
    (h : MinHeapInv den st) :
    ∀ i : ℕ, i < st.heap.length → heapKeyAt den st 0 ≤ heapKeyAt den st i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · have hp : (i - 1) / 2 < i := by
          have h1 : (i - 1) / 2 ≤ i - 1 := Nat.div_le_self _ _
          omega
        have hplen : (i - 1) / 2 < st.heap.length := lt_trans hp hi
        exact le_trans (ih ((i - 1) / 2) hp hplen) (h i hpos hi)


lemma HeapPosInv.distinct {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {i j : ℕ} (hi : i < st.heap.length) (hj : j < st.heap.length)
    (h : getHeapCoset st i = getHeapCoset st j) : i = j := by
  have h1 := (hpos.1 i hi).2.2
  have h2 := (hpos.1 j hj).2.2
  rw [h] at h1
  omega


lemma HeapPosInv.length_le_card {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st) :
    st.heap.length ≤ Fintype.card (V3 s) := by
  classical
  let f : Fin st.heap.length → V3 s := fun i => getHeapCoset st i.1
  have hinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (hpos.distinct a.2 b.2 hab)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard


lemma HeapPosInv.length_le_three_pow {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st) :
    st.heap.length ≤ 3 ^ s := by
  have h := hpos.length_le_card
  rwa [card_V3 s] at h


lemma HeapPosInv.heapPos_lt {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {c : V3 s} (hp : (st.tab c).present = true) (hset : (st.tab c).settled = false) :
    (st.tab c).heapPos < st.heap.length := (hpos.2 c hp hset).1

section ListD


lemma getD_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl


lemma getD_of_ge {α : Type*} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl


lemma getD_set_self {α : Type*} (l : List α) (i : ℕ) (a d : α) (h : i < l.length) :
    (l.set i a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_left (show i = i from rfl)]
  rw [ite_eq_left h]
  rfl


lemma getD_set_of_ne {α : Type*} (l : List α) {i j : ℕ} (a d : α) (h : j ≠ i) :
    (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right (show ¬ (i = j) from fun hh => h hh.symm)]


lemma getD_append_singleton {α : Type*} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d =
      if j < l.length then l.getD j d else if j = l.length then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hj : j < l.length
  · rw [ite_eq_left hj, ite_eq_left hj, ← List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hj, ite_eq_right hj]
    by_cases hje : j = l.length
    · subst hje
      simp
    · rw [ite_eq_right hje]
      obtain ⟨k, hk⟩ : ∃ k, j - l.length = k + 1 := ⟨j - l.length - 1, by omega⟩
      rw [hk]
      simp


lemma getD_dropLast {α : Type*} (l : List α) (d : α) (j : ℕ) :
    l.dropLast.getD j d = if j < l.length - 1 then l.getD j d else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  by_cases hj : j < l.length - 1
  · rw [ite_eq_left hj, ite_eq_left hj, ← List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hj, ite_eq_right hj]
    rfl

end ListD


lemma getHeapCoset_of_lt {s : ℕ} {st : IndexedHeapState s} {i : ℕ}
    (h : i < st.heap.length) : getHeapCoset st i = st.heap[i] := getD_of_lt h


lemma getHeapCoset_of_ge {s : ℕ} {st : IndexedHeapState s} {i : ℕ}
    (h : st.heap.length ≤ i) : getHeapCoset st i = 0 := getD_of_ge h


lemma swap_heap_eq {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) :
    (swapHeapEntries st i j).heap =
      (st.heap.set i (getHeapCoset st j)).set j (getHeapCoset st i) := rfl


lemma swap_heap_length {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) :
    (swapHeapEntries st i j).heap.length = st.heap.length := by
  simp [swapHeapEntries]


lemma swap_get_left {s : ℕ} (st : IndexedHeapState s) {i j : ℕ}
    (hi : i < st.heap.length) (hij : i ≠ j) :
    getHeapCoset (swapHeapEntries st i j) i = getHeapCoset st j := by
  unfold getHeapCoset
  rw [swap_heap_eq]
  rw [getD_set_of_ne (l := st.heap.set i (getHeapCoset st j)) (i := j) (j := i)
    (a := getHeapCoset st i) (d := 0) (h := hij)]
  exact getD_set_self (l := st.heap) (i := i) (a := getHeapCoset st j) (d := 0) hi


lemma swap_get_right {s : ℕ} (st : IndexedHeapState s) {i j : ℕ}
    (hj : j < st.heap.length) :
    getHeapCoset (swapHeapEntries st i j) j = getHeapCoset st i := by
  unfold getHeapCoset
  rw [swap_heap_eq]
  exact getD_set_self (l := (st.heap.set i (getHeapCoset st j)))
    (i := j) (a := getHeapCoset st i) (d := 0) (by simpa using hj)


lemma swap_get_other {s : ℕ} (st : IndexedHeapState s) {i j k : ℕ}
    (hki : k ≠ i) (hkj : k ≠ j) :
    getHeapCoset (swapHeapEntries st i j) k = getHeapCoset st k := by
  unfold getHeapCoset
  rw [swap_heap_eq]
  rw [getD_set_of_ne (l := st.heap.set i (getHeapCoset st j)) (i := j) (j := k)
    (a := getHeapCoset st i) (d := 0) (h := hkj)]
  exact getD_set_of_ne (l := st.heap) (i := i) (j := k)
    (a := getHeapCoset st j) (d := 0) (h := hki)


lemma heapSlot_update_heapPos_update {s : ℕ} (sl : HeapSlot s) (a b : ℕ) :
    { { sl with heapPos := a } with heapPos := b } = { sl with heapPos := b } := rfl


lemma swap_tab_apply {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    (swapHeapEntries st i j).tab c =
      if c = getHeapCoset st j then { st.tab c with heapPos := i }
      else if c = getHeapCoset st i then { st.tab c with heapPos := j }
      else st.tab c := by
  unfold swapHeapEntries
  dsimp only
  by_cases h2 : c = getHeapCoset st j
  · subst c
    by_cases h1 : getHeapCoset st j = getHeapCoset st i
    · simp [h1]
    · simp [h1]
  · by_cases h1 : c = getHeapCoset st i
    · subst c
      simp [Function.update_apply, h2]
    · simp [Function.update_apply, h1, h2]


lemma swap_tab_cj {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) :
    (swapHeapEntries st i j).tab (getHeapCoset st j) =
      { st.tab (getHeapCoset st j) with heapPos := i } := by
  rw [swap_tab_apply]
  simp


lemma swap_tab_ci {s : ℕ} (st : IndexedHeapState s) {i j : ℕ}
    (hne : getHeapCoset st i ≠ getHeapCoset st j) :
    (swapHeapEntries st i j).tab (getHeapCoset st i) =
      { st.tab (getHeapCoset st i) with heapPos := j } := by
  rw [swap_tab_apply]
  simp [hne]


lemma swap_tab_other {s : ℕ} (st : IndexedHeapState s) {i j : ℕ} {c : V3 s}
    (hci : c ≠ getHeapCoset st i) (hcj : c ≠ getHeapCoset st j) :
    (swapHeapEntries st i j).tab c = st.tab c := by
  rw [swap_tab_apply]
  simp [hci, hcj]


lemma swap_tab_present {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    ((swapHeapEntries st i j).tab c).present = (st.tab c).present := by
  rw [swap_tab_apply]
  split_ifs <;> rfl


lemma swap_tab_settled {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    ((swapHeapEntries st i j).tab c).settled = (st.tab c).settled := by
  rw [swap_tab_apply]
  split_ifs <;> rfl


lemma swap_tab_coord {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    ((swapHeapEntries st i j).tab c).coord = (st.tab c).coord := by
  rw [swap_tab_apply]
  split_ifs <;> rfl


lemma swap_tab_primKey {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    ((swapHeapEntries st i j).tab c).primKey = (st.tab c).primKey := by
  rw [swap_tab_apply]
  split_ifs <;> rfl


lemma swap_tab_secKey {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    ((swapHeapEntries st i j).tab c).secKey = (st.tab c).secKey := by
  rw [swap_tab_apply]
  split_ifs <;> rfl


lemma heapKeyAt_swap_left {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i j : ℕ}
    (hi : i < st.heap.length) (hij : i ≠ j) :
    heapKeyAt den (swapHeapEntries st i j) i = heapKeyAt den st j := by
  unfold heapKeyAt
  rw [swap_get_left st hi hij]
  rw [swap_tab_cj]
  rfl


lemma heapKeyAt_swap_right {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i j : ℕ}
    (hpos : HeapPosInv st) (hi : i < st.heap.length) (hj : j < st.heap.length)
    (hij : i ≠ j) :
    heapKeyAt den (swapHeapEntries st i j) j = heapKeyAt den st i := by
  have hne : getHeapCoset st i ≠ getHeapCoset st j := by
    intro h
    exact hij (hpos.distinct hi hj h)
  unfold heapKeyAt
  rw [swap_get_right st hj]
  rw [swap_tab_ci st hne]
  rfl


lemma heapKeyAt_swap_other {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i j k : ℕ}
    (hpos : HeapPosInv st) (hi : i < st.heap.length) (hj : j < st.heap.length)
    (hk : k < st.heap.length) (hki : k ≠ i) (hkj : k ≠ j) :
    heapKeyAt den (swapHeapEntries st i j) k = heapKeyAt den st k := by
  have hci : getHeapCoset st k ≠ getHeapCoset st i := by
    intro h
    exact hki (hpos.distinct hk hi h)
  have hcj : getHeapCoset st k ≠ getHeapCoset st j := by
    intro h
    exact hkj (hpos.distinct hk hj h)
  unfold heapKeyAt
  rw [swap_get_other st hki hkj]
  rw [swap_tab_other st hci hcj]


lemma heapPosInv_swap {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {i j : ℕ} (hi : i < st.heap.length) (hj : j < st.heap.length) (hij : i ≠ j) :
    HeapPosInv (swapHeapEntries st i j) := by
  have hlen : (swapHeapEntries st i j).heap.length = st.heap.length := swap_heap_length st i j
  have hci : getHeapCoset st i = st.heap[i] := getHeapCoset_of_lt hi
  have hcj : getHeapCoset st j = st.heap[j] := getHeapCoset_of_lt hj
  have hne : getHeapCoset st i ≠ getHeapCoset st j := by
    intro h
    exact hij (hpos.distinct hi hj h)
  constructor
  · intro k hk
    have hkold : k < st.heap.length := by omega
    by_cases hki : k = i
    · subst hki
      rw [swap_get_left st hi hij, swap_tab_cj]
      exact ⟨(hpos.1 j hj).1, (hpos.1 j hj).2.1, rfl⟩
    · by_cases hkj : k = j
      · subst hkj
        rw [swap_get_right st hj, swap_tab_ci st hne]
        exact ⟨(hpos.1 i hi).1, (hpos.1 i hi).2.1, rfl⟩
      · have hci' : getHeapCoset st k ≠ getHeapCoset st i := by
          intro h
          exact hki (hpos.distinct hkold hi h)
        have hcj' : getHeapCoset st k ≠ getHeapCoset st j := by
          intro h
          exact hkj (hpos.distinct hkold hj h)
        rw [swap_get_other st hki hkj, swap_tab_other st hci' hcj']
        exact hpos.1 k hkold
  · intro c hp hs
    have hp0 : (st.tab c).present = true := by
      rw [← swap_tab_present st i j c]
      exact hp
    have hs0 : (st.tab c).settled = false := by
      rw [← swap_tab_settled st i j c]
      exact hs
    have hmem := hpos.2 c hp0 hs0
    by_cases hci' : c = getHeapCoset st i
    · have htab : (swapHeapEntries st i j).tab c = { st.tab c with heapPos := j } := by
        rw [hci', swap_tab_ci st hne]
      have hheapPos : ((swapHeapEntries st i j).tab c).heapPos = j := by rw [htab]
      refine ⟨?_, ?_⟩
      · rw [hheapPos]
        omega
      · rw [hheapPos, swap_get_right st hj, ← hci']
    · by_cases hcj' : c = getHeapCoset st j
      · have htab : (swapHeapEntries st i j).tab c = { st.tab c with heapPos := i } := by
          rw [hcj', swap_tab_cj]
        have hheapPos : ((swapHeapEntries st i j).tab c).heapPos = i := by rw [htab]
        refine ⟨?_, ?_⟩
        · rw [hheapPos]
          omega
        · rw [hheapPos, swap_get_left st hi hij, ← hcj']
      · have hkc_ne_i : (st.tab c).heapPos ≠ i := by
          intro h
          have : getHeapCoset st i = c := by
            rw [← h]
            exact hmem.2
          exact hci' this.symm
        have hkc_ne_j : (st.tab c).heapPos ≠ j := by
          intro h
          have : getHeapCoset st j = c := by
            rw [← h]
            exact hmem.2
          exact hcj' this.symm
        rw [swap_tab_other st hci' hcj']
        refine ⟨?_, ?_⟩
        · show (st.tab c).heapPos < (swapHeapEntries st i j).heap.length
          omega
        · rw [swap_get_other st hkc_ne_i hkc_ne_j]
          exact hmem.2



lemma parent_lt {j : ℕ} (hj : 0 < j) : (j - 1) / 2 < j := by
  have h1 : (j - 1) / 2 ≤ j - 1 := Nat.div_le_self _ _
  omega


lemma siftUpInv_of_minHeap {s : ℕ} {den : ℕ} {st : IndexedHeapState s} {i : ℕ}
    (h : MinHeapInv den st) : SiftUpInv den st i := by
  refine ⟨fun j hj0 hj _ => h j hj0 hj, ?_⟩
  intro hi0 hi j hj0 hj hpar
  have h1 := h i hi0 hi
  have h2 := h j hj0 hj
  unfold EdgeLe at h1 h2
  rw [hpar] at h2
  exact le_trans h1 h2


lemma siftUpInv_to_minHeap {s : ℕ} {den : ℕ} {st : IndexedHeapState s} {i : ℕ}
    (h : SiftUpInv den st i) (hedge : 0 < i → i < st.heap.length → EdgeLe den st i) :
    MinHeapInv den st := by
  intro j hj0 hj
  by_cases hji : j = i
  · subst hji
    exact hedge hj0 hj
  · exact h.1 j hj0 hj hji


lemma siftUpInv_swap {s : ℕ} (den : ℕ) {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {i : ℕ} (hi : i < st.heap.length) (hi0 : 0 < i)
    (hs : SiftUpInv den st i)
    (hviol : heapKeyAt den st i < heapKeyAt den st ((i - 1) / 2)) :
    SiftUpInv den (swapHeapEntries st i ((i - 1) / 2)) ((i - 1) / 2) := by
  set p := (i - 1) / 2 with hpdef
  have hp_lt : p < i := by
    rw [hpdef]
    exact parent_lt hi0
  have hp_len : p < st.heap.length := lt_trans hp_lt hi
  have hlen : (swapHeapEntries st i p).heap.length = st.heap.length := swap_heap_length st i p
  have hne : i ≠ p := by omega
  constructor
  · intro j hj0 hjlen hjp
    have hjlen0 : j < st.heap.length := by omega
    unfold EdgeLe
    by_cases hji : j = i
    · subst j
      have e1 : (i - 1) / 2 = p := hpdef.symm
      rw [e1]
      rw [heapKeyAt_swap_right den st hpos hi hp_len hne,
        heapKeyAt_swap_left den st hi hne]
      exact le_of_lt hviol
    · by_cases hpar : (j - 1) / 2 = i
      · have hjp' : j ≠ p := by
          have hji_lt : i < j := by
            have h1 : (j - 1) / 2 ≤ j - 1 := Nat.div_le_self _ _
            omega
          omega
        rw [hpar]
        rw [heapKeyAt_swap_left den st hi hne,
          heapKeyAt_swap_other den st hpos hi hp_len hjlen0 hji hjp']
        have h := hs.2 hi0 hi j hj0 hjlen0 hpar
        rw [← hpdef] at h
        exact h
      · by_cases hparp : (j - 1) / 2 = p
        · have hjp' : j ≠ p := by
            intro h
            rw [h] at hparp
            have := parent_lt hj0
            omega
          rw [hparp]
          rw [heapKeyAt_swap_right den st hpos hi hp_len hne,
            heapKeyAt_swap_other den st hpos hi hp_len hjlen0 hji hjp']
          have hle := hs.1 j hj0 hjlen0 hji
          unfold EdgeLe at hle
          rw [hparp] at hle
          exact le_trans (le_of_lt hviol) hle
        · have hplen' : (j - 1) / 2 < st.heap.length := by
            have := parent_lt hj0
            omega
          rw [heapKeyAt_swap_other den st hpos hi hp_len hjlen0 hji hjp]
          rw [heapKeyAt_swap_other den st hpos hi hp_len hplen' hpar hparp]
          exact hs.1 j hj0 hjlen0 hji
  · intro hp0 hplen' j hj0 hjlen hparj
    have hp0' : 0 < p := hp0
    have hp_old_len : p < st.heap.length := by omega
    have hjp : j ≠ p := by
      intro h
      rw [h] at hparj
      have := parent_lt hp0'
      omega
    have hgp_lt : (p - 1) / 2 < p := parent_lt hp0'
    have hgp_ne_i : (p - 1) / 2 ≠ i := by omega
    have hgp_ne_p : (p - 1) / 2 ≠ p := by omega
    have hgp_len : (p - 1) / 2 < st.heap.length := lt_trans hgp_lt hp_old_len
    have hgp_swap : heapKeyAt den (swapHeapEntries st i p) ((p - 1) / 2) =
        heapKeyAt den st ((p - 1) / 2) :=
      heapKeyAt_swap_other den st hpos hi hp_len hgp_len hgp_ne_i hgp_ne_p
    have hjlen0 : j < st.heap.length := by omega
    by_cases hji : j = i
    · subst j
      rw [hgp_swap, heapKeyAt_swap_left den st hi hne]
      have hle := hs.1 p hp0' hp_old_len (by omega : p ≠ i)
      unfold EdgeLe at hle
      exact hle
    · rw [hgp_swap, heapKeyAt_swap_other den st hpos hi hp_len hjlen0 hji hjp]
      have hle1 := hs.1 p hp0' hp_old_len (by omega : p ≠ i)
      unfold EdgeLe at hle1
      have hle2 := hs.1 j hj0 hjlen0 hji
      unfold EdgeLe at hle2
      rw [hparj] at hle2
      exact le_trans hle1 hle2


lemma heapSiftUp_spec {s : ℕ} (den wp ws we : ℕ) :
    ∀ (i : ℕ) (st : IndexedHeapState s),
      HeapPosInv st → SiftUpInv den st i → i < st.heap.length →
      MinHeapInv den (heapSiftUp den wp ws we st i).1 ∧
      HeapPosInv (heapSiftUp den wp ws we st i).1 ∧
      (heapSiftUp den wp ws we st i).2.1 ≤ heapDepth i ∧
      (heapSiftUp den wp ws we st i).2.2 ≤
        heapDepth i * heapLevelCost s wp ws we + 2 * costCell (heapIndexWidth s) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro st hpos hs hi
      rw [heapSiftUp]
      by_cases hi0 : i = 0
      · subst hi0
        have hmin : MinHeapInv den st :=
          siftUpInv_to_minHeap hs (fun h => absurd h (lt_irrefl 0))
        exact ⟨hmin, hpos, Nat.zero_le _, Nat.zero_le _⟩
      · simp only [dite_eq_right hi0]
        have hp_lt : (i - 1) / 2 < i := parent_lt (by omega : 0 < i)
        have hp_len : (i - 1) / 2 < st.heap.length := lt_trans hp_lt hi
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st ((i - 1) / 2)))
            (st.tab (getHeapCoset st i)) = true
        · simp only [ite_eq_left hle]
          have hedge : EdgeLe den st i := by
            unfold EdgeLe heapKeyAt
            exact (heapKeyLe_true_iff den _ _).mp hle
          have hmin : MinHeapInv den st :=
            siftUpInv_to_minHeap hs (fun _ _ => hedge)
          have hd : 1 ≤ heapDepth i := by
            have hpd := heapDepth_parent (i := i) (by omega : 0 < i)
            omega
          have hlev : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
              ≤ heapLevelCost s wp ws we := by
            unfold heapLevelCost
            omega
          have hmul : heapLevelCost s wp ws we ≤
              heapDepth i * heapLevelCost s wp ws we := by
            calc heapLevelCost s wp ws we = 1 * heapLevelCost s wp ws we := by ring
              _ ≤ heapDepth i * heapLevelCost s wp ws we :=
                  Nat.mul_le_mul_right _ hd
          refine ⟨hmin, hpos, Nat.zero_le _, ?_⟩
          exact le_trans (le_trans hlev hmul) (Nat.le_add_right _ _)
        · simp only [ite_eq_right hle]
          have hviol : heapKeyAt den st i < heapKeyAt den st ((i - 1) / 2) := by
            unfold heapKeyAt
            have hnot : ¬ combinedHeapKey den (st.tab (getHeapCoset st ((i - 1) / 2))) ≤
                combinedHeapKey den (st.tab (getHeapCoset st i)) := by
              intro h
              exact hle ((heapKeyLe_true_iff den _ _).mpr h)
            exact lt_of_not_ge hnot
          have hne : i ≠ (i - 1) / 2 := by omega
          have hpos' : HeapPosInv (swapHeapEntries st i ((i - 1) / 2)) :=
            heapPosInv_swap hpos hi hp_len hne
          have hs' : SiftUpInv den (swapHeapEntries st i ((i - 1) / 2)) ((i - 1) / 2) :=
            siftUpInv_swap den hpos hi (by omega : 0 < i) hs hviol
          have hrec := ih ((i - 1) / 2) hp_lt (swapHeapEntries st i ((i - 1) / 2))
            hpos' hs' (by rw [swap_heap_length]; exact hp_len)
          have hdepth : heapDepth i = 1 + heapDepth ((i - 1) / 2) :=
            heapDepth_parent (by omega : 0 < i)
          have hcost : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
              heapSwapCost s = heapLevelCost s wp ws we := by
            unfold heapLevelCost
            ring
          refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
          · -- levels
            have h1 : (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2))
                ((i - 1) / 2)).2.1 + 1 ≤ heapDepth ((i - 1) / 2) + 1 :=
              Nat.succ_le_succ hrec.2.2.1
            omega
          · -- cost
            have h2 : heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                heapSwapCost s +
                (heapSiftUp den wp ws we (swapHeapEntries st i ((i - 1) / 2))
                  ((i - 1) / 2)).2.2
                ≤ heapLevelCost s wp ws we +
                  (heapDepth ((i - 1) / 2) * heapLevelCost s wp ws we +
                    2 * costCell (heapIndexWidth s)) := by
              rw [hcost]
              exact Nat.add_le_add_left hrec.2.2.2 _
            have h3 : heapLevelCost s wp ws we +
                (heapDepth ((i - 1) / 2) * heapLevelCost s wp ws we +
                  2 * costCell (heapIndexWidth s)) =
                (1 + heapDepth ((i - 1) / 2)) * heapLevelCost s wp ws we +
                  2 * costCell (heapIndexWidth s) := by ring
            rw [h3, ← hdepth] at h2
            exact h2



lemma eq_left_or_right_of_parent {i j : ℕ} (hj : 0 < j) (h : (j - 1) / 2 = i) :
    j = 2 * i + 1 ∨ j = 2 * i + 2 := by
  have hm := Nat.div_add_mod (j - 1) 2
  rw [h] at hm
  have hmod : (j - 1) % 2 = 0 ∨ (j - 1) % 2 = 1 := by
    have := Nat.mod_lt (j - 1) (by norm_num : 0 < 2)
    omega
  omega


lemma three_pow_lt_two_pow_two_mul_local {s : ℕ} (hs : 1 ≤ s) :
    3 ^ s < 2 ^ (2 * s) := by
  have hpow : 3 ^ s < 4 ^ s :=
    Nat.pow_lt_pow_left (by norm_num : (3 : ℕ) < 4) (by omega : s ≠ 0)
  have h4 : (4 : ℕ) ^ s = 2 ^ (2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rwa [h4] at hpow


lemma three_pow_lt_two_pow_indexWidth_local {s : ℕ} (hs : 1 ≤ s) :
    3 ^ s < 2 ^ (heapIndexWidth s) := by
  have h1 := three_pow_lt_two_pow_two_mul_local hs
  have h2 : 2 ^ (2 * s) < 2 ^ (2 * s + 1) :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 2 * s < 2 * s + 1)
  unfold heapIndexWidth
  exact lt_trans h1 h2


lemma chooseChild_cases {s : ℕ} (den : ℕ) (st : IndexedHeapState s) (i : ℕ) :
    chooseChild den st i = 2 * i + 1 ∨ chooseChild den st i = 2 * i + 2 := by
  unfold chooseChild
  dsimp only
  by_cases hr : 2 * i + 2 < st.heap.length
  · rw [ite_eq_left hr]
    by_cases hle : heapKeyLe den (st.tab (getHeapCoset st (2 * i + 2)))
        (st.tab (getHeapCoset st (2 * i + 1))) = true
    · rw [ite_eq_left hle]
      exact Or.inr rfl
    · rw [ite_eq_right hle]
      exact Or.inl rfl
  · rw [ite_eq_right hr]
    exact Or.inl rfl


lemma chooseChild_lt {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i : ℕ}
    (hl : 2 * i + 1 < st.heap.length) : chooseChild den st i < st.heap.length := by
  unfold chooseChild
  dsimp only
  by_cases hr : 2 * i + 2 < st.heap.length
  · rw [ite_eq_left hr]
    by_cases hle : heapKeyLe den (st.tab (getHeapCoset st (2 * i + 2)))
        (st.tab (getHeapCoset st (2 * i + 1))) = true
    · rw [ite_eq_left hle]
      exact hr
    · rw [ite_eq_right hle]
      omega
  · rw [ite_eq_right hr]
    exact hl


lemma chooseChild_gt {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i : ℕ}
    (_hl : 2 * i + 1 < st.heap.length) : i < chooseChild den st i := by
  rcases chooseChild_cases den st i with h | h <;> omega


lemma chooseChild_le {s : ℕ} (den : ℕ) (st : IndexedHeapState s) {i j : ℕ}
    (hl : 2 * i + 1 < st.heap.length)
    (hj : j = 2 * i + 1 ∨ j = 2 * i + 2) (hjlen : j < st.heap.length) :
    heapKeyAt den st (chooseChild den st i) ≤ heapKeyAt den st j := by
  unfold heapKeyAt
  by_cases hr : 2 * i + 2 < st.heap.length
  · unfold chooseChild
    dsimp only
    rw [ite_eq_left hr]
    by_cases hle : heapKeyLe den (st.tab (getHeapCoset st (2 * i + 2)))
        (st.tab (getHeapCoset st (2 * i + 1))) = true
    · rw [ite_eq_left hle]
      have hle' := (heapKeyLe_true_iff den _ _).mp hle
      rcases hj with h | h
      · subst h
        exact hle'
      · subst h
        exact le_rfl
    · rw [ite_eq_right hle]
      have hlt : combinedHeapKey den (st.tab (getHeapCoset st (2 * i + 1))) <
          combinedHeapKey den (st.tab (getHeapCoset st (2 * i + 2))) := by
        have hnot : ¬ combinedHeapKey den (st.tab (getHeapCoset st (2 * i + 2))) ≤
            combinedHeapKey den (st.tab (getHeapCoset st (2 * i + 1))) := by
          intro h
          exact hle ((heapKeyLe_true_iff den _ _).mpr h)
        exact lt_of_not_ge hnot
      rcases hj with h | h
      · subst h
        exact le_rfl
      · subst h
        exact le_of_lt hlt
  · have hjl : j = 2 * i + 1 := by
      rcases hj with h | h
      · exact h
      · omega
    subst hjl
    unfold chooseChild
    dsimp only
    rw [ite_eq_right hr]


lemma siftDownInv_swap {s : ℕ} (den : ℕ) {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {i : ℕ} (hi : i < st.heap.length) (hl : 2 * i + 1 < st.heap.length)
    (hs : SiftDownInv den st i)
    (hviol : heapKeyAt den st (chooseChild den st i) < heapKeyAt den st i) :
    SiftDownInv den (swapHeapEntries st i (chooseChild den st i))
      (chooseChild den st i) := by
  set b := chooseChild den st i with hbdef
  have hb_lt : b < st.heap.length := chooseChild_lt den st hl
  have hi_lt_b : i < b := chooseChild_gt den st hl
  have hne : i ≠ b := by omega
  have hb_cases : b = 2 * i + 1 ∨ b = 2 * i + 2 := chooseChild_cases den st i
  have hb_par : (b - 1) / 2 = i := by
    rcases hb_cases with h | h <;> rw [h] <;> omega
  have hlen : (swapHeapEntries st i b).heap.length = st.heap.length := swap_heap_length st i b
  constructor
  · intro j hj0 hjlen hjb1 hjb2
    have hjlen0 : j < st.heap.length := by omega
    unfold EdgeLe
    by_cases hji : j = i
    · subst j
      have h1 : heapKeyAt den st ((i - 1) / 2) ≤ heapKeyAt den st b :=
        hs.2 (by omega : 0 < i) hi b hb_lt (Or.inr hb_cases)
      have hp_lt_i : (i - 1) / 2 < i := parent_lt (by omega : 0 < i)
      have hplt : (i - 1) / 2 < st.heap.length := lt_trans hp_lt_i hi
      rw [heapKeyAt_swap_other den st hpos hi hb_lt hplt (by omega) (by omega),
          heapKeyAt_swap_left den st hi hne]
      exact h1
    · by_cases hjb : j = b
      · subst j
        rw [hb_par, heapKeyAt_swap_left den st hi hne,
            heapKeyAt_swap_right den st hpos hi hb_lt hne]
        exact le_of_lt hviol
      · by_cases hpar : (j - 1) / 2 = i
        · have hj_cases := eq_left_or_right_of_parent hj0 hpar
          have hle := chooseChild_le den st hl hj_cases hjlen0
          rw [hpar, heapKeyAt_swap_left den st hi hne,
              heapKeyAt_swap_other den st hpos hi hb_lt hjlen0 hji hjb]
          exact hle
        · by_cases hpar_b : (j - 1) / 2 = b
          · exfalso
            rcases eq_left_or_right_of_parent hj0 hpar_b with h | h
            · exact hjb1 h
            · exact hjb2 h
          · have hpar_lt : (j - 1) / 2 < st.heap.length := by
              have := parent_lt hj0
              omega
            rw [heapKeyAt_swap_other den st hpos hi hb_lt hjlen0 hji hjb,
                heapKeyAt_swap_other den st hpos hi hb_lt hpar_lt hpar hpar_b]
            have hjl : j ≠ 2 * i + 1 := by
              intro h
              apply hpar
              rw [h]
              omega
            have hjr : j ≠ 2 * i + 2 := by
              intro h
              apply hpar
              rw [h]
              omega
            exact hs.1 j hj0 hjlen0 hjl hjr
  · intro hb0 hblen j hjlen hjcase
    have hb0' : 0 < b := by omega
    have hjlen0 : j < st.heap.length := by omega
    rw [hb_par, heapKeyAt_swap_left den st hi hne]
    rcases hjcase with h | h | h
    · subst j
      rw [heapKeyAt_swap_right den st hpos hi hb_lt hne]
      exact le_of_lt hviol
    · subst j
      have hne_i : 2 * b + 1 ≠ i := by omega
      have hne_b : 2 * b + 1 ≠ b := by omega
      have hlt : 2 * b + 1 < st.heap.length := by omega
      have hl_ne : 2 * b + 1 ≠ 2 * i + 1 := by omega
      have hr_ne : 2 * b + 1 ≠ 2 * i + 2 := by omega
      rw [heapKeyAt_swap_other den st hpos hi hb_lt hlt hne_i hne_b]
      have hle := hs.1 (2 * b + 1) (by omega) hlt hl_ne hr_ne
      unfold EdgeLe at hle
      rw [show (2 * b + 1 - 1) / 2 = b by omega] at hle
      exact hle
    · subst j
      have hne_i : 2 * b + 2 ≠ i := by omega
      have hne_b : 2 * b + 2 ≠ b := by omega
      have hlt : 2 * b + 2 < st.heap.length := by omega
      have hl_ne : 2 * b + 2 ≠ 2 * i + 1 := by omega
      have hr_ne : 2 * b + 2 ≠ 2 * i + 2 := by omega
      rw [heapKeyAt_swap_other den st hpos hi hb_lt hlt hne_i hne_b]
      have hle := hs.1 (2 * b + 2) (by omega) hlt hl_ne hr_ne
      unfold EdgeLe at hle
      rw [show (2 * b + 2 - 1) / 2 = b by omega] at hle
      exact hle


lemma heapSiftDownAux_spec {s : ℕ} (den wp ws we : ℕ) :
    ∀ (fuel : ℕ) (st : IndexedHeapState s) (i : ℕ),
      HeapPosInv st → SiftDownInv den st i → i < st.heap.length →
      st.heap.length < 2 ^ fuel * (i + 1) →
      MinHeapInv den (heapSiftDownAux den wp ws we fuel st i).1 ∧
      HeapPosInv (heapSiftDownAux den wp ws we fuel st i).1 ∧
      (heapSiftDownAux den wp ws we fuel st i).2.1 ≤ fuel ∧
      (heapSiftDownAux den wp ws we fuel st i).2.2 ≤
        fuel * heapDownLevelMaxCost s wp ws we := by
  intro fuel
  induction fuel with
  | zero =>
      intro st i hpos hs hi hb
      omega
  | succ fuel ih =>
      intro st i hpos hs hi hb
      rw [heapSiftDownAux]
      by_cases hl : 2 * i + 1 < st.heap.length
      · simp only [dite_eq_left hl]
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st i))
            (st.tab (getHeapCoset st (chooseChild den st i))) = true
        · simp only [ite_eq_left hle]
          have hedge : ∀ j : ℕ, 0 < j → j < st.heap.length → EdgeLe den st j := by
            intro j hj0 hjlen
            by_cases hjl : j = 2 * i + 1
            · subst hjl
              unfold EdgeLe
              rw [show (2 * i + 1 - 1) / 2 = i by omega]
              have h1 := (heapKeyLe_true_iff den _ _).mp hle
              have h2 := chooseChild_le den st hl (Or.inl rfl) (by omega : 2 * i + 1 < st.heap.length)
              exact le_trans h1 h2
            · by_cases hjr : j = 2 * i + 2
              · subst hjr
                unfold EdgeLe
                rw [show (2 * i + 2 - 1) / 2 = i by omega]
                have h1 := (heapKeyLe_true_iff den _ _).mp hle
                have h2 := chooseChild_le den st hl (Or.inr rfl) (by omega)
                exact le_trans h1 h2
              · exact hs.1 j hj0 hjlen hjl hjr
          refine ⟨hedge, hpos, Nat.zero_le _, ?_⟩
          have hc : 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)
              ≤ heapDownLevelMaxCost s wp ws we := by
            unfold heapDownLevelMaxCost
            omega
          have hmul : heapDownLevelMaxCost s wp ws we ≤
              (fuel + 1) * heapDownLevelMaxCost s wp ws we := by
            calc heapDownLevelMaxCost s wp ws we
                = 1 * heapDownLevelMaxCost s wp ws we := by ring
              _ ≤ (fuel + 1) * heapDownLevelMaxCost s wp ws we :=
                  Nat.mul_le_mul_right _ (by omega : 1 ≤ fuel + 1)
          exact le_trans hc hmul
        · simp only [ite_eq_right hle]
          have hviol : heapKeyAt den st (chooseChild den st i) < heapKeyAt den st i := by
            unfold heapKeyAt
            have hnot : ¬ combinedHeapKey den (st.tab (getHeapCoset st i)) ≤
                combinedHeapKey den (st.tab (getHeapCoset st (chooseChild den st i))) := by
              intro h
              exact hle ((heapKeyLe_true_iff den _ _).mpr h)
            exact lt_of_not_ge hnot
          have hbest_lt : chooseChild den st i < st.heap.length := chooseChild_lt den st hl
          have hne : i ≠ chooseChild den st i := by
            have := chooseChild_gt den st hl
            omega
          have hpos' : HeapPosInv (swapHeapEntries st i (chooseChild den st i)) :=
            heapPosInv_swap hpos hi hbest_lt hne
          have hs' : SiftDownInv den (swapHeapEntries st i (chooseChild den st i))
              (chooseChild den st i) :=
            siftDownInv_swap den hpos hi hl hs hviol
          have hb' : (swapHeapEntries st i (chooseChild den st i)).heap.length <
              2 ^ fuel * (chooseChild den st i + 1) := by
            rw [swap_heap_length]
            have h2 : 2 ^ (fuel + 1) * (i + 1) = 2 ^ fuel * (2 * (i + 1)) := by
              rw [pow_succ]
              ring
            have hbest : 2 * (i + 1) ≤ chooseChild den st i + 1 := by
              have hcases := chooseChild_cases den st i
              omega
            calc st.heap.length < 2 ^ (fuel + 1) * (i + 1) := hb
              _ = 2 ^ fuel * (2 * (i + 1)) := h2
              _ ≤ 2 ^ fuel * (chooseChild den st i + 1) :=
                  Nat.mul_le_mul_left _ hbest
          have hrec := ih (swapHeapEntries st i (chooseChild den st i))
            (chooseChild den st i) hpos' hs'
            (by rw [swap_heap_length]; exact hbest_lt) hb'
          have hcost : 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
              heapSwapCost s = heapDownLevelMaxCost s wp ws we := by
            unfold heapDownLevelMaxCost
            ring
          refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
          · have h1 : (heapSiftDownAux den wp ws we fuel
                (swapHeapEntries st i (chooseChild den st i))
                (chooseChild den st i)).2.1 + 1 ≤ fuel + 1 := by
              have := hrec.2.2.1
              omega
            exact h1
          · have h2 : 2 * heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s) +
                heapSwapCost s +
                (heapSiftDownAux den wp ws we fuel
                  (swapHeapEntries st i (chooseChild den st i))
                  (chooseChild den st i)).2.2
                ≤ heapDownLevelMaxCost s wp ws we +
                  fuel * heapDownLevelMaxCost s wp ws we := by
              rw [hcost]
              exact Nat.add_le_add_left hrec.2.2.2 _
            have h3 : heapDownLevelMaxCost s wp ws we +
                fuel * heapDownLevelMaxCost s wp ws we =
                (fuel + 1) * heapDownLevelMaxCost s wp ws we := by ring
            rw [h3] at h2
            exact h2
      · simp only [dite_eq_right hl]
        have hedge : ∀ j : ℕ, 0 < j → j < st.heap.length → EdgeLe den st j := by
          intro j hj0 hjlen
          have h1 : j ≠ 2 * i + 1 := by omega
          have h2 : j ≠ 2 * i + 2 := by omega
          exact hs.1 j hj0 hjlen h1 h2
        refine ⟨hedge, hpos, Nat.zero_le _, Nat.zero_le _⟩


lemma heapSiftDown_correct {s : ℕ} {den wp ws we : ℕ} (hs : 1 ≤ s)
    {st : IndexedHeapState s} {i : ℕ} (hpos : HeapPosInv st)
    (hiv : SiftDownInv den st i) (hi : i < st.heap.length)
    (hlen : st.heap.length ≤ 3 ^ s) :
    MinHeapInv den (heapSiftDown den wp ws we st i).1 ∧
    HeapPosInv (heapSiftDown den wp ws we st i).1 := by
  have hb : st.heap.length < 2 ^ heapIndexWidth s * (i + 1) := by
    have h1 : 3 ^ s < 2 ^ heapIndexWidth s := three_pow_lt_two_pow_indexWidth_local hs
    have h2 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    calc st.heap.length ≤ 3 ^ s := hlen
      _ < 2 ^ heapIndexWidth s := h1
      _ = 2 ^ heapIndexWidth s * 1 := (mul_one _).symm
      _ ≤ 2 ^ heapIndexWidth s * (i + 1) := Nat.mul_le_mul_left _ h2
  have h := heapSiftDownAux_spec den wp ws we (heapIndexWidth s) st i hpos hiv hi hb
  exact ⟨h.1, h.2.1⟩


lemma HeapPosInv.pos_eq_of_getHeapCoset_eq {s : ℕ} {st : IndexedHeapState s}
    (hpos : HeapPosInv st) {i : ℕ} (hi : i < st.heap.length) {c : V3 s}
    (h : getHeapCoset st i = c) : (st.tab c).heapPos = i := by
  have h1 := hpos.1 i hi
  rw [h] at h1
  exact h1.2.2


lemma HeapPosInv.getHeapCoset_ne_of_not_present {s : ℕ} {st : IndexedHeapState s}
    (hpos : HeapPosInv st) {i : ℕ} (hi : i < st.heap.length) {c : V3 s}
    (hp : (st.tab c).present = false) : getHeapCoset st i ≠ c := by
  intro h
  have h1 := (hpos.1 i hi).1
  rw [h] at h1
  rw [hp] at h1
  exact Bool.false_ne_true h1


lemma HeapPosInv.length_lt_three_pow_of_not_present {s : ℕ} {st : IndexedHeapState s}
    (hpos : HeapPosInv st) {c : V3 s} (hp : (st.tab c).present = false) :
    st.heap.length < 3 ^ s := by
  classical
  let f : Fin (st.heap.length + 1) → V3 s := fun i =>
    if h : i.1 < st.heap.length then getHeapCoset st i.1 else c
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    by_cases ha : a.1 < st.heap.length <;> by_cases hb : b.1 < st.heap.length
    · simp only [ha, hb, dite_true] at hab
      exact Fin.ext (hpos.distinct ha hb hab)
    · simp only [ha, hb, dite_true, dite_false] at hab
      exact absurd hab.symm (Ne.symm (hpos.getHeapCoset_ne_of_not_present ha hp))
    · simp only [ha, hb, dite_true, dite_false] at hab
      exact absurd hab (Ne.symm (hpos.getHeapCoset_ne_of_not_present hb hp))
    · simp only [ha, hb, dite_false] at hab
      exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, card_V3 s] at hcard
  omega


lemma updateTableSlot_tab_self {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (sl : HeapSlot s) :
    (updateTableSlot st c sl).tab c = sl := by
  simp [updateTableSlot]


lemma updateTableSlot_tab_other {s : ℕ} (st : IndexedHeapState s) {c d : V3 s} (sl : HeapSlot s)
    (h : d ≠ c) : (updateTableSlot st c sl).tab d = st.tab d := by
  simp [updateTableSlot, h]


lemma updateTableSlot_heap {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (sl : HeapSlot s) :
    (updateTableSlot st c sl).heap = st.heap := rfl


lemma heapKeyAt_updateTableSlot_of_eq {s : ℕ} (den : ℕ) {st : IndexedHeapState s}
    {c : V3 s} {sl' : HeapSlot s} {i : ℕ} (h : getHeapCoset st i = c) :
    heapKeyAt den (updateTableSlot st c sl') i = combinedHeapKey den sl' := by
  unfold heapKeyAt
  have hcos : getHeapCoset (updateTableSlot st c sl') i = getHeapCoset st i := rfl
  rw [hcos, h, updateTableSlot_tab_self]


lemma heapKeyAt_updateTableSlot_of_ne {s : ℕ} (den : ℕ) {st : IndexedHeapState s}
    {c : V3 s} {sl' : HeapSlot s} {i : ℕ} (h : getHeapCoset st i ≠ c) :
    heapKeyAt den (updateTableSlot st c sl') i = heapKeyAt den st i := by
  unfold heapKeyAt
  have hcos : getHeapCoset (updateTableSlot st c sl') i = getHeapCoset st i := rfl
  rw [hcos, updateTableSlot_tab_other st sl' h]


lemma siftUpInv_decrease {s : ℕ} (den : ℕ) {st : IndexedHeapState s} {c : V3 s}
    (hpos : HeapPosInv st) (hmin : MinHeapInv den st) {sl' : HeapSlot s}
    (_hsl' : sl'.heapPos = (st.tab c).heapPos)
    (hsmall : combinedHeapKey den sl' < combinedHeapKey den (st.tab c))
    (hi : (st.tab c).heapPos < st.heap.length)
    (hget : getHeapCoset st (st.tab c).heapPos = c) :
    SiftUpInv den (updateTableSlot st c sl') (st.tab c).heapPos := by
  have hsmall' : combinedHeapKey den sl' < heapKeyAt den st (st.tab c).heapPos := by
    unfold heapKeyAt
    rw [hget]
    exact hsmall
  constructor
  · intro j hj0 hjlen hji
    have hjlen0 : j < st.heap.length := by simpa [updateTableSlot] using hjlen
    unfold EdgeLe
    have hpar_lt : (j - 1) / 2 < st.heap.length := by
      have := parent_lt hj0
      omega
    by_cases hpj : getHeapCoset st ((j - 1) / 2) = c
    · have hpar_i : (j - 1) / 2 = (st.tab c).heapPos :=
        (hpos.pos_eq_of_getHeapCoset_eq hpar_lt hpj).symm
      rw [heapKeyAt_updateTableSlot_of_eq den hpj]
      rw [heapKeyAt_updateTableSlot_of_ne den]
      · have h1 := hmin j hj0 hjlen0
        unfold EdgeLe at h1
        rw [hpar_i] at h1
        exact le_trans (le_of_lt hsmall') h1
      · intro hjc
        have hjpos := hpos.pos_eq_of_getHeapCoset_eq hjlen0 hjc
        exact absurd hjpos.symm hji
    · by_cases hjc : getHeapCoset st j = c
      · have hjpos := hpos.pos_eq_of_getHeapCoset_eq hjlen0 hjc
        exact absurd hjpos.symm hji
      · rw [heapKeyAt_updateTableSlot_of_ne den hpj, heapKeyAt_updateTableSlot_of_ne den hjc]
        exact hmin j hj0 hjlen0
  · intro hi0 hilen j hj0 hjlen hpar
    have hjlen0 : j < st.heap.length := by simpa [updateTableSlot] using hjlen
    have hp_ne_c : getHeapCoset st (((st.tab c).heapPos - 1) / 2) ≠ c := by
      intro h
      have hpar_lt : ((st.tab c).heapPos - 1) / 2 < (st.tab c).heapPos := parent_lt hi0
      have := hpos.pos_eq_of_getHeapCoset_eq (lt_trans hpar_lt hi) h
      omega
    have hj_ne_c : getHeapCoset st j ≠ c := by
      intro h
      have hjpos := hpos.pos_eq_of_getHeapCoset_eq hjlen0 h
      omega
    rw [heapKeyAt_updateTableSlot_of_ne den hp_ne_c, heapKeyAt_updateTableSlot_of_ne den hj_ne_c]
    have h1 := hmin (st.tab c).heapPos hi0 hi
    have h2 := hmin j hj0 hjlen0
    unfold EdgeLe at h1 h2
    rw [hpar] at h2
    exact le_trans h1 h2


lemma insertState_tab {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    (insertState st c x pk sk).tab =
      Function.update st.tab c (insertedSlot (st.tab c) x pk sk st.heap.length) := rfl


lemma insertState_heap {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    (insertState st c x pk sk).heap = st.heap ++ [c] := rfl


lemma insertState_heap_length {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s)
    (pk sk : ℤ) :
    (insertState st c x pk sk).heap.length = st.heap.length + 1 := by
  rw [insertState_heap, List.length_append]
  rfl


lemma getHeapCoset_insertState_lt {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s)
    (pk sk : ℤ) {i : ℕ} (h : i < st.heap.length) :
    getHeapCoset (insertState st c x pk sk) i = getHeapCoset st i := by
  unfold getHeapCoset
  rw [insertState_heap, getD_append_singleton]
  rw [ite_eq_left h]


lemma getHeapCoset_insertState_self {s : ℕ} (st : IndexedHeapState s) (c : V3 s) (x : ZVec s)
    (pk sk : ℤ) :
    getHeapCoset (insertState st c x pk sk) st.heap.length = c := by
  unfold getHeapCoset
  rw [insertState_heap, getD_append_singleton]
  rw [ite_eq_right (lt_irrefl _)]
  rw [ite_eq_left rfl]


lemma heapPosInv_insert {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {c : V3 s} (hp : (st.tab c).present = false) {x : ZVec s} {pk sk : ℤ} :
    HeapPosInv (insertState st c x pk sk) := by
  constructor
  · intro i hi
    have hilen : i < st.heap.length + 1 := by
      simpa [insertState_heap] using hi
    by_cases hin : i < st.heap.length
    · rw [getHeapCoset_insertState_lt st c x pk sk hin]
      have hne := hpos.getHeapCoset_ne_of_not_present hin hp
      have htab : (insertState st c x pk sk).tab (getHeapCoset st i) =
          st.tab (getHeapCoset st i) := by
        rw [insertState_tab]
        simp [hne]
      rw [htab]
      exact hpos.1 i hin
    · have hieq : i = st.heap.length := by omega
      subst hieq
      rw [getHeapCoset_insertState_self st c x pk sk]
      have htab : (insertState st c x pk sk).tab c =
          insertedSlot (st.tab c) x pk sk st.heap.length := by
        rw [insertState_tab]
        simp
      rw [htab]
      exact ⟨rfl, rfl, rfl⟩
  · intro d hp' hs'
    by_cases hdc : d = c
    · subst d
      have htab : (insertState st c x pk sk).tab c =
          insertedSlot (st.tab c) x pk sk st.heap.length := by
        rw [insertState_tab]
        simp
      rw [htab]
      refine ⟨?_, ?_⟩
      · show st.heap.length < (insertState st c x pk sk).heap.length
        rw [insertState_heap_length]
        omega
      · exact getHeapCoset_insertState_self st c x pk sk
    · have htab : (insertState st c x pk sk).tab d = st.tab d := by
        rw [insertState_tab]
        simp [hdc]
      have hp0 : (st.tab d).present = true := by
        rw [htab] at hp'
        exact hp'
      have hs0 : (st.tab d).settled = false := by
        rw [htab] at hs'
        exact hs'
      have hmem := hpos.2 d hp0 hs0
      rw [htab]
      refine ⟨?_, ?_⟩
      · show (st.tab d).heapPos < (insertState st c x pk sk).heap.length
        rw [insertState_heap_length]
        omega
      · rw [getHeapCoset_insertState_lt st c x pk sk hmem.1]
        exact hmem.2


lemma siftUpInv_insert {s : ℕ} (den : ℕ) {st : IndexedHeapState s} (hpos : HeapPosInv st)
    (hmin : MinHeapInv den st) {c : V3 s} (hp : (st.tab c).present = false)
    {x : ZVec s} {pk sk : ℤ} :
    SiftUpInv den (insertState st c x pk sk) st.heap.length := by
  have hlen : (insertState st c x pk sk).heap.length = st.heap.length + 1 :=
    insertState_heap_length st c x pk sk
  constructor
  · intro j hj0 hjlen hjn
    have hjlt : j < st.heap.length := by omega
    unfold EdgeLe heapKeyAt
    rw [getHeapCoset_insertState_lt st c x pk sk hjlt]
    have hpar_lt : (j - 1) / 2 < st.heap.length := by
      have := parent_lt hj0
      omega
    rw [getHeapCoset_insertState_lt st c x pk sk hpar_lt]
    have h1 := hmin j hj0 hjlt
    unfold EdgeLe heapKeyAt at h1
    have hne_par : getHeapCoset st ((j - 1) / 2) ≠ c :=
      hpos.getHeapCoset_ne_of_not_present hpar_lt hp
    have hne_j : getHeapCoset st j ≠ c := hpos.getHeapCoset_ne_of_not_present hjlt hp
    have htab_par : (insertState st c x pk sk).tab (getHeapCoset st ((j - 1) / 2)) =
        st.tab (getHeapCoset st ((j - 1) / 2)) := by
      rw [insertState_tab]
      simp [hne_par]
    have htab_j : (insertState st c x pk sk).tab (getHeapCoset st j) =
        st.tab (getHeapCoset st j) := by
      rw [insertState_tab]
      simp [hne_j]
    rw [htab_par, htab_j]
    exact h1
  · intro hn0 hlen' j hj0 hjlen hpar
    exfalso
    have hjgt : j > st.heap.length := by
      have h1 : (j - 1) / 2 = st.heap.length := hpar
      have h2 : (j - 1) / 2 ≤ j - 1 := Nat.div_le_self _ _
      omega
    omega




def removeAtState {s : ℕ} (st : IndexedHeapState s) (k : ℕ) (c clast : V3 s) :
    IndexedHeapState s :=
  { tab := Function.update (Function.update st.tab c { st.tab c with settled := true })
      clast { st.tab clast with heapPos := k },
    heap := (st.heap.set k clast).dropLast }


lemma removeAtState_heap_length {s : ℕ} (st : IndexedHeapState s) (k : ℕ) (c clast : V3 s) :
    (removeAtState st k c clast).heap.length = st.heap.length - 1 := by
  unfold removeAtState
  dsimp only
  rw [List.length_dropLast, List.length_set]


lemma removeAtState_tab_c {s : ℕ} (st : IndexedHeapState s) (k : ℕ) {c clast : V3 s}
    (hne : c ≠ clast) :
    (removeAtState st k c clast).tab c = { st.tab c with settled := true } := by
  unfold removeAtState
  dsimp only
  rw [Function.update_apply, ite_eq_right hne, Function.update_apply]
  rw [ite_eq_left rfl]


lemma removeAtState_tab_clast {s : ℕ} (st : IndexedHeapState s) (k : ℕ) (c clast : V3 s) :
    (removeAtState st k c clast).tab clast = { st.tab clast with heapPos := k } := by
  unfold removeAtState
  dsimp only
  rw [Function.update_apply, ite_eq_left rfl]


lemma removeAtState_tab_other {s : ℕ} (st : IndexedHeapState s) (k : ℕ) {c clast d : V3 s}
    (hd : d ≠ c) (hd' : d ≠ clast) :
    (removeAtState st k c clast).tab d = st.tab d := by
  unfold removeAtState
  dsimp only
  rw [Function.update_apply, ite_eq_right hd', Function.update_apply, ite_eq_right hd]


lemma getHeapCoset_removeAtState_lt {s : ℕ} (st : IndexedHeapState s) (k : ℕ) (c clast : V3 s)
    {i : ℕ} (hi : i < st.heap.length - 1) :
    getHeapCoset (removeAtState st k c clast) i =
      if i = k then clast else getHeapCoset st i := by
  unfold getHeapCoset removeAtState
  dsimp only
  rw [getD_dropLast]
  have hcond : i < (st.heap.set k clast).length - 1 := by
    rw [List.length_set]
    exact hi
  rw [ite_eq_left hcond]
  by_cases hik : i = k
  · rw [ite_eq_left hik, hik]
    rw [getD_set_self (l := st.heap) (i := k) (a := clast) (d := 0) (by omega)]
  · rw [ite_eq_right hik]
    exact getD_set_of_ne (l := st.heap) (i := k) (j := i) (a := clast) (d := 0) hik


lemma getHeapCoset_removeAtState_k {s : ℕ} (st : IndexedHeapState s) (k : ℕ) (c clast : V3 s)
    (hk : k < st.heap.length - 1) :
    getHeapCoset (removeAtState st k c clast) k = clast := by
  rw [getHeapCoset_removeAtState_lt st k c clast hk, ite_eq_left rfl]


lemma heapKeyAt_removeAtState_k {s : ℕ} (den : ℕ) {st : IndexedHeapState s}
    (hpos : HeapPosInv st) {k : ℕ} (hk : k < st.heap.length) (hkn : k < st.heap.length - 1)
    {c clast : V3 s} (hc : getHeapCoset st k = c)
    (hclast : getHeapCoset st (st.heap.length - 1) = clast) :
    heapKeyAt den (removeAtState st k c clast) k = heapKeyAt den st (st.heap.length - 1) := by
  unfold heapKeyAt
  rw [getHeapCoset_removeAtState_k st k c clast hkn]
  have hne : c ≠ clast := by
    intro h
    have h1 : getHeapCoset st k = getHeapCoset st (st.heap.length - 1) := by
      rw [hc, h, hclast]
    exact (by omega : k ≠ st.heap.length - 1) (hpos.distinct hk (by omega) h1)
  rw [removeAtState_tab_clast, hclast]
  simp [combinedHeapKey]


lemma heapKeyAt_removeAtState_other {s : ℕ} (den : ℕ) {st : IndexedHeapState s}
    (hpos : HeapPosInv st) {k : ℕ} (hk : k < st.heap.length)
    {c clast : V3 s} (hc : getHeapCoset st k = c)
    (hclast : getHeapCoset st (st.heap.length - 1) = clast)
    {i : ℕ} (hi : i < st.heap.length - 1) (hik : i ≠ k) :
    heapKeyAt den (removeAtState st k c clast) i = heapKeyAt den st i := by
  unfold heapKeyAt
  rw [getHeapCoset_removeAtState_lt st k c clast hi]
  rw [ite_eq_right hik]
  have hne_c : getHeapCoset st i ≠ c := by
    intro h
    have h1 : getHeapCoset st k = getHeapCoset st i := by rw [hc, h]
    exact hik (hpos.distinct hk (by omega) h1).symm
  have hne_clast : getHeapCoset st i ≠ clast := by
    intro h
    have h1 : getHeapCoset st i = getHeapCoset st (st.heap.length - 1) := by rw [h, hclast]
    exact (by omega : i ≠ st.heap.length - 1)
      (hpos.distinct (by omega) (by omega) h1)
  rw [removeAtState_tab_other st k hne_c hne_clast]



lemma heapPosInv_removeAtState {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {k : ℕ} (hk : k < st.heap.length) (hkn : k < st.heap.length - 1)
    {clast : V3 s} (hclast : getHeapCoset st (st.heap.length - 1) = clast) :
    HeapPosInv (removeAtState st k (getHeapCoset st k) clast) := by
  have hcne : getHeapCoset st k ≠ clast := by
    intro h
    have h1 : getHeapCoset st k = getHeapCoset st (st.heap.length - 1) := h.trans hclast.symm
    exact (by omega : k ≠ st.heap.length - 1) (hpos.distinct hk (by omega) h1)
  have hlen : (removeAtState st k (getHeapCoset st k) clast).heap.length = st.heap.length - 1 :=
    removeAtState_heap_length st k _ clast
  constructor
  · intro i hi
    have hi0 : i < st.heap.length - 1 := by omega
    have hi_lt : i < st.heap.length := by omega
    by_cases hik : i = k
    · subst i
      rw [getHeapCoset_removeAtState_k st k (getHeapCoset st k) clast hkn]
      rw [removeAtState_tab_clast]
      have hmem := hpos.1 (st.heap.length - 1) (by omega : st.heap.length - 1 < st.heap.length)
      rw [hclast] at hmem
      exact ⟨hmem.1, hmem.2.1, rfl⟩
    · rw [getHeapCoset_removeAtState_lt st k (getHeapCoset st k) clast hi0, ite_eq_right hik]
      have hd_lt : getHeapCoset st i ≠ getHeapCoset st k := by
        intro h
        exact hik (hpos.distinct hi_lt hk h)
      have hd_cl : getHeapCoset st i ≠ clast := by
        intro h
        have h1 : getHeapCoset st i = getHeapCoset st (st.heap.length - 1) := h.trans hclast.symm
        exact (by omega : i ≠ st.heap.length - 1) (hpos.distinct hi_lt (by omega) h1)
      rw [removeAtState_tab_other st k hd_lt hd_cl]
      exact hpos.1 i hi_lt
  · intro d hp hs
    by_cases hdc : d = getHeapCoset st k
    · have htab : (removeAtState st k (getHeapCoset st k) clast).tab d =
          { st.tab d with settled := true } := by
        rw [hdc, removeAtState_tab_c st k hcne]
      rw [htab] at hs
      simp at hs
    · by_cases hdcl : d = clast
      · have htab : (removeAtState st k (getHeapCoset st k) clast).tab d =
            { st.tab clast with heapPos := k } := by
          rw [hdcl, removeAtState_tab_clast]
        have hheapPos : ((removeAtState st k (getHeapCoset st k) clast).tab d).heapPos = k := by
          rw [htab]
        refine ⟨?_, ?_⟩
        · rw [hheapPos, hlen]
          omega
        · rw [hheapPos, hdcl]
          exact getHeapCoset_removeAtState_k st k (getHeapCoset st k) clast hkn
      · have htab : (removeAtState st k (getHeapCoset st k) clast).tab d = st.tab d := by
          rw [removeAtState_tab_other st k hdc hdcl]
        have hp0 : (st.tab d).present = true := by
          rw [htab] at hp
          exact hp
        have hs0 : (st.tab d).settled = false := by
          rw [htab] at hs
          exact hs
        have hmem := hpos.2 d hp0 hs0
        have hpk : (st.tab d).heapPos ≠ k := by
          intro h
          apply hdc
          rw [← hmem.2, h]
        have hpn : (st.tab d).heapPos ≠ st.heap.length - 1 := by
          intro h
          apply hdcl
          rw [← hmem.2, h, hclast]
        rw [htab]
        refine ⟨?_, ?_⟩
        · rw [hlen]
          omega
        · rw [getHeapCoset_removeAtState_lt st k (getHeapCoset st k) clast (by omega)]
          rw [ite_eq_right hpk]
          exact hmem.2


lemma siftDownInv_removeAtState {s : ℕ} (den : ℕ) {st : IndexedHeapState s}
    (hpos : HeapPosInv st) (hmin : MinHeapInv den st)
    {k : ℕ} (hk : k < st.heap.length) (hkn : k < st.heap.length - 1)
    {clast : V3 s} (hclast : getHeapCoset st (st.heap.length - 1) = clast)
    (hkmin : ∀ j : ℕ, j < st.heap.length → heapKeyAt den st k ≤ heapKeyAt den st j) :
    SiftDownInv den (removeAtState st k (getHeapCoset st k) clast) k := by
  have hlen : (removeAtState st k (getHeapCoset st k) clast).heap.length =
      st.heap.length - 1 := removeAtState_heap_length st k _ clast
  constructor
  · intro j hj0 hjlen hjb1 hjb2
    have hjlt : j < st.heap.length - 1 := by omega
    unfold EdgeLe
    by_cases hji : j = k
    · subst j
      have hp_lt : (k - 1) / 2 < k := parent_lt hj0
      have hp_lt' : (k - 1) / 2 < st.heap.length - 1 := by omega
      have hp_ne : (k - 1) / 2 ≠ k := by omega
      rw [heapKeyAt_removeAtState_other den hpos hk (rfl) hclast hp_lt' hp_ne,
          heapKeyAt_removeAtState_k den hpos hk hkn (rfl) hclast]
      have h1 := hmin k hj0 hk
      unfold EdgeLe at h1
      have h2 := hkmin (st.heap.length - 1) (by omega)
      exact le_trans h1 h2
    · by_cases hpar : (j - 1) / 2 = k
      · exfalso
        rcases eq_left_or_right_of_parent hj0 hpar with h | h
        · exact hjb1 h
        · exact hjb2 h
      · have hpar_lt : (j - 1) / 2 < st.heap.length - 1 := by
          have := parent_lt hj0
          omega
        rw [heapKeyAt_removeAtState_other den hpos hk (rfl) hclast hjlt hji,
            heapKeyAt_removeAtState_other den hpos hk (rfl) hclast hpar_lt hpar]
        exact hmin j hj0 (by omega)
  · intro hk0 hklen j hjlen hjcase
    have hp_lt : (k - 1) / 2 < k := parent_lt hk0
    have hp_lt' : (k - 1) / 2 < st.heap.length - 1 := by omega
    have hp_ne : (k - 1) / 2 ≠ k := by omega
    rw [heapKeyAt_removeAtState_other den hpos hk (rfl) hclast hp_lt' hp_ne]
    have hjlt : j < st.heap.length - 1 := by omega
    rcases hjcase with h | h | h
    · subst j
      rw [heapKeyAt_removeAtState_k den hpos hk hkn (rfl) hclast]
      have h1 := hmin k hk0 hk
      unfold EdgeLe at h1
      have h2 := hkmin (st.heap.length - 1) (by omega)
      exact le_trans h1 h2
    · subst j
      have hne : 2 * k + 1 ≠ k := by omega
      rw [heapKeyAt_removeAtState_other den hpos hk (rfl) hclast
        (by omega : 2 * k + 1 < st.heap.length - 1) hne]
      have h1 := hmin k hk0 hk
      unfold EdgeLe at h1
      have h2 := hmin (2 * k + 1) (by omega) (by omega : 2 * k + 1 < st.heap.length)
      unfold EdgeLe at h2
      rw [show (2 * k + 1 - 1) / 2 = k by omega] at h2
      exact le_trans h1 h2
    · subst j
      have hne : 2 * k + 2 ≠ k := by omega
      rw [heapKeyAt_removeAtState_other den hpos hk (rfl) hclast
        (by omega : 2 * k + 2 < st.heap.length - 1) hne]
      have h1 := hmin k hk0 hk
      unfold EdgeLe at h1
      have h2 := hmin (2 * k + 2) (by omega) (by omega : 2 * k + 2 < st.heap.length)
      unfold EdgeLe at h2
      rw [show (2 * k + 2 - 1) / 2 = k by omega] at h2
      exact le_trans h1 h2


lemma heapSiftDownAux_length {s : ℕ} (den wp ws we : ℕ) :
    ∀ (fuel : ℕ) (st : IndexedHeapState s) (i : ℕ),
      (heapSiftDownAux den wp ws we fuel st i).1.heap.length = st.heap.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro st i
      rfl
  | succ fuel ih =>
      intro st i
      rw [heapSiftDownAux]
      by_cases hl : 2 * i + 1 < st.heap.length
      · simp only [dite_eq_left hl]
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st i))
            (st.tab (getHeapCoset st (chooseChild den st i))) = true
        · simp only [ite_eq_left hle]
        · simp only [ite_eq_right hle]
          rw [ih, swap_heap_length]
      · simp only [dite_eq_right hl]


lemma heapSiftDown_length {s : ℕ} (den wp ws we : ℕ) (st : IndexedHeapState s) (i : ℕ) :
    (heapSiftDown den wp ws we st i).1.heap.length = st.heap.length :=
  heapSiftDownAux_length den wp ws we (heapIndexWidth s) st i



def removeLastState {s : ℕ} (st : IndexedHeapState s) (k : ℕ) : IndexedHeapState s :=
  { st with
      tab := Function.update st.tab (getHeapCoset st k)
        { st.tab (getHeapCoset st k) with settled := true },
      heap := st.heap.dropLast }


lemma removeLastState_heap {s : ℕ} (st : IndexedHeapState s) (k : ℕ) :
    (removeLastState st k).heap = st.heap.dropLast := rfl


lemma removeLastState_heap_length {s : ℕ} (st : IndexedHeapState s) (k : ℕ) :
    (removeLastState st k).heap.length = st.heap.length - 1 := by
  rw [removeLastState_heap, List.length_dropLast]


lemma removeLastState_tab_c {s : ℕ} (st : IndexedHeapState s) (k : ℕ) :
    (removeLastState st k).tab (getHeapCoset st k) =
      { st.tab (getHeapCoset st k) with settled := true } := by
  unfold removeLastState
  dsimp only
  rw [Function.update_apply, ite_eq_left rfl]


lemma removeLastState_tab_other {s : ℕ} (st : IndexedHeapState s) (k : ℕ) {d : V3 s}
    (hd : d ≠ getHeapCoset st k) :
    (removeLastState st k).tab d = st.tab d := by
  unfold removeLastState
  dsimp only
  rw [Function.update_apply, ite_eq_right hd]


lemma getHeapCoset_removeLastState_lt {s : ℕ} (st : IndexedHeapState s) (k : ℕ) {i : ℕ}
    (hi : i < st.heap.length - 1) :
    getHeapCoset (removeLastState st k) i = getHeapCoset st i := by
  unfold getHeapCoset removeLastState
  dsimp only
  rw [getD_dropLast]
  rw [ite_eq_left hi]


def heapRemoveAtSettle {s : ℕ} (den wp ws we : ℕ) (st : IndexedHeapState s) (k : ℕ) :
    IndexedHeapState s × ℕ × StepCost :=
  if _hk : k < st.heap.length then
    if _hkn : k + 1 = st.heap.length then
      (removeLastState st k, 0, 0)
    else
      let res := heapSiftDown den wp ws we
        (removeAtState st k (getHeapCoset st k) (getHeapCoset st (st.heap.length - 1))) k
      (res.1, res.2.1, res.2.2)
  else (st, 0, 0)


lemma heapRemoveAtSettle_spec {s : ℕ} (den wp ws we : ℕ) (hs : 1 ≤ s)
    {st : IndexedHeapState s} {k : ℕ} (hpos : HeapPosInv st) (hmin : MinHeapInv den st)
    (hk : k < st.heap.length)
    (hkmin : ∀ j : ℕ, j < st.heap.length → heapKeyAt den st k ≤ heapKeyAt den st j) :
    MinHeapInv den (heapRemoveAtSettle den wp ws we st k).1 ∧
    HeapPosInv (heapRemoveAtSettle den wp ws we st k).1 ∧
    (heapRemoveAtSettle den wp ws we st k).1.heap.length = st.heap.length - 1 ∧
    (heapRemoveAtSettle den wp ws we st k).2.1 ≤ heapIndexWidth s ∧
    (heapRemoveAtSettle den wp ws we st k).2.2 ≤
      heapIndexWidth s * heapDownLevelMaxCost s wp ws we := by
  unfold heapRemoveAtSettle
  rw [dite_eq_left hk]
  by_cases hkn : k + 1 = st.heap.length
  · rw [dite_eq_left hkn]
    dsimp only
    have hkeq : k = st.heap.length - 1 := by omega
    have hlen1 : (removeLastState st k).heap.length = st.heap.length - 1 :=
      removeLastState_heap_length st k
    have hcne : ∀ i : ℕ, i < st.heap.length - 1 →
        getHeapCoset st i ≠ getHeapCoset st k := by
      intro i hi h
      exact (by omega : i ≠ k) (hpos.distinct (by omega) hk h)
    refine ⟨?_, ?_, hlen1, Nat.zero_le _, Nat.zero_le _⟩
    · intro j hj0 hjlen
      have hjlt : j < st.heap.length - 1 := by
        rw [hlen1] at hjlen
        exact hjlen
      have hpar_lt : (j - 1) / 2 < st.heap.length - 1 := by
        have := parent_lt hj0
        omega
      unfold EdgeLe heapKeyAt
      rw [getHeapCoset_removeLastState_lt st k hjlt,
          getHeapCoset_removeLastState_lt st k hpar_lt]
      rw [removeLastState_tab_other st k (hcne j hjlt),
          removeLastState_tab_other st k (hcne ((j - 1) / 2) hpar_lt)]
      exact hmin j hj0 (by omega)
    · constructor
      · intro i hi
        have hilen : i < st.heap.length - 1 := by
          rw [hlen1] at hi
          exact hi
        rw [getHeapCoset_removeLastState_lt st k hilen,
            removeLastState_tab_other st k (hcne i hilen)]
        exact hpos.1 i (by omega)
      · intro d hp hs'
        by_cases hdc : d = getHeapCoset st k
        · have htab : (removeLastState st k).tab d = { st.tab d with settled := true } := by
            rw [hdc, removeLastState_tab_c]
          rw [htab] at hs'
          simp at hs'
        · have htab : (removeLastState st k).tab d = st.tab d :=
            removeLastState_tab_other st k hdc
          have hp0 : (st.tab d).present = true := by
            rw [htab] at hp
            exact hp
          have hs0 : (st.tab d).settled = false := by
            rw [htab] at hs'
            exact hs'
          have hmem := hpos.2 d hp0 hs0
          have hpk : (st.tab d).heapPos ≠ k := by
            intro h
            apply hdc
            rw [← hmem.2, h]
          rw [htab]
          refine ⟨?_, ?_⟩
          · show (st.tab d).heapPos < (removeLastState st k).heap.length
            rw [hlen1]
            omega
          · rw [getHeapCoset_removeLastState_lt st k
              (by omega : (st.tab d).heapPos < st.heap.length - 1)]
            exact hmem.2
  · rw [dite_eq_right hkn]
    have hklt : k < st.heap.length - 1 := by omega
    dsimp only
    set clast := getHeapCoset st (st.heap.length - 1) with hclast
    have hclast' : getHeapCoset st (st.heap.length - 1) = clast := hclast
    have hmoved_pos : HeapPosInv
        (removeAtState st k (getHeapCoset st k) clast) :=
      heapPosInv_removeAtState hpos hk hklt hclast'
    have hmoved_sd : SiftDownInv den
        (removeAtState st k (getHeapCoset st k) clast) k :=
      siftDownInv_removeAtState den hpos hmin hk hklt hclast' hkmin
    have hk_moved : k < (removeAtState st k (getHeapCoset st k) clast).heap.length := by
      rw [removeAtState_heap_length]
      omega
    have hmoved_len : (removeAtState st k (getHeapCoset st k) clast).heap.length ≤ 3 ^ s :=
      hmoved_pos.length_le_three_pow
    have hcorr := heapSiftDown_correct (den := den) (wp := wp) (ws := ws) (we := we) hs
      hmoved_pos hmoved_sd hk_moved hmoved_len
    refine ⟨hcorr.1, hcorr.2, ?_, heapSiftDown_levels_le (den := den) (wp := wp) (ws := ws) (we := we) _ k,
      heapSiftDown_cost_le (den := den) (wp := wp) (ws := ws) (we := we) _ k⟩
    rw [heapSiftDown_length, removeAtState_heap_length]


def heapExtractMinAt {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s) (c : V3 s) :
    IndexedHeapState s × ℕ × StepCost :=
  let sl := st.tab c
  if _hok : sl.present = true ∧ sl.settled = false ∧ sl.heapPos < st.heap.length then
    let res := heapRemoveAtSettle den wp ws we st sl.heapPos
    (res.1, res.2.1, tableLookupCost s + heapExtractMinFixedCost s wc wp ws + res.2.2)
  else (st, 0, 0)


lemma heapExtractMinAt_spec {s : ℕ} (den wc wp ws we : ℕ) (hs : 1 ≤ s)
    {st : IndexedHeapState s} {c : V3 s} (hpos : HeapPosInv st) (hmin : MinHeapInv den st)
    (hp : (st.tab c).present = true) (hset : (st.tab c).settled = false)
    (hkmin : ∀ j : ℕ, j < st.heap.length →
      heapKeyAt den st ((st.tab c).heapPos) ≤ heapKeyAt den st j) :
    MinHeapInv den (heapExtractMinAt den wc wp ws we st c).1 ∧
    HeapPosInv (heapExtractMinAt den wc wp ws we st c).1 ∧
    (heapExtractMinAt den wc wp ws we st c).1.heap.length = st.heap.length - 1 ∧
    (heapExtractMinAt den wc wp ws we st c).2.1 ≤ heapIndexWidth s ∧
    (heapExtractMinAt den wc wp ws we st c).2.2 ≤
      heapExtractMinBoundCost s wc wp ws we := by
  have hmem := hpos.2 c hp hset
  have hk : (st.tab c).heapPos < st.heap.length := hmem.1
  unfold heapExtractMinAt
  dsimp only
  rw [dite_eq_left (show (st.tab c).present = true ∧ (st.tab c).settled = false ∧
    (st.tab c).heapPos < st.heap.length from ⟨hp, hset, hk⟩)]
  dsimp only
  have hspec := heapRemoveAtSettle_spec den wp ws we hs hpos hmin hk hkmin
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  have hcost : tableLookupCost s + heapExtractMinFixedCost s wc wp ws +
      (heapRemoveAtSettle den wp ws we st (st.tab c).heapPos).2.2 ≤
      heapExtractMinBoundCost s wc wp ws we := by
    unfold heapExtractMinBoundCost
    exact Nat.add_le_add_left hspec.2.2.2.2 _
  exact hcost



lemma heapSiftUp_length {s : ℕ} (den wp ws we : ℕ) :
    ∀ (i : ℕ) (st : IndexedHeapState s),
      (heapSiftUp den wp ws we st i).1.heap.length = st.heap.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro st
      rw [heapSiftUp]
      by_cases hi0 : i = 0
      · subst hi0
        simp
      · simp only [dite_eq_right hi0]
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st ((i - 1) / 2)))
            (st.tab (getHeapCoset st i)) = true
        · simp only [ite_eq_left hle]
        · simp only [ite_eq_right hle]
          have hp_lt : (i - 1) / 2 < i := parent_lt (by omega : 0 < i)
          rw [ih ((i - 1) / 2) hp_lt, swap_heap_length]


lemma heapPosInv_updateTableSlot {s : ℕ} {st : IndexedHeapState s} (hpos : HeapPosInv st)
    {c : V3 s} {sl : HeapSlot s}
    (hpres : sl.present = (st.tab c).present)
    (hset : sl.settled = (st.tab c).settled)
    (hpos' : sl.heapPos = (st.tab c).heapPos) :
    HeapPosInv (updateTableSlot st c sl) := by
  have hcoset : ∀ i : ℕ, getHeapCoset (updateTableSlot st c sl) i = getHeapCoset st i :=
    fun i => rfl
  constructor
  · intro i hi
    have hi' : i < st.heap.length := by simpa [updateTableSlot] using hi
    rw [hcoset]
    by_cases hci : getHeapCoset st i = c
    · have htab : (updateTableSlot st c sl).tab (getHeapCoset st i) = sl := by
        rw [hci, updateTableSlot_tab_self]
      have hgi := hpos.1 i hi'
      rw [hci] at hgi
      rw [htab]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpres]; exact hgi.1
      · rw [hset]; exact hgi.2.1
      · rw [hpos']; exact hgi.2.2
    · have htab : (updateTableSlot st c sl).tab (getHeapCoset st i) =
          st.tab (getHeapCoset st i) :=
        updateTableSlot_tab_other st sl hci
      rw [htab]
      exact hpos.1 i hi'
  · intro d hp hs
    by_cases hdc : d = c
    · subst d
      have htab : (updateTableSlot st c sl).tab c = sl := updateTableSlot_tab_self st c sl
      have hp0 : (st.tab c).present = true := by
        rw [htab] at hp
        rw [hpres] at hp
        exact hp
      have hs0 : (st.tab c).settled = false := by
        rw [htab] at hs
        rw [hset] at hs
        exact hs
      have hmem := hpos.2 c hp0 hs0
      rw [htab]
      refine ⟨?_, ?_⟩
      · show sl.heapPos < (updateTableSlot st c sl).heap.length
        rw [hpos']
        simpa [updateTableSlot] using hmem.1
      · have hget : getHeapCoset (updateTableSlot st c sl) sl.heapPos =
            getHeapCoset st (st.tab c).heapPos := by
          rw [hpos']
          rfl
        rw [hget]
        exact hmem.2
    · have htab : (updateTableSlot st c sl).tab d = st.tab d :=
        updateTableSlot_tab_other st sl hdc
      have hp0 : (st.tab d).present = true := by
        rw [htab] at hp
        exact hp
      have hs0 : (st.tab d).settled = false := by
        rw [htab] at hs
        exact hs
      have hmem := hpos.2 d hp0 hs0
      rw [htab]
      refine ⟨?_, ?_⟩
      · show (st.tab d).heapPos < (updateTableSlot st c sl).heap.length
        simpa [updateTableSlot] using hmem.1
      · have hget : getHeapCoset (updateTableSlot st c sl) (st.tab d).heapPos =
            getHeapCoset st (st.tab d).heapPos := rfl
        rw [hget]
        exact hmem.2

lemma heapDecreaseKey_spec {s : ℕ} (den wc wp ws we : ℕ) (hs : 1 ≤ s)
    {st : IndexedHeapState s} (hpos : HeapPosInv st) (hmin : MinHeapInv den st)
    (hlen : st.heap.length ≤ 3 ^ s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    MinHeapInv den (heapDecreaseKey den wc wp ws we st c x pk sk).1 ∧
    HeapPosInv (heapDecreaseKey den wc wp ws we st c x pk sk).1 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).1.heap.length ≤ 3 ^ s ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.1 ≤ heapIndexWidth s ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 ≤
      heapDecreaseKeyCostBound s wc wp ws we := by
  have hcell_nonneg : 0 ≤ costCell (slotBits s wc wp ws) := by unfold costCell; omega
  have hcw_nonneg : 0 ≤ costCell (heapIndexWidth s) := by unfold costCell; omega
  have hcmp_nonneg : 0 ≤ heapKeyCompareCost wp ws we := by unfold heapKeyCompareCost; omega
  have hlev_nonneg : 0 ≤ heapLevelCost s wp ws we := by
    unfold heapLevelCost heapKeyCompareCost heapSwapCost costCell costSwap
    positivity
  have hsettle_le : settledCheckCost ≤ costCell (slotBits s wc wp ws) := by
    unfold settledCheckCost costCell; omega
  unfold heapDecreaseKey
  dsimp only
  by_cases hsettled : (st.tab c).settled = true
  · rw [ite_eq_left hsettled]
    refine ⟨hmin, hpos, hlen, Nat.zero_le _, ?_⟩
    change tableLookupCost s + settledCheckCost ≤
      heapDecreaseKeyCostBound s wc wp ws we
    unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
    have hprod : 0 ≤ heapIndexWidth s * heapLevelCost s wp ws we := Nat.zero_le _
    omega
  · rw [ite_eq_right hsettled]
    have hset0 : (st.tab c).settled = false := by
      cases h : (st.tab c).settled <;> simp_all
    by_cases hpresent : (st.tab c).present = true
    · rw [ite_eq_left hpresent]
      by_cases hdec : combinedHeapKey den (updatedSlotKeys (st.tab c) x pk sk) <
          combinedHeapKey den (st.tab c)
      · rw [ite_eq_left hdec]
        dsimp only
        set newSl := updatedSlotKeys (st.tab c) x pk sk with hnewSl
        have hmem := hpos.2 c hpresent hset0
        have hi : (st.tab c).heapPos < st.heap.length := hmem.1
        have hget : getHeapCoset st (st.tab c).heapPos = c := hmem.2
        have hpos1 : HeapPosInv (updateTableSlot st c newSl) :=
          heapPosInv_updateTableSlot hpos rfl rfl rfl
        have hsu : SiftUpInv den (updateTableSlot st c newSl) (st.tab c).heapPos :=
          siftUpInv_decrease den hpos hmin rfl hdec hi hget
        have hspec := heapSiftUp_spec den wp ws we (st.tab c).heapPos
          (updateTableSlot st c newSl) hpos1 hsu (by simpa [updateTableSlot] using hi)
        have hd : heapDepth (st.tab c).heapPos ≤ heapIndexWidth s :=
          heapDepth_le_indexWidth (s := s) hs (le_trans (le_of_lt hi) hlen)
        refine ⟨hspec.1, hspec.2.1, ?_, ?_, ?_⟩
        · rw [heapSiftUp_length]
          simpa [updateTableSlot] using hlen
        · exact le_trans hspec.2.2.1 hd
        · change tableLookupCost s + costCell (slotBits s wc wp ws) +
              heapKeyCompareCost wp ws we +
              (heapSiftUp den wp ws we (updateTableSlot st c newSl)
                (st.tab c).heapPos).2.2 ≤
            heapDecreaseKeyCostBound s wc wp ws we
          have hrec := hspec.2.2.2
          have hrec' : (heapSiftUp den wp ws we (updateTableSlot st c newSl)
              (st.tab c).heapPos).2.2 ≤
              heapIndexWidth s * heapLevelCost s wp ws we +
                2 * costCell (heapIndexWidth s) :=
            le_trans hrec (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
          unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
          calc
            tableLookupCost s + costCell (slotBits s wc wp ws) +
                heapKeyCompareCost wp ws we +
                (heapSiftUp den wp ws we (updateTableSlot st c newSl)
                  (st.tab c).heapPos).2.2
              ≤ tableLookupCost s + costCell (slotBits s wc wp ws) +
                  heapKeyCompareCost wp ws we +
                  (heapIndexWidth s * heapLevelCost s wp ws we +
                    2 * costCell (heapIndexWidth s)) := Nat.add_le_add_left hrec' _
            _ ≤ (tableLookupCost s + costCell (slotBits s wc wp ws) +
                  heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)) +
                  2 * costCell (heapIndexWidth s) +
                  heapIndexWidth s * heapLevelCost s wp ws we := by omega
      · rw [ite_eq_right hdec]
        refine ⟨hmin, hpos, hlen, Nat.zero_le _, ?_⟩
        change tableLookupCost s + costCell (slotBits s wc wp ws) +
            heapKeyCompareCost wp ws we ≤
          heapDecreaseKeyCostBound s wc wp ws we
        unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
        have hprod : 0 ≤ heapIndexWidth s * heapLevelCost s wp ws we := Nat.zero_le _
        omega
    · rw [ite_eq_right hpresent]
      have hpres0 : (st.tab c).present = false := by
        cases h : (st.tab c).present <;> simp_all
      dsimp only
      have hpos1 : HeapPosInv (insertState st c x pk sk) :=
        heapPosInv_insert hpos hpres0
      have hsu : SiftUpInv den (insertState st c x pk sk) st.heap.length :=
        siftUpInv_insert den hpos hmin hpres0
      have hi : st.heap.length < (insertState st c x pk sk).heap.length := by
        rw [insertState_heap_length]
        omega
      have hspec := heapSiftUp_spec den wp ws we st.heap.length
        (insertState st c x pk sk) hpos1 hsu hi
      have hd : heapDepth st.heap.length ≤ heapIndexWidth s :=
        heapDepth_le_indexWidth (s := s) hs hlen
      refine ⟨hspec.1, hspec.2.1, hspec.2.1.length_le_three_pow, ?_, ?_⟩
      · exact le_trans hspec.2.2.1 hd
      · change tableLookupCost s + costCell (slotBits s wc wp ws) +
            costCell (heapIndexWidth s) +
            (heapSiftUp den wp ws we (insertState st c x pk sk)
              st.heap.length).2.2 ≤
          heapDecreaseKeyCostBound s wc wp ws we
        have hrec := hspec.2.2.2
        have hrec' : (heapSiftUp den wp ws we (insertState st c x pk sk)
            st.heap.length).2.2 ≤
            heapIndexWidth s * heapLevelCost s wp ws we +
              2 * costCell (heapIndexWidth s) :=
          le_trans hrec (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
        unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
        calc
          tableLookupCost s + costCell (slotBits s wc wp ws) +
              costCell (heapIndexWidth s) +
              (heapSiftUp den wp ws we (insertState st c x pk sk)
                st.heap.length).2.2
            ≤ tableLookupCost s + costCell (slotBits s wc wp ws) +
                costCell (heapIndexWidth s) +
                (heapIndexWidth s * heapLevelCost s wp ws we +
                  2 * costCell (heapIndexWidth s)) := Nat.add_le_add_left hrec' _
          _ ≤ (tableLookupCost s + costCell (slotBits s wc wp ws) +
                heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)) +
                2 * costCell (heapIndexWidth s) +
                heapIndexWidth s * heapLevelCost s wp ws we := by omega

/-! ## Field-preservation helpers for heap operations -/

def SlotFieldsEq {s : ℕ} (a b : HeapSlot s) : Prop :=
  a.present = b.present ∧ a.settled = b.settled ∧ a.coord = b.coord ∧
    a.primKey = b.primKey ∧ a.secKey = b.secKey

def SlotFieldsNoSettled {s : ℕ} (a b : HeapSlot s) : Prop :=
  a.present = b.present ∧ a.coord = b.coord ∧
    a.primKey = b.primKey ∧ a.secKey = b.secKey

lemma SlotFieldsEq.trans {s : ℕ} {a b c : HeapSlot s}
    (h1 : SlotFieldsEq a b) (h2 : SlotFieldsEq b c) : SlotFieldsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

lemma SlotFieldsNoSettled.trans {s : ℕ} {a b c : HeapSlot s}
    (h1 : SlotFieldsNoSettled a b) (h2 : SlotFieldsNoSettled b c) :
    SlotFieldsNoSettled a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
    h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

lemma swap_tab_fields {s : ℕ} (st : IndexedHeapState s) (i j : ℕ) (c : V3 s) :
    SlotFieldsEq ((swapHeapEntries st i j).tab c) (st.tab c) :=
  ⟨swap_tab_present st i j c, swap_tab_settled st i j c, swap_tab_coord st i j c,
    swap_tab_primKey st i j c, swap_tab_secKey st i j c⟩

lemma heapSiftDownAux_fields {s : ℕ} (den wp ws we : ℕ) :
    ∀ (fuel : ℕ) (st : IndexedHeapState s) (i : ℕ) (c : V3 s),
      SlotFieldsEq ((heapSiftDownAux den wp ws we fuel st i).1.tab c) (st.tab c)
  | 0, st, i, c => by
      simp only [heapSiftDownAux]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | fuel + 1, st, i, c => by
      rw [heapSiftDownAux]
      by_cases hl : 2 * i + 1 < st.heap.length
      · simp only [dite_eq_left hl]
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st i))
            (st.tab (getHeapCoset st (chooseChild den st i))) = true
        · simp only [ite_eq_left hle]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · simp only [ite_eq_right hle]
          exact (heapSiftDownAux_fields den wp ws we fuel
            (swapHeapEntries st i (chooseChild den st i)) (chooseChild den st i) c).trans
            (swap_tab_fields st i (chooseChild den st i) c)
      · simp only [dite_eq_right hl]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma heapSiftDown_fields {s : ℕ} (den wp ws we : ℕ) (st : IndexedHeapState s)
    (i : ℕ) (c : V3 s) :
    SlotFieldsEq ((heapSiftDown den wp ws we st i).1.tab c) (st.tab c) :=
  heapSiftDownAux_fields den wp ws we (heapIndexWidth s) st i c

lemma removeAtState_fields_noSettled {s : ℕ} (st : IndexedHeapState s) (k : ℕ)
    (c clast d : V3 s) :
    SlotFieldsNoSettled ((removeAtState st k c clast).tab d) (st.tab d) := by
  unfold removeAtState
  dsimp only
  by_cases hcl : d = clast
  · subst d
    rw [Function.update_apply, ite_eq_left rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [Function.update_apply, ite_eq_right hcl]
    by_cases hc : d = c
    · subst d
      rw [Function.update_apply, ite_eq_left rfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [Function.update_apply, ite_eq_right hc]
      exact ⟨rfl, rfl, rfl, rfl⟩

lemma removeAtState_settled_iff {s : ℕ} (st : IndexedHeapState s) (k : ℕ)
    {c clast : V3 s} (hne : c ≠ clast) (d : V3 s) :
    ((removeAtState st k c clast).tab d).settled = true ↔
      d = c ∨ (d ≠ c ∧ (st.tab d).settled = true) := by
  unfold removeAtState
  dsimp only
  by_cases hcl : d = clast
  · subst d
    rw [Function.update_apply, ite_eq_left rfl]
    constructor
    · intro h
      exact Or.inr ⟨Ne.symm hne, h⟩
    · intro h
      rcases h with h | h
      · exact absurd h (Ne.symm hne)
      · exact h.2
  · rw [Function.update_apply, ite_eq_right hcl]
    by_cases hc : d = c
    · subst d
      rw [Function.update_apply, ite_eq_left rfl]
      simp
    · rw [Function.update_apply, ite_eq_right hc]
      constructor
      · intro h; exact Or.inr ⟨hc, h⟩
      · intro h
        rcases h with h | h
        · exact absurd h hc
        · exact h.2

lemma removeLastState_fields_noSettled {s : ℕ} (st : IndexedHeapState s) (k : ℕ)
    (d : V3 s) :
    SlotFieldsNoSettled ((removeLastState st k).tab d) (st.tab d) := by
  unfold removeLastState
  dsimp only
  by_cases h : d = getHeapCoset st k
  · subst d
    rw [Function.update_apply, ite_eq_left rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [Function.update_apply, ite_eq_right h]
    exact ⟨rfl, rfl, rfl, rfl⟩

lemma removeLastState_settled_iff {s : ℕ} (st : IndexedHeapState s) (k : ℕ)
    (d : V3 s) :
    ((removeLastState st k).tab d).settled = true ↔
      d = getHeapCoset st k ∨
        (d ≠ getHeapCoset st k ∧ (st.tab d).settled = true) := by
  unfold removeLastState
  dsimp only
  by_cases h : d = getHeapCoset st k
  · subst d
    rw [Function.update_apply, ite_eq_left rfl]
    simp
  · rw [Function.update_apply, ite_eq_right h]
    constructor
    · intro hs; exact Or.inr ⟨h, hs⟩
    · intro hs
      rcases hs with hs | hs
      · exact absurd hs h
      · exact hs.2

lemma heapRemoveAtSettle_length {s : ℕ} (den wp ws we : ℕ)
    {st : IndexedHeapState s} {k : ℕ} (hk : k < st.heap.length) :
    (heapRemoveAtSettle den wp ws we st k).1.heap.length = st.heap.length - 1 := by
  unfold heapRemoveAtSettle
  rw [dite_eq_left hk]
  by_cases hkn : k + 1 = st.heap.length
  · rw [dite_eq_left hkn]
    exact removeLastState_heap_length st k
  · rw [dite_eq_right hkn]
    rw [heapSiftDown_length, removeAtState_heap_length]

lemma heapRemoveAtSettle_fields_noSettled {s : ℕ} (den wp ws we : ℕ)
    (st : IndexedHeapState s) (k : ℕ) (d : V3 s) :
    SlotFieldsNoSettled ((heapRemoveAtSettle den wp ws we st k).1.tab d) (st.tab d) := by
  unfold heapRemoveAtSettle
  by_cases hk : k < st.heap.length
  · rw [dite_eq_left hk]
    by_cases hkn : k + 1 = st.heap.length
    · rw [dite_eq_left hkn]
      exact removeLastState_fields_noSettled st k d
    · rw [dite_eq_right hkn]
      have hsd := heapSiftDown_fields den wp ws we
        (removeAtState st k (getHeapCoset st k) (getHeapCoset st (st.heap.length - 1))) k d
      have hsd' : SlotFieldsNoSettled
          ((heapSiftDown den wp ws we
            (removeAtState st k (getHeapCoset st k)
              (getHeapCoset st (st.heap.length - 1))) k).1.tab d)
          ((removeAtState st k (getHeapCoset st k)
              (getHeapCoset st (st.heap.length - 1))).tab d) :=
        ⟨hsd.1, hsd.2.2.1, hsd.2.2.2.1, hsd.2.2.2.2⟩
      exact hsd'.trans (removeAtState_fields_noSettled st k (getHeapCoset st k)
        (getHeapCoset st (st.heap.length - 1)) d)
  · rw [dite_eq_right hk]
    exact ⟨rfl, rfl, rfl, rfl⟩

lemma heapRemoveAtSettle_settled_iff {s : ℕ} (den wp ws we : ℕ)
    {st : IndexedHeapState s} (hpos : HeapPosInv st) {k : ℕ}
    (hk : k < st.heap.length) (d : V3 s) :
    ((heapRemoveAtSettle den wp ws we st k).1.tab d).settled = true ↔
      d = getHeapCoset st k ∨ (st.tab d).settled = true := by
  unfold heapRemoveAtSettle
  rw [dite_eq_left hk]
  by_cases hkn : k + 1 = st.heap.length
  · rw [dite_eq_left hkn]
    rw [removeLastState_settled_iff]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨by
          rintro rfl
          have hfalse : (st.tab (getHeapCoset st k)).settled = false := (hpos.1 k hk).2.1
          rw [hfalse] at h
          exact Bool.noConfusion h, h⟩
  · rw [dite_eq_right hkn]
    have hklt : k < st.heap.length - 1 := by omega
    set clast := getHeapCoset st (st.heap.length - 1) with hclast
    have hne : getHeapCoset st k ≠ clast := by
      intro h
      have h1 : getHeapCoset st k = getHeapCoset st (st.heap.length - 1) := h.trans hclast.symm
      exact (by omega : k ≠ st.heap.length - 1) (hpos.distinct hk (by omega) h1)
    have hset := (heapSiftDown_fields den wp ws we
      (removeAtState st k (getHeapCoset st k) clast) k d).2.1
    rw [hset, removeAtState_settled_iff st k hne d]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨by
          rintro rfl
          have hfalse : (st.tab (getHeapCoset st k)).settled = false := (hpos.1 k hk).2.1
          rw [hfalse] at h
          exact Bool.noConfusion h, h⟩

lemma heapExtractMinAt_fields_noSettled {s : ℕ} (den wc wp ws we : ℕ)
    {st : IndexedHeapState s} {c : V3 s} (hpos : HeapPosInv st)
    (hp : (st.tab c).present = true) (hset : (st.tab c).settled = false) (d : V3 s) :
    SlotFieldsNoSettled ((heapExtractMinAt den wc wp ws we st c).1.tab d) (st.tab d) := by
  have hmem := hpos.2 c hp hset
  unfold heapExtractMinAt
  dsimp only
  rw [dite_eq_left (show (st.tab c).present = true ∧ (st.tab c).settled = false ∧
    (st.tab c).heapPos < st.heap.length from ⟨hp, hset, hmem.1⟩)]
  exact heapRemoveAtSettle_fields_noSettled den wp ws we st (st.tab c).heapPos d

lemma heapExtractMinAt_settled_iff {s : ℕ} (den wc wp ws we : ℕ)
    {st : IndexedHeapState s} {c : V3 s} (hpos : HeapPosInv st)
    (hp : (st.tab c).present = true) (hset : (st.tab c).settled = false) (d : V3 s) :
    ((heapExtractMinAt den wc wp ws we st c).1.tab d).settled = true ↔
      d = c ∨ (st.tab d).settled = true := by
  have hmem := hpos.2 c hp hset
  unfold heapExtractMinAt
  dsimp only
  rw [dite_eq_left (show (st.tab c).present = true ∧ (st.tab c).settled = false ∧
    (st.tab c).heapPos < st.heap.length from ⟨hp, hset, hmem.1⟩)]
  have hsetiff := heapRemoveAtSettle_settled_iff den wp ws we hpos hmem.1 d
  rw [hsetiff, hmem.2]

lemma heapExtractMinAt_length {s : ℕ} (den wc wp ws we : ℕ)
    {st : IndexedHeapState s} {c : V3 s} (hpos : HeapPosInv st)
    (hp : (st.tab c).present = true) (hset : (st.tab c).settled = false) :
    (heapExtractMinAt den wc wp ws we st c).1.heap.length = st.heap.length - 1 := by
  have hmem := hpos.2 c hp hset
  unfold heapExtractMinAt
  dsimp only
  rw [dite_eq_left (show (st.tab c).present = true ∧ (st.tab c).settled = false ∧
    (st.tab c).heapPos < st.heap.length from ⟨hp, hset, hmem.1⟩)]
  exact heapRemoveAtSettle_length den wp ws we hmem.1

/-- Concrete heap insertion (assumes the slot is currently absent). -/
def heapInsert {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) :
    IndexedHeapState s × ℕ × StepCost :=
  let st1 := insertState st c x pk sk
  let res := heapSiftUp den wp ws we st1 st.heap.length
  (res.1, res.2.1, tableLookupCost s + costCell (slotBits s wc wp ws) +
    costCell (heapIndexWidth s) + res.2.2)

lemma heapInsert_spec {s : ℕ} (den wc wp ws we : ℕ) (hs : 1 ≤ s)
    {st : IndexedHeapState s} (hpos : HeapPosInv st) (hmin : MinHeapInv den st)
    (hlen : st.heap.length ≤ 3 ^ s) {c : V3 s} (hp : (st.tab c).present = false)
    (x : ZVec s) (pk sk : ℤ) :
    MinHeapInv den (heapInsert den wc wp ws we st c x pk sk).1 ∧
    HeapPosInv (heapInsert den wc wp ws we st c x pk sk).1 ∧
    (heapInsert den wc wp ws we st c x pk sk).1.heap.length ≤ 3 ^ s ∧
    (heapInsert den wc wp ws we st c x pk sk).2.1 ≤ heapIndexWidth s ∧
    (heapInsert den wc wp ws we st c x pk sk).2.2 ≤
      heapDecreaseKeyCostBound s wc wp ws we := by
  unfold heapInsert
  dsimp only
  have hpos1 : HeapPosInv (insertState st c x pk sk) := heapPosInv_insert hpos hp
  have hsu : SiftUpInv den (insertState st c x pk sk) st.heap.length :=
    siftUpInv_insert den hpos hmin hp
  have hi : st.heap.length < (insertState st c x pk sk).heap.length := by
    rw [insertState_heap_length]; omega
  have hspec := heapSiftUp_spec den wp ws we st.heap.length (insertState st c x pk sk)
    hpos1 hsu hi
  have hd : heapDepth st.heap.length ≤ heapIndexWidth s := heapDepth_le_indexWidth (s := s) hs hlen
  refine ⟨hspec.1, hspec.2.1, hspec.2.1.length_le_three_pow, le_trans hspec.2.2.1 hd, ?_⟩
  have hrec := hspec.2.2.2
  have hrec' : (heapSiftUp den wp ws we (insertState st c x pk sk) st.heap.length).2.2 ≤
      heapIndexWidth s * heapLevelCost s wp ws we + 2 * costCell (heapIndexWidth s) :=
    le_trans hrec (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  unfold heapDecreaseKeyCostBound heapDecreaseKeyFixedCost
  have hcmp : 0 ≤ heapKeyCompareCost wp ws we := Nat.zero_le _
  have hcw : 0 ≤ costCell (heapIndexWidth s) := Nat.zero_le _
  calc
    tableLookupCost s + costCell (slotBits s wc wp ws) +
        costCell (heapIndexWidth s) +
        (heapSiftUp den wp ws we (insertState st c x pk sk) st.heap.length).2.2
      ≤ tableLookupCost s + costCell (slotBits s wc wp ws) +
          costCell (heapIndexWidth s) +
          (heapIndexWidth s * heapLevelCost s wp ws we +
            2 * costCell (heapIndexWidth s)) := Nat.add_le_add_left hrec' _
    _ ≤ (tableLookupCost s + costCell (slotBits s wc wp ws) +
          heapKeyCompareCost wp ws we + 2 * costCell (heapIndexWidth s)) +
          2 * costCell (heapIndexWidth s) +
          heapIndexWidth s * heapLevelCost s wp ws we := by omega

/-! ## Sift-up field preservation, decrease-key branch shapes, and simulation relation -/

lemma heapSiftUp_fields {s : ℕ} (den wp ws we : ℕ) :
    ∀ (i : ℕ) (st : IndexedHeapState s) (c : V3 s),
      SlotFieldsEq ((heapSiftUp den wp ws we st i).1.tab c) (st.tab c) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro st c
      rw [heapSiftUp]
      by_cases hi : i = 0
      · simp only [dite_eq_left hi]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [dite_eq_right hi]
        by_cases hle : heapKeyLe den (st.tab (getHeapCoset st ((i - 1) / 2)))
            (st.tab (getHeapCoset st i)) = true
        · simp only [ite_eq_left hle]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · simp only [ite_eq_right hle]
          have hp : (i - 1) / 2 < i := by
            have h1 : (i - 1) / 2 ≤ i - 1 := Nat.div_le_self _ _
            omega
          exact (ih ((i - 1) / 2) hp (swapHeapEntries st i ((i - 1) / 2)) c).trans
            (swap_tab_fields st i ((i - 1) / 2) c)

lemma heapDecreaseKey_settled_eq {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ) (hset : (st.tab c).settled = true) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).1 = st ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 =
      tableLookupCost s + settledCheckCost := by
  unfold heapDecreaseKey
  dsimp only
  rw [ite_eq_left hset]
  exact ⟨rfl, rfl⟩

lemma heapDecreaseKey_absent_eq {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ)
    (hset : (st.tab c).settled = false) (hpres : (st.tab c).present = false) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).1 =
      (heapSiftUp den wp ws we (insertState st c x pk sk) st.heap.length).1 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.1 =
      (heapSiftUp den wp ws we (insertState st c x pk sk) st.heap.length).2.1 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 =
      tableLookupCost s + costCell (slotBits s wc wp ws) + costCell (heapIndexWidth s) +
        (heapSiftUp den wp ws we (insertState st c x pk sk) st.heap.length).2.2 := by
  unfold heapDecreaseKey
  dsimp only
  rw [ite_eq_right (by simp [hset]), ite_eq_right (by simp [hpres])]
  exact ⟨rfl, rfl, rfl⟩

lemma heapDecreaseKey_present_dec_eq {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ)
    (hset : (st.tab c).settled = false) (hpres : (st.tab c).present = true)
    (hdec : combinedHeapKey den (updatedSlotKeys (st.tab c) x pk sk) <
      combinedHeapKey den (st.tab c)) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).1 =
      (heapSiftUp den wp ws we
        (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
        (st.tab c).heapPos).1 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.1 =
      (heapSiftUp den wp ws we
        (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
        (st.tab c).heapPos).2.1 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 =
      tableLookupCost s + costCell (slotBits s wc wp ws) + heapKeyCompareCost wp ws we +
        (heapSiftUp den wp ws we
          (updateTableSlot st c (updatedSlotKeys (st.tab c) x pk sk))
          (st.tab c).heapPos).2.2 := by
  unfold heapDecreaseKey
  dsimp only
  rw [ite_eq_right (by simp [hset]), ite_eq_left hpres]
  rw [ite_eq_left hdec]
  exact ⟨rfl, rfl, rfl⟩

lemma heapDecreaseKey_present_nodec_eq {s : ℕ} (den wc wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (pk sk : ℤ)
    (hset : (st.tab c).settled = false) (hpres : (st.tab c).present = true)
    (hdec : ¬ combinedHeapKey den (updatedSlotKeys (st.tab c) x pk sk) <
      combinedHeapKey den (st.tab c)) :
    (heapDecreaseKey den wc wp ws we st c x pk sk).1 = st ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.1 = 0 ∧
    (heapDecreaseKey den wc wp ws we st c x pk sk).2.2 =
      tableLookupCost s + costCell (slotBits s wc wp ws) +
        heapKeyCompareCost wp ws we := by
  unfold heapDecreaseKey
  dsimp only
  rw [ite_eq_right (by simp [hset]), ite_eq_left hpres]
  rw [ite_eq_right hdec]
  exact ⟨rfl, rfl, rfl⟩

/-- Coupling relation between an `IndexedHeapState` and a DState. -/
def SimulatesDState {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (hs : IndexedHeapState s) (ds : DState s) : Prop :=
  (∀ c : V3 s, (hs.tab c).settled = true ↔ c ∈ ds.settled) ∧
  (∀ c : V3 s, (hs.tab c).present = true ↔ (ds.tab c).isSome) ∧
  (∀ c : V3 s, ∀ x : ZVec s, ds.tab c = some x →
      (hs.tab c).coord = x ∧
      (hs.tab c).primKey = qZi GZ x ∧
      (hs.tab c).secKey = qZi (D2 s (shiftMQ GZ q)) x) ∧
  MinHeapInv (denEps GZ q) hs ∧
  HeapPosInv hs ∧
  hs.heap.length ≤ 3 ^ s

def rootHeapSlot (s : ℕ) (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) : HeapSlot s :=
  { coord := 0, primKey := qZi GZ 0,
    secKey := qZi (D2 s (shiftMQ GZ q)) 0,
    settled := false, heapPos := 0, present := true }

def rootInsertState (s : ℕ) (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) :
    IndexedHeapState s :=
  { tab := Function.update (fun _ : V3 s => emptyHeapSlot s) 0 (rootHeapSlot s GZ q),
    heap := [0] }

lemma rootInsertState_simulates {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (_hs : 1 ≤ s) :
    SimulatesDState GZ q (rootInsertState s GZ q) (initDState s) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    unfold rootInsertState initDState
    simp only [rootHeapSlot]
    by_cases hc : c = 0
    · subst c
      simp
    · simp [hc, emptyHeapSlot]
  · intro c
    unfold rootInsertState initDState
    simp only [rootHeapSlot]
    by_cases hc : c = 0
    · subst c
      simp
    · simp [hc, emptyHeapSlot]
  · intro c x hx
    unfold initDState at hx
    by_cases hc : c = 0
    · subst c
      simp only [↓reduceIte, Option.some.injEq] at hx
      subst hx
      unfold rootInsertState rootHeapSlot
      simp
    · simp [hc] at hx
  · intro j hj0 hjlen
    unfold rootInsertState at hjlen
    simp at hjlen
    omega
  · constructor
    · intro i hi
      have hi0 : i = 0 := by simpa [rootInsertState] using hi
      subst i
      refine ⟨?_, ?_, ?_⟩
      · simp [rootInsertState, rootHeapSlot, getHeapCoset]
      · simp [rootInsertState, rootHeapSlot, getHeapCoset]
      · simp [rootInsertState, rootHeapSlot, getHeapCoset]
    · intro d hp hs'
      have hd0 : d = 0 := by
        by_contra hd
        have htab : (rootInsertState s GZ q).tab d = emptyHeapSlot s := by
          change Function.update (fun _ : V3 s => emptyHeapSlot s) 0
            (rootHeapSlot s GZ q) d = emptyHeapSlot s
          rw [Function.update_apply, ite_eq_right hd]
        rw [htab] at hp
        simp [emptyHeapSlot] at hp
      subst d
      refine ⟨?_, ?_⟩
      · simp [rootInsertState, rootHeapSlot]
      · simp [rootInsertState, rootHeapSlot, getHeapCoset]
  · unfold rootInsertState
    simp
    exact Nat.one_le_pow s 3 (by norm_num)

lemma insertState_tab_self {s : ℕ} (st : IndexedHeapState s) (c : V3 s)
    (x : ZVec s) (pk sk : ℤ) :
    (insertState st c x pk sk).tab c = insertedSlot (st.tab c) x pk sk st.heap.length := by
  rw [insertState_tab]
  simp

lemma insertState_tab_other {s : ℕ} (st : IndexedHeapState s) (c : V3 s)
    (x : ZVec s) (pk sk : ℤ) {d : V3 s} (hd : d ≠ c) :
    (insertState st c x pk sk).tab d = st.tab d := by
  rw [insertState_tab]
  simp [hd]

lemma simulates_update_some {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    {st : IndexedHeapState s} {ds : DState s} {hs' : IndexedHeapState s}
    {c' : V3 s} {x' : ZVec s} {pk sk : ℤ}
    (hsim : SimulatesDState GZ q st ds) (hc' : c' ∉ ds.settled)
    (hpk : pk = qZi GZ x')
    (hsk : sk = qZi (D2 s (shiftMQ GZ q)) x')
    (hmin' : MinHeapInv (denEps GZ q) hs')
    (hpos' : HeapPosInv hs')
    (hlen' : hs'.heap.length ≤ 3 ^ s)
    (hother : ∀ d : V3 s, d ≠ c' → SlotFieldsEq (hs'.tab d) (st.tab d))
    (hself : SlotFieldsEq (hs'.tab c')
      (insertedSlot (emptyHeapSlot s) x' pk sk 0)) :
    SimulatesDState GZ q hs' { settled := ds.settled, tab := Function.update ds.tab c' (some x') } := by
  rcases hsim with ⟨hsett, hpres, hkeys, hmin, hpos, hlen⟩
  rcases hself with ⟨hsp, hss, hsc, hspk, hssk⟩
  refine ⟨?_, ?_, ?_, hmin', hpos', hlen'⟩
  · intro d
    by_cases hd : d = c'
    · subst d
      simp [hss, hc', insertedSlot]
    · have hfd := hother d hd
      rw [hfd.2.1]
      exact hsett d
  · intro d
    by_cases hd : d = c'
    · subst d
      simp [hsp, insertedSlot]
    · have hfd := hother d hd
      rw [hfd.1]
      have hup : (Function.update ds.tab c' (some x') d) = ds.tab d := by
        rw [Function.update_apply, ite_eq_right hd]
      change (st.tab d).present = true ↔
        (Function.update ds.tab c' (some x') d).isSome = true
      rw [hup]
      exact hpres d
  · intro d y hy
    by_cases hd : d = c'
    · subst d
      have hup : (Function.update ds.tab c' (some x') c') = some x' := by
        rw [Function.update_apply, ite_eq_left rfl]
      change Function.update ds.tab c' (some x') c' = some y at hy
      rw [hup] at hy
      have hyx : y = x' := (Option.some.inj hy).symm
      subst y
      exact ⟨hsc, hspk.trans hpk, hssk.trans hsk⟩
    · have hup : (Function.update ds.tab c' (some x') d) = ds.tab d := by
        rw [Function.update_apply, ite_eq_right hd]
      change Function.update ds.tab c' (some x') d = some y at hy
      rw [hup] at hy
      have hk := hkeys d y hy
      have hfd := hother d hd
      exact ⟨hfd.2.2.1.trans hk.1, hfd.2.2.2.1.trans hk.2.1,
        hfd.2.2.2.2.trans hk.2.2⟩

/-- Exact bit-cost bound for one concrete relaxation transition. -/
def relaxStepBound (MD : MulCostModel) (s wc wG wD wp ws we : ℕ) : ℕ :=
  relaxEvalCost MD s wc wG wD wp ws we + heapDecreaseKeyCostBound s wc wp ws we

/-- Concrete step-counted relaxation transition: candidate key computation plus
guarded indexed-heap decrease-key / insertion. -/
def relaxTransition {s : ℕ} (MD : MulCostModel) (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (wc wG wD wp ws we : ℕ) (st : IndexedHeapState s) (c' : V3 s) (x' : ZVec s) :
    IndexedHeapState s × StepCost :=
  let pk := qZi GZ x'
  let sk := qZi (D2 s (shiftMQ GZ q)) x'
  let res := heapDecreaseKey (denEps GZ q) wc wp ws we st c' x' pk sk
  (res.1, relaxEvalCost MD s wc wG wD wp ws we + res.2.2)

lemma relaxTransition_sim {s : ℕ} (MD : MulCostModel) (GZ : Matrix (Fin s) (Fin s) ℤ)
    (q : ℕ) (wc wG wD wp ws we : ℕ) (hG : (matZtoR GZ).PosDef) (hs1 : 1 ≤ s)
    (R : U3Rep (Hrat GZ q))
    {st : IndexedHeapState s} {ds : DState s} (hsim : SimulatesDState GZ q st ds)
    (hinv1 : ∀ d ∈ ds.settled, ds.tab d = some (R.toVec d))
    {c : V3 s} {x : ZVec s} (hx : toV x = c) (r : ZVec s) :
    SimulatesDState GZ q
      (relaxTransition MD GZ q wc wG wD wp ws we st (c + toV r) (x + r)).1
      { ds with tab := relaxOne (Hrat GZ q) (c + toV r) (x + r) ds.tab } ∧
    (relaxTransition MD GZ q wc wG wD wp ws we st (c + toV r) (x + r)).2 ≤
      relaxStepBound MD s wc wG wD wp ws we ∧
    (∀ d ∈ ds.settled,
      ({ ds with tab := relaxOne (Hrat GZ q) (c + toV r) (x + r) ds.tab }).tab d =
        some (R.toVec d)) := by
  let c' : V3 s := c + toV r
  let x' : ZVec s := x + r
  change SimulatesDState GZ q
      (relaxTransition MD GZ q wc wG wD wp ws we st c' x').1
      { settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } ∧
    (relaxTransition MD GZ q wc wG wD wp ws we st c' x').2 ≤
      relaxStepBound MD s wc wG wD wp ws we ∧
    (∀ d ∈ ds.settled,
      ({ settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } : DState s).tab d =
        some (R.toVec d))
  have htoV : toV x' = c' := by
    simp [x', c', toV_add, hx]
  have hsim0 : SimulatesDState GZ q st ds := hsim
  rcases hsim with ⟨hsett, hpres, hkeys, hmin, hpos, hlen⟩
  unfold relaxTransition relaxStepBound
  dsimp only
  set den := denEps GZ q with hden
  set pk := qZi GZ x' with hpk
  set sk := qZi (D2 s (shiftMQ GZ q)) x' with hsk
  have hspec := heapDecreaseKey_spec den wc wp ws we hs1 hpos hmin hlen c' x' pk sk
  have hcostBound : (heapDecreaseKey den wc wp ws we st c' x' pk sk).2.2 ≤
      heapDecreaseKeyCostBound s wc wp ws we := hspec.2.2.2.2
  have hcostFinal : relaxEvalCost MD s wc wG wD wp ws we +
        (heapDecreaseKey den wc wp ws we st c' x' pk sk).2.2 ≤
      relaxEvalCost MD s wc wG wD wp ws we +
        heapDecreaseKeyCostBound s wc wp ws we :=
    Nat.add_le_add_left hcostBound _
  by_cases hmem : c' ∈ ds.settled
  · have hsetc : (st.tab c').settled = true := (hsett c').mpr hmem
    have hdk := heapDecreaseKey_settled_eq den wc wp ws we st c' x' pk sk hsetc
    have hrelax_eq : (fun d : V3 s => relaxOne (Hrat GZ q) c' x' ds.tab d) = ds.tab := by
      funext d
      unfold relaxOne
      by_cases hd : d = c'
      · subst d
        rw [ite_eq_left rfl, hinv1 c' hmem]
        have hnot : ¬ qZ (Hrat GZ q) x' < qZ (Hrat GZ q) (R.toVec c') :=
          not_lt.mpr (R.min c' x' htoV)
        simp [hnot]
      · rw [ite_eq_right hd]
    have hds_eq : ({ settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } : DState s) = ds := by
      cases ds
      simp [hrelax_eq]
    refine ⟨?_, hcostFinal, ?_⟩
    · rw [hdk.1]
      rw [hds_eq]
      exact hsim0
    · intro d hd
      rw [congrFun hrelax_eq d]
      exact hinv1 d hd
  · have hset0 : (st.tab c').settled = false := by
      cases h : (st.tab c').settled with
      | false => rfl
      | true => exact absurd ((hsett c').mp h) hmem
    cases htabc : ds.tab c' with
    | none =>
        have hpres0 : (st.tab c').present = false := by
          have his : ¬ (ds.tab c').isSome := by simp [htabc]
          cases h : (st.tab c').present with
          | false => rfl
          | true => exact absurd ((hpres c').mp h) his
        have hdk := heapDecreaseKey_absent_eq den wc wp ws we st c' x' pk sk hset0 hpres0
        have hrelax_update : (fun d : V3 s => relaxOne (Hrat GZ q) c' x' ds.tab d) =
            Function.update ds.tab c' (some x') := by
          funext d
          unfold relaxOne
          by_cases hd : d = c'
          · subst d
            rw [ite_eq_left rfl, htabc]
            simp
          · rw [ite_eq_right hd, Function.update_apply, ite_eq_right hd]
        have hs' := hdk.1
        have hf_self := heapSiftUp_fields den wp ws we st.heap.length
          (insertState st c' x' pk sk) c'
        rw [insertState_tab_self (st := st) (c := c') (x := x') (pk := pk) (sk := sk)] at hf_self
        have hself : SlotFieldsEq
            ((heapSiftUp den wp ws we (insertState st c' x' pk sk) st.heap.length).1.tab c')
            (insertedSlot (emptyHeapSlot s) x' pk sk 0) :=
          hf_self.trans ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hother : ∀ d : V3 s, d ≠ c' →
            SlotFieldsEq
              ((heapSiftUp den wp ws we (insertState st c' x' pk sk) st.heap.length).1.tab d)
              (st.tab d) := by
          intro d hd
          have hf := heapSiftUp_fields den wp ws we st.heap.length
            (insertState st c' x' pk sk) d
          rw [insertState_tab_other st c' x' pk sk hd] at hf
          exact hf
        have hother' : ∀ d : V3 s, d ≠ c' →
            SlotFieldsEq ((heapDecreaseKey den wc wp ws we st c' x' pk sk).1.tab d)
              (st.tab d) := by
          intro d hd
          rw [hs']
          exact hother d hd
        have hself' : SlotFieldsEq
            ((heapDecreaseKey den wc wp ws we st c' x' pk sk).1.tab c')
            (insertedSlot (emptyHeapSlot s) x' pk sk 0) := by
          rw [hs']
          exact hself
        have hsim' := simulates_update_some hsim0 hmem hpk hsk hspec.1 hspec.2.1 hspec.2.2.1
          hother' hself'
        rw [show ({ settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } : DState s) =
            { settled := ds.settled, tab := Function.update ds.tab c' (some x') } by
              cases ds; simp [hrelax_update]]
        refine ⟨hsim', hcostFinal, ?_⟩
        intro d hd
        rw [congrFun hrelax_update d]
        rw [Function.update_apply, ite_eq_right (by rintro rfl; exact hmem hd)]
        exact hinv1 d hd
    | some old =>
        have hpres1 : (st.tab c').present = true :=
          (hpres c').mpr (by rw [htabc]; rfl)
        have hkeys_old := hkeys c' old htabc
        have hbridge := combinedHeapKey_lt_iff_qZ_Hrat_lt GZ hG q x' old
          (updatedSlotKeys (st.tab c') x' pk sk) (st.tab c')
          (by rfl) (by rfl) hkeys_old.2.1 hkeys_old.2.2
        by_cases hdec : combinedHeapKey den (updatedSlotKeys (st.tab c') x' pk sk) <
            combinedHeapKey den (st.tab c')
        · have hqdec : qZ (Hrat GZ q) x' < qZ (Hrat GZ q) old := hbridge.mp hdec
          have hdk := heapDecreaseKey_present_dec_eq den wc wp ws we st c' x' pk sk
            hset0 hpres1 hdec
          have hrelax_update : (fun d : V3 s => relaxOne (Hrat GZ q) c' x' ds.tab d) =
              Function.update ds.tab c' (some x') := by
            funext d
            unfold relaxOne
            by_cases hd : d = c'
            · subst d
              rw [ite_eq_left rfl, htabc]
              simp [hqdec]
            · rw [ite_eq_right hd, Function.update_apply, ite_eq_right hd]
          set newSl := updatedSlotKeys (st.tab c') x' pk sk with hnewSl
          have hnew_fields : SlotFieldsEq newSl
              (insertedSlot (emptyHeapSlot s) x' pk sk 0) := by
            dsimp [newSl, updatedSlotKeys, insertedSlot]
            exact ⟨hpres1, hset0, rfl, rfl, rfl⟩
          have hf_self := heapSiftUp_fields den wp ws we (st.tab c').heapPos
            (updateTableSlot st c' newSl) c'
          rw [updateTableSlot_tab_self] at hf_self
          have hself : SlotFieldsEq
              ((heapSiftUp den wp ws we (updateTableSlot st c' newSl)
                (st.tab c').heapPos).1.tab c')
              (insertedSlot (emptyHeapSlot s) x' pk sk 0) :=
            hf_self.trans hnew_fields
          have hother : ∀ d : V3 s, d ≠ c' →
              SlotFieldsEq
                ((heapSiftUp den wp ws we (updateTableSlot st c' newSl)
                  (st.tab c').heapPos).1.tab d)
                (st.tab d) := by
            intro d hd
            have hf := heapSiftUp_fields den wp ws we (st.tab c').heapPos
              (updateTableSlot st c' newSl) d
            rw [updateTableSlot_tab_other st newSl hd] at hf
            exact hf
          have hother' : ∀ d : V3 s, d ≠ c' →
              SlotFieldsEq ((heapDecreaseKey den wc wp ws we st c' x' pk sk).1.tab d)
                (st.tab d) := by
            intro d hd
            rw [hdk.1]
            exact hother d hd
          have hself' : SlotFieldsEq
              ((heapDecreaseKey den wc wp ws we st c' x' pk sk).1.tab c')
              (insertedSlot (emptyHeapSlot s) x' pk sk 0) := by
            rw [hdk.1]
            exact hself
          have hsim' := simulates_update_some hsim0 hmem hpk hsk hspec.1 hspec.2.1 hspec.2.2.1
            hother' hself'
          rw [show ({ settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } : DState s) =
              { settled := ds.settled, tab := Function.update ds.tab c' (some x') } by
                cases ds; simp [hrelax_update]]
          refine ⟨hsim', hcostFinal, ?_⟩
          intro d hd
          rw [congrFun hrelax_update d]
          rw [Function.update_apply, ite_eq_right (by rintro rfl; exact hmem hd)]
          exact hinv1 d hd
        · have hqnot : ¬ qZ (Hrat GZ q) x' < qZ (Hrat GZ q) old :=
            fun hq => hdec (hbridge.mpr hq)
          have hdk := heapDecreaseKey_present_nodec_eq den wc wp ws we st c' x' pk sk
            hset0 hpres1 hdec
          have hrelax_eq : (fun d : V3 s => relaxOne (Hrat GZ q) c' x' ds.tab d) = ds.tab := by
            funext d
            unfold relaxOne
            by_cases hd : d = c'
            · subst d
              rw [ite_eq_left rfl, htabc]
              simp [hqnot]
            · rw [ite_eq_right hd]
          have hds_eq : ({ settled := ds.settled, tab := relaxOne (Hrat GZ q) c' x' ds.tab } : DState s) = ds := by
            cases ds; simp [hrelax_eq]
          refine ⟨?_, hcostFinal, ?_⟩
          · rw [hdk.1]
            rw [hds_eq]
            exact hsim0
          · intro d hd
            rw [congrFun hrelax_eq d]
            exact hinv1 d hd

/-- Worst-case bit cost of one concrete `heapExtractMinAt` call. -/
def heapExtractMinCost (s wc wp ws we : ℕ) : ℕ :=
  heapExtractMinBoundCost s wc wp ws we

/-- Bit cost charged for the initial root insertion. -/
def rootInsertCost (s wc wp ws : ℕ) : ℕ :=
  heapRootInsertCost s wc wp ws

/-- Run the concrete relaxation transitions along an edge list `L`, accumulating
the actual `StepCost` of each transition. -/
def relaxList {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (wc wG wD wp ws we : ℕ) :
    IndexedHeapState s → V3 s → ZVec s → List (ZVec s) →
      IndexedHeapState s × StepCost
  | st, _, _, [] => (st, 0)
  | st, c, x, r :: rs =>
      let st1 := relaxTransition MD GZ q wc wG wD wp ws we st (c + toV r) (x + r)
      let rest := relaxList MD GZ q wc wG wD wp ws we st1.1 c x rs
      (rest.1, st1.2 + rest.2)

/-- One concrete heap-level Dijkstra step: extract the minimal unsettled slot `c`
and relax all edges `L` from its label `x`, charging the sum of the actual
extract-min and relaxation costs. -/
def dijkstraStepHeap {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (wc wG wD wp ws we : ℕ) (st : IndexedHeapState s)
    (c : V3 s) (x : ZVec s) (L : List (ZVec s)) :
    IndexedHeapState s × StepCost :=
  let ext := heapExtractMinAt (denEps GZ q) wc wp ws we st c
  let rel := relaxList MD GZ q wc wG wD wp ws we ext.1 c x L
  (rel.1, ext.2.2 + rel.2)

/-- Cumulative cost bound for a trace that has settled `k` cosets. -/
def traceCostBound (MD : MulCostModel) (s wc wG wD wp ws we : ℕ)
    (L : List (ZVec s)) (k : ℕ) : ℕ :=
  rootInsertCost s wc wp ws +
    k * heapExtractMinBoundCost s wc wp ws we +
    (k * L.length) * relaxStepBound MD s wc wG wD wp ws we

/-- Cost-counted simulation trace: the initial root insert followed by concrete
heap-level Dijkstra steps, recording accumulated actual `StepCost`.  The
`hxR` field ties every settled label to the unique `U₃` representative. -/
inductive SimTrace {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (wc wG wD wp ws we : ℕ) (R : U3Rep (Hrat GZ q)) (L : List (ZVec s)) :
    IndexedHeapState s → DState s → StepCost → Prop
  | init :
      SimTrace MD GZ q wc wG wD wp ws we R L
        (rootInsertState s GZ q) (initDState s)
        (rootInsertCost s wc wp ws)
  | step {st : IndexedHeapState s} {ds : DState s} {cost : StepCost}
      (c : V3 s) (x : ZVec s)
      (htr : SimTrace MD GZ q wc wG wD wp ws we R L st ds cost)
      (hc : c ∉ ds.settled)
      (htab : ds.tab c = some x)
      (hxR : x = R.toVec c)
      (hmin : ∀ c' ∉ ds.settled, ∀ y, ds.tab c' = some y →
        qZ (Hrat GZ q) x ≤ qZ (Hrat GZ q) y) :
      SimTrace MD GZ q wc wG wD wp ws we R L
        (dijkstraStepHeap MD GZ q wc wG wD wp ws we st c x L).1
        { settled := insert c ds.settled,
          tab := relaxSeq (Hrat GZ q) c x L ds.tab }
        (cost + (dijkstraStepHeap MD GZ q wc wG wD wp ws we st c x L).2)

/-- Compositional simulation and cost bound for `relaxList`. -/
lemma relaxList_sim {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) (wc wG wD wp ws we : ℕ)
    (hG : (matZtoR GZ).PosDef) (hs1 : 1 ≤ s)
    (R : U3Rep (Hrat GZ q))
    {c : V3 s} {x : ZVec s} (hx : toV x = c) (L : List (ZVec s)) :
    ∀ {st : IndexedHeapState s} {ds : DState s},
      SimulatesDState GZ q st ds →
      (∀ d ∈ ds.settled, ds.tab d = some (R.toVec d)) →
      SimulatesDState GZ q
          (relaxList MD GZ q wc wG wD wp ws we st c x L).1
          { ds with tab := relaxSeq (Hrat GZ q) c x L ds.tab } ∧
        (relaxList MD GZ q wc wG wD wp ws we st c x L).2 ≤
          L.length * relaxStepBound MD s wc wG wD wp ws we ∧
        (∀ d ∈ ds.settled,
          ({ ds with tab := relaxSeq (Hrat GZ q) c x L ds.tab } : DState s).tab d =
            some (R.toVec d)) := by
  induction L with
  | nil =>
      intro st ds hsim hinv
      refine ⟨?_, ?_, ?_⟩
      · simpa [relaxList, relaxSeq] using hsim
      · simp [relaxList]
      · intro d hd
        simpa [relaxSeq] using hinv d hd
  | cons r rs ih =>
      intro st ds hsim hinv
      let st1 := relaxTransition MD GZ q wc wG wD wp ws we st (c + toV r) (x + r)
      have hstep := relaxTransition_sim MD GZ q wc wG wD wp ws we hG hs1 R hsim hinv hx r
      rcases hstep with ⟨hsim1, hcost1, hinv1⟩
      obtain ⟨hsim2, hcost2, hinv2⟩ := ih (st := st1.1)
        (ds := { ds with tab := relaxOne (Hrat GZ q) (c + toV r) (x + r) ds.tab })
        hsim1 hinv1
      refine ⟨?_, ?_, ?_⟩
      · simpa [relaxList, relaxSeq, st1] using hsim2
      · change st1.2 + (relaxList MD GZ q wc wG wD wp ws we st1.1 c x rs).2 ≤
          (r :: rs).length * relaxStepBound MD s wc wG wD wp ws we
        rw [List.length_cons]
        calc st1.2 + (relaxList MD GZ q wc wG wD wp ws we st1.1 c x rs).2
            ≤ relaxStepBound MD s wc wG wD wp ws we +
                rs.length * relaxStepBound MD s wc wG wD wp ws we :=
              Nat.add_le_add hcost1 hcost2
          _ = (rs.length + 1) * relaxStepBound MD s wc wG wD wp ws we := by ring
      · intro d hd
        simpa [relaxSeq, st1] using hinv2 d hd

/-- One concrete `heapExtractMinAt` step on a minimum unsettled slot preserves
the `SimulatesDState` coupling and matches the settle transition of `DStep`,
with cost bounded by `heapExtractMinCost`. -/
lemma heapExtractMinAt_simulates {s : ℕ} (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ)
    (wc wp ws we : ℕ) (hG : (matZtoR GZ).PosDef) (hs1 : 1 ≤ s)
    (R : U3Rep (Hrat GZ q))
    {st : IndexedHeapState s} {ds : DState s}
    (hsim : SimulatesDState GZ q st ds)
    (hinv1 : ∀ d ∈ ds.settled, ds.tab d = some (R.toVec d))
    {c : V3 s} {x : ZVec s} (hc : c ∉ ds.settled) (htab : ds.tab c = some x)
    (hxR : x = R.toVec c)
    (hminq : ∀ c' ∉ ds.settled, ∀ y, ds.tab c' = some y →
      qZ (Hrat GZ q) x ≤ qZ (Hrat GZ q) y) :
    SimulatesDState GZ q
        (heapExtractMinAt (denEps GZ q) wc wp ws we st c).1
        { ds with settled := insert c ds.settled } ∧
      (heapExtractMinAt (denEps GZ q) wc wp ws we st c).2.2 ≤
        heapExtractMinCost s wc wp ws we ∧
      (∀ d ∈ insert c ds.settled,
        ({ ds with settled := insert c ds.settled } : DState s).tab d =
          some (R.toVec d)) := by
  rcases hsim with ⟨hsett, hpres, hkeys, hminInv, hpos, hlen⟩
  have hp : (st.tab c).present = true :=
    (hpres c).mpr (by rw [htab]; rfl)
  have hset0 : (st.tab c).settled = false := by
    cases hh : (st.tab c).settled with
    | false => rfl
    | true => exact absurd ((hsett c).mp hh) hc
  have hmem := hpos.2 c hp hset0
  have hkmin : ∀ j : ℕ, j < st.heap.length →
      heapKeyAt (denEps GZ q) st ((st.tab c).heapPos) ≤
        heapKeyAt (denEps GZ q) st j := by
    intro j hj
    let d : V3 s := getHeapCoset st j
    have hdj := hpos.1 j hj
    have hdis : (ds.tab d).isSome = true := (hpres d).mp hdj.1
    obtain ⟨y, hty⟩ : ∃ y : ZVec s, ds.tab d = some y := by
      cases h : ds.tab d with
      | none => simp [h] at hdis
      | some y => exact ⟨y, rfl⟩
    have hdnot : d ∉ ds.settled := by
      intro hmemd
      have htrue : (st.tab d).settled = true := (hsett d).mpr hmemd
      rw [hdj.2.1] at htrue
      exact Bool.noConfusion htrue
    have hqle := hminq d hdnot y hty
    have hbridge := combinedHeapKey_le_iff_qZ_Hrat_le GZ hG q x y
      (st.tab c) (st.tab d)
      (hkeys c x htab).2.1 (hkeys c x htab).2.2
      (hkeys d y hty).2.1 (hkeys d y hty).2.2
    have hle : combinedHeapKey (denEps GZ q) (st.tab c) ≤
        combinedHeapKey (denEps GZ q) (st.tab d) := hbridge.mpr hqle
    change combinedHeapKey (denEps GZ q)
      (st.tab (getHeapCoset st (st.tab c).heapPos)) ≤
      combinedHeapKey (denEps GZ q) (st.tab (getHeapCoset st j))
    rw [hmem.2]
    simpa [d] using hle
  have hspec := heapExtractMinAt_spec (denEps GZ q) wc wp ws we hs1 hpos hminInv hp hset0 hkmin
  rcases hspec with ⟨hmin', hpos', hlen_eq, hlevels, hcost⟩
  have hlen' : (heapExtractMinAt (denEps GZ q) wc wp ws we st c).1.heap.length ≤ 3 ^ s := by
    rw [hlen_eq]
    exact Nat.le_trans (Nat.sub_le _ _) hlen
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hmin', hpos', hlen'⟩
    · intro d
      rw [heapExtractMinAt_settled_iff (denEps GZ q) wc wp ws we hpos hp hset0 d]
      rw [hsett d, Finset.mem_insert]
    · intro d
      have hslot := heapExtractMinAt_fields_noSettled (denEps GZ q) wc wp ws we hpos hp hset0 d
      rw [hslot.1]
      exact hpres d
    · intro d y hy
      have hslot := heapExtractMinAt_fields_noSettled (denEps GZ q) wc wp ws we hpos hp hset0 d
      have hk := hkeys d y hy
      exact ⟨hslot.2.1.trans hk.1, hslot.2.2.1.trans hk.2.1,
        hslot.2.2.2.trans hk.2.2⟩
  · unfold heapExtractMinCost
    exact hcost
  · intro d hd
    rcases Finset.mem_insert.mp hd with hdc | hdold
    · rw [hdc]
      change ds.tab c = some (R.toVec c)
      rw [htab, hxR]
    · exact hinv1 d hdold

/-- One full concrete Dijkstra heap step (extract-min followed by all relaxations)
simulates the corresponding `DStep`, with additive actual-cost bound. -/
lemma dijkstraStepHeap_sim {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) (wc wG wD wp ws we : ℕ)
    (hG : (matZtoR GZ).PosDef) (hs1 : 1 ≤ s)
    (R : U3Rep (Hrat GZ q))
    {st : IndexedHeapState s} {ds : DState s}
    (hsim : SimulatesDState GZ q st ds)
    (hinv1 : ∀ d ∈ ds.settled, ds.tab d = some (R.toVec d))
    {c : V3 s} {x : ZVec s} (hc : c ∉ ds.settled) (htab : ds.tab c = some x)
    (hxR : x = R.toVec c)
    (hminq : ∀ c' ∉ ds.settled, ∀ y, ds.tab c' = some y →
      qZ (Hrat GZ q) x ≤ qZ (Hrat GZ q) y) (L : List (ZVec s)) :
    SimulatesDState GZ q
        (dijkstraStepHeap MD GZ q wc wG wD wp ws we st c x L).1
        { settled := insert c ds.settled,
          tab := relaxSeq (Hrat GZ q) c x L ds.tab } ∧
      (dijkstraStepHeap MD GZ q wc wG wD wp ws we st c x L).2 ≤
        heapExtractMinCost s wc wp ws we +
          L.length * relaxStepBound MD s wc wG wD wp ws we ∧
      (∀ d ∈ insert c ds.settled,
        ({ settled := insert c ds.settled,
           tab := relaxSeq (Hrat GZ q) c x L ds.tab } : DState s).tab d =
          some (R.toVec d)) := by
  let ext := heapExtractMinAt (denEps GZ q) wc wp ws we st c
  have hExt := heapExtractMinAt_simulates GZ q wc wp ws we hG hs1 R hsim hinv1 hc htab hxR hminq
  rcases hExt with ⟨hsim1, hcost1, hexact1⟩
  have hx : toV x = c := by
    rw [hxR]
    exact R.coset c
  have hRel := relaxList_sim MD GZ q wc wG wD wp ws we hG hs1 R hx L hsim1 hexact1
  rcases hRel with ⟨hsim2, hcost2, hexact2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [dijkstraStepHeap, ext] using hsim2
  · change ext.2.2 + (relaxList MD GZ q wc wG wD wp ws we ext.1 c x L).2 ≤
      heapExtractMinCost s wc wp ws we +
        L.length * relaxStepBound MD s wc wG wD wp ws we
    exact Nat.add_le_add hcost1 hcost2
  · intro d hd
    simpa [dijkstraStepHeap, ext] using hexact2 d hd

/-- Every `SimTrace` preserves `SimulatesDState`, the unique-representative
invariant on settled cosets, and the cumulative cost bound in terms of the
number of settled cosets. -/
lemma simTrace_inv {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) (wc wG wD wp ws we : ℕ)
    (hG : (matZtoR GZ).PosDef) (hs1 : 1 ≤ s)
    (R : U3Rep (Hrat GZ q)) (L : List (ZVec s)) :
    ∀ {st : IndexedHeapState s} {ds : DState s} {cost : StepCost},
      SimTrace MD GZ q wc wG wD wp ws we R L st ds cost →
      SimulatesDState GZ q st ds ∧
      (∀ d ∈ ds.settled, ds.tab d = some (R.toVec d)) ∧
      cost ≤ traceCostBound MD s wc wG wD wp ws we L ds.settled.card := by
  intro st ds cost htr
  induction htr with
  | init =>
      refine ⟨?_, ?_, ?_⟩
      · exact rootInsertState_simulates GZ q hs1
      · intro d hd
        simp [initDState] at hd
      · simp [traceCostBound, initDState, rootInsertCost]
  | step c x htr hc htab hxR hminq ih =>
      rename_i st0 ds0 cost0
      rcases ih with ⟨hsim, hinv1, hcost⟩
      have hstep := dijkstraStepHeap_sim MD GZ q wc wG wD wp ws we hG hs1 R
        hsim hinv1 hc htab hxR hminq L
      rcases hstep with ⟨hsim', hcost', hinv'⟩
      refine ⟨hsim', hinv', ?_⟩
      have hcard : (insert c ds0.settled).card = ds0.settled.card + 1 :=
        Finset.card_insert_of_notMem hc
      change cost0 + (dijkstraStepHeap MD GZ q wc wG wD wp ws we st0 c x L).2 ≤
        traceCostBound MD s wc wG wD wp ws we L (insert c ds0.settled).card
      rw [hcard]
      unfold traceCostBound
      calc cost0 + (dijkstraStepHeap MD GZ q wc wG wD wp ws we st0 c x L).2
          ≤ (rootInsertCost s wc wp ws +
                ds0.settled.card * heapExtractMinBoundCost s wc wp ws we +
                (ds0.settled.card * L.length) * relaxStepBound MD s wc wG wD wp ws we) +
              (heapExtractMinCost s wc wp ws we +
                L.length * relaxStepBound MD s wc wG wD wp ws we) :=
            Nat.add_le_add hcost hcost'
        _ = rootInsertCost s wc wp ws +
              (ds0.settled.card + 1) * heapExtractMinBoundCost s wc wp ws we +
              ((ds0.settled.card + 1) * L.length) *
                relaxStepBound MD s wc wG wD wp ws we := by
            unfold heapExtractMinCost
            ring

/-- Every `Reachable` DState trace admits a faithful `SimTrace` simulation
preserving `SimulatesDState` and obeying the cumulative cost bound. -/
lemma reachable_simTrace {s : ℕ} (MD : MulCostModel)
    (GZ : Matrix (Fin s) (Fin s) ℤ) (q : ℕ) (wc wG wD wp ws we : ℕ)
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (R : U3Rep (Hrat GZ q))
    {st : DState s}
    (hreach : Reachable (Hrat GZ q)
      (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st) :
    ∃ hs cost,
      SimTrace MD GZ q wc wG wD wp ws we R
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList hs st cost ∧
      SimulatesDState GZ q hs st ∧
      cost ≤ traceCostBound MD s wc wG wD wp ws we
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st.settled.card := by
  classical
  have hH : (Hrat GZ q).PosDef := by
    unfold Hrat
    exact Geps_posDef hG (epsRat_cast_pos GZ q)
  have hbox2 : ∀ x : ZVec s, IsMinMod (Hrat GZ q) 2 x →
      x ∈ box (s := s) (shiftM (matZtoR GZ) q) :=
    fun x hx => epsRat_box_bound GZ hG hq (by norm_num) (by norm_num) hx
  have hLmem : ∀ r ∈ Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q),
      r ∈ (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList :=
    fun r hr => Finset.mem_toList.mpr hr
  induction hreach with
  | init =>
      refine ⟨rootInsertState s GZ q, rootInsertCost s wc wp ws, ?_, ?_, ?_⟩
      · exact SimTrace.init
      · exact rootInsertState_simulates GZ q hs
      · simp [traceCostBound, initDState, rootInsertCost]
  | step hprev hstep ih =>
      rename_i st0 st1
      rcases ih with ⟨hs0, cost0, htr, hsim, hcost⟩
      rcases hstep with ⟨c, x, hc, htab, hminq, hsettled', htab'⟩
      have hinv := reachable_invariant hH hbox2 R
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList hLmem hprev
      have hxR : x = R.toVec c :=
        DStep_exact_of_inv hH hbox2 R
          (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList hLmem hinv hc htab hminq
      have htr' := SimTrace.step (MD := MD) (GZ := GZ) (q := q)
        (wc := wc) (wG := wG) (wD := wD) (wp := wp) (ws := ws) (we := we)
        (R := R) (L := (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList)
        c x htr hc htab hxR hminq
      have hinvTrace := simTrace_inv MD GZ q wc wG wD wp ws we hG hs R
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList htr'
      rcases hinvTrace with ⟨hsim', _hexact', hcost'⟩
      have hst1 : st1 = DState.mk (insert c st0.settled)
          (relaxSeq (Hrat GZ q) c x
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st0.tab) := by
        cases st1
        simp only [DState.mk.injEq]
        exact ⟨hsettled', htab'⟩
      refine ⟨(dijkstraStepHeap MD GZ q wc wG wD wp ws we hs0 c x
          (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList).1,
        cost0 + (dijkstraStepHeap MD GZ q wc wG wD wp ws we hs0 c x
          (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList).2, ?_, ?_, ?_⟩
      · simpa [hst1] using htr'
      · simpa [hst1] using hsim'
      · simpa [hst1] using hcost'

/-- Trace simulation and cumulative actual bit-cost theorem for the flat
mod-3 Dijkstra computation over the rational Gram matrix `Hrat GZ q`.

For every `Reachable` state there is a faithful `SimTrace` heap simulation, and
for every complete run (all `3^s` cosets settled, with at most `3^s * cardR <
2 * 6^s` relaxations) the actual accumulated `StepCost` is bounded by
`step1DijkstraBitOpsModel`. -/
theorem dijkstra_trace_simulation_and_cumulative_cost
    (MD : MulCostModel) {s : ℕ} {GZ : Matrix (Fin s) (Fin s) ℤ} {q : ℕ}
    (hG : (matZtoR GZ).PosDef) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (wc wG wD wp ws we : ℕ)
    (R : U3Rep (Hrat GZ q)) :
    (∀ st : DState s,
      Reachable (Hrat GZ q)
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st →
      ∃ hs0 cost,
        SimTrace MD GZ q wc wG wD wp ws we R
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList hs0 st cost ∧
          SimulatesDState GZ q hs0 st ∧
          cost ≤ traceCostBound MD s wc wG wD wp ws we
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st.settled.card) ∧
    (∀ st : DState s,
      Reachable (Hrat GZ q)
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st →
      st.settled = Finset.univ →
      ∃ hs0 cost,
        SimTrace MD GZ q wc wG wD wp ws we R
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList hs0 st cost ∧
          SimulatesDState GZ q hs0 st ∧
          cost ≤ step1DijkstraBitOpsModel MD s wc wG wD wp ws we
            (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card ∧
          3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card < 2 * 6 ^ s) := by
  constructor
  · intro st hreach
    exact reachable_simTrace MD GZ q wc wG wD wp ws we hG hs hq R hreach
  · intro st hreach hcomplete
    obtain ⟨hs0, cost, htr, hsim, hcost⟩ :=
      reachable_simTrace MD GZ q wc wG wD wp ws we hG hs hq R hreach
    have hcard : st.settled.card = 3 ^ s := by
      rw [hcomplete, Finset.card_univ, card_V3]
    have hLlen : (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList.length =
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card := by
      simp
    have hstepBound : cost ≤ step1DijkstraBitOpsModel MD s wc wG wD wp ws we
        (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card := by
      calc cost
          ≤ traceCostBound MD s wc wG wD wp ws we
              (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList st.settled.card := hcost
        _ = rootInsertCost s wc wp ws +
              3 ^ s * heapExtractMinBoundCost s wc wp ws we +
              (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList.length) *
                relaxStepBound MD s wc wG wD wp ws we := by
              unfold traceCostBound
              rw [hcard]
        _ ≤ rootInsertCost s wc wp ws +
              3 ^ s * heapExtractMinBoundCost s wc wp ws we +
              (3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).toList.length) *
                (tableLookupCost s + relaxEvalCost MD s wc wG wD wp ws we +
                  heapDecreaseKeyCostBound s wc wp ws we) := by
              exact Nat.add_le_add_left
                (Nat.mul_le_mul_left _
                  (by unfold relaxStepBound; omega)) _
        _ = step1DijkstraBitOpsModel MD s wc wG wD wp ws we
              (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card := by
              rw [hLlen]
              unfold step1DijkstraBitOpsModel rootInsertCost
              ring
    have hrelCount : 3 ^ s * (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card <
        2 * 6 ^ s := by
      have hH : (Hrat GZ q).PosDef := by
        unfold Hrat
        exact Geps_posDef hG (epsRat_cast_pos GZ q)
      have hnotie : NoTiesOnBox (Hrat GZ q) (shiftM (matZtoR GZ) q) :=
        epsRat_noTies GZ hG q
      exact relaxation_bound (s := s)
        (cardR := (Rfinset (Hrat GZ q) (shiftM (matZtoR GZ) q)).card)
        (card_Rfinset_le hH hnotie)
    exact ⟨hs0, cost, htr, hsim, hstepBound, hrelCount⟩

end

end VoronoiHalving6sFullLean4
