import Order67ZeroMarkDegreeFiveRows

/-! Transport saturated source-9 terminals around the labelled four-cycle. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The involutive symmetry taking source 9 to the requested cycle label. -/
private def h5CyclePerm (s i : Fin 14) : Fin 14 :=
  if s = 8 then
    if i = 8 then 9 else if i = 9 then 8 else if i = 10 then 11 else if i = 11 then 10 else i
  else if s = 10 then
    if i = 8 then 11 else if i = 11 then 8 else if i = 9 then 10 else if i = 10 then 9 else i
  else if s = 11 then
    if i = 8 then 10 else if i = 10 then 8 else if i = 9 then 11 else if i = 11 then 9 else i
  else i

private theorem h5CyclePerm_involutive (s i : Fin 14) :
    h5CyclePerm s (h5CyclePerm s i) = i := by
  fin_cases s <;> fin_cases i <;> decide

private theorem h5CyclePerm_neighbors (s i j : Fin 14) :
    j ∈ zeroMarkH5Label.neighbors i ↔
      h5CyclePerm s j ∈ zeroMarkH5Label.neighbors (h5CyclePerm s i) := by
  by_cases hs8 : s = 8
  · subst s; fin_cases i <;> fin_cases j <;> decide
  · by_cases hs10 : s = 10
    · subst s; fin_cases i <;> fin_cases j <;> decide
    · by_cases hs11 : s = 11
      · subst s; fin_cases i <;> fin_cases j <;> decide
      · simp [h5CyclePerm, hs8, hs10, hs11]

private theorem h5CyclePerm_spokes (s i : Fin 14) :
    zeroMarkH5Label.spokes (h5CyclePerm s i) = zeroMarkH5Label.spokes i := by
  fin_cases s <;> fin_cases i <;> decide

private def h5CycleRelabel (s : Fin 14) (e : Fin 14 ↪ Fin n) : Fin 14 ↪ Fin n where
  toFun i := e (h5CyclePerm s i)
  inj' := by
    intro i j hij
    have hp := e.injective hij
    calc
      i = h5CyclePerm s (h5CyclePerm s i) := (h5CyclePerm_involutive s i).symm
      _ = h5CyclePerm s (h5CyclePerm s j) := congrArg (h5CyclePerm s) hp
      _ = j := h5CyclePerm_involutive s j

private theorem h5CycleRelabel_range (s : Fin 14) (e : Fin 14 ↪ Fin n) :
    univ.map (h5CycleRelabel s e) = univ.map e := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, _, hi⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨h5CyclePerm s i, mem_univ _, hi⟩
  · intro hz
    obtain ⟨i, _, hi⟩ := mem_map.mp hz
    apply mem_map.mpr
    refine ⟨h5CyclePerm s i, mem_univ _, ?_⟩
    change e (h5CyclePerm s (h5CyclePerm s i)) = z
    rw [h5CyclePerm_involutive]
    exact hi

private theorem h5CycleRelabel_ambient {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkH5Ambient G e) (s : Fin 14) :
    ZeroMarkH5Ambient G (h5CycleRelabel s e) := by
  refine ⟨?_, ?_, ?_, h.maxIndependent, h.floors⟩
  · intro i j
    rw [h5CyclePerm_neighbors]
    exact h.bare (h5CyclePerm s i) (h5CyclePerm s j)
  · intro i
    rw [h5CycleRelabel_range]
    change bareContacts G (univ \ univ.map e) (e (h5CyclePerm s i)) = _
    rw [h.spokes, h5CyclePerm_spokes]
  · intro z hz
    rw [h5CycleRelabel_range] at hz
    exact h.lowDegree z hz

def zeroMarkH5CycleEntrantsA : Finset (Fin 14) := {0, 1, 5, 12}
def zeroMarkH5CycleEntrantsB : Finset (Fin 14) := {6, 7, 12, 13}

private theorem h5CyclePerm_fixed_entrants (s i : Fin 14)
    (hi : i ∈ zeroMarkH5CycleEntrantsA ∪ zeroMarkH5CycleEntrantsB) :
    h5CyclePerm s i = i := by
  fin_cases i <;> simp_all [zeroMarkH5CycleEntrantsA, zeroMarkH5CycleEntrantsB, h5CyclePerm]

private theorem h5CycleRelabel_fixed_map (s : Fin 14) (e : Fin 14 ↪ Fin n)
    (T : Finset (Fin 14)) (hT : T ⊆ zeroMarkH5CycleEntrantsA ∪ zeroMarkH5CycleEntrantsB) :
    T.map (h5CycleRelabel s e) = T.map e := by
  ext z
  constructor <;> intro hz <;> obtain ⟨i, hi, hzi⟩ := mem_map.mp hz
  · refine mem_map.mpr ⟨i, hi, ?_⟩
    change e (h5CyclePerm s i) = z at hzi
    rw [h5CyclePerm_fixed_entrants s i (hT hi)] at hzi
    exact hzi
  · refine mem_map.mpr ⟨i, hi, ?_⟩
    change e (h5CyclePerm s i) = z
    rw [h5CyclePerm_fixed_entrants s i (hT hi)]
    exact hzi

open Classical in
/-- Every cycle source has a two-move saturated terminal whose four new
ambient highs are one of the two displayed fixed entrant sets. -/
theorem zero_mark_h5_cycle_saturated_terminal
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) (s : Fin 14)
    (hs : s ∈ ({8, 9, 10, 11} : Finset (Fin 14))) :
    ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e s)) K 2 ∧
      (K ∩ univ.map e).card = ((bareNeighborhood G (e s)) ∩ univ.map e).card + 4 ∧
      (((K \ bareNeighborhood G (e s)) ∩ univ.map e) = zeroMarkH5CycleEntrantsA.map e ∨
       ((K \ bareNeighborhood G (e s)) ∩ univ.map e) = zeroMarkH5CycleEntrantsB.map e) ∧
      (∑ z ∈ (univ \ (univ.map e)) \ K, (bareContacts G K z - 2)) = 0 := by
  let e' := h5CycleRelabel s e
  have h' : ZeroMarkH5Ambient G e' := h5CycleRelabel_ambient h s
  have hSource : h5CyclePerm s 9 = s := by
    fin_cases s <;> simp_all [h5CyclePerm]
  have hCenter : e' 9 = e s := by change e (h5CyclePerm s 9) = e s; rw [hSource]
  let I := bareNeighborhood G (e' 9)
  obtain ⟨K, m, hInd, hLocal, hChain, hRows, hZero⟩ := zero_mark_h5_source9_terminal h'
  have hm : m = 2 := by rcases hRows with ⟨hm, _⟩ | ⟨hm, _⟩ <;> exact hm
  have hChoice : highLabels e' K = ({0, 1, 5, 8, 10, 12} : Finset (Fin 14)) ∨
      highLabels e' K = ({6, 7, 8, 10, 12, 13} : Finset (Fin 14)) := by
    rcases hRows with ⟨_, hS⟩ | ⟨_, hS⟩
    · exact Or.inl (hS.trans (by decide))
    · exact Or.inr (hS.trans (by decide))
  have hOldLabels : highLabels e' I = zeroMarkH5Label.neighbors 9 := by
    ext j
    simp only [mem_highLabels]
    exact (h'.old 9 (e' j)).trans ((h'.bare 9 j).symm)
  have hNewLabels : highLabels e' (K \ I) =
      highLabels e' K \ zeroMarkH5Label.neighbors 9 := by
    ext j
    simp only [mem_highLabels, mem_sdiff]
    rw [h'.old 9 (e' j), ← h'.bare 9 j]
  have hKWidth : (K ∩ univ.map e').card = 6 := by
    rw [← highLabels_map, card_map]
    rcases hChoice with hA | hB
    · rw [hA]; decide
    · rw [hB]; decide
  have hIWidth : (I ∩ univ.map e').card = 2 := by
    rw [← highLabels_map, card_map, hOldLabels]
    decide
  have hNew : ((K \ I) ∩ univ.map e') = zeroMarkH5CycleEntrantsA.map e' ∨
      ((K \ I) ∩ univ.map e') = zeroMarkH5CycleEntrantsB.map e' := by
    rw [← highLabels_map, hNewLabels]
    rcases hChoice with hA | hB
    · left; rw [hA]; congr 1
    · right; rw [hB]; congr 1
  have hRange := h5CycleRelabel_range s e
  have hChain' : OrdinaryEnlargementChain G (bareNeighborhood G (e s)) K 2 := by
    simpa [I, hm, hCenter] using hChain
  have hGrowth : (K ∩ univ.map e).card =
      ((bareNeighborhood G (e s)) ∩ univ.map e).card + 4 := by
    rw [← hRange, ← hCenter]
    change (K ∩ univ.map e').card = (I ∩ univ.map e').card + 4
    omega
  have hNew' : ((K \ bareNeighborhood G (e s)) ∩ univ.map e) = zeroMarkH5CycleEntrantsA.map e ∨
      ((K \ bareNeighborhood G (e s)) ∩ univ.map e) = zeroMarkH5CycleEntrantsB.map e := by
    rw [← hRange, ← hCenter]
    change ((K \ I) ∩ univ.map e') = _ ∨ ((K \ I) ∩ univ.map e') = _
    rw [← h5CycleRelabel_fixed_map s e zeroMarkH5CycleEntrantsA (subset_union_left),
      ← h5CycleRelabel_fixed_map s e zeroMarkH5CycleEntrantsB (subset_union_right)]
    exact hNew
  have hZero' : (∑ z ∈ (univ \ (univ.map e)) \ K, (bareContacts G K z - 2)) = 0 := by
    rw [← hRange]
    exact hZero
  exact ⟨K, hInd, hLocal, hChain', hGrowth, hNew', hZero'⟩

end Erdos151.Order67
