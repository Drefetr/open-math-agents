import Order67ZeroMarkDegreeFiveRows

/-! Transport the fixed degree-five source-9 terminal to source 8 by the
automorphism swapping labels 8↔9 and 10↔11. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private def zeroMarkH5Swap (i : Fin 14) : Fin 14 :=
  if i = 8 then 9 else if i = 9 then 8 else if i = 10 then 11 else if i = 11 then 10 else i

private theorem zeroMarkH5Swap_involutive (i : Fin 14) :
    zeroMarkH5Swap (zeroMarkH5Swap i) = i := by
  fin_cases i <;> decide

private theorem zeroMarkH5Swap_injective {i j : Fin 14}
    (h : zeroMarkH5Swap i = zeroMarkH5Swap j) : i = j := by
  calc
    i = zeroMarkH5Swap (zeroMarkH5Swap i) := (zeroMarkH5Swap_involutive i).symm
    _ = zeroMarkH5Swap (zeroMarkH5Swap j) := congrArg zeroMarkH5Swap h
    _ = j := zeroMarkH5Swap_involutive j

private def zeroMarkH5Relabel (e : Fin 14 ↪ Fin n) : Fin 14 ↪ Fin n where
  toFun i := e (zeroMarkH5Swap i)
  inj' := by
    intro i j hij
    exact zeroMarkH5Swap_injective (e.injective hij)

private theorem zeroMarkH5Swap_neighbors (i j : Fin 14) :
    j ∈ zeroMarkH5Label.neighbors i ↔
      zeroMarkH5Swap j ∈ zeroMarkH5Label.neighbors (zeroMarkH5Swap i) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem zeroMarkH5Swap_spokes (i : Fin 14) :
    zeroMarkH5Label.spokes (zeroMarkH5Swap i) = zeroMarkH5Label.spokes i := by
  fin_cases i <;> decide

private theorem zeroMarkH5Relabel_range (e : Fin 14 ↪ Fin n) :
    univ.map (zeroMarkH5Relabel e) = univ.map e := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hzi⟩ := mem_map.mp hz
    apply mem_map.mpr
    refine ⟨zeroMarkH5Swap i, mem_univ _, ?_⟩
    change e (zeroMarkH5Swap i) = z at hzi
    exact hzi
  · intro hz
    obtain ⟨i, hi, hzi⟩ := mem_map.mp hz
    apply mem_map.mpr
    refine ⟨zeroMarkH5Swap i, mem_univ _, ?_⟩
    change e (zeroMarkH5Swap (zeroMarkH5Swap i)) = z
    rw [zeroMarkH5Swap_involutive]
    exact hzi

private theorem zeroMarkH5Ambient_relabel {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkH5Ambient G e) : ZeroMarkH5Ambient G (zeroMarkH5Relabel e) := by
  refine ⟨?_, ?_, ?_, h.maxIndependent, h.floors⟩
  · intro i j
    rw [zeroMarkH5Swap_neighbors]
    exact h.bare (zeroMarkH5Swap i) (zeroMarkH5Swap j)
  · intro i
    rw [zeroMarkH5Relabel_range]
    change bareContacts G (univ \ univ.map e) (e (zeroMarkH5Swap i)) =
      zeroMarkH5Label.spokes i
    rw [h.spokes, zeroMarkH5Swap_spokes]
  · intro z hz
    have hRange := zeroMarkH5Relabel_range e
    rw [hRange] at hz
    exact h.lowDegree z hz

def zeroMarkH5Source8SupportA : Finset (Fin 14) := {0, 1, 5, 9, 11, 12}
def zeroMarkH5Source8SupportB : Finset (Fin 14) := {6, 7, 9, 11, 12, 13}

/-- The source-8 terminal is the relabeled source-9 terminal. Its support is
one of the two displayed images, and its omitted-low excess is zero. -/
theorem zero_mark_h5_source8_terminal
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) :
    ∃ K : Finset (Fin n), ∃ m : Nat,
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 8)) K m ∧
      (m = 2 ∧ highLabels e K = zeroMarkH5Source8SupportA ∨
        m = 2 ∧ highLabels e K = zeroMarkH5Source8SupportB) ∧
      (∑ z ∈ (univ \ (univ.map e)) \ K, (bareContacts G K z - 2)) = 0 := by
  classical
  let e' := zeroMarkH5Relabel e
  have h' : ZeroMarkH5Ambient G e' := zeroMarkH5Ambient_relabel h
  obtain ⟨K, m, hInd, hLocal, hChain, hRows, hZero⟩ := zero_mark_h5_source9_terminal h'
  have hCenter : e' 9 = e 8 := by simp [e', zeroMarkH5Relabel, zeroMarkH5Swap]
  have hChain8 : OrdinaryEnlargementChain G (bareNeighborhood G (e 8)) K m := by
    simpa [e', hCenter] using hChain
  let S := highLabels e K
  let S' := highLabels e' K
  have hCoordinate (i : Fin 14) : i ∈ S ↔ zeroMarkH5Swap i ∈ S' := by
    simp only [S, S', mem_highLabels]
    change e i ∈ K ↔ e (zeroMarkH5Swap (zeroMarkH5Swap i)) ∈ K
    rw [zeroMarkH5Swap_involutive]
  have hRange := zeroMarkH5Relabel_range e
  have hZero8 : (∑ z ∈ (univ \ (univ.map e)) \ K,
      (bareContacts G K z - 2)) = 0 := by
    rw [← hRange]
    simpa [e'] using hZero
  rcases hRows with ⟨hm, hSupport⟩ | ⟨hm, hSupport⟩
  · have hSupportExplicit : S' = {0, 1, 5, 8, 10, 12} :=
      hSupport.trans (by decide)
    have hSupport8 : S = zeroMarkH5Source8SupportA := by
      ext i
      rw [hCoordinate i, hSupportExplicit]
      fin_cases i <;> decide
    exact ⟨K, m, hInd, hLocal, hChain8, Or.inl ⟨hm, by simpa [S] using hSupport8⟩, hZero8⟩
  · have hSupportExplicit : S' = {6, 7, 8, 10, 12, 13} :=
      hSupport.trans (by decide)
    have hSupport8 : S = zeroMarkH5Source8SupportB := by
      ext i
      rw [hCoordinate i, hSupportExplicit]
      fin_cases i <;> decide
    exact ⟨K, m, hInd, hLocal, hChain8, Or.inr ⟨hm, by simpa [S] using hSupport8⟩, hZero8⟩

end Erdos151.Order67
