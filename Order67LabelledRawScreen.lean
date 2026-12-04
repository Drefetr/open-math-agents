import Order67SoleIsolateDegreeSixAmbient

/-! Finite raw-budget screens on a labeled bare graph with optimistic grades. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def localRawCap (U : DegreeSixLabel) (m : Nat) (S : Finset (Fin 14)) : Nat :=
  5 * (9 + m - S.card) + ∑ i ∈ S, U.grade i

private def localRawFloor (U : DegreeSixLabel) (x : Fin 14) (m : Nat) (S : Finset (Fin 14)) : Nat :=
  degreeSixFloor m + (9 - m - 2) + U.excess x S

/-- Check that every independent candidate at a grade-nine source violates
the raw floor, even with the optimistic grades in `U`. -/
def labelledGradeNineRawCheck (U : DegreeSixLabel) (x : Fin 14) : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun m =>
    (degreeSixSupports U).all fun S => decide (
      x ∉ S ∧ (U.neighbors x).card ≤ U.crossings x S + m ∧ S.card ≤ U.crossings x S + 2 * m →
      localRawCap U m S < localRawFloor U x m S)

/-- Check that every independent global XII support violates its optimistic raw floor. -/
def labelledGlobalRawCheck (U : DegreeSixLabel) : Bool :=
  (degreeSixSupports U).all fun S => decide (S.card ≤ 12 →
    5 * (12 - S.card) + (∑ i ∈ S, U.grade i) <
      84 + ∑ j ∈ univ \ S, ((S ∩ U.neighbors j).card - 2))

theorem labelledGlobalRawCheck_sound {U : DegreeSixLabel} {S : Finset (Fin 14)}
    (hCheck : labelledGlobalRawCheck U = true) (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ U.neighbors i)
    (hWidth : S.card ≤ 12) (hRaw : 84 + (∑ j ∈ univ \ S, ((S ∩ U.neighbors j).card - 2)) ≤
      5 * (12 - S.card) + ∑ i ∈ S, U.grade i) : False := by
  have hTest := List.all_eq_true.mp hCheck S (mem_degreeSixSupports hInd)
  exact (not_le_of_gt ((of_decide_eq_true hTest) hWidth)) hRaw

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- An ambient grade-nine center supplies a local row that passes the raw
inequalities at any optimistic ambient grade profile. -/
theorem labelledGradeNineRawCheck_no_center {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} (hAdj : U.neighbors = L.neighbors) (hCap : ∀ i, L.grade i ≤ U.grade i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) (hCheck : labelledGradeNineRawCheck U x = true) : L.grade x ≠ 9 := by
  classical
  intro hNine
  let I := bareNeighborhood G (e x)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e x) z := by simp [I, bareNeighborhood]
  have hI : I.card = 9 := (h.labelGrade x).trans hNine
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hIndI
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hMax := h.maxIndependent K hInd
  have hm : m ≤ 3 := by omega
  have hMem : m ∈ ([0, 1, 2, 3] : List Nat) := by simp; omega
  have hFloor : degreeSixFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := h.floors K hLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hMoves with rfl | rfl | rfl | rfl
    · exact h9 (by omega)
    · exact h10 (by omega)
    · exact h11 (by omega)
    · exact h12 (by omega)
  obtain ⟨_, hxOut, hIndS, hRetains, hWidth, hRaw, _⟩ :=
    labelled_high_terminal_budgets e L.neighbors L.grade L.spokes h.bare h.labelGrade h.spokes
      (by omega : m < I.card) hOld hInd hChain h.lowDegree hSpokes hFloor
  let S := highLabels e K
  have hTest := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hMem) S
    (mem_degreeSixSupports (by simpa only [hAdj] using hIndS))
  have hRet : (U.neighbors x).card ≤ U.crossings x S + m := by
    simpa only [DegreeSixLabel.crossings, hAdj] using hRetains
  have hW : S.card ≤ U.crossings x S + 2 * m := by simpa only [DegreeSixLabel.crossings, hAdj] using hWidth
  have hStrict : localRawCap U m S < localRawFloor U x m S := (of_decide_eq_true hTest) ⟨hxOut, hRet, hW⟩
  have hLe : localRawFloor U x m S ≤ localRawCap U m S := by
    have hActual : localRawFloor U x m S ≤ 5 * (9 + m - S.card) + ∑ i ∈ S, L.grade i := by
      simpa only [localRawFloor, DegreeSixLabel.excess, DegreeSixLabel.crossings, hAdj, hI, inter_comm] using hRaw
    exact hActual.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => hCap i)) _)
  exact (not_le_of_gt hStrict) hLe

end Erdos151.Order67
