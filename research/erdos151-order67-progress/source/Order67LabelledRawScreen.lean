import Order67SoleIsolateDegreeSixAmbient

/-! Finite raw-budget screens on a labeled bare graph with optimistic grades. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def localRawCap (U : DegreeSixLabel) (grade moves : Nat) (S : Finset (Fin 14)) : Nat :=
  5 * (grade + moves - S.card) + ∑ i ∈ S, U.grade i

def localRawFloor (U : DegreeSixLabel) (x : Fin 14) (grade moves : Nat) (S : Finset (Fin 14)) : Nat :=
  degreeSixFloor (grade + moves - 9) + (grade - moves - 2) + U.excess x S

/-- Check that every independent candidate at the specified source grade violates
the raw floor, even with the optimistic grades in `U`. -/
def labelledGradeRawCheck (U : DegreeSixLabel) (x : Fin 14) (grade : Nat) : Bool :=
  (List.range (13 - grade)).all fun m =>
    (degreeSixSupports U).all fun S => decide (
      x ∉ S ∧ (U.neighbors x).card ≤ U.crossings x S + m ∧ S.card ≤ U.crossings x S + 2 * m →
      localRawCap U grade m S < localRawFloor U x grade m S)

def labelledGradeNineRawCheck (U : DegreeSixLabel) (x : Fin 14) : Bool :=
  labelledGradeRawCheck U x 9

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

/-- An ambient center of grade at least nine supplies a local row that passes the raw
inequalities at any optimistic ambient grade profile. -/
theorem exists_labelled_local_raw_candidate {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} (hAdj : U.neighbors = L.neighbors) (hCap : ∀ i, L.grade i ≤ U.grade i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) {grade : Nat} (hMin : 9 ≤ grade)
    (hGrade : L.grade x = grade) :
    ∃ (m : Nat) (S : Finset (Fin 14)), m < 13 - grade ∧
      (∀ i ∈ S, ∀ j ∈ S, j ∉ U.neighbors i) ∧
      x ∉ S ∧ (U.neighbors x).card ≤ U.crossings x S + m ∧
      S.card ≤ U.crossings x S + 2 * m ∧
      localRawFloor U x grade m S ≤ localRawCap U grade m S := by
  classical
  let I := bareNeighborhood G (e x)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e x) z := by simp [I, bareNeighborhood]
  have hI : I.card = grade := (h.labelGrade x).trans hGrade
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hIndI
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hMax := h.maxIndependent K hInd
  have hm : m < 13 - grade := by omega
  have hFloor : degreeSixFloor (grade + m - 9) ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := h.floors K hInd hLocal
    have hRanks : grade + m = 9 ∨ grade + m = 10 ∨ grade + m = 11 ∨ grade + m = 12 := by omega
    rcases hRanks with hs | hs | hs | hs
    · simpa [hs, degreeSixFloor] using h9 (hSize.trans hs)
    · simpa [hs, degreeSixFloor] using h10 (hSize.trans hs)
    · simpa [hs, degreeSixFloor] using h11 (hSize.trans hs)
    · simpa [hs, degreeSixFloor] using h12 (hSize.trans hs)
  obtain ⟨_, hxOut, hIndS, hRetains, hWidth, hRaw, _⟩ :=
    labelled_high_terminal_budgets e L.neighbors L.grade L.spokes h.bare h.labelGrade h.spokes
      (by omega : m < I.card) hOld hInd hChain h.lowDegree hSpokes hFloor
  let S := highLabels e K
  have hRet : (U.neighbors x).card ≤ U.crossings x S + m := by
    simpa only [DegreeSixLabel.crossings, hAdj] using hRetains
  have hW : S.card ≤ U.crossings x S + 2 * m := by simpa only [DegreeSixLabel.crossings, hAdj] using hWidth
  have hLe : localRawFloor U x grade m S ≤ localRawCap U grade m S := by
    have hActual : localRawFloor U x grade m S ≤ 5 * (grade + m - S.card) + ∑ i ∈ S, L.grade i := by
      simpa only [localRawFloor, DegreeSixLabel.excess, DegreeSixLabel.crossings, hAdj, hI, inter_comm] using hRaw
    exact hActual.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => hCap i)) _)
  exact ⟨m, S, hm, by simpa only [hAdj] using hIndS, hxOut, hRet, hW, hLe⟩

theorem labelledGradeRawCheck_no_center {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} (hAdj : U.neighbors = L.neighbors) (hCap : ∀ i, L.grade i ≤ U.grade i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) {grade : Nat} (hMin : 9 ≤ grade)
    (hCheck : labelledGradeRawCheck U x grade = true) : L.grade x ≠ grade := by
  intro hGrade
  obtain ⟨m, S, hm, hInd, hOut, hRet, hWidth, hRaw⟩ :=
    exists_labelled_local_raw_candidate h hAdj hCap hSpokes hMin hGrade
  have hTest := List.all_eq_true.mp (List.all_eq_true.mp hCheck m (List.mem_range.mpr hm)) S
    (mem_degreeSixSupports hInd)
  exact (not_le_of_gt ((of_decide_eq_true hTest) ⟨hOut, hRet, hWidth⟩)) hRaw

theorem labelledGradeNineRawCheck_no_center {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} (hAdj : U.neighbors = L.neighbors) (hCap : ∀ i, L.grade i ≤ U.grade i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) (hCheck : labelledGradeNineRawCheck U x = true) : L.grade x ≠ 9 :=
  labelledGradeRawCheck_no_center h hAdj hCap hSpokes (by decide) hCheck

end Erdos151.Order67
