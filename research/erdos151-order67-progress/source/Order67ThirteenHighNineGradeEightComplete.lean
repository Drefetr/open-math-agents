import Order67ThirteenHighNineGradeEightCSixClose
import Order67ThirteenHighNineGradeEightPairTypes
import Order67ThirteenHighNineGradeEightFiveSpokes
import Order67ThirteenHighNineGradeEightDominates

/-!
# Excluding grade eight at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3296-3298.

Combining the domination of the bare eight-neighbourhood, the impossibility of
five low spokes, the tight pair-swap types, and the `c = 6` sole-holder close,
no high vertex at thirteen highs has bare degree eight.
-/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At thirteen highs and ordinary independence nine, every high has bare degree
at most seven. -/
theorem nine_grade_le_seven_of_thirteen_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) :
    ∀ v ∈ H, bareDegree G v ≤ 7 := by
  classical
  intro u hu
  by_contra hBig
  have hu8 : bareDegree G u = 8 := by have := hGrade u hu; omega
  have hc4 : spokes G H u ≤ 4 := by
    by_contra hc
    have hc5 : 5 ≤ spokes G H u := by omega
    exact grade_eight_impossible_of_five_low_spokes hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hu hu8 hc5
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (z : Fin 67) (hz : z ∈ A) : Bare G u z := (mem_filter.mp hz).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hDegree (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using hNo14 (G.neighborFinset z)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG z)
  have hDomG : ∀ z ∉ A, ∃ a ∈ A, G.Adj z a :=
    grade_eight_dominates_thirteen hG hNo14 hH hAlpha hHigh hLow hSpokes hGrade hu hu8
  have hRetain : 5 ≤ bareContacts G A u := by
    have hFull : bareContacts G A u = A.card := by
      change (A.filter (Bare G u)).card = A.card
      rw [filter_eq_self.mpr hOld]
    omega
  have hNotLocal : ¬ OrdinaryLocal G A := fun hLoc =>
    eight_not_ordinary_local_of_five_bare_contacts hG hDegree hA hA8 huA hRetain hLoc
  have hNotClique : ¬ (∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x →
      OrdinaryPrivateAt G A a y → x ≠ y → G.Adj x y) :=
    fun hc => hNotLocal ⟨hDomG, hc⟩
  push_neg at hNotClique
  obtain ⟨a, ha, x, y, hx, hy, hxy, hMiss⟩ := hNotClique
  obtain ⟨hJ6, hb7, hq1, hk2⟩ := grade_eight_pair_types_thirteen hG hNo14 hH hAlpha
    hHigh hLow hSpokes hGrade hu hu8 hc4 ha hx hy hxy hMiss
  let J := insert x (insert y (A.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  change J.card = A.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hKeep : 7 ≤ bareContacts G J u := by
    have hSub : A.erase a ⊆ J.filter (Bare G u) := fun z hz =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
        (mem_filter.mp (mem_of_mem_erase hz)).2⟩
    have hcard := card_le_card hSub
    rw [card_erase_of_mem ha, hA8] at hcard
    change 7 ≤ (J.filter (Bare G u)).card
    omega
  have hq1' : bareContacts G (J \ H) u = 1 := by simpa [J] using hq1
  have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
  change bareContacts G (J \ H) u + bareContacts G (J ∩ H) u = bareContacts G J u at hPart
  have hHalf : 6 ≤ bareContacts G (J ∩ H) u := by omega
  have hJ6' : (J ∩ H).card = 6 := by simpa [J] using hJ6
  have hAllBare : ∀ z ∈ J ∩ H, Bare G u z := by
    have hEq : (J ∩ H).filter (Bare G u) = J ∩ H := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change (J ∩ H).card ≤ bareContacts G (J ∩ H) u
      omega
    intro z hz
    exact (mem_filter.mp (by rw [hEq]; exact hz)).2
  have ht : 6 ≤ bareContacts G H u := by
    have hle : bareContacts G (J ∩ H) u ≤ bareContacts G H u := by
      apply card_le_card
      apply filter_subset_filter
      intro z hz
      exact (mem_inter.mp hz).2
    omega
  have hk2' : 0 < ((J ∩ H).filter (fun z => spokes G H z = 6)).card :=
    lt_of_lt_of_le (by norm_num : (0 : Nat) < 2) (by simpa only [J] using hk2)
  obtain ⟨v, hv⟩ := card_pos.mp hk2'
  have hvJH : v ∈ J ∩ H := (mem_filter.mp hv).1
  have hv6 : spokes G H v = 6 := (mem_filter.mp hv).2
  have hvH : v ∈ H := (mem_inter.mp hvJH).2
  have hbv7 : bareDegree G v = 7 := by simpa [J] using hb7 v hvJH
  have huv : Bare G u v := hAllBare v hvJH
  exact grade_eight_no_six_spoke hG hNo14 hH hAlpha hHigh hLow hSpokes hGrade
    hu hu8 hvH hv6 huv ht

#print axioms nine_grade_le_seven_of_thirteen_highs

end Erdos151.Order67.ElevenHighThirteen
