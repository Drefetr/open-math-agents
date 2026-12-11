import Order67ThirteenHighTwelveEightTenTwoP3Regular
import Order67ThirteenHighTwelveEightTenThreeIsolatePairs

/-! The isolate choices in a terminal fix the allowed selections on the two paths. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

open Classical in
noncomputable def exteriorRow (x : Fin 67) : Finset (Fin 67) := (H \ eightTenHighs G H).filter (Bare G x)

theorem isolate_family_support
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {J : Finset (Fin 67)} {u v : Fin 67} (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v)
    (hA : f.isolateSet = {u,v})
    (hJ : G.IsIndepSet J) (huJ : u ∉ J)
    (hFour : (J ∩ eightTenHighs G H).card = 4)
    (hRow : (J ∩ H) \ eightTenHighs G H = exteriorRow (G := G) (H := H) u)
    (hCols : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) :
    (exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v →
      v ∉ J ∧ ∀ i, J ∩ f.pathSet i = f.leaves i) ∧
    (Disjoint (exteriorRow (G := G) (H := H) u) (exteriorRow (G := G) (H := H) v) →
      v ∈ J ∧ ∃ i, J ∩ f.pathSet i = {f.middle i} ∧ ∀ j, j ≠ i → J ∩ f.pathSet j = f.leaves j) := by
  classical
  have huP := (mem_sdiff.mp hu).1
  have hvP := (mem_sdiff.mp hv).1
  have hu0 := f.isolates u hu
  have hv0 := f.isolates v hv
  have hA2 := rank_twelve_eight_ten_isolate_neighbor_pair_card huP hu0
  have hIso := rank_twelve_eight_ten_isolate_pairs huP hvP hu0 hv0 hJ hRow hCols
  have hCut := f.path_partition_count J
  have hOther (i : Fin 2) := f.path_selection i hJ
  refine ⟨?_,?_⟩
  · intro hEq
    have hvJ : v ∉ J := by
      intro hvJ
      have hd := hIso.1 hvJ
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (exteriorRow (G := G) (H := H) u).card from by
        change 0 < ((H \ eightTenHighs G H).filter (Bare G u)).card; omega)
      have hb : a ∈ exteriorRow (G := G) (H := H) v := hEq ▸ ha
      exact Finset.disjoint_left.mp hd ha hb
    refine ⟨hvJ,?_⟩
    have hAI : J ∩ f.isolateSet = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨hxJ,hxA⟩ := mem_inter.mp hx
      rw [hA,mem_insert,mem_singleton] at hxA
      rcases hxA with rfl | rfl
      · exact huJ hxJ
      · exact hvJ hxJ
    rw [hAI,card_empty] at hCut
    intro i
    apply (hOther i).2.1
    have hCap0 := (hOther 0).1
    have hCap1 := (hOther 1).1
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with h | h <;> rw [h] <;> omega
  · intro hDisj
    have hvJ := rank_twelve_eight_ten_isolate_selected_of_disjoint huP hvP hu0 hv0 hJ hRow hCols hDisj
    have hAI : J ∩ f.isolateSet = {v} := by
      ext x
      simp only [hA,mem_inter,mem_insert,mem_singleton]
      exact ⟨fun h => h.2.resolve_left (fun he => huJ (he ▸ h.1)),fun h => ⟨h.symm ▸ hvJ,Or.inr h⟩⟩
    rw [hAI,card_singleton] at hCut
    have hInd := rank_twelve_eight_ten_isolate_complement_independent ctx hH hAlpha hCols
    have hSide0 := f.path_side 0 hJ hInd
    have hSide1 := f.path_side 1 hJ hInd
    refine ⟨hvJ,?_⟩
    rcases hSide0 with h0 | h0
    · rcases hSide1 with h1 | h1
      · rw [h0,h1,f.leaves_card,f.leaves_card,hFour] at hCut
        omega
      · exact ⟨1,h1,fun j hj => by fin_cases j; exact h0; exact (hj rfl).elim⟩
    · rcases hSide1 with h1 | h1
      · exact ⟨0,h0,fun j hj => by fin_cases j; exact (hj rfl).elim; exact h1⟩
      · rw [h0,h1,card_singleton,card_singleton,hFour] at hCut
        omega

#print axioms isolate_family_support
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
