import Order67ThirteenHighTwelveEightTenP5ExteriorCap
import Order67ThirteenHighTwelveEightTenThreeIsolatePairs

/-! The five-path model has an isolate pair and a third isolate with disjoint exterior pairs. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenP5Frame G H)

open Classical in
noncomputable def exteriorRow (x : Fin 67) : Finset (Fin 67) := (H \ eightTenHighs G H).filter (Bare G x)

structure IsolateFrame where
  first : Fin 67
  second : Fin 67
  single : Fin 67
  first_mem : first ∈ f.isolateSet
  second_mem : second ∈ f.isolateSet
  single_mem : single ∈ f.isolateSet
  first_second_ne : first ≠ second
  second_single_ne : second ≠ single
  single_first_ne : single ≠ first
  common_pair : exteriorRow (H := H) (G := G) first = exteriorRow (H := H) (G := G) second
  disjoint_pairs : Disjoint (exteriorRow (H := H) (G := G) first) (exteriorRow (H := H) (G := G) single)

theorem isolate_frame_exists (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : Nonempty f.IsolateFrame := by
  obtain ⟨p,hp,q,hq,r,hr,hpq,hqr,hrp,heq,hDisj⟩ := rank_twelve_eight_ten_three_isolate_pairs ctx hH hAlpha h8
    (f.isolate_card h8) (sdiff_subset : f.isolateSet ⊆ eightTenHighs G H) f.isolates (f.exterior_family_cap ctx hH hAlpha h8)
  exact ⟨⟨p,q,r,hp,hq,hr,hpq,hqr,hrp,heq,hDisj⟩⟩

variable {f}

noncomputable abbrev IsolateFrame.twinMates (p : f.IsolateFrame) : Finset (Fin 67) := exteriorRow (H := H) (G := G) p.first
noncomputable abbrev IsolateFrame.singleMates (p : f.IsolateFrame) : Finset (Fin 67) := exteriorRow (H := H) (G := G) p.single

theorem IsolateFrame.isolates_exact (p : f.IsolateFrame) (h8 : (eightTenHighs G H).card = 8) :
    f.isolateSet = {p.first,p.second,p.single} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset p.first_mem (insert_subset p.second_mem (singleton_subset_iff.mpr p.single_mem)))
  have hp : p.first ∉ ({p.second,p.single} : Finset (Fin 67)) := by simp [p.first_second_ne,p.single_first_ne.symm]
  have hq : p.second ∉ ({p.single} : Finset (Fin 67)) := by simp [p.second_single_ne]
  rw [card_insert_of_notMem hp,card_insert_of_notMem hq,card_singleton,f.isolate_card h8]

theorem IsolateFrame.mate_cards (p : f.IsolateFrame) : p.twinMates.card = 2 ∧ p.singleMates.card = 2 :=
  ⟨rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp p.first_mem).1 (f.isolates p.first p.first_mem),
   rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp p.single_mem).1 (f.isolates p.single p.single_mem)⟩

#print axioms isolate_frame_exists
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
