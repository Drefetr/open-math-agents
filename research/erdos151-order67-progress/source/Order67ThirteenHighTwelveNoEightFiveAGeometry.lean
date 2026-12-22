import Order67ThirteenHighTwelveNoEightFiveATerminal

/-! Five A highs would be independent with disjoint high bare rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_five_a_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hA5 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 5) :
    G.IsIndepSet (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  intro x hx y hy hxy
  have hxA : x ∈ A := hx
  have hyA : y ∈ A := hy
  have hyE : y ∈ A.erase x := mem_erase.mpr ⟨ Ne.symm hxy, hyA ⟩
  have hRemain : ((A.erase x).erase y).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hyE, card_erase_of_mem hxA]
    change A.card = 5 at hA5
    omega
  obtain ⟨ v, hv ⟩ := hRemain
  have hvNeY := ne_of_mem_erase hv
  have hvE := mem_of_mem_erase hv
  have hvNeX := ne_of_mem_erase hvE
  have hvA := mem_of_mem_erase hvE
  have hvType := (mem_filter.mp hvA).2
  have hvH := (mem_filter.mp hvA).1
  obtain ⟨ J, hJ, hvJ, hOthers, hKeep ⟩ := rank_twelve_no_eight_five_a_terminal_keeps_others
    c hH hAlpha hSpokes hA5 hvH hvType.1 hvType.2
  have hxJ := hOthers (mem_erase.mpr ⟨ Ne.symm hvNeX, hxA ⟩)
  have hyJ := hOthers (mem_erase.mpr ⟨ Ne.symm hvNeY, hyA ⟩)
  exact hJ hxJ hyJ hxy

open Classical in
theorem rank_twelve_no_eight_five_a_no_shared_high_bare_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA5 : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 5)
    (hxA : x ∈ H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))
    (hyA : y ∈ H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))
    (hxy : x ≠ y) (hzH : z ∈ H) (hxz : Bare G x z) (hyz : Bare G y z) : False := by
  have hxType := (mem_filter.mp hxA).2
  have hxH := (mem_filter.mp hxA).1
  obtain ⟨ J, hJ, hxJ, hOthers, hKeep ⟩ := rank_twelve_no_eight_five_a_terminal_keeps_others
    c hH hAlpha hSpokes hA5 hxH hxType.1 hxType.2
  have hyJ := hOthers (mem_erase.mpr ⟨ Ne.symm hxy, hyA ⟩)
  have hzJ := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hxz ⟩, hzH ⟩)
  exact (hJ hyJ hzJ hyz.1.ne) hyz.1

#print axioms rank_twelve_no_eight_five_a_independent
#print axioms rank_twelve_no_eight_five_a_no_shared_high_bare_neighbor
end Erdos151.Order67
