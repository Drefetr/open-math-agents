import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveAfterIsolationVerified

/-! Mark-free elevens and the exact isolated-mark budget at four and five marks. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint

open Finset SimpleGraph
open ElevenHighThirteen (effective spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem isolated_budget_all (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0) :
    e.floor + 2 * e.marks.card + e.deficit + e.lowExcess ≤ 5 * e.J.card + 26 + 3 * e.markCount := by
  let O := H \ e.J
  have hEach (y : Fin 67) (hy : y ∈ O) :
      (if spokes G H y = 8 then 2 else 0) ≤ e.retainedLow y + (2 - e.totalContacts y) := by
    split
    · rename_i h8
      have hz := hIso y (mem_sdiff.mp hy).1 h8
      have hle : bareContacts G (e.J ∩ H) y ≤ bareContacts G H y :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      have hp := bareContacts_partition (G := G) (I := e.J) (H := H) y
      change e.retainedLow y + bareContacts G (e.J ∩ H) y = e.totalContacts y at hp
      omega
    · exact Nat.zero_le _
  have hSum := sum_le_sum hEach
  rw [← sum_filter,sum_const,smul_eq_mul,sum_add_distrib] at hSum
  have hFilter : O.filter (fun y => spokes G H y = 8) = e.marks \ e.J := by
    ext y
    simp only [O,marks,mem_sdiff,mem_filter]
    tauto
  rw [hFilter] at hSum
  have hPart := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hPart
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hPart
  have hB := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H] at hB
  change effective G e.J + (∑ y ∈ O, e.retainedLow y) + _ + e.lowExcess +
    (∑ y ∈ O, (2 - e.totalContacts y)) + e.deficit = _ at hB
  have hf := e.floor_le ctx
  omega

theorem mark_free_eleven_terminal (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hm : 4 ≤ e.marks.card) (hI : I.card = 11) (hFree : I ∩ e.marks = ∅) :
    e.marks.card = 4 ∧ e.J.card = 12 ∧ e.steps = 1 ∧ e.markCount = 2 ∧
      e.deficit = 0 ∧ e.lowExcess = 0 := by
  have hSize := e.size
  have hGrow := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  simp only [hFree,empty_sdiff,card_empty,Nat.add_zero,Nat.zero_add] at hGrow
  change e.markCount ≤ 2 * e.steps at hGrow
  have hAll := e.isolated_budget_all ctx hH hIso
  rcases e.floor_cases (by omega) hAlpha with h | h | h | h <;> omega

theorem mark_free_eleven_low_root_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hm : 4 ≤ e.marks.card) (hI : I.card = 11) (hFree : I ∩ e.marks = ∅)
    {x : Fin 67} (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) (hLow : 2 ≤ bareContacts G (I \ H) x) :
    False := by
  obtain ⟨hm4,hn,hs,hk,_,_⟩ := e.mark_free_eleven_terminal ctx hH hAlpha hIso hm hI hFree
  let L := (I \ H).filter (Bare G x)
  have hL := e.retains_contacts L (filter_subset _ _ |>.trans sdiff_subset)
  have hLe : (L ∩ e.J).card ≤ e.retainedLow x := card_le_card (fun y hy => by
    obtain ⟨hyL,hyJ⟩ := mem_inter.mp hy
    obtain ⟨hyI,hxy⟩ := mem_filter.mp hyL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,(mem_sdiff.mp hyI).2⟩,hxy⟩)
  change 2 ≤ L.card at hLow
  have hPos : 0 < (L ∩ e.J).card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp hPos
  have hAdj : G.Adj x v := (mem_filter.mp (mem_inter.mp hv).1).2.1
  have hxJ : x ∉ e.J := fun hx => e.independent hx (mem_inter.mp hv).2 hAdj.ne hAdj
  have hBudget := e.isolated_budget ctx hH hIso hxH hxJ
  simp only [hx8,if_false] at hBudget
  have hf : e.floor = 84 := by simp [floor,hn]
  omega

#print axioms isolated_budget_all
#print axioms mark_free_eleven_terminal
#print axioms mark_free_eleven_low_root_impossible
end Erdos151.Order67.LocalEndpoint.Endpoint
