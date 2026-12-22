import Order67ThirteenHighTwelveDiscardedSpokes
import Order67ThirteenHighTwelveNoPMarked

/-!
Draft. A terminal containing x charges the common selected marks to
the discarded low row of x. The root need not be marked. The input
hNo is the impossibility of an independent eleven-set containing
seven bare low contacts to the root. The numerical reason for hNo
is given by seven_low_endpoint.
-/
namespace Erdos151.Order67.SevenSpokes
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow)
open scoped Classical

theorem seven_low_endpoint {n s r W f k m δ : ℕ}
    (hn : (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hr : 18 ≤ n + r) (hs : s+r ≤ n)
    (hk : k ≤ m) (hRaw : f+r ≤ W+2)
    (hCap : W+k ≤ 5*n+5*s+δ)
    (hBudget : f+m+r+δ ≤ 5*n+27+2*k) : False := by
  rcases hn with h | h <;> omega

variable {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {x : Fin 67}

/-- A common selected mark y cannot be an old high neighbour of x,
since the second terminal contains x. A hypothetical miss of all
discarded low spokes would let us append y to the full bare row. -/
theorem common_mark_hits
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hJ : G.IsIndepSet J) (hK : G.IsIndepSet K) (hxK : x ∈ K)
    (hxJ : x ∉ J) (hRow : bareRow G x ∩ H ⊆ J)
    (hNo : ∀ y ∉ bareRow G x, ¬ G.IsIndepSet (↑(insert y (bareRow G x)) : Set (Fin 67)))
    {y : Fin 67} (hyJ : y ∈ J) (hyK : y ∈ K) (hy8 : spokes G H y = 8) :
    0 < bareContacts G (((lows H).filter (Bare G x)) \ J) y := by
  have hne : x ≠ y := fun e => hxJ (e.symm ▸ hyJ)
  have hyn : y ∉ bareRow G x :=
    fun h => hK hxK hyK hne (mem_filter.mp h).2.1
  have hSome : ∃ l ∈ bareRow G x, G.Adj y l := by
    by_contra hn
    exact hNo y hyn (indep_insert_of_misses (TwelveHighUpper.bare_row_independent x)
      (fun l hl ha => hn ⟨l,hl,ha⟩))
  obtain ⟨l,hl,ha⟩ := hSome
  have hlj : l ∉ J := fun hh => hJ hyJ hh ha.ne ha
  have hlh : l ∉ H := fun hh => hlj (hRow (mem_inter.mpr ⟨hl,hh⟩))
  have hlc : l ∈ (lows H).filter (Bare G x) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlh⟩,(mem_filter.mp hl).2⟩
  have hb := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hy8 hlh ha
  exact card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlc,hlj⟩,hb⟩⟩

theorem common_mark_capacity
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hJ : G.IsIndepSet J) (hK : G.IsIndepSet K) (hxK : x ∈ K)
    (hxJ : x ∉ J) (hRow : bareRow G x ∩ H ⊆ J)
    (hNo : ∀ y ∉ bareRow G x, ¬ G.IsIndepSet (↑(insert y (bareRow G x)) : Set (Fin 67))) :
    let U := H.filter (fun y => spokes G H y = 8)
    let D := ((lows H).filter (Bare G x)) \ J
    (J ∩ U).card + (K ∩ U).card ≤
      U.card + D.card + ∑ l ∈ D, (bareContacts G K l - 2) := by
  intro U D
  let Y := (J ∩ U) ∩ (K ∩ U)
  have hn : x ∉ Y := fun h => hxJ (mem_inter.mp (mem_inter.mp h).1).1
  have hYK : Y ⊆ K := fun _ hy => (mem_inter.mp (mem_inter.mp hy).2).1
  have hD (l : Fin 67) (hl : l ∈ D) : Bare G x l :=
    (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hit (y : Fin 67) (hy : y ∈ Y) : 0 < bareContacts G D y := by
    obtain ⟨hju,hku⟩ := mem_inter.mp hy
    obtain ⟨hyj,hyu⟩ := mem_inter.mp hju
    exact common_mark_hits ctx hH hAlpha hP hJ hK hxK hxJ hRow hNo hyj
      (mem_inter.mp hku).1 (mem_filter.mp hyu).2
  have hCap := DiscardedSpokes.column_capacity hxK hn hYK hD hit
  have hSplit := card_union_add_card_inter (J ∩ U) (K ∩ U)
  have hSub : (J ∩ U) ∪ (K ∩ U) ⊆ U := union_subset inter_subset_right inter_subset_right
  have hBound := card_le_card hSub
  change ((J ∩ U) ∩ (K ∩ U)).card ≤ _ at hCap
  omega

#print axioms seven_low_endpoint
#print axioms common_mark_capacity
end Erdos151.Order67.SevenSpokes
