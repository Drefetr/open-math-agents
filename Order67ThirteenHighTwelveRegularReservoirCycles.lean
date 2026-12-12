import Order67ThirteenHighTwelveRegularThreeMarkProfile
import Order67ThirteenHighTwelveSafeReservoirSeventeen

/-! The regular three-mark face has the split four- and six-cycles. Its shared reservoir has exactly seventeen lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem regular_eighteen_low_support_impossible {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (h : EighteenLowSupport G H S) : False := by
  obtain ⟨D,_,h18,_,hi,hs⟩ := h
  have := safe_five_independent_four_reservoir_card_le_seventeen hG hi hs
  omega

def RegularSplitSeventeen (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  let M := H.filter (fun z => spokes G H z = 8)
  (∃ f : Fin 10 ↪ Fin 67, univ.map f = H \ M ∧ ∀ i j,
    (Bare G (f i) (f j) ↔ ThreeMarkCycles.step true i = j ∨ ThreeMarkCycles.step true j = i) ∧
    (G.Adj (f i) (f j) ↔ ThreeMarkCycles.step true i = j ∨ ThreeMarkCycles.step true j = i)) ∧
  ∃ S D : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 8 ∧ M ⊆ S ∧
    D = (lows H).filter (fun l => bareContacts G S l = 0) ∧ D.card = 17 ∧
    (∀ l ∈ D, ∀ y ∈ S, ¬ G.Adj y l) ∧
    (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧ (∀ T ⊆ D, Safe G T → T.card ≤ 5) ∧
    (∀ v : Fin 67, (D.filter (G.Adj v)).card ≤ 5) ∧
    ((G.induce (D : Set (Fin 67))).edgeFinset.card = 41 ∨ (G.induce (D : Set (Fin 67))).edgeFinset.card = 42)

theorem regular_three_mark_split_seventeen {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hProfile : RegularThreeMarkProfile G H) : RegularSplitSeventeen G H := by
  obtain ⟨hCycles,_,_,hShared,_⟩ := hProfile
  obtain ⟨S,X,D,hSH,hSI,hSc,hMS,_,_,_,hD,h17,hSep,hi,hs⟩ := hShared
  obtain ⟨split,f,hImage,hAdj,hE⟩ := hCycles
  have hSplit : split = true := by
    cases split
    · exact (regular_eighteen_low_support_impossible hG (hE rfl S hSH hSI hSc hMS)).elim
    · rfl
  subst split
  have he := Nat.le_antisymm (safe_five_independent_four_reservoir_card_le_seventeen hG hi hs) h17
  exact ⟨⟨f,hImage,hAdj⟩,S,D,hSH,hSI,hSc,hMS,hD,he,hSep,hi,hs,
    safe_five_reservoir_neighborhood hG hs,safe_five_independent_four_seventeen_edges hG hi hs he⟩

theorem rank_twelve_original_regular_split_seventeen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) → RegularSplitSeventeen G H := by
  intro H hm hRows
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hb
    exact hv (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hPos : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card := by omega
  have h := original_graph_after_isolation hG hc hn ha hPos
  have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  exact regular_three_mark_split_seventeen hG (regular_three_mark_profile ctx hH ha hP h hm hRows)

#print axioms regular_eighteen_low_support_impossible
#print axioms regular_three_mark_split_seventeen
#print axioms rank_twelve_original_regular_split_seventeen
end Erdos151.Order67.AfterIsolation
