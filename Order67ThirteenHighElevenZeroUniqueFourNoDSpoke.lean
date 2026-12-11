import Order67ThirteenHighElevenZeroUniqueFourLocalRow
import Order67ThirteenHighElevenZeroUniqueFourRowProfile

/-! The four-spoke hub's old high row has no ten-six spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_no_D_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hsS : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    spokes G H s ≠ 6 := by
  intro hs6
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G s
  let U := (A ∩ H).erase p
  obtain ⟨hsH,hps⟩ := mem_filter.mp hsS
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _,hsp⟩
  have hpAH := mem_inter.mpr ⟨hpA,hpH⟩
  have hSupport : A ∩ H = insert p U := (insert_erase hpAH).symm
  have hU3 : U.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change (A ∩ H).card + spokes G H s = bareDegree G s at h
    change ((A ∩ H).erase p).card = 3
    rw [card_erase_of_mem hpAH]
    omega
  have hSub : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hSplit : H = insert p S ∪ W := by
    ext x
    simp only [W,mem_union,mem_sdiff]
    constructor
    · intro hx
      by_cases h : x ∈ insert p S
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
    · rintro (hx | ⟨hx,_⟩)
      · exact hSub hx
      · exact hx
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpW : p ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hDisjoint : Disjoint S W := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (mem_insert_of_mem hx)
  have hS7 : S.card = 7 := by
    obtain ⟨h,hRow⟩ := bare_row_cut (G := G) (H := H) p
    rw [hRow] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW5 : W.card = 5 := by
    change (H \ insert p S).card = 5
    rw [card_sdiff_of_subset hSub,card_insert_of_notMem hpS,hS7,hH]
  have hUsub : U ⊆ W := by
    intro x hx
    obtain ⟨hxne,hxAH⟩ := mem_erase.mp hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxIn
    rcases mem_insert.mp hxIn with hEq | hxS
    · exact hxne hEq
    · have hInd := TwelveHighUpper.bare_row_independent (G := G) p
      have hxRow : x ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxS).2⟩
      have hsRow : s ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,hps⟩
      have hsx := (mem_filter.mp hxA).2
      exact hInd hsRow hxRow hsx.1.ne hsx.1
  have hpU : p ∉ U := notMem_erase _ _
  have hLocal : OrdinaryLocal G A := by
    by_contra hNonlocal
    obtain ⟨J,hJ,hStep⟩ :=
      exists_ordinary_enlargement_step (TwelveHighUpper.bare_row_independent s) hNonlocal
    have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
    obtain ⟨_,_,_,hKeep,_,hCap,_,_,_⟩ :=
      rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero hsH hs10 hs6 hJ hChain
    have hpJ := hKeep (mem_filter.mpr ⟨hpH,hsp⟩)
    have := hCap p (mem_inter.mpr ⟨hpJ,hpH⟩)
    omega
  exact rank_eleven_zero_unique_four_no_D_from_local_row
    c hH hAlpha hZero hSplit hpW hDisjoint rfl hW5 hpH hsH hp11 hp4 hsS hs10 hs6
    hUnique hUsub hU3 rfl hLocal hSupport hpU

#print axioms rank_eleven_zero_unique_four_no_D_spoke

open Classical in
theorem rank_eleven_zero_unique_four_columns
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    (∀ w ∈ W, bareContacts G S w ≤ 3) ∧
      (W.filter (fun w => 3 ≤ bareContacts G S w)).card ≤ 1 ∧
      (∑ w ∈ W, bareContacts G S w) ≤ 8 + (∑ s ∈ S, (7 - spokes G H s)) :=
  rank_eleven_zero_unique_four_hub_row_column_profile c hH hAlpha hZero hpH hp11 hp4 hUnique
    (fun _ hs hb => rank_eleven_zero_unique_four_no_D_spoke c hH hAlpha hZero hpH hp11 hp4 hUnique hs hb)

#print axioms rank_eleven_zero_unique_four_columns
end Erdos151.Order67
