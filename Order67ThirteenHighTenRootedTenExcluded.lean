import Order67ThirteenHighTenRootedSaturatedRows
import Order67ThirteenHighTenRootedThreeSpokeFull

/-! No high can have ten bare high neighbours in an independence-ten counterexample. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem rank_ten_original_bare_high_contacts_le_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x : Fin 67, bareContacts G H x ≤ 9 := by
  intro H x
  have hTop := (bare_degree_le_independence_number G x).trans_eq ha
  have hMon : bareContacts G H x ≤ bareDegree G x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  by_contra! hLarge
  have hx : bareContacts G H x = 10 := by omega
  have hH : H.card = 13 := hc
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  let P := H.filter (Bare G x)
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  obtain ⟨_,hxH,hP,hInd,_,_,_,_,_,_,_,_⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  have hPH : P ⊆ H := filter_subset _ _
  have hxOff : x ∉ P := fun h => (mem_filter.mp h).2.1.ne rfl
  have hDeg (y : Fin 67) (_ : y ∈ H) : G.degree y ≤ 13 := degree_le_thirteen_of_no_safe_fourteen hG
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (hn S hSafe)) y
  obtain ⟨hTwo,hRows⟩ := ten_high_neighbourhood_saturated_rows ctx hH ha hHigh hx
  apply ten_rooted_impure_spokes_of_one_or_three_contacts hH hP hPH hxH hxOff hInd
    (fun y hy => ⟨(mem_filter.mp hy).2.1.symm,fun ⟨w,h₁,h₂⟩ => (mem_filter.mp hy).2.2 ⟨w,h₂,h₁⟩⟩)
    hDeg hHigh hTwo
  intro y hy
  rcases hRows y hy with h3|⟨_,_,hImp,hLP⟩
  · exact Or.inr h3
  · apply Or.inl
    refine ⟨hLP,?_⟩
    by_contra! hAll
    exact hImp hAll

#print axioms rank_ten_original_bare_high_contacts_le_nine
end Erdos151.Order67.RankTenJoint
