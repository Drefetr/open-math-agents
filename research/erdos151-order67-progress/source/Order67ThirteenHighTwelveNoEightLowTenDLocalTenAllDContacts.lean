import Order67ThirteenHighTwelveNoEightLowTenDLocalTenShortage

/-! Twin D highs rule out every local-ten high-contact shortage. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_all_d_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    ∀ s ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      2 ≤ bareContacts G (I ∩ H) s := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := I ∩ H
  have hShort := rank_twelve_no_eight_low_ten_d_local_ten_d_shortage c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  change (∑ s ∈ S, (2 - bareContacts G T s)) ≤ 1 at hShort
  have hTypes := rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  change ∀ s ∈ S, 2 ≤ bareContacts G T s
  intro s hs
  obtain ⟨t, htS, hts, hTwin⟩ := rank_twelve_no_eight_low_ten_d_has_twin c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hs
  change t ∈ S at htS
  change A.filter (Bare G t) = A.filter (Bare G s) at hTwin
  have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
  have hpt : Bare G p t := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ htS)).1).2
  have hFilter : T.filter (Bare G s) = T.filter (Bare G t) := by
    ext x
    simp only [mem_filter]
    constructor
    . intro hx
      refine ⟨hx.1, ?_⟩
      by_cases hxp : x = p
      . subst x; exact hSym p t hpt
      . have hxType := hTypes.2 x hx.1 hxp
        have hxA : x ∈ A := mem_filter.mpr ⟨(mem_inter.mp hx.1).2, hxType.1, hxType.2⟩
        have hxTwin : x ∈ A.filter (Bare G t) := hTwin.symm ▸ (mem_filter.mpr ⟨hxA, hx.2⟩)
        exact (mem_filter.mp hxTwin).2
    . intro hx
      refine ⟨hx.1, ?_⟩
      by_cases hxp : x = p
      . subst x; exact hSym p s hps
      . have hxType := hTypes.2 x hx.1 hxp
        have hxA : x ∈ A := mem_filter.mpr ⟨(mem_inter.mp hx.1).2, hxType.1, hxType.2⟩
        have hxTwin : x ∈ A.filter (Bare G s) := hTwin ▸ (mem_filter.mpr ⟨hxA, hx.2⟩)
        exact (mem_filter.mp hxTwin).2
  have hSame : bareContacts G T s = bareContacts G T t := congrArg card hFilter
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({s,t} : Finset (Fin 67))) (t := S)
    (f := fun x => 2 - bareContacts G T x)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by intros; omega)
  simp [Ne.symm hts] at hPair
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_all_d_contacts
end Erdos151.Order67
