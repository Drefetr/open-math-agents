import Order67ThirteenHighElevenZeroSixSpokeBudget
import Order67NormalForm

/-! Locality of grade-ten bare rows when every high has at most six low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_no_eleven_retaining_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 8 ≤ (bareRow G u ∩ I).card) : False := by
  let R := bareRow G u ∩ I
  change 8 ≤ R.card at hRet
  have hLowSub : R \ H ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxR,hxH⟩ := mem_sdiff.mp hx
    obtain ⟨hxA,hxI⟩ := mem_inter.mp hxR
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,hxH⟩,(mem_filter.mp hxA).2⟩
  have hHighSub : R ∩ H ⊆ I ∩ H := by
    intro x hx
    obtain ⟨hxR,hxH⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hxR).2,hxH⟩
  have huI : u ∉ I := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨hxA,hxI⟩ := mem_inter.mp hx
    have ha := (mem_filter.mp hxA).2.1
    exact fun h => hI h hxI ha.ne ha
  have hLow := card_le_card hLowSub
  change (R \ H).card ≤ bareContacts G (I \ H) u at hLow
  have hHi := card_le_card hHighSub
  have hPart := card_sdiff_add_card_inter R H
  have hCap := (rank_eleven_six_spoke_local_eleven_budget (u := u) c hH hAlpha hSp hI hI11).2
    (mem_sdiff.mpr ⟨hu,huI⟩)
  omega

open Classical in
theorem rank_eleven_six_spoke_ten_row_local_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) :
    OrdinaryLocal G (bareRow G u) ∧ PureAt G u := by
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hImpossible (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
      (hJ11 : J.card = 11) (hLost : (A \ J).card ≤ 1) : False := by
    have hPart := card_inter_add_card_sdiff A J
    exact rank_eleven_six_spoke_no_eleven_retaining_eight c hH hAlpha hSp hu hJ hJ11 (by change 8 ≤ (A ∩ J).card; omega)
  constructor
  · by_contra hn
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hn
    exact hImpossible J hJ (by rw [hStep.size,hA10]) hStep.lost
  · intro v hv
    by_contra hn
    have hvA : v ∉ A := fun h => hn (mem_filter.mp h).2
    have hI : G.IsIndepSet (insert v A : Finset (Fin 67)) := indep_insert_of_misses hA
      (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,hv.symm,hvx⟩)
    exact hImpossible (insert v A) hI (by rw [card_insert_of_notMem hvA,hA10])
      (by have he : A \ insert v A = ∅ := by ext x; simp; exact fun h _ => h
          rw [he,card_empty]; decide)

#print axioms rank_eleven_six_spoke_ten_row_local_pure
end Erdos151.Order67
