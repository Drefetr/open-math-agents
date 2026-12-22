import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorRootTwoRound4
/-! A low-drop swap retains exactly four high and four low bare contacts of the center. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_low_drop_contacts_four_four_round4
    {y a x q : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (ha : a ∈ bareRow G y \ H) (hxA : x ∉ bareRow G y) (hqA : q ∉ bareRow G y) :
    let J := insert x (insert q ((bareRow G y).erase a))
    bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4 := by
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hAHigh : (A ∩ H).card = 4 := by omega
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hRet8 : (A.erase a).card = 8 := by
    rw [card_erase_of_mem (mem_sdiff.mp ha).1,hA9]
  have hxNotBare : ¬ Bare G y x := by
    intro h
    exact hxA (mem_filter.mpr ⟨mem_univ x,h⟩)
  have hqNotBare : ¬ Bare G y q := by
    intro h
    exact hqA (mem_filter.mpr ⟨mem_univ q,h⟩)
  have hBase : (A.erase a).filter (Bare G y) = A.erase a := by
    apply filter_eq_self.mpr
    intro r hr
    exact (mem_filter.mp (mem_of_mem_erase hr)).2
  have hFilter : J.filter (Bare G y) = A.erase a := by
    change (insert x (insert q (A.erase a))).filter (Bare G y) = A.erase a
    simp [filter_insert,hxNotBare,hqNotBare,hBase]
  have hTotal : bareContacts G J y = 8 := by
    change (J.filter (Bare G y)).card = 8
    rw [hFilter,hRet8]
  have hHighSet : (J ∩ H).filter (Bare G y) = A ∩ H := by
    have heq : (J ∩ H).filter (Bare G y) = (J.filter (Bare G y)) ∩ H := by
      ext r; simp; tauto
    rw [heq,hFilter]
    ext r
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hrA⟩,hrH⟩; exact ⟨hrA,hrH⟩
    · rintro ⟨hrA,hrH⟩
      have hne : r ≠ a := by intro he; subst r; exact haLow hrH
      exact ⟨⟨hne,hrA⟩,hrH⟩
  have hHigh : bareContacts G (J ∩ H) y = 4 := by
    change ((J ∩ H).filter (Bare G y)).card = 4
    rw [hHighSet,hAHigh]
  let P := J.filter (Bare G y)
  let Q := (J ∩ H).filter (Bare G y)
  let L := (J \ H).filter (Bare G y)
  have hQsub : Q ⊆ P := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
  have hPq : P \ Q = L := by
    ext r
    simp only [P,Q,L,mem_sdiff,mem_filter,mem_inter]
    tauto
  have hInter : P ∩ Q = Q := inter_eq_right.mpr hQsub
  have hPart := card_sdiff_add_card_inter P Q
  rw [hPq,hInter] at hPart
  change bareContacts G (J \ H) y + bareContacts G (J ∩ H) y = bareContacts G J y at hPart
  change bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4
  exact ⟨hHigh,by omega⟩

#print axioms thirteen_ten_nine_five_low_drop_contacts_four_four_round4
end
end Erdos151.Order67.ElevenHighThirteen
