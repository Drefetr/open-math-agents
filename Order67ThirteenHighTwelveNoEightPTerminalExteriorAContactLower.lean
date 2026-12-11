import Order67ThirteenHighTwelveNoEightNineATwoPTwoDSelectedPSupport

/-! Omitted exterior highs need one or two A contacts in a P terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_p_terminal_exterior_a_contact_lower
    {G : SimpleGraph (Fin 67)} {H J A : Finset (Fin 67)} {p a x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G a ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) a)
    (hSupport : J ∩ H ⊆ insert p A)
    (hxH : x ∈ H) (hxJ : x ∉ J) (hxa : x ≠ a) :
    1 ≤ (A.filter (Bare G x)).card ∧
      (¬ Bare G x p → 2 ≤ (A.filter (Bare G x)).card) := by
  let N := A.filter (Bare G x)
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet
  have hTwo := hShort.2 x (mem_sdiff.mpr ⟨hxH, hxJ⟩) hxa
  have hSub : (J ∩ H).filter (Bare G x) ⊆ insert p N := by
    intro y hy
    have hyT := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    rcases mem_insert.mp (hSupport hyT) with he | hyA
    . exact mem_insert.mpr (Or.inl he)
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hyA, hxy⟩)
  have hc := card_le_card hSub
  have hi := card_insert_le p N
  have hFirst : 1 ≤ N.card := by
    change 2 ≤ ((J ∩ H).filter (Bare G x)).card at hTwo
    omega
  constructor
  . exact hFirst
  . intro hxp
    change 2 ≤ N.card
    have hSub' : (J ∩ H).filter (Bare G x) ⊆ N := by
      intro y hy
      rcases mem_insert.mp (hSub hy) with he | hyN
      . subst y
        exact False.elim (hxp (mem_filter.mp hy).2)
      . exact hyN
    have hc' := card_le_card hSub'
    change 2 ≤ ((J ∩ H).filter (Bare G x)).card at hTwo
    omega

#print axioms rank_twelve_no_eight_p_terminal_exterior_a_contact_lower
end Erdos151.Order67
