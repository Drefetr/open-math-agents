import Order67ThirteenHighTenExteriorGradeIncidenceTerra

/-! Selected grade-eight highs also consume exterior crossing capacity. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem eight_exterior_grade_eight_incidence_budget {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {x w : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10)
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8)
    (hPind : G.IsIndepSet (↑P : Set (Fin 67)))
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K)
    (hKJ : K ⊆ J) (hKH : K ⊆ H) (hJind : G.IsIndepSet (↑J : Set (Fin 67))) :
    let S := K.erase x
    let m := (S.filter fun z => bareDegree G z=10).card
    let j := (S.filter fun z => bareDegree G z=9).card
    let k := (S.filter fun z => bareDegree G z=8).card
    5*m+2*j+k+bareContacts G P w ≤ (∑ q ∈ P,bareContacts G H q)-8+bareContacts G K w := by
  intro S m j k
  have hPS : P ⊆ H := by rw [hP]; exact filter_subset _ _
  have hPoint (z : Fin 67) (hz : z∈S) :
      (if bareDegree G z=10 then 5 else 0)+(if bareDegree G z=9 then 2 else 0)+
        (if bareDegree G z=8 then 1 else 0) ≤
          bareContacts G P z+(if Bare G z w then 1 else 0) := by
    have hzK := (mem_erase.mp hz).2
    have hc := eight_exterior_selected_high_crossing hPS hA hKJ hJind hzK
    have hg := (eight_exterior_selected_grade_crossings ctx h13 ha hPS hA hKJ hKH hJind hzK).1
    have hs := seven_spokes ctx h13 ha z (hKH hzK)
    have hCut := (ManyHigh.bare_row_cut (G:=G) (H:=H) z).1
    rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) z).2] at hCut
    change bareContacts G H z+spokes G H z=bareDegree G z at hCut
    by_cases h10 : bareDegree G z=10 <;>
      by_cases h9 : bareDegree G z=9 <;>
      by_cases h8 : bareDegree G z=8 <;>
      simp [h10,h9,h8] at hg ⊢ <;> omega
  have h10 : (∑ z∈S, if bareDegree G z=10 then 5 else 0)=5*m := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  have h9 : (∑ z∈S, if bareDegree G z=9 then 2 else 0)=2*j := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  have h8 : (∑ z∈S, if bareDegree G z=8 then 1 else 0)=k := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib,h10,h9,h8] at hSum
  have hTouch : (∑ z∈S, if Bare G z w then 1 else 0) ≤ bareContacts G K w := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro z hz
    obtain ⟨hzS,hzB⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp hzS).2,RankTwelveCrossing.flipBare hzB⟩
  have hCross := eight_exterior_selected_incidence hP hPc hPind hx hw hA
  change (∑ q∈P,bareContacts G H q)=8+bareContacts G P w+
      ∑ z∈S,bareContacts G P z at hCross
  omega

#print axioms eight_exterior_grade_eight_incidence_budget
end Erdos151.Order67.RankTenJoint
