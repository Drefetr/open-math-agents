import Order67ThirteenHighTenExteriorIncidenceTerra
import Order67ThirteenHighTenExteriorGradeCrossingTerra

/-! Summed grade-nine/ten crossings in the five-high exterior. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_grade_incidence_budget {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {x w : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10)
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8)
    (hPind : G.IsIndepSet (↑P : Set (Fin 67)))
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K)
    (hKJ : K ⊆ J) (hKH : K ⊆ H) (hJind : G.IsIndepSet (↑J : Set (Fin 67))) :
    let S := K.erase x
    let m := (S.filter fun z => bareDegree G z=10).card
    let j := (S.filter fun z => bareDegree G z=9).card
    5*m+2*j+bareContacts G P w ≤ (∑ q ∈ P,bareContacts G H q)-8+bareContacts G K w ∧
      bareContacts G P w+4*m+j ≤ (∑ q ∈ P,bareContacts G H q)-8 := by
  intro S m j
  have hPS : P ⊆ H := by rw [hP]; exact filter_subset _ _
  have hPoint (z : Fin 67) (hz : z∈S) :=
    eight_exterior_selected_grade_crossings ctx h13 ha hPS hA hKJ hKH hJind (mem_erase.mp hz).2
  have hDisj (z : Fin 67) : ¬ (bareDegree G z=10 ∧ bareDegree G z=9) := by omega
  have hI1 (z : Fin 67) :
      (if bareDegree G z=10 then 5 else if bareDegree G z=9 then 2 else 0) =
      (if bareDegree G z=10 then 5 else 0)+(if bareDegree G z=9 then 2 else 0) := by
    split <;> split <;> omega
  have hI2 (z : Fin 67) :
      (if bareDegree G z=10 then 4 else if bareDegree G z=9 then 1 else 0) =
      (if bareDegree G z=10 then 4 else 0)+(if bareDegree G z=9 then 1 else 0) := by
    split <;> split <;> omega
  have h10a : (∑ z∈S, if bareDegree G z=10 then 5 else 0)=5*m := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  have h9a : (∑ z∈S, if bareDegree G z=9 then 2 else 0)=2*j := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  have h10b : (∑ z∈S, if bareDegree G z=10 then 4 else 0)=4*m := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  have h9b : (∑ z∈S, if bareDegree G z=9 then 1 else 0)=j := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have h1 := sum_le_sum (s:=S) (fun z hz => (hPoint z hz).1)
  have h2 := sum_le_sum (s:=S) (fun z hz => (hPoint z hz).2)
  simp only [hI1,sum_add_distrib,h10a,h9a] at h1
  simp only [hI2,sum_add_distrib,h10b,h9b] at h2
  have hTouch : (∑ z∈S, if Bare G z w then 1 else 0) ≤ bareContacts G K w := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro z hz
    obtain ⟨hzS,hzB⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp hzS).2,RankTwelveCrossing.flipBare hzB⟩
  have hCross := eight_exterior_selected_incidence hP hPc hPind hx hw hA
  change (∑ q∈P,bareContacts G H q)=8+bareContacts G P w+
      ∑ z∈S,bareContacts G P z at hCross
  constructor <;> omega

#print axioms eight_exterior_grade_incidence_budget
end Erdos151.Order67.RankTenJoint
