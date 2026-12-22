import Order67ThirteenHighTenRank23ExcessRowsTerra
import Order67ThirteenHighTenRank23SelectedDegreeTerra
import Order67ThirteenHighTenRank23WitnessTerra
import Order67ThirteenHighTenRank23GeometryArithmeticTerra

/-! Tight physical high-column geometry at a grade-seven terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade23_three_threes_tight_physical {G : SimpleGraph (Fin 67)}
    {H P Q K T : Finset (Fin 67)} {x u w : Fin 67}
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8) (hInd : G.IsIndepSet P)
    (hQP : Q⊆P) (hQ : Q.card=3) (hd : ∀ q∈Q,bareContacts G H q=3)
    (huP : u∈P) (huQ : u∉Q) (hOutside : P⊆univ \ T)
    (hK : K⊆T) (hT : G.IsIndepSet T) (hKcard : K.card=4)
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K)
    (hKeep : 6≤bareContacts G T u) (hEx : ElevenSlack.excess G T≤5)
    (hD : (∑ q∈P,bareContacts G H q)=18)
    (hGrade : 23+ElevenSlack.excess G T≤∑ z∈K.erase x,bareDegree G z)
    (hCap : 2*(∑ z∈K.erase x,bareDegree G z)≤45+∑ z∈K.erase x,bareContacts G H z) :
    (∑ q∈Q,if Bare G q w then 1 else 0)=3 ∧
    bareContacts G P w=3 ∧ bareContacts G K w=2 ∧ ElevenSlack.excess G T=4 ∧
    (∑ z∈K.erase x,bareContacts G H z)=9 ∧
    (∑ z∈K.erase x,bareDegree G z)=27 := by
  let k := ∑ q∈Q,if Bare G q w then 1 else 0
  let c := bareContacts G P w
  let t := bareContacts G K w
  let X := ElevenSlack.excess G T
  let degrees := ∑ z∈K.erase x,bareContacts G H z
  let grades := ∑ z∈K.erase x,bareDegree G z
  have hfilter : k=(Q.filter fun q => Bare G q w).card := by
    dsimp [k]
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have hk : k≤3 := by rw [hfilter]; exact (card_le_card (filter_subset _ _)).trans_eq hQ
  have hkc : k≤c := by
    rw [hfilter]
    apply card_le_card
    intro q hq
    obtain ⟨hq,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hQP hq,RankTwelveCrossing.flipBare hb⟩
  have hmiss := three_rows_pivot_excess hInd hQP hQ hd huP huQ hOutside hK hA hKeep
  change 7≤X+k at hmiss
  have h4 : 4≤X := by
    have huOut := hOutside huP
    have hh := single_le_sum (s:=univ \ T) (f:=fun q => bareContacts G T q-2)
      (fun _ _ => Nat.zero_le _) huOut
    change bareContacts G T u-2≤X at hh
    omega
  have hk2 : 2≤k := by omega
  have hShared : 1≤(Q.filter fun q => Bare G q w).card := by rw [←hfilter]; omega
  obtain ⟨q,hq,z,hz,hqw,hqz⟩ := shared_three_row_has_selected_neighbour hInd hQP hA hd hShared
  have hSc : (K.erase x).card=3 := by rw [card_erase_of_mem hx,hKcard]
  have hSmall := bare_shared_neighbour_column_le_two hSc hz hqw hqz
  have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
  have hwP : w∉P := (mem_sdiff.mp hwA).2
  have hNo : ¬ Bare G w x := by
    intro hh
    apply hwP
    rw [hP]
    exact mem_filter.mpr ⟨(mem_sdiff.mp hwA).1,RankTwelveCrossing.flipBare hh⟩
  have hEq : K.filter (Bare G w)=(K.erase x).filter (Bare G w) := by
    ext v
    simp only [mem_filter,mem_erase]
    constructor
    · intro h
      exact ⟨⟨fun hv => hNo (hv ▸ h.2),h.1⟩,h.2⟩
    · exact fun h => ⟨h.1.2,h.2⟩
  have ht : t≤2 := by
    change (K.filter (Bare G w)).card≤2
    rw [hEq]
    exact hSmall
  have hCross := selected_high_degree_sum_crossing hP hPc hInd hx hw hA hK hT
  rw [hD] at hCross
  change 8+degrees+c≤18+t at hCross
  exact grade23_three_threes_tight_arithmetic hk hkc ht h4 hmiss hGrade hCap (by omega)

#print axioms grade23_three_threes_tight_physical
end Erdos151.Order67.RankTenJoint
