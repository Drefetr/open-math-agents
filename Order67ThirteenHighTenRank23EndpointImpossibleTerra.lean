import Order67ThirteenHighTenRank23TightPhysicalTerra
import Order67ThirteenHighTenRank23PartitionTerra
import Order67ThirteenHighTenGrade23Selected

/-! The saturated B=23 high-row terminal is impossible. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenSlack (excess)
open scoped Classical

theorem grade23_profile_terminal_impossible {G : SimpleGraph (Fin 67)}
    {H P Q A T : Finset (Fin 67)} {x u w r : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hP : P=H.filter (Bare G x)) (hPc : P.card=8)
    (hInd : G.IsIndepSet P) (hQP : Q⊆P) (hQ : Q.card=3)
    (hdQ : ∀ q∈Q,bareContacts G H q=3) (hAP : A⊆P)
    (gA : ∀ a∈A,bareDegree G a=7) (dA : ∀ a∈A,2≤bareContacts G H a)
    (hCover : P⊆insert r (A∪Q)) (hrP : r∈P) (hrD : bareContacts G H r=1)
    (huA : u∈A) (huQ : u∉Q) (hOutside : P⊆univ \ T)
    (hT : G.IsIndepSet T) (ts : T.card=10) (hKcard : (T∩H).card=4)
    (hxH : x∈H) (hxT : x∈T) (hx10 : bareDegree G x=10)
    (hw : w∉T∩H) (hInsert : H \ P=insert w (T∩H))
    (hKeep : 6≤bareContacts G T u) (hEx : ElevenSlack.excess G T≤5)
    (hD : (∑ q∈P,bareContacts G H q)=18)
    (hCols : ∀ v∈H, v∉P → 2≤bareContacts G P v) : False := by
  let K := T∩H
  have hxK : x∈K := mem_inter.mpr ⟨hxT,hxH⟩
  have hGrade := TenSlack.selected_grade_bounds ctx hH ha cut hT ts hKcard hxH hxT hx10
  obtain ⟨hk,hc,ht,hX,hdeg,hgrade⟩ := grade23_three_threes_tight_physical hP hPc hInd hQP hQ hdQ
    (hAP huA) huQ hOutside inter_subset_left hT hKcard hxK hw hInsert hKeep hEx hD hGrade.1 hGrade.2
  have hLower : ∀ v∈K.erase x,2≤bareContacts G H v := by
    intro v hv
    have hvK := (mem_erase.mp hv).2
    have hvT := (mem_inter.mp hvK).1
    have hvH := (mem_inter.mp hvK).2
    have hvP : v∉P := fun hp => (mem_sdiff.mp (hOutside hp)).2 hvT
    have col := hCols v hvH hvP
    have sub : P.filter (Bare G v)⊆H.filter (Bare G v) := filter_subset_filter _ (by rw [hP]; exact filter_subset _ _)
    exact col.trans (card_le_card sub)
  have hSelected := TenSlack.selected_grade_eq ctx hH ha cut hT ts hKcard hxH hxT hx10 hdeg hgrade hLower
  have hQall : ∀ q∈Q, Bare G q w := by
    have hfilter : (Q.filter fun q => Bare G q w).card=3 := by
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at hk
      exact hk
    have eq : Q.filter (fun q => Bare G q w)=Q := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro q hq
    have hm : q∈Q.filter (fun q => Bare G q w) := by rw [eq]; exact hq
    exact (mem_filter.mp hm).2
  have hwOut : w∈H \ P := by rw [hInsert]; exact mem_insert_self _ _
  have hNo : ¬Bare G w x := by
    intro hb
    apply (mem_sdiff.mp hwOut).2
    rw [hP]
    exact mem_filter.mpr ⟨(mem_sdiff.mp hwOut).1,RankTwelveCrossing.flipBare hb⟩
  change bareContacts G K w=2 at ht
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(K.filter (Bare G w)).card by change 0<bareContacts G K w; omega)
  obtain ⟨hzK,hwz⟩ := mem_filter.mp hz
  have hzx : z≠x := fun h => hNo (h ▸ hwz)
  have hzS : z∈K.erase x := mem_erase.mpr ⟨hzx,hzK⟩
  have hzH : z∈H := (mem_inter.mp hzK).2
  have hRrow : H.filter (Bare G r)={x} := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · apply singleton_subset_iff.mpr
      have hrB : Bare G x r := (mem_filter.mp (hP ▸ hrP)).2
      exact mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hrB⟩
    · simp [show (H.filter (Bare G r)).card=1 from hrD]
  have hrOnly : ∀ v∈H, Bare G r v → v=x := by
    intro v hv hb
    have hm : v∈H.filter (Bare G r) := mem_filter.mpr ⟨hv,hb⟩
    rw [hRrow] at hm
    simpa using hm
  have hCov : H⊆insert w (A∪Q∪insert r K) := by
    intro v hv
    by_cases hvP : v∈P
    · have hv' := hCover hvP
      rcases mem_insert.mp hv' with h | h
      · simp [h]
      · rcases mem_union.mp h with h | h
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ h))
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ h))
    · have hm : v∈H \ P := mem_sdiff.mpr ⟨hv,hvP⟩
      rw [hInsert] at hm
      rcases mem_insert.mp hm with h|h
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right _ (mem_insert_of_mem h))
  apply grade23_partition_impossible ctx hH ha cut hzH (hSelected z hzS).2 (hSelected z hzS).1
    ((hAP.trans (by rw [hP]; exact filter_subset _ _))) gA dA hCov (hT.mono (coe_subset.mpr inter_subset_left)) hzK
    (RankTwelveCrossing.flipBare hwz) hQall hrOnly hzx

#print axioms grade23_profile_terminal_impossible
end Erdos151.Order67.RankTenJoint
