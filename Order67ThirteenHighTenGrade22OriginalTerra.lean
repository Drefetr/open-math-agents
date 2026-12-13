import Order67ThirteenHighTenRank23EndpointImpossibleTerra
import Order67ThirteenHighTenGrade23Profile
import Order67ThirteenHighTenGrade23Columns

/-! The grade-23 profile contradicts its actual grade-seven endpoint. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem eight_pivot_grade_sum_le_twenty_two {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    (∑ y∈P,(bareDegree G y-5))≤22 := by
  intro H x hx10 hx8 P
  by_contra! hB
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  let A := P.filter fun y => bareContacts G H y=2
  let Q := P.filter fun y => bareContacts G H y=3
  let R := P.filter fun y => bareContacts G H y=1
  obtain ⟨hRows,hR,hA,hQ⟩ := TenSlack.grade23_profile hG hc hn ha x hx10 hx8 hB
  change (∀ y∈P, (bareContacts G H y=1 ∧ bareDegree G y=8) ∨
    (bareContacts G H y=2 ∧ bareDegree G y=7 ∧ 9≤ordinaryContacts G (lows H) y-purity G y) ∨
    (bareContacts G H y=3 ∧ bareDegree G y=9)) at hRows
  have hPc : P.card=8 := hx8
  change R.card=1 at hR
  change A.card=4 at hA
  change Q.card=3 at hQ
  have hAP : A⊆P := filter_subset _ _
  have hQP : Q⊆P := filter_subset _ _
  have hPind : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show P⊆bareRow G x from fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have rowA (a : Fin 67) (haA : a∈A) : bareContacts G H a=2 ∧ bareDegree G a=7 ∧
      9≤ordinaryContacts G (lows H) a-purity G a := by
    have hd := (mem_filter.mp haA).2
    have hr := hRows a (hAP haA)
    rcases hr with h|h|h <;> omega
  have hdQ (q : Fin 67) (hq : q∈Q) : bareContacts G H q=3 := (mem_filter.mp hq).2
  have gA (a : Fin 67) (haA : a∈A) : bareDegree G a=7 := (rowA a haA).2.1
  have dA (a : Fin 67) (haA : a∈A) : 2≤bareContacts G H a := by have := (rowA a haA).1; omega
  obtain ⟨u,huA⟩ := card_pos.mp (show 0<A.card by omega)
  have huP := hAP huA
  have huQ : u∉Q := by intro h; have a := (rowA u huA).1; have b := hdQ u h; omega
  have huH : u∈H := (mem_filter.mp huP).1
  have hux : Bare G x u := (mem_filter.mp huP).2
  obtain ⟨T,hT,ts,hKcard,hRet,hKeep⟩ := TenSlack.seven_exchange ctx ha (rowA u huA).1 (rowA u huA).2.1 (by have := (rowA u huA).2.2; omega)
  have hxT : x∈T := hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,RankTwelveCrossing.flipBare hux⟩,hxH⟩)
  have huT : u∉T := fun hu => hT hxT hu hux.1.ne hux.1
  have hEx := TenSlack.narrow ctx hH ha cut hT ts hKcard hxH hxT hx10 hx8 huH huT (rowA u huA).1 hKeep
  let K := T∩H
  have hOutside : P⊆univ \ T := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun vt => hT hxT vt (mem_filter.mp hv).2.1.ne (mem_filter.mp hv).2.1⟩
  have hSub : K⊆H \ P := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun hp => (mem_sdiff.mp (hOutside hp)).2 (mem_inter.mp hv).1⟩
  have hExt : (H \ P).card=5 := by rw [card_sdiff_of_subset (filter_subset _ _),hH,hPc]
  have hOne : ((H \ P) \ K).card=1 := by rw [card_sdiff_of_subset hSub,hExt,hKcard]
  obtain ⟨w,hwset⟩ := card_eq_one.mp hOne
  have hwD : w∈(H \ P) \ K := hwset ▸ mem_singleton_self _
  have hwK : w∉K := (mem_sdiff.mp hwD).2
  have hInsert : H \ P=insert w K := by rw [←singleton_union,←hwset,sdiff_union_of_subset hSub]
  obtain ⟨hD,hCols⟩ := TenSlack.grade23_columns hG hc hn ha x hx10 hx8 hB
  obtain ⟨r,hrset⟩ := card_eq_one.mp hR
  have hrR : r∈R := hrset ▸ mem_singleton_self _
  have hrP : r∈P := (mem_filter.mp hrR).1
  have hrD : bareContacts G H r=1 := (mem_filter.mp hrR).2
  have hCover : P⊆insert r (A∪Q) := by
    intro v hv
    rcases hRows v hv with h|h|h
    · have hvR : v∈R := mem_filter.mpr ⟨hv,h.1⟩
      rw [hrset] at hvR
      exact (mem_singleton.mp hvR) ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hv,h.1⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hv,h.1⟩))
  exact grade23_profile_terminal_impossible ctx hH ha cut rfl hx8 hPind hQP hQ hdQ hAP gA dA hCover hrP hrD huA huQ hOutside
    hT ts hKcard hxH hxT hx10 hwK hInsert hKeep hEx hD hCols

#print axioms eight_pivot_grade_sum_le_twenty_two
end Erdos151.Order67.RankTenJoint
