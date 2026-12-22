import Order67ThirteenHighTwelveLocalEndpoint
import Order67ThirteenHighTwelveFiveMarksTenRows
import Order67ThirteenHighTwelveAfterIsolationVerified

/-! A set of omitted highs contributes its excess alongside omitted lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows effective)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem endpoint_high_set_raw_floor
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (Q : Finset (Fin 67)) (hQ : Q ⊆ H \ e.J) :
    e.floor + (∑ x ∈ Q, (e.totalContacts x - 2)) + e.lowExcess ≤ e.raw := by
  let B := lows H \ e.J
  let A := (univ : Finset (Fin 67)) \ e.J
  have hDis : Disjoint Q B := Finset.disjoint_left.mpr (fun z hzQ hzB => by
    have hzH := (mem_sdiff.mp (hQ hzQ)).1
    exact (mem_sdiff.mp (mem_sdiff.mp hzB).1).2 hzH)
  have hSub : Q ∪ B ⊆ A := by
    intro z hz
    rcases mem_union.mp hz with hzQ | hzB
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (hQ hzQ)).2⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hzB).2⟩
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G e.J y - 2) hSub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDis] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hF := e.floor_le ctx
  change (∑ x ∈ Q, (e.totalContacts x - 2)) + e.lowExcess ≤
    (∑ y ∈ univ \ e.J, (bareContacts G e.J y - 2)) at hEx
  omega

#print axioms endpoint_high_set_raw_floor
end Erdos151.Order67.AfterIsolation

/-! Five marks cannot coexist with three grade-ten highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem five_marks_no_three_grade_ten_highs
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hm : (H.filter fun y => spokes G H y = 8).card = 5) :
    (H.filter fun y => bareDegree G y = 10).card ≠ 3 := by
  intro ht
  let T := H.filter fun y => bareDegree G y = 10
  let M := H.filter fun y => spokes G H y = 8
  let U := H \ (M ∪ T)
  have hTcard : T.card = 3 := ht
  obtain ⟨x,hxT⟩ := card_pos.mp (by omega : 0 < T.card)
  have hxH := (mem_filter.mp hxT).1
  have hx10 := (mem_filter.mp hxT).2
  have hCross := five_marks_three_tens_complete_high_crossing ctx hH h hm ht x hxH hx10
  obtain ⟨e,hn,hw,hk,hr,hDef,hlost,hRawLo,hRawHi⟩ :=
    five_marks_grade_ten_five_endpoint_saturated ctx hH hAlpha h hGrade hm hxH hx10 hCross.1
  have hOld : bareRow G x ∩ H ⊆ e.J :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hlost)
  have hRow : bareRow G x ∩ H = H.filter (Bare G x) := by
    ext y
    simp [bareRow,and_comm]
  have hUin : U ⊆ e.J := by
    have hUeq : H.filter (Bare G x) = U := hCross.2
    rw [hRow,hUeq] at hOld
    exact hOld
  have hTOut : T ⊆ H \ e.J := by
    intro y hyT
    have hyH := (mem_filter.mp hyT).1
    have hy10 := (mem_filter.mp hyT).2
    have hyOut : y ∉ e.J := by
      intro hyJ
      have hyS : y ∈ e.J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
      have hyDef := single_le_sum (s := e.J ∩ H) (f := fun z => 7 - spokes G H z)
        (fun _ _ => Nat.zero_le _) hyS
      change 7 - spokes G H y ≤ e.deficit at hyDef
      have hyCut := (h.2 y hyH).2 (by omega)
      omega
    exact mem_sdiff.mpr ⟨hyH,hyOut⟩
  have hEach (y : Fin 67) (hyT : y ∈ T) : 5 ≤ e.totalContacts y := by
    have hyH := (mem_filter.mp hyT).1
    have hy10 := (mem_filter.mp hyT).2
    have hyCross := (five_marks_three_tens_complete_high_crossing ctx hH h hm ht y hyH hy10).2
    have hSub : U ⊆ e.J.filter (Bare G y) := by
      intro z hzU
      have hzN : z ∈ H.filter (Bare G y) := hyCross.symm ▸ hzU
      exact mem_filter.mpr ⟨hUin hzU,(mem_filter.mp hzN).2⟩
    have hUcard : U.card = 5 := by
      have hh := congrArg Finset.card hyCross
      have hs : bareDegree G y = spokes G H y + bareContacts G H y := by
        simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
          (bareContacts_partition (I := univ) (H := H) (G := G) y).symm
      have hy5 := (five_marks_three_tens_complete_high_crossing ctx hH h hm ht y hyH hy10).1
      change bareContacts G H y = U.card at hh
      omega
    have hh := card_le_card hSub
    change U.card ≤ e.totalContacts y at hh
    omega
  have hRoot := e.bare_row_bounds
  have hxContact : 8 ≤ e.totalContacts x := by omega
  have hEraseCard : (T.erase x).card = 2 := by rw [card_erase_of_mem hxT,hTcard]
  have hEachSum : (∑ _y ∈ T.erase x, (3 : ℕ)) ≤
      (∑ y ∈ T.erase x, (e.totalContacts y - 2)) := by
    apply sum_le_sum
    intro y hy
    have hyT := (mem_erase.mp hy).2
    have hh := hEach y hyT
    omega
  have hConst : (∑ _y ∈ T.erase x, (3 : ℕ)) = 6 := by simp [hEraseCard]
  rw [hConst] at hEachSum
  have hQ := endpoint_high_set_raw_floor ctx e T hTOut
  rw [← sum_erase_add T (fun y => e.totalContacts y - 2) hxT] at hQ
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  rw [hFloor] at hQ
  omega

#print axioms five_marks_no_three_grade_ten_highs
end Erdos151.Order67.AfterIsolation

/-! At most two tens at five marks, including the actual high-set caller. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem five_marks_grade_tens_at_most_two
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hm : (H.filter fun y => spokes G H y = 8).card = 5) :
    (H.filter fun y => bareDegree G y = 10).card ≤ 2 := by
  let T := H.filter fun y => bareDegree G y = 10
  by_cases hEmpty : T = ∅
  · rw [show (H.filter fun y => bareDegree G y = 10) = T from rfl,hEmpty,card_empty]
    omega
  · have hPos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hEmpty)
    obtain ⟨x,hxT⟩ := card_pos.mp hPos
    have hCount := four_marks_and_grade_tens_at_most_eight ctx hH h (by omega) x
      (mem_filter.mp hxT).1 (mem_filter.mp hxT).2
    have hNotThree := five_marks_no_three_grade_ten_highs ctx hH hAlpha h hGrade hm
    change (H.filter fun y => spokes G H y = 8).card + T.card ≤ 8 at hCount
    change T.card ≠ 3 at hNotThree
    change T.card ≤ 2
    omega

theorem original_graph_five_marks_grade_tens_at_most_two
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (H.filter fun y => spokes G H y = 8).card = 5 →
      (H.filter fun y => bareDegree G y = 10).card ≤ 2 := by
  intro H hm
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hPos : 1 ≤ (H.filter fun y => spokes G H y = 8).card := by omega
  have h : Conclusion G H := original_graph_after_isolation hG hHigh hNo14 hAlpha hPos
  have hGrade := SevenSpokes.original_graph_pointwise_grade_spoke_cap hG hHigh hNo14 hAlpha
  exact five_marks_grade_tens_at_most_two ctx hH hAlpha h hGrade hm

#print axioms five_marks_grade_tens_at_most_two
#print axioms original_graph_five_marks_grade_tens_at_most_two
end Erdos151.Order67.AfterIsolation
