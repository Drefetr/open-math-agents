import Order67ThirteenHighTwelveThreeMarkUnmarkedWord
import Order67ThirteenHighTwelveNineConeFast
import Order67ThirteenHighThreeMarkDegreeCutoff
import Order67ThirteenHighTwelveThreeMarkSubcubic
import Order67ThirteenHighTwelveGradeElevenTrace

/-! Choose a maximum-degree unmarked root, or a seven-spoke root when the high graph is subcubic. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem rank_twelve_original_three_mark_rooted_grade_replay {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 →
    ∃ (k : Fin 1897) (mask : Fin 512) (e : Fin 13 ↪ Fin 67),
      let a := nineDirectRows (nineCoreRows k) mask
      let d (i : Fin 13) := pop13 (row a i)
      univ.map e=H ∧ 3584=setWord (selectedLabels e M) ∧
      (∀ i j : Fin 13, (row a i).testBit j=true ↔ Bare G (e i) (e j)) ∧
      (∀ i : Fin 13, d i=bareContacts G H (e i)) ∧
      (∀ i j : Fin 13, mask.val.testBit i=true → mask.val.testBit j=true →
          (row a i).testBit j=false) ∧
      (((∀ i : Fin 13, d i≤3) ∧ (∃ i : Fin 13, 3≤d i) ∧ d 12≤2 ∧ bareDegree G (e 12)=7+d 12) ∨
        (4≤d 12 ∧ ∀ i : Fin 13, d i≤d 12)) ∧
      (∀ (trace : List (Fin 13)) (i : Fin 13),
        max (if (3584 : Nat).testBit i then 8 else 6) (d i) ≤ bareDegree G (e i) ∧
        bareDegree G (e i) ≤ row (capsAfter (fun a c => positiveFastRootWindow a c 3584)
          a trace (positiveElevenCaps a 3584)) i) := by
  intro H M h3
  have hH : H.card=13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v≤5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha (show 1≤M.card by omega)
  have hm0 (v : Fin 67) (hv : v ∈ M) : bareContacts G H v=0 := by
    have hi := (h.1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun w hw => hi w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1)
  have hRoot : ∃ x ∈ H \ M,
      ((∀ y ∈ H, bareContacts G H y≤3) ∧ bareContacts G H x≤2 ∧ spokes G H x=7) ∨
      (4≤bareContacts G H x ∧ ∀ y ∈ H, bareContacts G H y≤bareContacts G H x) := by
    by_cases hSub : ∀ y ∈ H, bareContacts G H y≤3
    · obtain ⟨x,hx,h7,h2⟩ := AfterIsolation.rank_twelve_original_three_mark_subcubic_needs_seven hG hc hn ha h3
        (fun y hy => hSub y (mem_sdiff.mp hy).1)
      exact ⟨x,hx,Or.inl ⟨hSub,h2,h7⟩⟩
    · obtain ⟨x,hx,hTop⟩ := exists_max_image H (bareContacts G H) (card_pos.mp (by omega))
      have h4 : 4≤bareContacts G H x := by
        by_contra! hs
        exact hSub (fun y hy => (hTop y hy).trans (by omega))
      exact ⟨x,mem_sdiff.mpr ⟨hx,fun hy => by have := hm0 x hy; omega⟩,Or.inr ⟨h4,hTop⟩⟩
  obtain ⟨x,hx,hCase⟩ := hRoot
  have hxH := (mem_sdiff.mp hx).1
  have hxOff : spokes G H x≠8 := fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxH,he⟩)
  obtain ⟨k,m,cols,e,hImg,hxEq,hW,hAdj,hRows⟩ := three_marks_any_unmarked_nine_core_cut hH h h3 hxH hxOff
  let a := nineDirectRows (nineCoreRows k) m
  have hDirect : a=nineConeRows (nineCoreRows k) m := nine_direct_correct _ (nine_core_rows_bounded k) m.isLt
  let F := indexedCut (by decide : 9+4=13) (atlasGraphAtNine k) cols
  have rows : RowsFor (fun i => row a i) F := hDirect ▸ hRows
  have bits (i j : Fin 13) : (row a i).testBit j=true ↔ Bare G (e i) (e j) := (rows i j).trans (hAdj i j)
  have hD (i : Fin 13) : pop13 (row a i)=bareContacts G H (e i) :=
    ((pop13_correct _).trans (bitCount_degree rows i)).trans (projected_contacts (J := H) hImg hAdj i).2
  have hMem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hRow12 : row a 12=m.val := hDirect ▸ nine_cone_root_row _ m.isLt
  have hD12 : pop13 (row a 12)=bareContacts G H x := (hD 12).trans (congrArg (bareContacts G H) hxEq)
  refine ⟨k,m,e,hImg,hW,bits,hD,?_,?_,?_⟩
  · intro i j hi hj
    rw [← hRow12] at hi hj
    apply Bool.eq_false_iff.mpr
    intro he
    have hb := (bits 12 i).mp hi
    have hc := (bits 12 j).mp hj
    have hv := (bits i j).mp he
    exact hb.2 ⟨e j,hc.1.symm,hv.1.symm⟩
  · change ((∀ i : Fin 13, pop13 (row a i)≤3) ∧ (∃ i : Fin 13, 3≤pop13 (row a i))
        ∧ pop13 (row a 12)≤2 ∧ bareDegree G (e 12)=7+pop13 (row a 12)) ∨
        (4≤pop13 (row a 12) ∧ ∀ i : Fin 13, pop13 (row a i)≤pop13 (row a 12))
    rcases hCase with ⟨hSub,h2,h7⟩ | ⟨h4,hTop⟩
    · obtain ⟨v,hv,hd⟩ := AfterIsolation.rank_twelve_original_three_marks_unmarked_degree_at_least_three hG hc hn ha h3
      have hvH : v ∈ H := (mem_sdiff.mp hv).1
      rw [← hImg] at hvH
      obtain ⟨i,_,he⟩ := mem_map.mp hvH
      have hsplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
      left
      refine ⟨fun j => (hD j).trans_le (hSub _ (hMem j)),⟨i,?_⟩,?_,?_⟩
      · rwa [hD,he]
      · rwa [hD12]
      · rw [hD12,hxEq]; omega
    · right
      exact ⟨by rwa [hD12],fun i => by rw [hD i,hD12]; exact hTop _ (hMem i)⟩
  · intro trace i
    exact positive_eleven_caps_enclose_original ctx hH ha (fun _ hy => (mem_filter.mp hy).2)
      h hImg hAdj rows hW trace i

#print axioms rank_twelve_original_three_mark_rooted_grade_replay
end Erdos151.Order67.RankTwelveSupport
