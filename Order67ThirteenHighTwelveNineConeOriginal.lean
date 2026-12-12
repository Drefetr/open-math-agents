import Order67ThirteenHighTwelveNineConeRows
import Order67ThirteenHighTwelveThreeMarkMaximumWidth

namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical
set_option maxHeartbeats 1600000

private theorem nine_core_mark_word {e : Fin 13 ↪ Fin 67} {M : Finset (Fin 67)}
    (hOut : ∀ i : Fin 9, e (cutIndex (by decide : 9+4=13) (.inl i)) ∉ M)
    (hIn : ∀ j : Fin 4, e (insideLabel (by decide : 9+4=13) j) ∈ M ↔ j ≠ 3) :
    3584 = setWord (selectedLabels e M) := by
  have hBits : ∀ i : Fin 13, (3584 : Nat).testBit i.val = decide (9 ≤ i.val ∧ i.val < 12) := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 13
  · let i : Fin 13 := ⟨n,hn⟩
    change (3584 : Nat).testBit i = (setWord (selectedLabels e M)).testBit i
    apply Bool.eq_iff_iff.mpr
    rw [hBits,setWord_test,decide_eq_true_eq]
    obtain ⟨v,hv⟩ := (cutIndex (by decide : 9+4=13)).surjective i
    rw [← hv]
    cases v with
    | inl j =>
      have he : (cutIndex (by decide : 9+4=13) (.inl j)).val = j.val := rfl
      simp [he,selectedLabels,hOut j,show ¬ 9 ≤ j.val by omega]
    | inr j =>
      change (9 ≤ 9+j.val ∧ 9+j.val < 12) ↔ insideLabel (by decide : 9+4=13) j ∈ selectedLabels e M
      simp only [selectedLabels,mem_filter,mem_univ,true_and,hIn]
      constructor
      · rintro ⟨_,h⟩ rfl
        omega
      · intro hz
        have hj : j.val ≠ 3 := fun h => hz (Fin.ext h)
        omega
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ n)
    have h1 := Nat.testBit_lt_two_pow ((by decide : 3584 < 2^13).trans_le hh)
    have h2 := Nat.testBit_lt_two_pow ((encodeRow_lt (fun i : Fin 13 => decide (i ∈ selectedLabels e M))).trans_le hh)
    exact h1.trans h2.symm

theorem three_marks_grade_ten_nine_core_cut {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ (k : Fin 1897) (mask : Fin 512) (m : Fin 4 → Nat) (e : Fin 13 ↪ Fin 67),
      let F := indexedCut (by decide : 9+4=13) (atlasGraphAtNine k) m
      univ.map e = H ∧ e 12 = x ∧ 3584 = setWord (selectedLabels e M) ∧
      (∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) ∧
      RowsFor (fun i => row (nineConeRows (nineCoreRows k) mask) i) F := by
  intro M
  let P := insert x M
  have hM : M ⊆ H := filter_subset _ _
  have hxM : x ∉ M := fun hx => by
    have := AfterIsolation.marked_grade h x hxH (mem_filter.mp hx).2
    omega
  have hP : P ⊆ H := insert_subset hxH hM
  have hP4 : P.card = 4 := by change (insert x M).card = 4; rw [card_insert_of_notMem hxM]; exact congrArg (·+1) hm
  have hPI : G.IsIndepSet P := by
    intro a ha b hb hne hab
    rcases mem_insert.mp ha with rfl | haM
    · rcases mem_insert.mp hb with he | hbM
      · exact hne he.symm
      · exact (h.1 b (hM hbM) (mem_filter.mp hbM).2).1 _ hxH hab.symm
    · exact (h.1 a (hM haM) (mem_filter.mp haM).2).1 _ (hP hb) hab
  have h9 : (H \ P).card = 9 := by rw [card_sdiff_of_subset hP,hH,hP4]
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut h9 atlasGraphAtNine every_triangle_free_fin9_is_atlas_representative
  let hw : 9+4=13 := by decide
  have hPH : P ∩ H = P := inter_eq_left.mpr hP
  have hWidth : (P ∩ H).card = 4 := by rwa [hPH]
  obtain ⟨m,e,hMon,hBound,hImg,hAdj,hOut,hIn,hOnto⟩ := sorted_incidence_cut (I := P) (H := H) hw hWidth hPI ho hB
  have hoMem (i : Fin 9) : o i ∈ H \ P := ho ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hBit (j : Fin 4) (i : Fin 9) : (m j).testBit i.val = true ↔ Bare G (e (insideLabel hw j)) (o i) := by
    have hh := hAdj (insideLabel hw j) (cutIndex hw (.inl i))
    rw [hOut] at hh
    simpa [indexedCut,cutGraph,insideLabel] using hh
  have hXmem : x ∈ P ∩ H := mem_inter.mpr ⟨mem_insert_self _ _,hxH⟩
  obtain ⟨jx,hjx⟩ := hOnto x hXmem
  have hRootD : 5 ≤ bareContacts G H x := by
    have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    have hCut := (h.2 x hxH).2 hx10.ge
    omega
  have hxNon : m jx ≠ 0 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.filter (Bare G x)).card from (by decide : 0<5).trans_le hRootD)
    obtain ⟨hvH,hBare⟩ := mem_filter.mp hv
    have hvP : v ∉ P := fun hIn => hPI (mem_inter.mp hXmem).1 hIn hBare.1.ne hBare.1
    have hvO : v ∈ univ.map o := by rw [ho]; exact mem_sdiff.mpr ⟨hvH,hvP⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp hvO
    have he := (hBit jx i).mpr (by rw [hjx,hi]; exact hBare)
    intro hz
    simp [hz] at he
  have hOther (j : Fin 4) (hj : j ≠ jx) : e (insideLabel hw j) ∈ M := by
    rcases mem_insert.mp (mem_inter.mp (hIn j)).1 with he | he
    · have hEq := (cutIndex hw).injective (e.injective (he.trans hjx.symm))
      exact (hj (Sum.inr.inj hEq)).elim
    · exact he
  have hZero (j : Fin 4) (hj : j ≠ jx) : m j = 0 := by
    have hz := hOther j hj
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 9
    · have hp := (h.1 _ (hM hz) (mem_filter.mp hz).2).1 _ (mem_sdiff.mp (hoMem ⟨i,hi⟩)).1
      have hNo : ¬ (m j).testBit i = true := fun hb => hp ((hBit j ⟨i,hi⟩).mp hb).1
      simp [Bool.eq_false_iff.mpr hNo]
    · have hp : m j < 2^i := (hBound j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i))
      simp [Nat.testBit_lt_two_pow hp]
  have hj3 : jx = 3 := by
    by_contra hne
    have hh := hMon (show jx ≤ 3 by exact Fin.le_last _)
    rw [hZero 3 (Ne.symm hne)] at hh
    exact hxNon (Nat.eq_zero_of_le_zero hh)
  subst jx
  refine ⟨k,⟨m 3,hBound 3⟩,m,e,hImg,hjx,nine_core_mark_word (fun i => ?_) (fun j => ?_),hAdj,?_⟩
  · rw [hOut]
    exact fun hz => (mem_sdiff.mp (hoMem i)).2 (mem_insert_of_mem hz)
  · refine ⟨?_,hOther j⟩
    intro hz he
    subst j
    rw [hjx] at hz
    exact hxM hz
  · apply cutWords_correct
    · exact nine_core_rows_correct k
    · intro j
      fin_cases j <;> first | exact (hZero _ (by decide)).symm | rfl

theorem three_marks_grade_ten_nine_core_survivor {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (h : AfterIsolation.Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    ∃ (k : Fin 1897) (mask : Fin 512), nineConeEligible (nineCoreRows k) mask = true ∧
      ∀ trace, positiveTraceRejected (nineConeRows (nineCoreRows k) mask) 3584 12 trace = false := by
  obtain ⟨k,mask,m,e,hImg,hX,hMarks,hAdj,hRows⟩ := three_marks_grade_ten_nine_core_cut hH h hm hxH hx10
  let F := indexedCut (by decide : 9+4=13) (atlasGraphAtNine k) m
  have ht : AtlasTriangleFree F := fun i j l hij hjl hli =>
    ((hAdj i j).mp hij).2 ⟨e l,((hAdj l i).mp hli).1,((hAdj j l).mp hjl).1.symm⟩
  have hRoot : bareDegree G (e 12) = 10 := by rw [hX,hx10]
  have hDegree := (projected_contacts (J := H) hImg hAdj 12).2
  rw [hX] at hDegree
  have hG := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have hCut := (h.2 x hxH).2 hx10.ge
  exact ⟨k,mask,nine_cone_eligible_of_actual mask.isLt hRows ht (by omega),
    positive_trace_sound ctx hH ha hHigh h (AfterIsolation.three_marks_high_grade_cap ctx hH ha hP h hm)
      hImg hAdj hRows hRoot hMarks⟩

#print axioms three_marks_grade_ten_nine_core_cut
#print axioms three_marks_grade_ten_nine_core_survivor
end Erdos151.Order67.RankTwelveSupport
