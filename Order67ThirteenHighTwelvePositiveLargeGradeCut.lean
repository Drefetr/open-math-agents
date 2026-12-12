import Order67ThirteenHighTwelvePositiveMaximumCut

/-! The independent high neighbours of a large-grade root and all isolated marks leave a small, genuinely labelled core. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem positive_large_grade_root_cut {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H) {x : Fin 67}
    (hxH : x ∈ H) (hg : 10 ≤ bareDegree G x) :
    let M := H.filter (fun z => spokes G H z = 8)
    1 ≤ M.card →
    ∃ (r w : Nat) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → Nat)
      (e : Fin 13 ↪ Fin 67) (u : Fin r),
      r + M.card + bareDegree G x = 13 + spokes G H x ∧
      r + M.card + 2*bareDegree G x ≤ 28 ∧ 1 ≤ r ∧ r ≤ 7 ∧ B ∈ positiveCoreList r ∧
      Monotone m ∧ (∀ j, m j < 2^r) ∧ univ.map e = H ∧ e (cutIndex hw (.inl u)) = x ∧
      (∀ i j, (indexedCut hw B m).Adj i j ↔ Bare G (e i) (e j)) ∧ (∀ i, e (cutIndex hw (.inl i)) ∉ M) ∧
      (∀ i, ¬ B.Adj u i) ∧
      (∀ j, ((m j).testBit u = true ↔ e (insideLabel hw j) ∉ M) ∧
        (e (insideLabel hw j) ∈ M → ∀ i : Fin r, (m j).testBit i = false)) := by
  intro M hm
  let N := H.filter (Bare G x)
  let P := N ∪ M
  have hN : N ⊆ H := filter_subset _ _
  have hM : M ⊆ H := filter_subset _ _
  have hP : P ⊆ H := union_subset hN hM
  have hIso (y : Fin 67) (hy : y ∈ M) := (h.1 y (hM hy) (mem_filter.mp hy).2).1
  have hDis : Disjoint N M := disjoint_left.mpr (fun y hyN hyM =>
    hIso y hyM x hxH (mem_filter.mp hyN).2.1.symm)
  have hxN : x ∉ N := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hxM : x ∉ M := fun hx => by
    have := AfterIsolation.marked_grade h x hxH (mem_filter.mp hx).2
    omega
  have hxP : x ∉ P := fun hx => (mem_union.mp hx).elim hxN hxM
  have hi : G.IsIndepSet P := by
    intro y hy z hz _ hadj
    rcases mem_union.mp hy with hyN | hyM
    · rcases mem_union.mp hz with hzN | hzM
      · exact (mem_filter.mp hyN).2.2 ⟨z,(mem_filter.mp hzN).2.1.symm,hadj.symm⟩
      · exact hIso z hzM y (hN hyN) hadj.symm
    · exact hIso y hyM z (hP hz) hadj
  let r := (H \ P).card
  let w := P.card
  have hpCount : w = N.card + M.card := card_union_of_disjoint hDis
  have hI : P ∩ H = P := inter_eq_left.mpr hP
  have hw : r+w=13 := by
    have hh := card_sdiff_add_card_inter H P
    rwa [inter_comm,hI,hH] at hh
  have hCut := ManyHigh.bare_row_cut (G := G) (H := H) x
  obtain ⟨hCutSum,hCutEq⟩ := hCut
  rw [hCutEq] at hCutSum
  have hNcard : N.card = bareContacts G H x := rfl
  have hGrade := (h.2 x hxH).2 hg
  have hBound : r + M.card + 2*bareDegree G x ≤ 28 := by omega
  have hr : 1 ≤ r := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxH,hxP⟩⟩
  have hR : r ≤ 7 := by omega
  have cover (Q : SimpleGraph (Fin r)) (hQ : AtlasTriangleFree Q) :
      ∃ i : {U // U ∈ positiveCoreList r}, Nonempty (Q ≃g i.val) := by
    obtain ⟨U,hu,hi⟩ := positive_core_coverage hr hR Q hQ
    exact ⟨⟨U,hu⟩,hi⟩
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut (G := G) (H := H \ P) (rfl : (H \ P).card = r) _ cover
  have hW : (P ∩ H).card = w := by rw [hI]
  obtain ⟨m,e,hm,hb,hImg,hAdj,hOut,hSel,_⟩ := sorted_incidence_cut hw hW hi ho hB
  have hxO : x ∈ univ.map o := ho.symm ▸ mem_sdiff.mpr ⟨hxH,hxP⟩
  obtain ⟨u,_,hu⟩ := mem_map.mp hxO
  have hRoot : e (cutIndex hw (.inl u)) = x := (hOut u).trans hu
  have hOutMem (i : Fin r) : o i ∈ H \ P := by
    exact Eq.mp (congrArg (fun Z : Finset (Fin 67) => o i ∈ Z) ho) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  refine ⟨r,w,hw,k.val,m,e,u,(by omega),hBound,hr,hR,k.property,hm,hb,hImg,hRoot,hAdj,?_,?_,?_⟩
  · intro i hiM
    rw [hOut] at hiM
    exact (mem_sdiff.mp (hOutMem i)).2 (mem_union_right N hiM)
  · intro i he
    have hxi := (hB u i).mp he
    rw [hu] at hxi
    exact (mem_sdiff.mp (hOutMem i)).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp (hOutMem i)).1,hxi⟩))
  · intro j
    let y := e (insideLabel hw j)
    have hyP : y ∈ P := (mem_inter.mp (hSel j)).1
    have hBit (i : Fin r) : (m j).testBit i = true ↔ Bare G (o i) y := by
      have he := hAdj (cutIndex hw (.inl i)) (insideLabel hw j)
      rw [hOut] at he
      simpa [y,indexedCut,cutGraph,cutIndex,insideLabel] using he
    constructor
    · rw [hBit,hu]
      exact ⟨fun hb hm => hIso y hm x hxH hb.1.symm,
        fun hn => (mem_filter.mp ((mem_union.mp hyP).resolve_right hn)).2⟩
    · intro hy i
      cases hVal : (m j).testBit i with
      | false => rfl
      | true => exact (hIso y hy (o i) (mem_sdiff.mp (hOutMem i)).1 ((hBit i).mp hVal).1.symm).elim

#print axioms positive_large_grade_root_cut
end Erdos151.Order67.RankTwelveSupport
