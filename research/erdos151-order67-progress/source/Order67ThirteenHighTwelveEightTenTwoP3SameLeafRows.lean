import Order67ThirteenHighTwelveEightTenTwoP3SameLeafCrossings

/-! Any low joining a regular leaf to the opposite path must see both opposite leaves. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ElevenHighThirteen (lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H} {u : Fin 67}

theorem SamePairShape.leaf_low_profile {v : Fin 67} (s : SamePairShape f u) (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v)
    (hA : f.isolateSet = {u,v}) (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    (K : IsolateProbe f u) {i j : Fin 2} (hij : i ≠ j) (a : Fin 3) (ha : a ≠ 1)
    (hReg : t.deficit ⟨f.path i a,f.path_vertex_family i a⟩ = 1) {l : Fin 67}
    (hl : l ∈ bareRow G (f.path i a) \ H) (hMeet : ∃ y ∈ f.leaves j, Bare G y l) :
    ∀ y ∈ f.leaves j, Bare G y l := by
  classical
  let P := eightTenHighs G H
  let w := f.path i a
  let x : P := ⟨w,f.path_vertex_family i a⟩
  let J := t.anchors x
  let C := bareRow G w \ H
  let E := exclusiveLows G H w
  let B := C \ E
  have hwSpoke := (mem_filter.mp x.property).2.1
  have hwH : w ∈ H := (filter_subset _ _) x.property
  have hwI : w ∈ f.pathSet i := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  have hwNe (p : Fin 67) (hp : p ∈ f.isolateSet) : w ≠ p := fun h =>
    Finset.disjoint_left.mp (f.path_disjoint_isolates i) hwI (h.symm ▸ hp)
  have hwCycle : w ∈ s.cycles := by
    have h : w ∈ s.sideCycle i := mem_insert_of_mem hwI
    fin_cases i
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hTarget := s.leaf_target_crossings t ctx hH hAlpha h8 hA hEq hij a ha
  have hC8 : C.card = 8 := by
    have he : C = (lows H).filter (Bare G w) := by ext z; simp [C,bareRow,lows,and_comm]
    rw [he]
    exact hwSpoke
  have hE5 : 5 ≤ E.card := by
    have h := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hwH (t.indep x) (t.card x) (t.width x) (t.retained x).ge
    change 4 + t.deficit x ≤ E.card at h
    change t.deficit x = 1 at hReg
    omega
  have hEsub : E ⊆ C := fun p hp => by
    obtain ⟨hpL,hwP,_⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hwP⟩,(mem_sdiff.mp hpL).2⟩
  have hB : B.card ≤ 3 := by
    change (C \ E).card ≤ _
    rw [card_sdiff_of_subset hEsub,hC8]
    omega
  have hShared (y p : Fin 67) (hyH : y ∈ H) (hyNe : y ≠ w) (hpC : p ∈ C) (hyp : Bare G y p) : p ∈ B := by
    refine mem_sdiff.mpr ⟨hpC,?_⟩
    exact fun h => hyNe ((mem_filter.mp h).2.2 y hyH hyp)
  have hIsoLow (p k : Fin 67) (hp : p ∈ f.isolateSet) (hk : k ∈ C) (hpk : Bare G p k) :
      bareContacts G s.cycles k = 4 ∧ ∀ q ∈ f.isolateSet, q ≠ p → ¬ Bare G q k := by
    have hpLow : k ∈ bareRow G p \ H := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpk⟩,(mem_sdiff.mp hk).2⟩
    have hwBare := (mem_filter.mp (mem_sdiff.mp hk).1).2
    have hkNot : k ∉ exclusiveLows G H p := fun h => hwNe p hp ((mem_filter.mp h).2.2 w hwH hwBare)
    have h := s.isolate_low_profile t ctx hH hAlpha h8 hu hv huv hA hEq K hp k hpLow hkNot
    exact ⟨h.1,fun q hq hne => h.2 q ((filter_subset _ _) (mem_sdiff.mp hq).1) hne (s.isolate_misses_cycles hq)⟩
  have hwSide := f.path_single_mate_sees_leaves (s.side_rows i) w (f.leaves_lookup i a ha)
  obtain ⟨_,hI,hOther,_,_,_,hOff⟩ := f.regular_support t ctx hH hAlpha h8 i a ha hReg (s.side_outside i) hwSide
  have hIsoNoOther (p k : Fin 67) (hp : p ∈ f.isolateSet) (hk : k ∈ C) (hpk : Bare G p k) :
      ∀ y ∈ f.leaves j, ¬ Bare G y k := by
    intro y hy hyk
    have hv4 := (hIsoLow p k hp hk hpk).1
    have hBoth := s.cycle_pairs_hit_both hv4 hy (flipBare hyk)
    have hpJ : p ∈ J := (mem_inter.mp (hI.symm ▸ hp)).1
    have hSelected : f.leaves j ⊆ J := fun y hy => (mem_inter.mp ((hOther j hij.symm).symm ▸ hy)).1
    have hpN : p ∉ f.leaves j := fun h => Finset.disjoint_left.mp (f.path_disjoint_isolates j) (f.leaves_subset j h) hp
    have hSub : insert p (f.leaves j) ⊆ J.filter (Bare G k) :=
      insert_subset (mem_filter.mpr ⟨hpJ,flipBare hpk⟩) (fun y hy => mem_filter.mpr ⟨hSelected hy,hBoth y hy⟩)
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpN,f.leaves_card] at h
    change 3 ≤ bareContacts G J k at h
    have hkNe : k ≠ w := fun he => (mem_sdiff.mp hk).2 (he.symm ▸ hwH)
    exact (Nat.not_succ_le_self 2) (h.trans (hOff k hkNe))
  obtain ⟨p,hp,hup⟩ := hTarget u (mem_union_left _ hu)
  obtain ⟨q,hq,hvq⟩ := hTarget v (mem_union_left _ hv)
  have hpB := hShared u p ((filter_subset _ _) (mem_sdiff.mp hu).1) (hwNe u hu).symm hp hup
  have hqB := hShared v q ((filter_subset _ _) (mem_sdiff.mp hv).1) (hwNe v hv).symm hq hvq
  have hpq : p ≠ q := fun he => (hIsoLow u p hu hp hup).2 v hv huv.symm (he.symm ▸ hvq)
  obtain ⟨y,hy,hyl⟩ := hMeet
  have hY (y : Fin 67) (hy : y ∈ f.leaves j) : y ∈ H ∧ y ≠ w := by
    refine ⟨(filter_subset _ _) (f.path_subset j (f.leaves_subset j hy)),?_⟩
    exact fun he => Finset.disjoint_left.mp (f.disjoint_path_sets hij) hwI (he ▸ f.leaves_subset j hy)
  have hlB := hShared y l (hY y hy).1 (hY y hy).2 hl hyl
  have hlp : l ≠ p := fun he => hIsoNoOther u p hu hp hup y hy (he ▸ hyl)
  have hlq : l ≠ q := fun he => hIsoNoOther v q hv hq hvq y hy (he ▸ hyl)
  have hLp : l ∉ ({p,q} : Finset (Fin 67)) := by simp [hlp,hlq]
  have hPq : p ∉ ({q} : Finset (Fin 67)) := fun h => hpq (mem_singleton.mp h)
  have hBExact : ({l,p,q} : Finset (Fin 67)) = B := by
    apply eq_of_subset_of_card_le (insert_subset hlB (insert_subset hpB (singleton_subset_iff.mpr hqB)))
    rw [card_insert_of_notMem hLp,card_insert_of_notMem hPq,card_singleton]
    exact hB
  intro y' hy'
  obtain ⟨l',hl',hyl'⟩ := hTarget y' (mem_union_right _ hy')
  have hYP := hY y' hy'
  have hl'B := hShared y' l' hYP.1 hYP.2 hl' hyl'
  rw [← hBExact,mem_insert,mem_insert,mem_singleton] at hl'B
  rcases hl'B with he | he | he
  · exact he ▸ hyl'
  · exact (hIsoNoOther u p hu hp hup y' hy' (he ▸ hyl')).elim
  · exact (hIsoNoOther v q hv hq hvq y' hy' (he ▸ hyl')).elim

#print axioms SamePairShape.leaf_low_profile
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
