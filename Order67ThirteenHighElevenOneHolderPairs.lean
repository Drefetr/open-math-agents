import Order67ThirteenHighElevenOneHolderGeometry
import Order67ThirteenHighElevenOneNearTenPurity


/-! The retained-spoke near-nine and near-ten successor chain. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open AtMostFiveHigh (fiber fiber_private fiber_contact)

open Classical in
theorem narrow_near_nine_not_local_of_grade_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hCap : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hJ : G.IsIndepSet J) (hn : J.card = 9)
    (ht : (J ∩ H).card ≤ 2) (hr : 7 ≤ bareContacts G (J \ H) u) :
    ¬ OrdinaryLocal G J := by
  intro hLoc
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEff : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc hn
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hHi := sum_le_sum (f := bareDegree G) (s := J ∩ H) (g := fun _ => 10) (fun x hx => hCap x (mem_inter.mp hx).2)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem rank_eleven_one_eight_near_nine_successor
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hn : I.card = 9) (ht : (I ∩ H).card ≤ 2)
    (hr : 7 ≤ bareContacts G (I \ H) u) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryEnlargementStep G I J ∧
      J.card = 10 ∧ (J ∩ H).card = 4 ∧ 6 ≤ bareContacts G (J \ H) u := by
  have hNot := narrow_near_nine_not_local_of_grade_cap c hGrade hI hn ht hr
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by rw [hStep.size,hn]
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hR : 6 ≤ bareContacts G (J \ H) u := by omega
  obtain ⟨_,hh,_,_⟩ := rank_eleven_one_eight_near_ten_budget
    c hH hAlpha hOne hu hGrade hSp hJ hJ10 (by omega) hR
  exact ⟨J,hJ,hStep,hJ10,hh,hR⟩

open Classical in
theorem rank_eleven_one_eight_holder_pair_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) :
    let C := (lows H).filter (Bare G u)
    ∀ a ∈ C, ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → Bare G v a ∨ Bare G w a := by
  intro C
  have hC8 : C.card = 8 := (mem_filter.mp hu).2
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC := bareNeighbors_independent G (lows H) u
  have hRetention (I : Finset (Fin 67)) : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,(mem_sdiff.mp (hCL hxC)).2⟩,(mem_filter.mp hxC).2⟩
  intro a ha v hv w hw hvw hNot
  let T : Finset (Fin 67) := {v,w}
  let I := C.erase a ∪ T
  have hTF : T ⊆ fiber G C H a := insert_subset hv (singleton_subset_iff.mpr hw)
  have hTH : T ⊆ H := hTF.trans (filter_subset _ _)
  have hTI : G.IsIndepSet T := indep_insert_of_misses
    (by simp : G.IsIndepSet ({w} : Finset (Fin 67))) (fun y hy => by rw [mem_singleton.mp hy]; exact hNot)
  have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 (hTH hy)
  have hPriv (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) : ¬ G.Adj x y := by
    have hxOut : x ∉ C := fun hh => (mem_sdiff.mp (hCL hh)).2 (hTH hx)
    exact (fiber_private (hTF hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
  have hI : G.IsIndepSet I := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
    · exact fun h => hPriv y hy x hx h.symm
    · exact hPriv x hx y hy
    · exact hTI hx hy hne
  have hSize : I.card = 9 := by
    change (C.erase a ∪ T).card = 9
    rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8,show T.card = 2 from card_pair hvw]
  have hEq : I ∩ H = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hx | hx
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
      · exact hx
    · exact fun x hx => mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
  have hKeep := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
    mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
  rw [card_erase_of_mem ha,hC8] at hKeep
  have hI2 : (I ∩ H).card = 2 := by rw [hEq,card_pair hvw]
  obtain ⟨K,hK,hStep,hK10,hK4,hR⟩ := rank_eleven_one_eight_near_nine_successor
    c hH hAlpha hOne hu hGrade hSp hI hSize (by omega) (by have := hRetention I; omega)
  have hChain : EnlargementChain I K 1 := .step hStep.size hStep.lost (.refl K)
  have hRetain := (enlargement_chain_of_full_high_gain (H := H) hChain (by omega)).1
  have hvI : v ∈ I ∩ H := hEq.symm ▸ (by simp [T])
  have hwI : w ∈ I ∩ H := hEq.symm ▸ (by simp [T])
  have haLow := (mem_sdiff.mp (hCL ha)).2
  by_contra! hBoth
  exact rank_eleven_one_eight_near_ten_nonbare_pair c hH hAlpha hOne hu hGrade hSp hK hK10
    (by omega) hR (mem_inter.mpr ⟨hRetain hvI,(mem_inter.mp hvI).2⟩)
    (mem_inter.mpr ⟨hRetain hwI,(mem_inter.mp hwI).2⟩) hvw
    ⟨a,haLow,(fiber_contact hv).2,hBoth.1⟩ ⟨a,haLow,(fiber_contact hw).2,hBoth.2⟩

#print axioms rank_eleven_one_eight_holder_pair_terminal
end Erdos151.Order67
