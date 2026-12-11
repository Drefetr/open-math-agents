import Order67AtMostFiveHighCommon
import Order67DominatingEightPrivate

/-! Low and high holders share the two private places of each anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private fiber_contact fiber_card_le_two oneContact sum_fiber_sizes four_clique_absurd)

open Classical in
theorem private_fiber_mixed_slots
    {G : SimpleGraph (Fin 67)} {C L H : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4)
    (hClique : G.IsClique (fiber G C L a : Set (Fin 67)))
    (hCross : ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C L a, G.Adj v w)
    (hPair : ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C H a, x ≠ y → ¬G.Adj x y →
      Bare G x a ∧ Bare G y a)
    (hNoTriple : ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) :
    (fiber G C L a).card + (fiber G C H a).card ≤ 2 := by
  let P := fiber G C L a
  let Q := fiber G C H a
  have hP : P.card ≤ 2 := fiber_card_le_two hG hClique
  have hQ : Q.card ≤ 2 := by
    by_contra! hLarge
    have hNotClique : ¬ G.IsClique (Q : Set (Fin 67)) := fun h => by
      have hCap : Q.card ≤ 2 := fiber_card_le_two hG h
      omega
    obtain ⟨x,hx,y,hy,hxy,hn⟩ : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬G.Adj x y := by
      by_contra! h
      exact hNotClique (fun x hx y hy hxy => h x hx y hy hxy)
    have hNotSub : ¬ Q ⊆ {x,y} := by
      intro h
      have hh := card_le_card h
      rw [card_pair hxy] at hh
      omega
    obtain ⟨z,hz,hzNot⟩ := Finset.not_subset.mp hNotSub
    have hzx : z ≠ x := fun h => hzNot (mem_insert.mpr (Or.inl h))
    have hzy : z ≠ y := fun h => hzNot (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
    obtain ⟨hxa,hya⟩ := hPair x hx y hy hxy hn
    have hPairInd : G.IsIndepSet ({x,y} : Finset (Fin 67)) := by
      intro s hs t ht hst
      simp only [Finset.mem_coe,mem_insert,mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (hst rfl).elim
      · exact hn
      · exact fun h => hn h.symm
      · exact (hst rfl).elim
    have hInd : G.IsIndepSet ({z,x,y} : Finset (Fin 67)) := by
      apply indep_insert_of_misses hPairInd
      intro t ht hzt
      rcases mem_insert.mp ht with h | h
      · subst t
        exact hxa.2 ⟨z,hzt,(fiber_contact hz).2⟩
      · have he := mem_singleton.mp h
        subst t
        exact hya.2 ⟨z,hzt,(fiber_contact hz).2⟩
    apply hNoTriple {z,x,y} (insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy))) _ hInd
    rw [card_insert_of_notMem (by simp [hzx,hzy]),card_pair hxy]
  change P.card + Q.card ≤ 2
  by_cases hp : P.card = 0
  · omega
  by_cases hq : Q.card = 0
  · omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
  have hPone : P.card ≤ 1 := by
    by_contra! he
    obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp (show P.card = 2 by omega)
    have hx : x ∈ P := hEq.symm ▸ by simp
    have hy : y ∈ P := hEq.symm ▸ by simp
    exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      (hClique hx hy hxy) (fiber_contact hv).2 (hCross v hv x hx) (hCross v hv y hy)
  have hQone : Q.card ≤ 1 := by
    by_contra! he
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp (show Q.card = 2 by omega)
    have hx : x ∈ Q := hEq.symm ▸ by simp
    have hy : y ∈ Q := hEq.symm ▸ by simp
    by_cases hAdj : G.Adj x y
    · exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        hAdj (fiber_contact hw).2 (hCross x hx w hw).symm (hCross y hy w hw).symm
    · exact (hPair x hx y hy hxy hAdj).1.2 ⟨w,(hCross x hx w hw).symm,(fiber_contact hw).2⟩
  omega

#print axioms private_fiber_mixed_slots
open Classical in
theorem eight_mixed_private_slots_impossible
    {G : SimpleGraph (Fin 67)} {C L H : Finset (Fin 67)} {u : Fin 67}
    (hC : C.card = 8) (hInd : G.IsIndepSet C) (hu : u ∉ C)
    (hDom : ∀ y ∉ C, ∃ a ∈ C, G.Adj y a)
    (hCenter : ∀ a ∈ C, G.Adj u a) (hDegree : ∀ a ∈ C, G.degree a ≤ 13)
    (hCover : univ \ C ⊆ L ∪ H)
    (hSlot : ∀ a ∈ C, (fiber G C L a).card + (fiber G C H a).card ≤ 2) : False := by
  have h20 := dominating_eight_private_holders hC hInd hu hDom hCenter hDegree
  change 20 ≤ (oneContact G C (univ \ C)).card at h20
  have hSub : oneContact G C (univ \ C) ⊆ oneContact G C L ∪ oneContact G C H := by
    intro v hv
    obtain ⟨hvO,hvOne⟩ := mem_filter.mp hv
    rcases mem_union.mp (hCover hvO) with hvL | hvH
    · exact mem_union_left _ (mem_filter.mpr ⟨hvL,hvOne⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvH,hvOne⟩)
  have hLe := (card_le_card hSub).trans (card_union_le _ _)
  have hHi := sum_le_sum (s := C) hSlot
  rw [sum_add_distrib,sum_fiber_sizes,sum_fiber_sizes,sum_const,smul_eq_mul,hC] at hHi
  omega

#print axioms eight_mixed_private_slots_impossible
open Classical in
theorem private_high_fiber_replacement
    {G : SimpleGraph (Fin 67)} {C H T : Finset (Fin 67)} {a : Fin 67}
    (hC : G.IsIndepSet C) (hDis : Disjoint C H) (h8 : C.card = 8) (ha : a ∈ C)
    (hT : T ⊆ fiber G C H a) (hInd : G.IsIndepSet T) :
    let J := C.erase a ∪ T
    G.IsIndepSet J ∧ J.card = 7 + T.card ∧ J ∩ H = T ∧ C.erase a ⊆ J := by
  intro J
  have hTH : T ⊆ H := hT.trans (filter_subset _ _)
  have hCross (v : Fin 67) (hv : v ∈ T) (w : Fin 67) (hw : w ∈ C.erase a) : ¬G.Adj v w :=
    (fiber_private (hT hv) (fun h => Finset.disjoint_left.mp hDis h (hTH hv))).2.2
      w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
  have hIndJ : G.IsIndepSet J := by
    intro v hv w hw hNe
    rcases mem_union.mp hv with hvC | hvT <;> rcases mem_union.mp hw with hwC | hwT
    · exact hC (mem_of_mem_erase hvC) (mem_of_mem_erase hwC) hNe
    · exact fun h => hCross w hwT v hvC h.symm
    · exact hCross v hvT w hwC
    · exact hInd hvT hwT hNe
  refine ⟨hIndJ,?_,?_,subset_union_left⟩
  · change (C.erase a ∪ T).card = 7 + T.card
    rw [card_union_of_disjoint (hDis.mono (erase_subset _ _) hTH),card_erase_of_mem ha,h8]
  · ext v
    constructor
    · rintro hv
      obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
      rcases mem_union.mp hvJ with h | h
      · exact (Finset.disjoint_left.mp hDis (mem_of_mem_erase h) hvH).elim
      · exact h
    · exact fun hv => mem_inter.mpr ⟨mem_union_right _ hv,hTH hv⟩

#print axioms private_high_fiber_replacement
end Erdos151.Order67
