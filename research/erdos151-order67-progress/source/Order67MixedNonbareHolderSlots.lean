import Order67AtMostFiveHighCommon
import Order67TenAnchorLinkCaps

/-! Weighted private-slot bounds for mixed low and nonbare high holders. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact fiber_card_le_two four_clique_absurd)

open Classical in
theorem mixed_nonbare_holder_slots
    {G : SimpleGraph (Fin 67)} {C L H : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4)
    (hClique : G.IsClique (fiber G C L a : Set (Fin 67)))
    (hCross : ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C L a, G.Adj x y)
    (hNoTriple : ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) :
    let P := fiber G C L a
    let Q := fiber G C H a
    let R := Q.filter fun x => ¬ Bare G x a
    5 * (P.card + Q.card) ≤ 10 + 3 * R.card := by
  intro P Q R
  have hP2 : P.card ≤ 2 := fiber_card_le_two hG hClique
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ Q) (hTI : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! h
    obtain ⟨D,hD,hD3⟩ := exists_subset_card_eq (s := T) (n := 3) (by omega)
    exact hNoTriple D (hD.trans hT) hD3 (fun x hx y hy => hTI (hD hx) (hD hy))
  by_cases hFull : P.card = 2
  · have hQ0 : Q.card = 0 := by
      by_contra! h
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
      obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hFull
      have hx : x ∈ P := hEq.symm ▸ (by simp : x ∈ ({x,y} : Finset (Fin 67)))
      have hy : y ∈ P := hEq.symm ▸ (by simp : y ∈ ({x,y} : Finset (Fin 67)))
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hClique hx hy hxy) (fiber_contact hv).2 (hCross v hv x hx) (hCross v hv y hy)
    omega
  by_cases hSingle : P.card = 1
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by omega)
    have hInd : G.IsIndepSet Q := by
      intro x hx y hy hxy hadj
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        hadj (fiber_contact hz).2 (hCross x hx z hz).symm (hCross y hy z hz).symm
    have hQ2 := hSmall Q Subset.rfl hInd
    have he : R = Q := filter_eq_self.mpr fun x hx hb =>
      hb.2 ⟨z,(hCross x hx z hz).symm,(fiber_contact hz).2⟩
    rw [he]
    omega
  have hP0 : P.card = 0 := by omega
  have hTri : G.CliqueFreeOn (Q : Set (Fin 67)) 3 := by
    intro T hT h
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp h
    have hx : x ∈ Q := hT (by simp)
    have hy : y ∈ Q := hT (by simp)
    have hz : z ∈ Q := hT (by simp)
    exact four_clique_absurd hG hxy hxz hyz (fiber_contact hx).2.symm
      (fiber_contact hy).2.symm (fiber_contact hz).2.symm
  have hQ5 := triangleFree_independentTwo_card_le_five hTri hSmall
  by_cases hAll : Q ⊆ R
  · have hQR := card_le_card hAll
    omega
  obtain ⟨x,hx,hxR⟩ := Finset.not_subset.mp hAll
  have hxBare : Bare G x a := by
    by_contra hh
    exact hxR (mem_filter.mpr ⟨hx,hh⟩)
  have hMiss (y : Fin 67) (hy : y ∈ Q) : ¬ G.Adj x y :=
    fun h => hxBare.2 ⟨y,h.symm,(fiber_contact hy).2⟩
  have hQRcl : G.IsClique (Q.erase x : Set (Fin 67)) := by
    intro y hy z hz hyz
    by_contra hNot
    have hyp : y ∈ Q := mem_of_mem_erase hy
    have hzp : z ∈ Q := mem_of_mem_erase hz
    have hP : G.IsIndepSet ({y,z} : Finset (Fin 67)) :=
      indep_insert_of_misses (by simp : G.IsIndepSet ({z} : Finset (Fin 67)))
        (fun w hw => by rw [mem_singleton.mp hw]; exact hNot)
    have hI := indep_insert_of_misses hP (fun w hw =>
      hMiss w (insert_subset hyp (singleton_subset_iff.mpr hzp) hw))
    have hSub : ({x,y,z} : Finset (Fin 67)) ⊆ Q :=
      insert_subset hx (insert_subset hyp (singleton_subset_iff.mpr hzp))
    exact hNoTriple _ hSub (by rw [card_insert_of_notMem (by
      simp [Ne.symm (ne_of_mem_erase hy),Ne.symm (ne_of_mem_erase hz)]),card_pair hyz]) hI
  have hFiber : fiber G C (Q.erase x) a = Q.erase x := filter_eq_self.mpr fun y hy =>
    (mem_filter.mp (mem_of_mem_erase hy)).2
  have hQsmall : (Q.erase x).card ≤ 2 := hFiber ▸ fiber_card_le_two hG
    (fun y hy z hz hne => hQRcl (mem_filter.mp hy).1 (mem_filter.mp hz).1 hne)
  have hErase := card_erase_of_mem hx
  by_cases hTwo : Q.card ≤ 2
  · omega
  have hRest2 : (Q.erase x).card = 2 := by omega
  have hSub : Q.erase x ⊆ R := by
    intro y hy
    have hyQ := mem_of_mem_erase hy
    refine mem_filter.mpr ⟨hyQ,fun hbare => ?_⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((Q.erase x).erase y).card by
      rw [card_erase_of_mem hy,hRest2]; decide)
    have hz' := mem_of_mem_erase hz
    exact hbare.2 ⟨z,(hQRcl hy hz' (ne_of_mem_erase hz).symm).symm,
      (fiber_contact (mem_of_mem_erase hz')).2⟩
  have hR2 := card_le_card hSub
  omega

#print axioms mixed_nonbare_holder_slots
open Classical in
theorem mixed_holder_slots_linear_of_high_cap
    {G : SimpleGraph (Fin 67)} {C L H : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4)
    (hClique : G.IsClique (fiber G C L a : Set (Fin 67)))
    (hCross : ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C L a, G.Adj x y)
    (hNoTriple : ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False)
    (hFour : (fiber G C H a).card ≤ 4) :
    let P := fiber G C L a
    let Q := fiber G C H a
    2 * (P.card + Q.card) ≤ 4 + Q.card := by
  intro P Q
  change Q.card ≤ 4 at hFour
  have hP2 : P.card ≤ 2 := fiber_card_le_two hG hClique
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ Q) (hTI : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! h
    obtain ⟨D,hD,hD3⟩ := exists_subset_card_eq (s := T) (n := 3) (by omega)
    exact hNoTriple D (hD.trans hT) hD3 (fun x hx y hy => hTI (hD hx) (hD hy))
  by_cases hFull : P.card = 2
  · have hQ0 : Q.card = 0 := by
      by_contra! h
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
      obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hFull
      have hx : x ∈ P := hEq.symm ▸ (by simp : x ∈ ({x,y} : Finset (Fin 67)))
      have hy : y ∈ P := hEq.symm ▸ (by simp : y ∈ ({x,y} : Finset (Fin 67)))
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hClique hx hy hxy) (fiber_contact hv).2 (hCross v hv x hx) (hCross v hv y hy)
    omega
  by_cases hSingle : P.card = 1
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by omega)
    have hInd : G.IsIndepSet Q := by
      intro x hx y hy hxy hadj
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        hadj (fiber_contact hz).2 (hCross x hx z hz).symm (hCross y hy z hz).symm
    have hQ2 := hSmall Q Subset.rfl hInd
    omega
  have hP0 : P.card = 0 := by omega
  omega

end Erdos151.Order67
