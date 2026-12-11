import Order67PEmptyEightBareSinglesCenterCover
import Order67PEmptyEightBareSinglesDoubleTerminal
import Order67PEmptyEightBareSinglesTripleCaps

/-! Routing of the other two double stars through the discarded spokes of a double root. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem double_centre_discarded_cover
    {G : SimpleGraph (Fin 67)} {H J L M JL JM : Finset (Fin 67)} {u p q r : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hJ : G.IsIndepSet J) (hRet : bareContacts G (J \ H) u = 5)
    (hL : L.card = 2) (hM : M.card = 2) (hLM : Disjoint L M)
    (hLq : ∀ z ∈ L, Bare G q z) (hMr : ∀ z ∈ M, Bare G r z)
    (hqM : q ∉ M) (hrL : r ∉ L) (huL : u ∉ L) (huM : u ∉ M)
    (hqr : q ≠ r) (huq : u ≠ q) (hur : u ≠ r)
    (hKeep : L ∪ M ⊆ J)
    (hTarget : ∀ z ∈ insert q (insert r (L ∪ M)), z ∈ H ∧ z ≠ u ∧ z ≠ p ∧
      ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y))
    (hCap : ∀ z, z ≠ u → bareContacts G J z ≤ 2)
    (huJL : u ∈ JL) (huJM : u ∈ JM) (hqJM : q ∈ JM) (hrJL : r ∈ JL)
    (hLJL : L ⊆ JL) (hMJM : M ⊆ JM)
    (hCapL : ∀ x ∉ H, bareContacts G JL x ≤ 2)
    (hCapM : ∀ x ∉ H, bareContacts G JM x ≤ 2) :
    let C := ((lows H).filter (Bare G u)) \ J
    ∃ x ∈ C, Bare G x q ∧ Bare G x r ∧
      (∀ y ∈ C, y ≠ x → ∃ v ∈ L, Bare G y v ∧ ∃ w ∈ M, Bare G y w) := by
  intro C
  let T := insert q (insert r (L ∪ M))
  have hLSub : L ⊆ T := fun z hz => mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl hz)))
  have hMSub : M ⊆ T := fun z hz => mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr hz)))
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hLowRoot (x : Fin 67) (hx : x ∈ C) : x ∉ H ∧ Bare G x u := by
    obtain ⟨hxL,hux⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    exact ⟨(mem_sdiff.mp hxL).2,hSym hux⟩
  have hC : C.card = 3 := by
    let B := (lows H).filter (Bare G u)
    have he : B \ J = B \ (J \ H) := by
      ext x
      by_cases hx : x ∈ B
      · have hn := (mem_sdiff.mp (mem_filter.mp hx).1).2
        simp [hx,hn]
      · simp [hx]
    change (B \ J).card = 3
    rw [he]
    exact eight_spoke_terminal_discards_three_bare_low_neighbors hu8 hRet
  have hQ : 2 ≤ bareContacts G (J ∩ H) q := by
    have hs : L ⊆ (J ∩ H).filter (Bare G q) := fun z hz =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_union.mpr (Or.inl hz)),(hTarget z (hLSub hz)).1⟩,hLq z hz⟩
    have hh := card_le_card hs
    rwa [hL] at hh
  have hR : 2 ≤ bareContacts G (J ∩ H) r := by
    have hs : M ⊆ (J ∩ H).filter (Bare G r) := fun z hz =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_union.mpr (Or.inr hz)),(hTarget z (hMSub hz)).1⟩,hMr z hz⟩
    have hh := card_le_card hs
    rwa [hM] at hh
  have hMeet (z : Fin 67) (hz : z ∈ T) : 1 ≤ bareContacts G C z := by
    obtain ⟨hzH,hzu,hzp,hMiss,hPure⟩ := hTarget z hz
    have hEither : z ∈ J ∨ 2 ≤ bareContacts G (J ∩ H) z := by
      rcases mem_insert.mp hz with he | hz'
      · exact Or.inr (he.symm ▸ hQ)
      rcases mem_insert.mp hz' with he | hz'
      · exact Or.inr (he.symm ▸ hR)
      · exact Or.inl (hKeep hz')
    obtain ⟨x,hx,hxz⟩ := noP_eight_pure_witness_meets_discarded hG hNo14 hH hLow hSpokes hAlpha
      hP huH hu8 hpH hup hzH hzu hzp hMiss hPure hJ (hCap z hzu) hEither
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hSym hxz⟩⟩
  have hSame (x z s : Fin 67) (hxs : Bare G x s) (hsz : Bare G s z) : ¬Bare G x z :=
    fun hxz => hxs.2 ⟨z,hxz.1.symm,hsz.1.symm⟩
  have hqL : q ∉ L := fun h => (hLq q h).1.ne rfl
  have hrM : r ∉ M := fun h => (hMr r h).1.ne rfl
  apply discarded_low_centres_and_leaves hC hL hM hLM hqr
    (fun h => (mem_union.mp h).elim hqL hqM) (fun h => (mem_union.mp h).elim hrL hrM) hMeet
    (fun x hx => bare_leaf_pair_cap_from_retained_root huL huJL hLJL
      (hLowRoot x hx).2 (hCapL x (hLowRoot x hx).1))
    (fun x hx => bare_leaf_pair_cap_from_retained_root huM huJM hMJM
      (hLowRoot x hx).2 (hCapM x (hLowRoot x hx).1))
  intro x hx hCenters z hz
  obtain ⟨hxLow,hxu⟩ := hLowRoot x hx
  have huz : u ≠ z := fun he => (mem_union.mp hz).elim (fun h => huL (he.symm ▸ h))
    (fun h => huM (he.symm ▸ h))
  rcases hCenters with hxq | hxr <;> rcases mem_union.mp hz with hzL | hzM
  · exact hSame x z q hxq (hLq z hzL)
  · exact two_retained_contacts_exclude_third huJM hqJM (hMJM hzM)
      huq huz (fun h => hqM (h.symm ▸ hzM)) hxu hxq (hCapM x hxLow)
  · exact two_retained_contacts_exclude_third huJL hrJL (hLJL hzL)
      hur huz (fun h => hrL (h.symm ▸ hzL)) hxu hxr (hCapL x hxLow)
  · exact hSame x z r hxr (hMr z hzM)

#print axioms double_centre_discarded_cover
end Erdos151.Order67.ThirteenHighThirteen
