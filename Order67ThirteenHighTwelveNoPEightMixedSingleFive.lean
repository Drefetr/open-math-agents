import Order67ThirteenHighTwelveNoPEightMixedTripleLeaves
import Order67ThirteenHighTwelveNoPEightMixedZeroPairSingleOmission

/-! A single-center probe must omit an entire double fiber to avoid a low triple. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem single_five_of_double_triples {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0)
    (hu : u ∈ noPMixedLeaves G H p) (hp1 : (noPMixedLeaves G H p).card = 1)
    (hD3 : D.card = 3) (hCap : ∀ l ∉ H, bareContacts G K.anchors l ≤ 2) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    p ∈ X → D ⊆ X → (∀ q ∈ D, (L q).card = 2) →
    (∀ a ∈ D, ∀ x ∈ L a, ∃ l ∉ H, Bare G l x ∧ ∀ q ∈ D, bareContacts G (L q) l = 1) →
      (K.anchors ∩ U).card = 5 := by
  intro U X L hp hDX hCounts hTriples
  let V := D.biUnion L
  rcases K.mark_count with hFive | hSix
  · exact hFive
  obtain ⟨v,a,ha,hap,hvA,hvu,hvU,hO,hvK,hvCut⟩ :=
    K.zero_pair_six_single_other_omission ctx hH hAlpha hP h8 hI0 hM0 hu hp1 hSix hp
  have hDH : D ⊆ H := hDX.trans sdiff_subset
  have hpH : p ∈ H := (mem_sdiff.mp hp).1
  have haH : a ∈ H := (mem_sdiff.mp ha).1
  have hpNotD : p ∉ D := fun h => by have h := hCounts p h; change (L p).card = 1 at hp1; omega
  have hDisj : (H : Set (Fin 67)).PairwiseDisjoint L := no_p_mixed_leaves_disjoint ctx hH hAlpha hP
  have huNot : u ∉ V := by
    intro h
    obtain ⟨b,hb,hub⟩ := mem_biUnion.mp h
    have hbp : b ≠ p := fun e => hpNotD (e ▸ hb)
    exact Finset.disjoint_left.mp (hDisj (hDH hb) hpH hbp) hub hu
  obtain ⟨l,hlH,hNoV,hCountsL⟩ : ∃ l ∉ H, (¬ Bare G l v ∨ v ∉ V) ∧ ∀ q ∈ D, bareContacts G (L q) l = 1 := by
    by_cases haD : a ∈ D
    · obtain ⟨x,hx,hxv⟩ := exists_mem_ne (by rw [hCounts a haD]; decide : 1 < (L a).card) v
      obtain ⟨l,hl,hBare,hCols⟩ := hTriples a haD x hx
      refine ⟨l,hl,Or.inl ?_,hCols⟩
      intro hb
      have hSub : ({x,v} : Finset (Fin 67)) ⊆ (L a).filter (Bare G l) :=
        insert_subset (mem_filter.mpr ⟨hx,hBare⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvA,hb⟩))
      have h := card_le_card hSub
      rw [card_insert_of_notMem (fun e => hxv (mem_singleton.mp e)),card_singleton] at h
      change 2 ≤ bareContacts G (L a) l at h
      have ha1 := hCols a haD
      omega
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [hCounts b hb]; decide : 0 < (L b).card)
      obtain ⟨l,hl,_,hCols⟩ := hTriples b hb x hx
      refine ⟨l,hl,Or.inr ?_,hCols⟩
      intro h
      obtain ⟨c,hc,hvC⟩ := mem_biUnion.mp h
      have hac : a ≠ c := fun e => haD (e.symm ▸ hc)
      exact Finset.disjoint_left.mp (hDisj haH (hDH hc) hac) hvA hvC
  have hSub : V.filter (Bare G l) ⊆ K.anchors.filter (Bare G l) := by
    intro y hy
    obtain ⟨hyV,hly⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_,hly⟩
    by_contra h
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hyV
    have hyU : y ∈ U := (mem_filter.mp hq).1
    have hyO : y ∈ U \ K.anchors := mem_sdiff.mpr ⟨hyU,h⟩
    rcases mem_insert.mp (hO ▸ hyO) with hu | hv
    · exact huNot (hu ▸ hyV)
    · have h := mem_singleton.mp hv
      exact hNoV.elim (fun hn => hn (h ▸ hly)) (fun hn => hn (h ▸ hyV))
  have hThree : bareContacts G V l = 3 := by
    change bareContacts G (D.biUnion L) l = 3
    rw [no_p_mixed_leaf_union_contacts ctx hH hAlpha hP hDH,sum_congr rfl hCountsL,
      sum_const,smul_eq_mul,hD3]
  have hLe := card_le_card hSub
  change bareContacts G V l ≤ bareContacts G K.anchors l at hLe
  have h := hCap l hlH
  omega

#print axioms single_five_of_double_triples
end Erdos151.Order67.EightMixedProbe
