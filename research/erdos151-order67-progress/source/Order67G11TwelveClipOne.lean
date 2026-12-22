import Order67G11TwelveClipCover
import Order67G11TwelveClipGuards

/-! With only one incident anchor, the other missed vertex and ten
protected private vertices form an independent subset of the link.
At most two covering vertices remain, one with at most six outside contacts. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x z v a : Fin 67}

namespace Short
variable (H : Short G x)
include H

theorem mate (hz : z ∈ Z G x) : ∃ v ∈ Z G x, z ≠ v := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp H.stats.1
  rw [eq] at hz ⊢
  rcases mem_insert.mp hz with rfl | h
  · exact ⟨v,mem_insert_of_mem (mem_singleton_self _),ne⟩
  · exact ⟨u,mem_insert_self _ _,(mem_singleton.mp h).symm ▸ ne.symm⟩

private theorem star (hz : z ∈ Z G x) (sole : A G x z = {a}) :
    ∃ L : Finset (Fin 67), L.card = 11 ∧ L ⊆ G.neighborFinset z ∧
      a ∉ L ∧ (∀ q ∈ L, bareDegree G q ≤ 5) ∧
      (∀ q ∈ L, ¬ Bare G z q → G.Adj a q) := by
  obtain ⟨v,hv,ne⟩ := H.mate hz
  obtain ⟨R,F⟩ := H.select hz
  have sa := (mem_filter.mp (show a ∈ A G x z by rw [sole]; simp)).1
  have za : a ∉ Z G x := fun k => disjoint_left.mp (disjoint_Z G x) sa k
  have av : a ≠ v := fun h => za (h.symm ▸ hv)
  have only (i) (hi : i ∈ A G x z) : i = a := mem_singleton.mp (sole ▸ hi)
  refine ⟨insert v R,?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem (F.off hv),F.size]
  · intro q hq
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hq with rfl|h
    · exact twelve_adj H.pure H.cap H.d hz hv ne
    · exact F.touch q h
  · exact fun h => F.outside ((mem_insert.mp h).resolve_left av) sa
  · intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact H.low_Z hv
    · exact F.low H h
  · intro q hq nb
    rcases mem_insert.mp hq with rfl|h
    · obtain ⟨b,hb,bz,bq⟩ := (twelve_pair_support H.pure H.cap H.d hz hv ne nb).2
      have eq := only b (mem_filter.mpr ⟨hb,(mem_filter.mp bz).2⟩)
      exact eq ▸ (mem_filter.mp bq).2
    · obtain ⟨b,hb,bq⟩ := F.repair q h nb
      exact (only b hb) ▸ bq

theorem no_single (hz : z ∈ Z G x) (sole : A G x z = {a}) : False := by
  obtain ⟨L,size,sub,away,low,repair⟩ := H.star hz sole
  have za := (mem_filter.mp (show a ∈ A G x z by rw [sole]; simp)).2.symm
  have ind : G.IsIndepSet L := by
    intro u hu v hv _ uv
    have zu := (G.mem_neighborFinset _ _).mp (sub hu)
    have zv := (G.mem_neighborFinset _ _).mp (sub hv)
    have au := repair u hu (fun h => h.2 ⟨v,zv.symm,uv.symm⟩)
    have av := repair v hv (fun h => h.2 ⟨u,zu.symm,uv⟩)
    apply H.h4 _ ((G.is3Clique_triple_iff.mpr ⟨zu,zv,uv⟩).insert (a := a) ?_)
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact za.symm
    · exact au
    · exact av
  have outer : outside G z a ≤ 6 := by
    have f := card_filter_add_card_filter_not (s := L) (Bare G z)
    have b : (L.filter (Bare G z)).card ≤ 5 :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (H.low_Z hz)
    have c := outside_add za ((filter_subset (fun q => ¬ Bare G z q) L).trans sub)
      (fun q hq => repair q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    have := H.degree a
    omega
  let D := G.neighborFinset z \ L
  have mem : a ∈ D := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr za,away⟩
  have count : D.card + 11 = G.degree z := by
    unfold D
    rw [← size,card_sdiff_add_card_eq_card sub, card_neighborFinset_eq_degree]
  have rest (y) (hy : y ∈ D.erase a) : outside G z y ≤ 12 := by
    have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_of_mem_erase hy)).1
    have := outside_add (L := ∅) e (empty_subset _) (by simp)
    have := H.degree y
    omega
  have remain := sum_le_sum rest
  rw [sum_const,smul_eq_mul,card_erase_of_mem mem] at remain
  have upper := cover_price sub ind low
  rw [size,← add_sum_erase D _ mem] at upper
  have lower := strongContactFloor_le_lambdaSum G z H.h4 H.cap
  rw [cover_outsiders_eq_outsiderSet] at lower
  have := H.degree z
  have := card_pos.mpr (show D.Nonempty from ⟨a,mem⟩)
  have b := H.low_Z hz
  have floors : ∀ d ∈ List.range 14, ∀ i ∈ List.range 6, 12 ≤ d →
      156 + 30*(d-12) ≤ strongContactFloor d i := by decide +kernel
  have := floors (G.degree z) (List.mem_range.mpr (by omega)) (bareDegree G z)
    (List.mem_range.mpr (by omega)) (by omega)
  omega

theorem two_anchors (hz : z ∈ Z G x) : (A G x z).card = 2 := by
  have pos := card_pos.mpr (H.anchors hz)
  have ub := H.union_bound hz hz
  rw [union_idempotent] at ub
  by_contra! bad
  obtain ⟨a,sole⟩ := card_eq_one.mp (show (A G x z).card = 1 by omega)
  exact H.no_single hz sole

#print axioms two_anchors
end Short
end Erdos151.Order67.G11.PureAnchor.TwelveClip
