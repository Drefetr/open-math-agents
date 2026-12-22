import Order67G11TenRootView

/-! Retain the same private groups in a projection, removing only
neighbors of its fixed spectators. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y : Fin 67} {D B U T : Finset (Fin 67)}

theorem independent_join (left : G.IsIndepSet B) (right : G.IsIndepSet T)
    (away : ∀ b ∈ B, ∀ u ∈ T, ¬ G.Adj b u) :
    G.IsIndepSet ((B ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
  intro i hi j hj ij e
  rcases mem_union.mp hi with bi|ti <;> rcases mem_union.mp hj with bj|tj
  · exact left bi bj ij e
  · exact away i bi j tj e
  · exact away j bj i ti e.symm
  · exact right ti tj ij e

theorem Root.join (R : Root G x) (anchors : D ⊆ S G x)
    (ind : G.IsIndepSet B) (clear : ∀ y ∈ D, ∀ b ∈ B, ¬ Bare G y b) :
    Safe G (D ∪ B) :=
  safe_union_of_independent (show G.IsIndepSet D from
    fun _ hi _ hj => independent R.pure (anchors hi) (anchors hj)) ind clear

theorem Root.hit (R : Root G x) (anchors : D ⊆ S G x)
    (base : Safe G (D ∪ B)) (sub : T ⊆ Z G x) (safe : Safe G T)
    (away : ∀ b ∈ B, ∀ t ∈ T, ¬ G.Adj b t)
    (size : 14 ≤ ((D ∪ B) ∪ T).card) :
    ∃ a ∈ D, ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  by_contra no
  apply (show ¬ ((D ∪ B) ∪ T).card ≤ 13 by omega)
  apply R.cap
  refine safe_union_of_no_cross_triangle base safe ?_ ?_ ?_
  · intro a ha t ht e
    rcases mem_union.mp ha with h|h
    · exact zero_contact (anchors h) (sub ht) e
    · exact away _ h t ht e.1
  · rintro a ha b hb t ht ⟨ab,at',bt⟩
    have i := (mem_union.mp ha).resolve_right fun h => away a h t ht at'
    have j := (mem_union.mp hb).resolve_right fun h => away b h t ht bt
    exact independent R.pure (anchors i) (anchors j) ab.ne ab
  · rintro u hu v hv a ha ⟨uv,ua,va⟩
    have i := (mem_union.mp ha).resolve_right fun h => away a h u hu ua.symm
    exact no ⟨a,i,u,hu,v,hv,uv,mem_filter.mpr ⟨sub hu,ua.symm⟩,
      mem_filter.mpr ⟨sub hv,va.symm⟩⟩

namespace Projection
variable (V : Projection G x D B U) (R : Root G x)
include V R

theorem triple (sub : T ⊆ U) (size : T.card = 3) (safe : Safe G T) :
    ∃ a ∈ D, ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  refine R.hit V.anchors (R.join V.anchors V.independent V.clear) (sub.trans V.zero) safe
    (fun b hb t ht => V.away b hb t (sub ht)) ?_
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨(disjoint_Z G x).mono V.anchors (sub.trans V.zero),V.apart.mono_right sub⟩),
    card_union_of_disjoint V.dis,V.size,size]

theorem background (hy : y ∈ D) :
    Safe G (D.erase y ∪ (B ∪ remaining G x B y)) ∧
    (D.erase y ∪ (B ∪ remaining G x B y)).card = 10 + (remaining G x B y).card := by
  have s : remaining G x B y ⊆ P G x y := filter_subset _ _
  have ind : G.IsIndepSet (remaining G x B y) :=
    fun _ hi _ hj => private_independent G x y (s hi) (s hj)
  have dis : Disjoint B (remaining G x B y) :=
    disjoint_left.mpr fun b hb q => V.clear y hy b hb (private_contact (s q)).1
  constructor
  · apply R.join ((erase_subset _ _).trans V.anchors)
      (independent_join V.independent ind (fun b hb p hp => (mem_filter.mp hp).2 b hb))
    intro a ha p hp
    rcases mem_union.mp hp with h|h
    · exact V.clear a (mem_of_mem_erase ha) p h
    exact (private_contact (s h)).2 a (mem_erase.mpr
      ⟨(mem_erase.mp ha).1,V.anchors (mem_of_mem_erase ha)⟩)
  · rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨V.dis.mono_left (erase_subset _ _),
      (disjoint_P G x y).mono ((erase_subset _ _).trans V.anchors) s⟩),
      card_union_of_disjoint dis,card_erase_of_mem hy]
    have := V.size
    have := card_pos.mpr ⟨y,hy⟩
    omega

theorem remaining_le (hy : y ∈ D) : (remaining G x B y).card ≤ 3 := by
  obtain ⟨safe,size⟩ := V.background R hy
  have := R.cap _ safe
  omega

theorem repeat_hit (hy : y ∈ D) (sub : T ⊆ U) (adj : T ⊆ J G x y)
    (size : projected G x B y < T.card) :
    ∃ a ∈ D.erase y, ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  obtain ⟨base,count⟩ := V.background R hy
  have connect (v) (hv : v ∈ T) : G.Adj y v := (mem_filter.mp (adj hv)).2
  have safe : Safe G T :=
    ⟨fun a ha b hb c hc => free_J G x y R.h4 a (adj ha) b (adj hb) c (adj hc),
      fun a ha b hb e => e.2 ⟨y,connect a ha,connect b hb⟩⟩
  apply R.hit ((erase_subset _ _).trans V.anchors) base (sub.trans V.zero) safe
  · intro b hb t ht
    rcases mem_union.mp hb with p|p
    · exact V.away b p t (sub ht)
    exact fun e => (private_contact (mem_filter.mp p).1).1.2 ⟨t,(connect t ht).symm,e.symm⟩
  · have dis := ((disjoint_Z G x).mono V.anchors (sub.trans V.zero)).mono_left (erase_subset y D)
    have sep := (P_disjoint_Z (V.anchors hy)).mono (show remaining G x B y ⊆ P G x y
      from filter_subset _ _) (sub.trans V.zero)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis,disjoint_union_left.mpr
      ⟨V.apart.mono_right sub,sep⟩⟩),count]
    unfold projected at size
    omega

end Projection
#print axioms Projection.repeat_hit
end Erdos151.Order67.G11.PureAnchor.Ten
