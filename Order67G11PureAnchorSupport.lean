import Order67G11PureAnchorBase

/-! If adding a set of outsiders would exceed the safe cap, an edge
inside that set must meet a surviving anchor in a triangle. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

def TriangleFree (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

variable {G : SimpleGraph V} {x y : V} {T : Finset V}

theorem free_J (G : SimpleGraph V) (x y : V) (h4 : G.CliqueFree 4) :
    TriangleFree G (J G x y) := by
  rintro a ha b hb c hc tri
  apply h4 _ ((G.is3Clique_triple_iff.mpr tri).insert (a := y) ?_)
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact (mem_filter.mp ha).2
  · exact (mem_filter.mp hb).2
  · exact (mem_filter.mp hc).2

private theorem support {A B : Finset V}
    (pure : G.degree x = bareDegree G x) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (anchors : A ⊆ S G x) (base : Safe G (A ∪ B))
    (sub : T ⊆ Z G x) (safe : Safe G T)
    (away : ∀ b ∈ B, ∀ t ∈ T, ¬ G.Adj b t)
    (size : 14 ≤ ((A ∪ B) ∪ T).card) :
    ∃ a ∈ A, ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  by_contra no
  apply (show ¬ ((A ∪ B) ∪ T).card ≤ 13 by omega)
  apply cap
  refine safe_union_of_no_cross_triangle base safe ?_ ?_ ?_
  · intro a ha t ht e
    rcases mem_union.mp ha with h|h
    · exact zero_contact (anchors h) (sub ht) e
    · exact away _ h t ht e.1
  · rintro a ha b hb t ht ⟨ab,at',bt⟩
    have i := (mem_union.mp ha).resolve_right fun h => away a h t ht at'
    have j := (mem_union.mp hb).resolve_right fun h => away b h t ht bt
    exact independent pure (anchors i) (anchors j) ab.ne ab
  · rintro u hu v hv a ha ⟨uv,ua,va⟩
    have i := (mem_union.mp ha).resolve_right fun h => away a h u hu ua.symm
    exact no ⟨a,i,u,hu,v,hv,uv,mem_filter.mpr ⟨sub hu,ua.symm⟩,
      mem_filter.mpr ⟨sub hv,va.symm⟩⟩

theorem support_Z (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) {T : Finset V}
    (sub : T ⊆ Z G x) (size : r G x ≤ T.card) (free : TriangleFree G T)
    (marked : ∀ u ∈ T, ∀ v ∈ T, ¬ Bare G u v) :
    ∃ a ∈ S G x, ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  refine support (B := ∅) pure cap Subset.rfl ?_ sub ⟨free,marked⟩ (by simp) ?_
  · exact safe_union_of_independent (independent pure) (by simp [IsIndepSet])
      (by simp)
  · rw [union_empty,card_union_of_disjoint ((disjoint_Z G x).mono_right sub),card_S]
    unfold r at size
    omega

theorem support_J (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x) {T : Finset V}
    (sub : T ⊆ J G x y) (size : m G x y + 1 ≤ T.card) :
    ∃ a ∈ (S G x).erase y, ∃ u ∈ T, ∃ v ∈ T,
      G.Adj u v ∧ u ∈ J G x a ∧ v ∈ J G x a := by
  have z : T ⊆ Z G x := sub.trans (filter_subset _ _)
  have adj (v) (hv : v ∈ T) : G.Adj y v := (mem_filter.mp (sub hv)).2
  have away : ∀ p ∈ P G x y, ∀ v ∈ T, ¬ G.Adj p v := fun p hp v hv e =>
    (private_contact hp).1.2 ⟨v,(adj v hv).symm,e.symm⟩
  refine support (B := P G x y) pure cap (erase_subset _ _) ?_ z ?_ away ?_
  · refine safe_union_of_independent ?_ ?_ (fun a ha p hp => (private_contact hp).2 a ha)
    · intro a ha b hb
      exact independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    · intro a ha b hb _ e
      exact (private_contact ha).1.2 ⟨b,(private_contact hb).1.1.symm,e.symm⟩
  · exact ⟨fun a ha b hb c hc => free_J G x y h4 a (sub ha) b (sub hb) c (sub hc),
      fun a ha b hb e => e.2 ⟨y,adj a ha,adj b hb⟩⟩
  · have pt : Disjoint (P G x y) T := disjoint_left.mpr fun _ hp ht =>
      zero_contact hy (z ht) (private_contact hp).1
    have at' := ((disjoint_Z G x).mono_right z).mono_left (erase_subset y _)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨at',pt⟩),
      card_union_of_disjoint ((disjoint_P G x y).mono_left (erase_subset y _)),
      card_erase_of_mem hy,card_S]
    unfold m r at size
    omega

#print axioms free_J
#print axioms support_J
#print axioms support_Z
end Erdos151.Order67.G11.PureAnchor
