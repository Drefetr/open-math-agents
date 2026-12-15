import Order67G11PureAnchorProtect

/-! A collection inside J_y with no edge supported by another anchor
can replace missing members of the private group P_y. An outsider
avoiding that collection must then meet P_y itself. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

theorem protect_with (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x) (hz : z ∈ Z G x)
    {C : Finset (Fin 67)} (sub : C ⊆ J G x y) (sz : C.card = m G x y)
    (unique : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      ∀ a ∈ (S G x).erase y, u ∈ J G x a → v ∉ J G x a)
    (nz : z ∉ C) (apart : ∀ v ∈ C, ¬ G.Adj z v) :
    ∃ p ∈ P G x y, G.Adj z p ∧ (Bare G z p ∨
      ∃ a ∈ (S G x).erase y, G.Adj z a ∧ G.Adj p a) := by
  by_contra no
  let B := (S G x).erase y
  have i : G.IsIndepSet B := fun _ ha _ hb =>
    independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have j := private_independent G x y
  have safe : Safe G (B ∪ P G x y) :=
    safe_union_of_independent i j (fun a ha p hp => (private_contact hp).2 a ha)
  have cs : C ⊆ Z G x := sub.trans (filter_subset _ _)
  have adj (u) (hu : u ∈ C) : G.Adj y u := (mem_filter.mp (sub hu)).2
  have away (p) (hp : p ∈ P G x y) (u) (hu : u ∈ C) : ¬ G.Adj p u :=
    fun e => (private_contact hp).1.2 ⟨u,(adj u hu).symm,e.symm⟩
  have initial : Safe G C :=
    ⟨fun a ha b hb c hc => free_J G x y h4 a (sub ha) b (sub hb) c (sub hc),
      fun a ha b hb e => e.2 ⟨y,adj a ha,adj b hb⟩⟩
  have base : Safe G ((B ∪ P G x y) ∪ C) := by
    refine safe_union_of_no_cross_triangle safe initial ?_ ?_ ?_
    · intro a ha u hu e
      rcases mem_union.mp ha with h|h
      · exact zero_contact (mem_of_mem_erase h) (cs hu) e
      · exact away _ h _ hu e.1
    · rintro a ha b hb u hu ⟨ab,au,bu⟩
      have ha' := (mem_union.mp ha).resolve_right fun h => away a h u hu au
      have hb' := (mem_union.mp hb).resolve_right fun h => away b h u hu bu
      exact i ha' hb' ab.ne ab
    · rintro u hu v hv a ha ⟨uv,ua,va⟩
      have ha' := (mem_union.mp ha).resolve_right fun h => away a h u hu ua.symm
      exact unique u hu v hv uv a ha' (mem_filter.mpr ⟨cs hu,ua.symm⟩)
        (mem_filter.mpr ⟨cs hv,va.symm⟩)
  have ext : Safe G (insert z ((B ∪ P G x y) ∪ C)) := by
    apply safe_insert base
    · intro p hp e
      have h := (mem_union.mp hp).resolve_right fun h => apart p h e.1
      rcases mem_union.mp h with a|b
      · exact zero_contact (mem_of_mem_erase a) hz ⟨e.1.symm,fun ⟨w,u,v⟩ => e.2 ⟨w,v,u⟩⟩
      exact no ⟨p,b,e.1,Or.inl e⟩
    · rintro a ha b hb ⟨za,zb,ab⟩
      have ha' := (mem_union.mp ha).resolve_right fun h => apart a h za
      have hb' := (mem_union.mp hb).resolve_right fun h => apart b h zb
      rcases mem_union.mp ha' with h|h <;> rcases mem_union.mp hb' with g|g
      · exact i h g ab.ne ab
      · exact no ⟨b,g,zb,Or.inr ⟨a,h,za,ab.symm⟩⟩
      · exact no ⟨a,h,za,Or.inr ⟨b,g,zb,ab⟩⟩
      · exact j h g ab.ne ab
  have dis : Disjoint (B ∪ P G x y) (Z G x) :=
    disjoint_union_left.mpr ⟨(disjoint_Z G x).mono_left (erase_subset _ _),P_disjoint_Z hy⟩
  have fresh : z ∉ (B ∪ P G x y) ∪ C := fun h =>
    disjoint_left.mp dis ((mem_union.mp h).resolve_right nz) hz
  have num := cap _ ext
  rw [card_insert_of_notMem fresh, card_union_of_disjoint (dis.mono_right cs),
    card_union_of_disjoint ((disjoint_P G x y).mono_left (erase_subset y _)),
    card_erase_of_mem hy, card_S,sz,m,r] at num
  omega

#print axioms protect_with
end Erdos151.Order67.G11.PureAnchor.Eleven
