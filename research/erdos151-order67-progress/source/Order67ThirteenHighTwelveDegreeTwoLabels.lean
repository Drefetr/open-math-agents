import Order67ThirteenHighTwelveDegreeTwoComponents

/-! Labels for the paths and cycles that partition the degree-two vertices. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem degree_two_component_labels
    {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hDeg : ∀ x ∈ A, (univ.filter (G.Adj x)).card = 2) :
    let κ := (G.induce A).ConnectedComponent
    ∃ length : κ → ℕ, ∃ e : (Σ c : κ, Fin (length c + 1)) ≃ A,
    ∃ close : κ → Prop,
      (∀ c i, (G.induce A).connectedComponentMk (e ⟨c,i⟩) = c) ∧
      (∀ c (i j : Fin (length c + 1)), i < j →
        (G.Adj (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = length c ∧ close c))) ∧
      (∀ c (i : Fin (length c + 1)), 0 < i.val → i.val < length c →
        outsideNeighbors G A (e ⟨c,i⟩).val = ∅) ∧
      (∀ c, length c = 0 → (outsideNeighbors G A (e ⟨c,0⟩).val).card = 2) ∧
      (∀ c, 0 < length c → ¬ (1 < length c ∧ close c) →
        (outsideNeighbors G A (e ⟨c,0⟩).val).card = 1 ∧
        (outsideNeighbors G A (e ⟨c,Fin.last (length c)⟩).val).card = 1) ∧
      (∀ c, 1 < length c → close c →
        outsideNeighbors G A (e ⟨c,0⟩).val = ∅ ∧
        outsideNeighbors G A (e ⟨c,Fin.last (length c)⟩).val = ∅) := by
  intro κ
  choose u v p hPath hCover hAdj hInterior hSingle hOpen hCycle using
    (fun c : κ => degree_two_component_attachments hDeg c)
  let f : (Σ c : κ, Fin ((p c).length + 1)) → A := fun x => ((p x.1).getVert x.2.val).val
  have hComp (c : κ) (i : Fin ((p c).length + 1)) : (G.induce A).connectedComponentMk (f ⟨c,i⟩) = c :=
    (ConnectedComponent.mem_supp_iff c _).mp ((p c).getVert i.val).property
  have hInj : Function.Injective f := by
    intro x y h
    obtain ⟨a,i⟩ := x
    obtain ⟨b,j⟩ := y
    have hab := (hComp a i).symm.trans ((congrArg (G.induce A).connectedComponentMk h).trans (hComp b j))
    subst b
    have hEq : (p a).getVert i.val = (p a).getVert j.val := Subtype.ext h
    have hVal := (hPath a).getVert_injOn (show i.val ≤ (p a).length by omega)
      (show j.val ≤ (p a).length by omega) hEq
    have hIJ : i = j := Fin.ext hVal
    rw [hIJ]
  have hSurj : Function.Surjective f := by
    intro x
    let c := (G.induce A).connectedComponentMk x
    let y : c := ⟨x, (ConnectedComponent.mem_supp_iff c x).mpr rfl⟩
    obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (hCover c y)
    exact ⟨⟨c, ⟨i, by omega⟩⟩, congrArg Subtype.val hi⟩
  let e := Equiv.ofBijective f ⟨hInj,hSurj⟩
  have hFirst (c : κ) : e ⟨c,0⟩ = (u c).val := by
    change ((p c).getVert 0).val = _
    rw [Walk.getVert_zero]
  have hLast (c : κ) : e ⟨c,Fin.last (p c).length⟩ = (v c).val := by
    change ((p c).getVert (p c).length).val = _
    rw [Walk.getVert_length]
  refine ⟨fun c => (p c).length, e, fun c => c.toSimpleGraph.Adj (u c) (v c), hComp, ?_, ?_, ?_, ?_, ?_⟩
  · intro c i j hij
    exact hAdj c i.val j.val (show i.val < j.val from hij) (Nat.le_of_lt_succ j.isLt)
  · exact fun c i hi hj => hInterior c i.val hi hj
  · intro c hc
    simpa only [hFirst] using hSingle c hc
  · intro c hc hopen
    simpa only [hFirst, hLast] using hOpen c hc hopen
  · intro c hc hclose
    simpa only [hFirst, hLast] using hCycle c hc hclose

#print axioms degree_two_component_labels
end Erdos151.Order67.RankTwelveCrossing
