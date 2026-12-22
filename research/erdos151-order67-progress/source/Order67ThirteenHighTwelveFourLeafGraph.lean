import Order67ThirteenHighTwelveFourLeafAtlas

/-! Reattach the four selected high leaves to the nine-vertex atlas in the ambient graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def fourLeafGraph (B : SimpleGraph (Fin 9)) (parent : Fin 4 → Fin 9) : SimpleGraph (Fin 9 ⊕ Fin 4) where
  Adj
    | .inl i, .inl j => B.Adj i j
    | .inl i, .inr a => parent a = i
    | .inr a, .inl i => parent a = i
    | .inr _, .inr _ => False
  symm := ⟨by intro i j hij; cases i <;> cases j <;> first | exact hij | exact hij.symm⟩
  loopless := ⟨by intro i; cases i with
                  | inl j => exact B.irrefl
                  | inr _ => exact id⟩

theorem rank_twelve_no_mark_four_leaf_graph {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (k : Fin 1897) (parent : Fin 4 → Fin 9) (e : (Fin 9 ⊕ Fin 4) ↪ Fin 67),
      univ.map e = H ∧
      (∀ i j, (fourLeafGraph (atlasGraphAtNine k) parent).Adj i j ↔ Bare G (e i) (e j)) ∧
      ∀ a, e (.inr a) ∈ I ∧ bareDegree G (e (.inr a)) = 8 ∧
        spokes G H (e (.inr a)) = 7 ∧ e (.inl (parent a)) ∉ I := by
  intro H hSeven
  obtain ⟨L,hL,h4,hInd,k,core,hImage,hCore,leaf⟩ :=
    rank_twelve_no_mark_four_leaf_atlas hG hHigh hNo14 hAlpha hI hI12 hSeven
  let label : Fin 4 ≃ L := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using h4)).symm
  have hl (a : Fin 4) := leaf (label a) (label a).property
  choose parent hParent using (fun a => (hl a).2.2)
  have core_mem (i : Fin 9) : core i ∈ H \ L := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let e : (Fin 9 ⊕ Fin 4) ↪ Fin 67 := {
    toFun := Sum.elim core (fun a => (label a).val)
    inj' := by
      intro a b he
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (core.injective he)
        | inr j =>
          change core i = (label j).val at he
          exact False.elim ((mem_sdiff.mp (core_mem i)).2 (he.symm ▸ (label j).property))
      | inr i =>
        cases b with
        | inl j =>
          change (label i).val = core j at he
          exact False.elim ((mem_sdiff.mp (core_mem j)).2 (he ▸ (label i).property))
        | inr j => exact congrArg Sum.inr (label.injective (Subtype.ext he)) }
  refine ⟨k,parent,e,?_,?_,?_⟩
  · ext y
    constructor
    · rintro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      cases i with
      | inl z => exact (mem_sdiff.mp (core_mem z)).1
      | inr z => exact (mem_inter.mp (hL (label z).property)).2
    · intro hy
      by_cases hyL : y ∈ L
      · exact mem_map.mpr ⟨.inr (label.symm ⟨y,hyL⟩),mem_univ _,congrArg Subtype.val (label.apply_symm_apply ⟨y,hyL⟩)⟩
      · have hyCore : y ∈ univ.map core := hImage.symm ▸ mem_sdiff.mpr ⟨hy,hyL⟩
        obtain ⟨i,_,he⟩ := mem_map.mp hyCore
        exact mem_map.mpr ⟨.inl i,mem_univ _,he⟩
  · intro i j
    have hEdge (a : Fin 4) (v : Fin 9) : Bare G (label a) (core v) ↔ parent a = v := by
      rw [(hParent a).2 (core v) (mem_sdiff.mp (core_mem v)).1]
      exact ⟨fun he => (core.injective he).symm,fun he => congrArg core he.symm⟩
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hCore i j
      | inr j => exact ⟨fun he => RankTwelveCrossing.flipBare ((hEdge j i).mpr he),
                         fun he => (hEdge j i).mp (RankTwelveCrossing.flipBare he)⟩
    | inr i =>
      cases j with
      | inl j => exact (hEdge i j).symm
      | inr j => exact ⟨False.elim,fun he => hInd (label i).property (label j).property he.1.ne he.1⟩
  · intro a
    exact ⟨(mem_inter.mp (hL (label a).property)).1,(hl a).1,(hl a).2.1,(hParent a).1⟩

#print axioms rank_twelve_no_mark_four_leaf_graph
end Erdos151.Order67
