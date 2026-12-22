import Order67Generalisation13RootContacts
import Order67Generalisation13RootInsertion

/-! Extend only the chosen root, keeping the same eight low bare neighbours. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem extend_root_preserving_low {G : Graph} {v : Fin 67} {P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13)
    (hP : ∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) (hm : ¬ Dominates G v) :
    ∃ F : Graph, F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
      (∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5) ∧ G.degree v < F.degree v := by
  classical
  unfold Dominates at hm
  push_neg at hm
  obtain ⟨x,hx,hm⟩ := hm
  obtain ⟨hxv,hvx⟩ := (mem_filter.mp hx).2
  have hCom : ¬ ∃ w, G.Adj v w ∧ G.Adj x w := fun ⟨w,hvw,hxw⟩ => hm w hvw hxw
  obtain ⟨F,hF,hSafe,hBare,hNew,hAdj⟩ := add_bare_edge_with_adjacencies hG hxv.symm hvx hCom
  have hOld {a b : Fin 67} (h : G.Adj a b) : F.Adj a b := (hAdj a b).mpr (Or.inl h)
  refine ⟨F,hF,fun T hT => hc T (hSafe T hT),?_,?_⟩
  · intro y hy
    obtain ⟨hb,hl⟩ := hP y hy
    refine ⟨hBare v y hb,le_trans ?_ hl⟩
    have hyv : y ≠ v := fun he => G.irrefl (he ▸ hb.1)
    have hyx : y ≠ x := fun he => hvx (he ▸ hb.1)
    unfold bareDegree
    apply card_le_card
    intro z hz
    obtain ⟨hEdge,hEmpty⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rcases (hAdj y z).mp hEdge with h | h | h
      · exact h
      · exact (hyv h.1).elim
      · exact (hyx h.1).elim
    · exact fun ⟨w,hwy,hwz⟩ => hEmpty ⟨w,hOld hwy,hOld hwz⟩
  · have hSub : G.neighborFinset v ⊂ F.neighborFinset v := by
      refine lt_of_le_of_ne (fun y hy => (F.mem_neighborFinset _ _).mpr (hOld ((G.mem_neighborFinset _ _).mp hy))) ?_
      intro he
      have hxF := (F.mem_neighborFinset _ _).mpr hNew.1
      rw [← he] at hxF
      exact hvx ((G.mem_neighborFinset _ _).mp hxF)
    simpa using card_lt_card hSub

theorem exists_dominating_root_preserving_low {G : Graph} {v : Fin 67} {P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13)
    (hP : ∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) :
    ∃ F : Graph, F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
      (∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5) ∧ Dominates F v := by
  classical
  let ok (F : Graph) := F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
    ∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5
  let Q (k : ℕ) := ∃ F : Graph, ok F ∧ 13 - F.degree v = k
  have hQ : ∃ k, Q k := ⟨_,G,⟨hG,hc,hP⟩,rfl⟩
  obtain ⟨F,⟨hF,hcap,hLow⟩,hEq⟩ := Nat.find_spec hQ
  refine ⟨F,hF,hcap,hLow,?_⟩
  by_contra hMiss
  obtain ⟨J,hJ,hJcap,hJLow,hInc⟩ := extend_root_preserving_low hF hcap hLow hMiss
  have hMin := Nat.find_min' hQ (show Q (13 - J.degree v) from ⟨J,⟨hJ,hJcap,hJLow⟩,rfl⟩)
  have hBound : J.degree v ≤ 13 := by
    simpa using hJcap (J.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood J hJ v)
  omega

#print axioms extend_root_preserving_low
#print axioms exists_dominating_root_preserving_low
end Erdos151.Order67.G13