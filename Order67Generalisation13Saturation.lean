import Order67Generalisation13RootInsertion

/-! Maximise bare pairs without allowing a fourteenth high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def SaturatedBelowFourteen (G : SimpleGraph (Fin 67)) : Prop :=
  ∀ u v, u≠v → ¬G.Adj u v → (¬ ∃ w, G.Adj u w ∧ G.Adj v w) →
    bareDegree G u=5 ∨ bareDegree G v=5

set_option maxRecDepth 4000 in
theorem saturated_counterexample {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hc : highCount G≤13) (hn : ∀ T, Safe G T → T.card≤13) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧ highCount F≤13 ∧
      (∀ T, Safe F T → T.card≤13) ∧ (∀ a b, Bare G a b → Bare F a b) ∧ SaturatedBelowFourteen F := by
  classical
  let A := (univ : Finset (Fin 67 × Fin 67))
  let pairs (J : SimpleGraph (Fin 67)) := A.filter fun p => Bare J p.1 p.2
  let ok (J : SimpleGraph (Fin 67)) := J.CliqueFree 4 ∧ highCount J≤13 ∧
    (∀ T, Safe J T → T.card≤13) ∧ (∀ a b, Bare G a b → Bare J a b)
  let P (k : Nat) := ∃ J, ok J ∧ A.card-(pairs J).card=k
  have hp : ∃ k, P k := ⟨_,G,⟨hG,hc,hn,fun _ _ h => h⟩,rfl⟩
  obtain ⟨F,⟨hf,ch,cap,retain⟩,eq⟩ := Nat.find_spec hp
  refine ⟨F,hf,ch,cap,retain,?_⟩
  intro u v ne miss common
  by_contra! no
  obtain ⟨J,hj,safe,old,bare,adj⟩ := add_bare_edge_with_adjacencies hf ne miss common
  have lifts (x : Fin 67) (hx : 6≤bareDegree J x) : 6≤bareDegree F x := by
    let B := univ.filter (Bare F x)
    let C := univ.filter (Bare J x)
    let w := if x=u then v else u
    have sub : C ⊆ insert w B := by
      intro z hz
      have h := (mem_filter.mp hz).2
      rcases (adj x z).mp h.1 with e|⟨a,b⟩|⟨a,b⟩
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,e,fun ⟨y,yx,yz⟩ =>
          h.2 ⟨y,(adj _ _).mpr (Or.inl yx),(adj _ _).mpr (Or.inl yz)⟩⟩))
      · simp [w,a,b]
      · simp [w,a,b,ne.symm]
    have hle := (card_le_card sub).trans (card_insert_le w B)
    change 6≤C.card at hx
    by_cases hu : x=u
    · have he : B.card≠5 := by change bareDegree F x≠5; rw [hu]; exact no.1
      change 6≤B.card
      omega
    by_cases hv : x=v
    · have he : B.card≠5 := by change bareDegree F x≠5; rw [hv]; exact no.2
      change 6≤B.card
      omega
    apply le_trans hx
    apply card_le_card
    intro z hz
    have h := (mem_filter.mp hz).2
    have e := ((adj x z).mp h.1).resolve_right (fun hh => hh.elim (fun e => hu e.1) (fun e => hv e.1))
    exact mem_filter.mpr ⟨mem_univ _,e,fun ⟨y,yx,yz⟩ =>
      h.2 ⟨y,(adj _ _).mpr (Or.inl yx),(adj _ _).mpr (Or.inl yz)⟩⟩
  have cj : highCount J≤highCount F :=
    card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,lifts x (mem_filter.mp hx).2⟩)
  have oj : ok J := ⟨hj,cj.trans ch,fun T ht => cap T (safe T ht),fun a b h => old a b (retain a b h)⟩
  have bound := Nat.find_min' hp (show P (A.card-(pairs J).card) from ⟨J,oj,rfl⟩)
  have strict : pairs F ⊂ pairs J := by
    have inc : pairs F ⊆ pairs J := by
      intro p h
      simp only [pairs,mem_filter] at h ⊢
      exact ⟨h.1,old p.1 p.2 h.2⟩
    refine ⟨inc,?_⟩
    intro sub
    have h : (u,v)∈pairs J := by simp only [pairs,mem_filter]; exact ⟨mem_univ _,bare⟩
    have k := sub h
    simp only [pairs,mem_filter] at k
    exact miss k.2.1
  have lt := card_lt_card strict
  have le : (pairs J).card≤A.card := card_le_card (filter_subset _ _)
  omega

#print axioms saturated_counterexample
end Erdos151.Order67
