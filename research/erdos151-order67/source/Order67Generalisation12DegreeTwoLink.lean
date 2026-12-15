import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The exclusive sides of a two-neighbour vertex in a maximal triangle-free link are completely joined. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

def DiameterTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x≠y → ¬G.Adj x y → ∃ w, G.Adj x w ∧ G.Adj y w

theorem diameter_two_of_maximal {V : Type*} {G : SimpleGraph V}
    (ht : G.CliqueFree 3) (hm : ∀ F : SimpleGraph V, G≤F → F.CliqueFree 3 → F≤G) :
    DiameterTwo G := by
  classical
  intro x y hxy hne
  by_contra no
  let J := G ⊔ SimpleGraph.edge x y
  have hadj {a b : V} : J.Adj a b ↔ G.Adj a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
    change G.Adj a b ∨ (SimpleGraph.edge x y).Adj a b ↔ _
    rw [SimpleGraph.edge_adj]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl h
      · apply Or.inr
        refine ⟨h,?_⟩
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hxy
        · exact hxy.symm
  have rotate (a b c : V) (h : (a=x ∧ b=y) ∨ (a=y ∧ b=x))
      (hac : J.Adj a c) (hbc : J.Adj b c) : False := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have ha : G.Adj a c := (hadj.mp hac).resolve_right (by
        rintro (⟨_,rfl⟩|⟨rfl,_⟩)
        · exact (J.irrefl hbc)
        · exact hxy rfl)
      have hb : G.Adj b c := (hadj.mp hbc).resolve_right (by
        rintro (⟨he,_⟩|⟨_,rfl⟩)
        · exact hxy he.symm
        · exact J.irrefl hac)
      exact no ⟨c,ha,hb⟩
    · have ha : G.Adj a c := (hadj.mp hac).resolve_right (by
        rintro (⟨he,_⟩|⟨_,rfl⟩)
        · exact hxy he.symm
        · exact J.irrefl hbc)
      have hb : G.Adj b c := (hadj.mp hbc).resolve_right (by
        rintro (⟨_,rfl⟩|⟨he,_⟩)
        · exact J.irrefl hac
        · exact hxy he)
      exact no ⟨c,hb,ha⟩
  have hJ : J.CliqueFree 3 := by
    intro S hs
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := J.is3Clique_iff.mp hs
    rcases hadj.mp hab with h₁|e
    · rcases hadj.mp hac with h₂|e
      · rcases hadj.mp hbc with h₃|e
        · exact ht _ (G.is3Clique_triple_iff.mpr ⟨h₁,h₂,h₃⟩)
        · exact rotate _ _ _ e hab.symm hac.symm
      · exact rotate _ _ _ e hab hbc.symm
    · exact rotate _ _ _ e hac hbc
  exact hne (hm J le_sup_left hJ (hadj.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))))

theorem degree_two_sides {V : Type*} {G : SimpleGraph V} (ht : G.CliqueFree 3) (h2 : DiameterTwo G)
    (r a b : V) (row : ∀ z, G.Adj r z ↔ z=a ∨ z=b) :
    (∀ z, z≠r → z≠a → z≠b → G.Adj a z ∨ G.Adj b z) ∧
    (∀ x y, x≠r → x≠a → x≠b → y≠r → y≠a → y≠b →
      G.Adj a x → ¬G.Adj b x → ¬G.Adj a y → G.Adj b y → G.Adj x y) := by
  have cover (z : V) (zr : z≠r) (za : z≠a) (zb : z≠b) : G.Adj a z ∨ G.Adj b z := by
    obtain ⟨w,hw,hz⟩ := h2 r z zr.symm (fun edge => ((row _).mp edge).elim za zb)
    rcases (row _).mp hw with rfl|rfl
    · exact Or.inl hz.symm
    · exact Or.inr hz.symm
  refine ⟨cover,?_⟩
  intro x y xr xa xb yr ya yb ax bx ay by'
  by_contra hxy
  obtain ⟨w,hx,hy⟩ := h2 x y (fun h => ay (h ▸ ax)) hxy
  have wr : w≠r := fun h => ((row _).mp (h ▸ hx.symm)).elim xa xb
  have wa : w≠a := fun h => ay (h ▸ hy.symm)
  have wb : w≠b := fun h => bx (h ▸ hx.symm)
  rcases cover w wr wa wb with aw|bw
  · exact ht _ (G.is3Clique_triple_iff.mpr ⟨ax,aw,hx⟩)
  · exact ht _ (G.is3Clique_triple_iff.mpr ⟨by',bw,hy⟩)

#print axioms diameter_two_of_maximal
#print axioms degree_two_sides
end Erdos151.Order67.LinkBounds