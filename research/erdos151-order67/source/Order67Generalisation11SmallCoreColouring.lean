import RootedSpokeExtension
import Order67Reduction
import Mathlib.Tactic

/-! Five vertex colours suffice when at most two active vertices miss two spokes of a triangle. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

def pentagon (a b : Fin 5) : Bool := decide ((a.val+1)%5=b.val ∨ (b.val+1)%5=a.val)

theorem pentagon_palette :
    (∀ a b, pentagon a b=pentagon b a) ∧
    (∀ a b c : Fin 5, a≠b → b≠c → c≠a → ¬(pentagon a b=pentagon b c ∧ pentagon b c=pentagon c a)) := by decide

theorem good_of_proper_five {n : Nat} {G : SimpleGraph (Fin n)}
    (f : Fin n → Fin 5) (proper : ∀ x y, G.Adj x y → f x≠f y) :
    ∃ c, GoodEdgeColoring G c :=
  ⟨fun x y => pentagon (f x) (f y),fun x y => pentagon_palette.1 _ _,
    fun x y z hxy hyz hzx => pentagon_palette.2 _ _ _ (proper _ _ hxy) (proper _ _ hyz) (proper _ _ hzx)⟩

theorem no_adj_on_common_pair {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {a b x y : Fin n} (hab : G.Adj a b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : ¬G.Adj x y := by
  intro hxy
  have tri : G.IsNClique 3 ({a,b,x} : Finset (Fin n)) := G.is3Clique_triple_iff.mpr ⟨hab,hax,hbx⟩
  exact hG _ (tri.insert (a:=y) (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hay.symm
    · exact hby.symm
    · exact hxy.symm))

theorem colourable_of_triangle_and_two_exceptions {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    (a b c : Fin n) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (D : Finset (Fin n)) (hD : D.card≤2)
    (covered : ∀ x, 0<G.degree x → x∉D →
      (G.Adj a x ∧ G.Adj b x) ∨ (G.Adj a x ∧ G.Adj c x) ∨ (G.Adj b x ∧ G.Adj c x)) :
    ∃ co, GoodEdgeColoring G co := by
  classical
  let name : D ↪ Fin 2 := (Fintype.equivFinOfCardEq (by simp : Fintype.card D = D.card)).toEmbedding.trans (Fin.castLEEmb hD)
  let f (x : Fin n) : Fin 5 := if hx : x∈D then ⟨3+(name ⟨x,hx⟩).val,by have h := (name ⟨x,hx⟩).isLt; omega⟩
    else if G.Adj a x ∧ G.Adj b x then 0 else if G.Adj a x ∧ G.Adj c x then 1 else 2
  apply good_of_proper_five f
  intro x y hxy eq
  have exy := congrArg Fin.val eq
  have hxpos : 0<G.degree x := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y,(G.mem_neighborFinset _ _).mpr hxy⟩
  have hypos : 0<G.degree y := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  by_cases hx : x∈D <;> by_cases hy : y∈D
  · simp only [f,dif_pos hx,dif_pos hy,Nat.add_left_cancel_iff] at exy
    exact hxy.ne (congrArg Subtype.val (name.injective (Fin.ext exy)))
  · simp only [f,dif_pos hx,dif_neg hy] at exy
    split_ifs at exy <;> simp at exy <;> omega
  · simp only [f,dif_neg hx,dif_pos hy] at exy
    split_ifs at exy <;> simp at exy <;> omega
  · have hX := covered x hxpos hx
    have hY := covered y hypos hy
    have z0 (t : Fin n) (ht : t∉D) (h : G.Adj a t ∧ G.Adj b t) : f t=0 := by
      dsimp only [f]
      rw [dif_neg ht,if_pos h]
    have z1 (t : Fin n) (ht : t∉D) (ab : ¬(G.Adj a t ∧ G.Adj b t)) (ac : G.Adj a t ∧ G.Adj c t) : f t=1 := by
      dsimp only [f]
      rw [dif_neg ht,if_neg ab,if_pos ac]
    have z2 (t : Fin n) (ht : t∉D) (ab : ¬(G.Adj a t ∧ G.Adj b t)) (ac : ¬(G.Adj a t ∧ G.Adj c t)) : f t=2 := by
      dsimp only [f]
      rw [dif_neg ht,if_neg ab,if_neg ac]
    by_cases abx : G.Adj a x ∧ G.Adj b x
    · by_cases aby : G.Adj a y ∧ G.Adj b y
      · exact no_adj_on_common_pair hG hab abx.1 abx.2 aby.1 aby.2 hxy
      · by_cases acy : G.Adj a y ∧ G.Adj c y
        · rw [z0 x hx abx,z1 y hy aby acy] at eq
          exact (by decide : (0 : Fin 5) ≠ 1) eq
        · rw [z0 x hx abx,z2 y hy aby acy] at eq
          exact (by decide : (0 : Fin 5) ≠ 2) eq
    · by_cases aby : G.Adj a y ∧ G.Adj b y
      · by_cases acx : G.Adj a x ∧ G.Adj c x
        · rw [z1 x hx abx acx,z0 y hy aby] at eq
          exact (by decide : (1 : Fin 5) ≠ 0) eq
        · rw [z2 x hx abx acx,z0 y hy aby] at eq
          exact (by decide : (2 : Fin 5) ≠ 0) eq
      · by_cases acx : G.Adj a x ∧ G.Adj c x
        · by_cases acy : G.Adj a y ∧ G.Adj c y
          · exact no_adj_on_common_pair hG hac acx.1 acx.2 acy.1 acy.2 hxy
          · rw [z1 x hx abx acx,z2 y hy aby acy] at eq
            exact (by decide : (1 : Fin 5) ≠ 2) eq
        · by_cases acy : G.Adj a y ∧ G.Adj c y
          · rw [z2 x hx abx acx,z1 y hy aby acy] at eq
            exact (by decide : (2 : Fin 5) ≠ 1) eq
          · have bcx := (hX.resolve_left abx).resolve_left acx
            have bcy := (hY.resolve_left aby).resolve_left acy
            exact no_adj_on_common_pair hG hbc bcx.1 bcx.2 bcy.1 bcy.2 hxy

#print axioms pentagon_palette
#print axioms good_of_proper_five
#print axioms no_adj_on_common_pair
#print axioms colourable_of_triangle_and_two_exceptions
end Erdos151.Order67.G11Core