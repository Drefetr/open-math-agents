import Ordered
import Mathlib.Data.Finset.Card

/-!
# Overlap of two deletion rows

The order premise applies when every tip of the chosen edge is covered.
Two common row entries would use up the full allowance in that case.
The graph-theoretic origin of the order premise is separate.
-/

namespace Erdos151.Return78

variable {V : Type*} [DecidableEq V] {G : Graph V} {U : V → Finset V}
    {limit : ℕ} {x y z w : V}

private theorem shared_unique
    (cheap : (U x).card + (U y).card ≤ limit + 2)
    (large : limit < (U x ∪ U y).card)
    (xz : z ∈ U x) (yz : z ∈ U y) (xw : w ∈ U x) (yw : w ∈ U y) :
    z = w := by
  by_contra h
  have cnt : 1 < (U x ∩ U y).card := Finset.one_lt_card.mpr
    ⟨z, Finset.mem_inter.mpr ⟨xz, yz⟩, w, Finset.mem_inter.mpr ⟨xw, yw⟩, h⟩
  have := Finset.card_union_add_card_inter (U x) (U y)
  omega

private theorem tip_mem (row : Row G x (fun b => b ∈ U x)) (edge : G.adj x y)
    (hy : y ∉ U x) (xz : G.adj x z) (yz : G.adj y z) : z ∈ U x := by
  by_contra h
  exact row.independent y z hy h ⟨edge, xz, yz⟩

variable (rows : ∀ a, Row G a (fun b => b ∈ U a)) (edge : G.adj x y)
    (cheap : (U x).card + (U y).card ≤ limit + 2)
    (order : (∀ t, G.adj x t → G.adj y t → t ∈ U x ∨ t ∈ U y) →
      limit < (U x ∪ U y).card)
include rows edge cheap order

/-- A single payment for the opposite endpoint leaves no room for shared tips. -/
theorem pair_one_way (hy : y ∉ U x) (hx : x ∈ U y)
    (xz : G.adj x z) (yz : G.adj y z) : z ∉ U y := by
  have pay := fun t => tip_mem (z := t) (rows x) edge hy
  have large := order fun t ht kt => .inl (pay t ht kt)
  intro hz
  have e := shared_unique cheap large (rows x).centre hx (pay z xz yz) hz
  exact G.loopless x (e.symm ▸ xz)

/-- When both endpoints are left out of the opposite row, every tip is shared. -/
theorem pair_neither (hy : y ∉ U x) (hx : x ∉ U y)
    (xz : G.adj x z) (yz : G.adj y z) (xw : G.adj x w) (yw : G.adj y w) :
    z = w := by
  have pay := fun t => tip_mem (z := t) (rows x) edge hy
  have other := fun t => tip_mem (z := t) (rows y) (G.symm edge) hx
  have large := order fun t ht kt => .inl (pay t ht kt)
  exact shared_unique cheap large (pay z xz yz) (other z yz xz)
    (pay w xw yw) (other w yw xw)

/-- When both endpoints are paid, some tip must be uncovered. -/
theorem pair_mutual (hy : y ∈ U x) (hx : x ∈ U y) :
    ∃ t, G.adj x t ∧ G.adj y t ∧ t ∉ U x ∧ t ∉ U y := by
  by_contra h
  have large := order fun t ht kt => by
    by_cases p : t ∈ U x
    · exact .inl p
    · exact .inr (Classical.byContradiction fun q => h ⟨t, ht, kt, p, q⟩)
  have e := shared_unique cheap large (rows x).centre hx hy (rows y).centre
  exact G.loopless x (e.symm ▸ edge)

#print axioms pair_one_way
#print axioms pair_neither
#print axioms pair_mutual

end Erdos151.Return78
