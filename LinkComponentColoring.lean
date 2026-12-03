import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sigma
import RootedSpokeExtension

/-!
# Splitting vertices along components of their links

An edge knows which component it enters at either endpoint. Replacing each
vertex by its link components preserves the edge variables and triangle constraints.
-/

namespace Erdos151.RootedColoring

open SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

def vertexLink (v : V) : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)

def LinkVertex := Σ v : V, (vertexLink G v).ConnectedComponent

def linkEndpoint {v w : V} (h : G.Adj v w) : LinkVertex G :=
  ⟨v, (vertexLink G v).connectedComponentMk ⟨w, h⟩⟩

private theorem endpoint_eq_of_adj {v w z : V} (hvw : G.Adj v w) (hvz : G.Adj v z)
    (hwz : G.Adj w z) : linkEndpoint G hvw = linkEndpoint G hvz := by
  have hlink : (vertexLink G v).Adj ⟨w, hvw⟩ ⟨z, hvz⟩ := hwz
  exact congrArg (fun C => (⟨v, C⟩ : LinkVertex G))
    (ConnectedComponent.connectedComponentMk_eq_of_adj hlink)

def splitByLink : SimpleGraph (LinkVertex G) where
  Adj x y := ∃ h : G.Adj x.1 y.1, x = linkEndpoint G h ∧ y = linkEndpoint G h.symm
  symm.symm := by
    rintro _ _ ⟨h, hx, hy⟩
    exact ⟨h.symm, hy, hx⟩
  loopless.irrefl := fun _ ⟨h, _, _⟩ => G.irrefl h

theorem splitByLink_adj_projects {x y : LinkVertex G} (h : (splitByLink G).Adj x y) :
    G.Adj x.1 y.1 := h.choose

/-- The original graph admits a two-edge-coloring without monochromatic triangles
if and only if its split graph does. -/
theorem splitByLink_colorable_iff :
    (∃ color, GoodEdgeColoring (splitByLink G) color) ↔ ∃ color, GoodEdgeColoring G color := by
  classical
  constructor
  · rintro ⟨color, hColor⟩
    let pull (a b : V) : Bool := if h : G.Adj a b then color (linkEndpoint G h) (linkEndpoint G h.symm) else false
    refine ⟨pull, ?_, ?_⟩
    · intro a b
      by_cases h : G.Adj a b
      · simp only [pull, dif_pos h, dif_pos h.symm]
        exact hColor.1 _ _
      · have hr : ¬ G.Adj b a := fun ha => h ha.symm
        simp [pull, h, hr]
    · intro a b c hab hbc hca
      let A := linkEndpoint G hab
      let B := linkEndpoint G hab.symm
      let C := linkEndpoint G hca
      have hb : B = linkEndpoint G hbc := endpoint_eq_of_adj G hab.symm hbc hca.symm
      have hc : C = linkEndpoint G hbc.symm := endpoint_eq_of_adj G hca hbc.symm hab
      have ha : A = linkEndpoint G hca.symm := endpoint_eq_of_adj G hab hca.symm hbc
      have hab' : (splitByLink G).Adj A B := ⟨hab, rfl, rfl⟩
      have hbc' : (splitByLink G).Adj B C := ⟨hbc, hb, hc⟩
      have hca' : (splitByLink G).Adj C A := ⟨hca, rfl, ha⟩
      simpa only [pull, dif_pos hab, dif_pos hbc, dif_pos hca, ← hb, ← hc, ← ha] using
        (hColor.2 A B C hab' hbc' hca')
  · rintro ⟨color, hColor⟩
    refine ⟨fun x y => color x.1 y.1, fun x y => hColor.1 x.1 y.1, ?_⟩
    intro x y z hxy hyz hzx
    exact hColor.2 x.1 y.1 z.1 (splitByLink_adj_projects G hxy)
      (splitByLink_adj_projects G hyz) (splitByLink_adj_projects G hzx)

theorem splitByLink_cliqueFree {k : ℕ} (hG : G.CliqueFree k) : (splitByLink G).CliqueFree k := by
  classical
  intro T hT
  let project (x : LinkVertex G) : V := x.1
  have hInj : Set.InjOn project (T : Set (LinkVertex G)) := by
    intro x hx y hy heq
    by_contra hne
    exact (splitByLink_adj_projects G (hT.isClique hx hy hne)).ne heq
  refine hG (T.image project) ⟨?_, (Finset.card_image_iff.mpr hInj).trans hT.card_eq⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact splitByLink_adj_projects G (hT.isClique hx hy (fun heq => hab (congrArg project heq)))

private theorem endpoint_eq_of_first_eq {a b c : V} (h : G.Adj a c) (h' : G.Adj b c) (e : a = b) :
    linkEndpoint G h = linkEndpoint G h' := by
  subst b
  rfl

/-- The neighbors of a split vertex correspond to the original vertices belonging
to that single link component. -/
noncomputable def splitByLinkNeighbors (x : LinkVertex G) :
    (splitByLink G).neighborSet x ≃ x.2.supp := by
  classical
  obtain ⟨v, component⟩ := x
  let x : LinkVertex G := ⟨v, component⟩
  have endpoint_iff (w : V) (h : G.Adj v w) :
      x = linkEndpoint G h ↔ (⟨w, h⟩ : G.neighborSet v) ∈ component.supp := by
    let embed : (vertexLink G v).ConnectedComponent → LinkVertex G := fun C => ⟨v, C⟩
    have injective : Function.Injective embed :=
      @sigma_mk_injective V (fun z => (vertexLink G z).ConnectedComponent) v
    change embed component = embed ((vertexLink G v).connectedComponentMk ⟨w, h⟩) ↔ _
    rw [ConnectedComponent.mem_supp_iff]
    exact ⟨fun e => (injective e).symm, fun e => congrArg embed e.symm⟩
  let project (y : (splitByLink G).neighborSet x) : component.supp :=
    ⟨⟨y.1.1, y.2.choose⟩, (endpoint_iff _ _).mp y.2.choose_spec.1⟩
  apply Equiv.ofBijective project
  constructor
  · intro y z heq
    apply Subtype.ext
    obtain ⟨hy, _, hy'⟩ := y.2
    obtain ⟨hz, _, hz'⟩ := z.2
    have e : y.1.1 = z.1.1 := congrArg (fun w => w.1.1) heq
    exact hy'.trans ((endpoint_eq_of_first_eq G hy.symm hz.symm e).trans hz'.symm)
  · rintro ⟨⟨w, h⟩, hw⟩
    exact ⟨⟨linkEndpoint G h.symm, h, (endpoint_iff w h).mpr hw, rfl⟩, Subtype.ext rfl⟩

/-- A degree-eight coloring theorem also applies when each link component has
at most eight vertices. -/
theorem colorable_of_small_link_components [Finite V] (hG : G.CliqueFree 4)
    (hSmall : ∀ v (C : (vertexLink G v).ConnectedComponent), Nat.card C.supp ≤ 8)
    (hDegree : ∀ {W : Type u} [Finite W] (H : SimpleGraph W), H.CliqueFree 4 →
      (∀ w, Nat.card (H.neighborSet w) ≤ 8) → ∃ color, GoodEdgeColoring H color) :
    ∃ color, GoodEdgeColoring G color := by
  let : Finite (LinkVertex G) :=
    inferInstanceAs (Finite (Σ v : V, (vertexLink G v).ConnectedComponent))
  apply (splitByLink_colorable_iff G).mp
  apply hDegree (splitByLink G) (splitByLink_cliqueFree G hG)
  intro x
  rw [Nat.card_congr (splitByLinkNeighbors G x)]
  exact hSmall x.1 x.2

end Erdos151.RootedColoring
