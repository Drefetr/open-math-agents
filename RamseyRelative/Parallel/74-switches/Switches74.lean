import SwitchBare74
import SwitchCap74
import SwitchSelector74
import SwitchMap74
import SwitchContract74

/-! Assemble the layer from either finite selector interface. The same
private graph witnesses all fields and its size does not depend on m. -/
namespace Price58.R6
open Finset Sum
open scoped Classical

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
    {Q : Graph (M ⊕ Fin 3)}

namespace Switches

noncomputable def build (K : Input Q T) : LayerKit Q (Y K) where
  H := graph K
  contact := contact K
  k := k K
  point := inl (K.marker (inr 0))
  tf := tf K
  unique := unique K
  fibres := fibres K
  dominance := strict_dominance K
  cap := cap K
  cover := covers K
  selector := by
    intro U dec G f g dis inside cross link rim links reflect
    refine mapSelector (selector K) G f g dis inside cross link rim ?_ reflect
    rintro x y ⟨a,r⟩
    exact links a x y r
  triangleLeaf := by
    intro U dec G f g dis inside cross
    exact mapTriangle (Q := Q) (H := old K) (triangle K) G f g dis inside cross

end Switches

/-- Direct specialization to an explicit selector produced by Leaves73. -/
noncomputable def layerKit (K : LeafKit Q T) :
    LayerKit Q (Switches.Y (Switches.Input.ofLeaves K)) :=
  Switches.build (Switches.Input.ofLeaves K)

/-- The parameters when starting with the actual selector of 73. The
weaker assembly interface need not specify the value of its base cap. -/
theorem layer_parameters (K : LeafKit Q T) :
    let D := Switches.Input.ofLeaves K
    Fintype.card T + 12 * Fintype.card (M ⊕ Fin 3) + 10 < Switches.b D ∧
    Switches.c D = Switches.b D * K.O.card +
      (Fintype.card (M ⊕ Fin 3) + (Leaves.triangles Q).card - 1) ∧
    (layerKit K).k = Switches.c D + K.O.card * Switches.l D := by
  intro D
  refine ⟨?_,?_,rfl⟩
  · unfold Switches.b
    omega
  · rw [← K.size]
    rfl

/-- On a graph with a triangle, the selector and its extension exist
without an input kit or any signing hypothesis. -/
theorem hasLayerKit (Q : Graph (M ⊕ Fin 3)) (tri : ∃ x y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), Nonempty (LayerKit Q Y) := by
  obtain ⟨T,fin,dec,⟨K⟩⟩ := hasLeafKit Q tri
  exact ⟨_,_,_,⟨layerKit K⟩⟩

/-- Exact component type consumed by the assembly. In particular, the
given contract selector is used, including its original parts and markers. -/
theorem makeLayer : Contracts.MakeLayer := by
  intro h C T fin dec K
  exact ⟨LayerKit.toContract C (Switches.build (Switches.Input.ofContract C K))⟩

/-- Combined 73 and 74 on a supplied core. -/
theorem layerForCore {h : ℕ} (C : Contracts.CoreKit h) : Nonempty (Contracts.LayerKit C) := by
  obtain ⟨Y,fin,dec,⟨L⟩⟩ := hasLayerKit C.Q C.triangle
  exact ⟨LayerKit.toContract C L⟩

end Price58.R6
