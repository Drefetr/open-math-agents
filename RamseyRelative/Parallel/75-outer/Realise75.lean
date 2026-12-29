import Outer75
import Core72
import Switches74

/-! Independent specialization to the actual sender core and switch layer.
This module has no assembly import and no local existence hypotheses. -/

namespace Price58.R6
open Finset Sum Walk Outer75
variable {h : ℕ} {V : Type} [DecidableEq V] [Fintype V]

/-- The construction of 74 exhausts its local type. Thus its copies
satisfy even the all-label inducedness requested by OuterFrame. -/
theorem fullLayer75 (C : Contracts.CoreKit h) :
    ∃ L : Contracts.LayerKit C, ∀ x : L.U, x ∈ univ.map L.e ∪ L.Y := by
  obtain ⟨Y,fin,dec,⟨L⟩⟩ := hasLayerKit C.Q C.triangle
  refine ⟨LayerKit.toContract C L,?_⟩
  rintro (x|y)
  · exact mem_union_left _ (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
  · exact mem_union_right _ (mem_map.mpr ⟨y,mem_univ _,rfl⟩)

/-- Provide a fixed layer before any design or class parameter is selected. -/
theorem frame75 (C : Contracts.CoreKit h) :
    ∃ L : Contracts.LayerKit C, ∀ (V : Type) [DecidableEq V] [Fintype V] (D : Design V h),
      ∃ m₀, ∀ m ≥ m₀, Nonempty (Contracts.OuterFrame D L m) := by
  obtain ⟨L,all⟩ := fullLayer75 C
  refine ⟨L,?_⟩
  intro V dec fin D
  let p : Plan V h := ⟨D,C,L⟩
  exact ⟨p.threshold,fun m hm => ⟨p.frame m hm all⟩⟩

/-- The missing realization from 58, with no cube or rank assumption. -/
theorem realise75 (pos : 0 < h) (D : Design V h) : ∃ m₀, ∀ m ≥ m₀, Realised D m := by
  let C := core72 h pos
  obtain ⟨L⟩ := layerForCore C
  exact outer75 pos D C L

/-- Run and price guarantees for every ranked finite design. -/
theorem achieved75 (pos : 0 < h) (D : Design V h) (rank : Ranked D) :
    ∃ m₀, ∀ m ≥ m₀, Achieved h D.S.card m := by
  let C := core72 h pos
  obtain ⟨L⟩ := layerForCore C
  exact target75 pos D rank C L

/-- One graph per m, with the pair and the star fixed before the choice
of terminal signing and side. -/
theorem unbounded_price75 : ∀ h : ℕ, 0 < h →
    ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m :=
  unbounded_host fun _ pos _ _ D _ _ => realise75 pos D

end Price58.R6
