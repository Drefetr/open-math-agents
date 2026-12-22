import Order67ResidualTwelveExactAtlasPhysical

/-! Assemble exact-width certificates for one pair of rooted sides. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

abbrev ResidualTwelveExactProfileCovered (s d : Nat) (outside neighbors : Array Nat) (widths : List Nat) : Prop :=
  ∀ {budget : Nat} {masks : Nat → Nat},
    ResidualRootCutModel s d outside neighbors budget masks →
    (List.range d).map (fun i => residualRootMaskCard s (masks i)) = widths →
    let H := residualRootGraph s d outside neighbors masks
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B)

abbrev ResidualTwelveExactPairCovered (s d : Nat) (outside neighbors : Array Nat) : Prop :=
  ∀ masks : Nat → Nat,
    let budget := residualRootEdgeBudget s d outside neighbors 26
    let H := residualRootGraph s d outside neighbors masks
    ResidualRootCutModel s d outside neighbors budget masks →
    ResidualRootPairWidthBound s d neighbors masks →
    ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum = budget →
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B)

theorem residual_twelve_exact_pair_of_profiles {s d : Nat} {outside neighbors : Array Nat}
    {profiles : List (List Nat)}
    (hProfiles : exactWidths s d neighbors (residualRootEdgeBudget s d outside neighbors 26) = profiles)
    (hCovered : ∀ w ∈ profiles, ResidualTwelveExactProfileCovered s d outside neighbors w) :
    ResidualTwelveExactPairCovered s d outside neighbors := by
  intro masks
  dsimp only
  intro model hPair hExact
  let widths := (List.range d).map fun i => residualRootMaskCard s (masks i)
  have hMem : widths ∈ exactWidths s d neighbors (residualRootEdgeBudget s d outside neighbors 26) := by
    apply List.mem_filter.mpr
    exact ⟨residual_root_model_widths_mem model hPair, by simp [widths, hExact]⟩
  rw [hProfiles] at hMem
  exact hCovered widths hMem model rfl

end Erdos151.Order67
