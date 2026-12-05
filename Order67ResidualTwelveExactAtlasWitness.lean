import Order67ResidualRootGraph
import Order67TenResidueRootedCaseCheck

/-! Kernel-check the witnesses attached to a complete rooted row catalogue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

theorem residual_root_iso_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x : V) : H.degree (e x) = G.degree x := by
  let neighbors : G.neighborSet x ≃ H.neighborSet (e x) :=
    Equiv.subtypeEquiv e.toEquiv (fun _ => e.map_rel_iff.symm)
  rw [← H.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree, Fintype.card_congr neighbors]

abbrev residualTwelveAtlasGraphs (graphs : List (Array Nat)) : List (SimpleGraph (Fin 12)) :=
  graphs.map atlasGraphOfRows

inductive ResidualTwelveAtlasExit (s d : Nat) where
  | degree : ResidualRootLabel s d → ResidualTwelveAtlasExit s d
  | independent : Finset (ResidualRootLabel s d) → ResidualTwelveAtlasExit s d
  | iso : Nat → Array Nat → ResidualTwelveAtlasExit s d

structure ResidualTwelveAtlasRow (s d : Nat) where
  masks : List Nat
  exit : ResidualTwelveAtlasExit s d

private def twelveRootLabelIndex {s d : Nat} : ResidualRootLabel s d → Nat
  | none => 0
  | some (.inl i) => 1 + i.val
  | some (.inr i) => 1 + d + i.val

private def twelveTargetImage {s d : Nat} (images : Array Nat) (i : ResidualRootLabel s d) : Fin 12 :=
  ⟨images[twelveRootLabelIndex i]?.getD 0 % 12, Nat.mod_lt _ (by decide)⟩

def residualTwelveAtlasRowCheck (s d : Nat) (outside neighbors : Array Nat)
    (graphs : List (Array Nat)) (row : ResidualTwelveAtlasRow s d) : Bool :=
  let H := residualRootGraph s d outside neighbors (fun i => row.masks[i]?.getD 0)
  match row.exit with
  | .degree x => decide (H.degree x < d)
  | .independent Q => decide (Hᶜ.IsNClique 4 Q)
  | .iso target images =>
    let B : SimpleGraph (Fin 12) := atlasGraphOfRows (graphs[target]?.getD #[])
    let f : ResidualRootLabel s d → Fin 12 := twelveTargetImage images
    decide (target < graphs.length) &&
      decide (∀ a b, f a = f b → a = b) &&
      decide (∀ x, ∃ a, f a = x) &&
      decide (∀ a b, B.Adj (f a) (f b) ↔ H.Adj a b)

/-- An isomorphism witness is independent of the structural exits used by other rows. -/
theorem residual_twelve_atlas_iso_sound {s d : Nat} (outside neighbors : Array Nat)
    (graphs : List (Array Nat)) (masks : List Nat) (target : Nat) (images : Array Nat)
    (hChecked : residualTwelveAtlasRowCheck s d outside neighbors graphs ⟨masks, .iso target images⟩ = true) :
    ∃ B ∈ residualTwelveAtlasGraphs graphs,
      Nonempty (residualRootGraph s d outside neighbors (fun i => masks[i]?.getD 0) ≃g B) := by
  simp only [residualTwelveAtlasRowCheck, Bool.and_eq_true, decide_eq_true_eq] at hChecked
  obtain ⟨⟨⟨hIndex, hInj⟩, hSurj⟩, hAdj⟩ := hChecked
  let B : SimpleGraph (Fin 12) := atlasGraphOfRows (graphs[target]?.getD #[])
  have hB : B ∈ residualTwelveAtlasGraphs graphs := by
    apply List.mem_map.mpr
    exact ⟨graphs[target], List.getElem_mem hIndex, by simp [B, List.getElem?_eq_getElem hIndex]⟩
  have hi : Function.Injective (twelveTargetImage (s := s) (d := d) images) := fun {_ _} he => hInj _ _ he
  let e := Equiv.ofBijective (twelveTargetImage (s := s) (d := d) images) ⟨hi, hSurj⟩
  exact ⟨B, hB, ⟨⟨e, fun {a b} => hAdj a b⟩⟩⟩

theorem residual_twelve_atlas_row_sound {s d : Nat} (outside neighbors : Array Nat)
    (graphs : List (Array Nat)) (row : ResidualTwelveAtlasRow s d)
    (hChecked : residualTwelveAtlasRowCheck s d outside neighbors graphs row = true) :
    let H := residualRootGraph s d outside neighbors (fun i => row.masks[i]?.getD 0)
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs graphs, Nonempty (H ≃g B) := by
  dsimp only
  intro hMin hInd
  rcases row with ⟨row, exit⟩
  cases exit with
  | degree x =>
    have h := hMin x
    simp only [residualTwelveAtlasRowCheck, decide_eq_true_eq] at hChecked
    exact (Nat.not_lt_of_ge h hChecked).elim
  | independent Q =>
    simp only [residualTwelveAtlasRowCheck, decide_eq_true_eq] at hChecked
    exact (hInd Q hChecked).elim
  | iso target images =>
    exact residual_twelve_atlas_iso_sound outside neighbors graphs row target images hChecked

theorem residual_twelve_atlas_width_sound {s d budget : Nat} {outside neighbors : Array Nat}
    {common touching : Nat} {widths : List Nat} {masks : Nat → Nat}
    (graphs : List (Array Nat)) (rows : List (ResidualTwelveAtlasRow s d)) (catalogue : List (List Nat))
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hWidths : (List.range d).map (fun i => residualRootMaskCard s (masks i)) = widths)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hCoverage : checkWidth s d outside neighbors common touching (inCatalogue d catalogue) widths = true)
    (hRows : rows.map ResidualTwelveAtlasRow.masks = catalogue)
    (hWitnesses : rows.all (residualTwelveAtlasRowCheck s d outside neighbors graphs) = true) :
    let H := residualRootGraph s d outside neighbors masks
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs graphs, Nonempty (H ≃g B) := by
  dsimp only
  intro hMin hInd
  have hMatch := checkWidth_sound model hTables
    (leaf := inCatalogue d catalogue) (by
      intro a b h
      unfold inCatalogue
      congr 1
      exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi)))
    (by rw [hWidths]; exact hCoverage)
  have hm := List.contains_iff_mem.mp hMatch
  rw [← hRows] at hm
  obtain ⟨row, hRow, hMasks⟩ := List.mem_map.mp hm
  have hMaskEq : ∀ i < d, masks i = row.masks[i]?.getD 0 := by
    intro i hi
    rw [hMasks]
    simp [List.getElem?_range hi]
  have hGraph := residual_root_graph_masks_eq (s := s) outside neighbors hMaskEq
  let H := residualRootGraph s d outside neighbors masks
  let J := residualRootGraph s d outside neighbors (fun i => row.masks[i]?.getD 0)
  change H = J at hGraph
  let e : H ≃g J := ⟨Equiv.refl _, fun {a b} => by change J.Adj a b ↔ H.Adj a b; rw [hGraph]⟩
  have hMinJ (x : ResidualRootLabel s d) : d ≤ J.degree x := by
    have he := residual_root_iso_degree e x
    change J.degree x = H.degree x at he
    exact he ▸ hMin x
  have hIndJ : Jᶜ.CliqueFree 4 := by
    rw [← hGraph]
    exact hInd
  obtain ⟨B, hB, ⟨iso⟩⟩ := residual_twelve_atlas_row_sound outside neighbors graphs row
    (List.all_eq_true.mp hWitnesses row hRow) hMinJ hIndJ
  exact ⟨B, hB, ⟨e.trans iso⟩⟩

end Erdos151.Order67
