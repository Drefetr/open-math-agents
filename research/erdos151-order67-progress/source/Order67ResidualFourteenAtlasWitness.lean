import Order67ResidualRootGraph

/-! Check a rooted fourteen-vertex cut's isomorphism to a catalogue entry. -/
namespace Erdos151.Order67

open SimpleGraph

structure ResidualFourteenAtlasWitness where
  masks : List Nat
  target : Nat
  images : Array Nat

abbrev residualFourteenCatalogue (graphs : List (Array Nat)) : List (SimpleGraph (Fin 14)) :=
  graphs.map atlasGraphOfRows

private def rootLabelIndex {s d : Nat} : ResidualRootLabel s d → Nat
  | none => 0
  | some (.inl i) => 1 + i.val
  | some (.inr i) => 1 + d + i.val

private def targetImage {s d : Nat} (images : Array Nat) (i : ResidualRootLabel s d) : Fin 14 :=
  ⟨images[rootLabelIndex i]?.getD 0 % 14, Nat.mod_lt _ (by decide)⟩

def residualFourteenAtlasWitnessCheck (s d : Nat) (outside neighbors : Array Nat)
    (graphs : List (Array Nat)) (w : ResidualFourteenAtlasWitness) : Bool :=
  let B : SimpleGraph (Fin 14) := atlasGraphOfRows (graphs[w.target]?.getD #[])
  let H := residualRootGraph s d outside neighbors (fun i => w.masks[i]?.getD 0)
  let f : ResidualRootLabel s d → Fin 14 := targetImage w.images
  decide (w.target < graphs.length) &&
    decide (∀ a b, f a = f b → a = b) &&
    decide (∀ x, ∃ a, f a = x) &&
    decide (∀ a b, B.Adj (f a) (f b) ↔ H.Adj a b)

theorem residual_fourteen_atlas_witness_sound (s d : Nat) (outside neighbors : Array Nat)
    (graphs : List (Array Nat)) (w : ResidualFourteenAtlasWitness)
    (hChecked : residualFourteenAtlasWitnessCheck s d outside neighbors graphs w = true) :
    ∃ B ∈ residualFourteenCatalogue graphs,
      Nonempty (residualRootGraph s d outside neighbors (fun i => w.masks[i]?.getD 0) ≃g B) := by
  simp only [residualFourteenAtlasWitnessCheck, Bool.and_eq_true, decide_eq_true_eq] at hChecked
  obtain ⟨⟨⟨hIndex, hInj⟩, hSurj⟩, hAdj⟩ := hChecked
  let B : SimpleGraph (Fin 14) := atlasGraphOfRows (graphs[w.target]?.getD #[])
  have hB : B ∈ residualFourteenCatalogue graphs := by
    apply List.mem_map.mpr
    exact ⟨graphs[w.target], List.getElem_mem hIndex, by simp [B, List.getElem?_eq_getElem hIndex]⟩
  have hi : Function.Injective (targetImage (s := s) (d := d) w.images) := fun {_ _} he => hInj _ _ he
  let e := Equiv.ofBijective (targetImage (s := s) (d := d) w.images) ⟨hi, hSurj⟩
  exact ⟨B, hB, ⟨⟨e, fun {a b} => hAdj a b⟩⟩⟩

end Erdos151.Order67
