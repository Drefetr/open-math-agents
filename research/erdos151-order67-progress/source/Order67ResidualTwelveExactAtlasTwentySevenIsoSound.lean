import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenPhysical
import Order67FourFiveEighteenEdge49Far27Replay

/-! Transfer the lightweight literal checks to rooted graph witnesses. -/

/- Transfer the lightweight witness checks to the existing graph-side replay API. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven

open SimpleGraph

private def labelIndex {s d : Nat} : ResidualRootLabel s d → Nat
  | none => 0
  | some (.inl i) => 1 + i.val
  | some (.inr j) => 1 + d + j.val

private def labelView {s d : Nat} : ResidualRootLabel s d → CutVertex
  | none => .root
  | some (.inl i) => .near i.val
  | some (.inr j) => .far j.val

private theorem label_index_lt {s d : Nat} (hOrder : 1 + d + s = 12) (a : ResidualRootLabel s d) :
    labelIndex a < 12 := by
  rcases a with _ | (i | j)
  · change 0 < 12
    decide
  · simp only [labelIndex]
    have hi := i.isLt
    omega
  · simp only [labelIndex]
    have hj := j.isLt
    omega

private theorem label_index_injective {s d : Nat} : Function.Injective (labelIndex (s := s) (d := d)) := by
  intro a b he
  rcases a with _ | (a | a) <;> rcases b with _ | (b | b)
  <;> simp only [labelIndex, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at he ⊢
  <;> first | rfl | omega

private theorem decode_index {s d : Nat} (a : ResidualRootLabel s d) :
    decodeCutVertex d (labelIndex a) = labelView a := by
  rcases a with _ | (i | j)
  · rfl
  · have hiLt := i.isLt
    have hi : 1 + i.val ≤ d := by omega
    simp [decodeCutVertex, labelIndex, labelView, hi]
  · have hj : ¬ 1 + d + j.val ≤ d := by omega
    simp [decodeCutVertex, labelIndex, labelView, hj]

private theorem cut_adj_iff {s d : Nat} (outside near : Array Nat) (masks : Nat → Nat)
    (a b : ResidualRootLabel s d) :
    cutVertexAdjacent outside near masks (decodeCutVertex d (labelIndex a))
      (decodeCutVertex d (labelIndex b)) = true ↔ (residualRootGraph s d outside near masks).Adj a b := by
  rw [decode_index, decode_index]
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
  <;> first
  | exact residualRootAdj_iff near _ _
  | exact residualRootOutsideAdj_iff outside _ _
  | rfl
  | simp [cutVertexAdjacent, labelView, residualRootGraph, residualRootGraphAdj]

/-- Interpret a witness in the existing rooted atlas replay. -/
def IsoWitness.toAtlasRow (s d : Nat) (w : IsoWitness) : ResidualTwelveAtlasRow s d :=
  ⟨w.masks, .iso w.target w.image⟩

theorem iso_check_atlas_row_sound {s d : Nat} {outside near : Array Nat} {catalogue : List (Array Nat)}
    {w : IsoWitness} (h : isoCheck s d outside near catalogue w = true) :
    residualTwelveAtlasRowCheck s d outside near catalogue (w.toAtlasRow s d) = true := by
  obtain ⟨⟨hOrder, hTarget⟩, hEntries⟩ := iso_check_of_true h
  let f (a : ResidualRootLabel s d) : Fin 12 :=
    ⟨targetIndex w.image (labelIndex a), Nat.mod_lt _ (by decide)⟩
  have hInjective : Function.Injective f := by
    intro a b he
    rcases (hEntries _ _ (label_index_lt hOrder a) (label_index_lt hOrder b)).1 with hi | hi
    · exact label_index_injective hi
    · exact (hi (congrArg Fin.val he)).elim
  have hCard : Fintype.card (ResidualRootLabel s d) = Fintype.card (Fin 12) := by
    simp [ResidualRootLabel]
    omega
  have hSurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInjective, hCard⟩).2
  let masks := fun i : Nat => w.masks[i]?.getD 0
  let B : SimpleGraph (Fin 12) := atlasGraphOfRows (catalogue[w.target]?.getD #[])
  have hAdj (a b : ResidualRootLabel s d) :
      B.Adj (f a) (f b) ↔ (residualRootGraph s d outside near masks).Adj a b := by
    have he := (hEntries _ _ (label_index_lt hOrder a) (label_index_lt hOrder b)).2
    refine (residualRootAdj_iff (catalogue[w.target]?.getD #[]) (f a) (f b)).symm.trans ?_
    exact (Iff.of_eq (congrArg (fun v : Bool => v = true) he)).trans (cut_adj_iff outside near masks a b)
  change (decide (w.target < catalogue.length) &&
    decide (∀ a b, f a = f b → a = b) && decide (∀ x, ∃ a, f a = x) &&
    decide (∀ a b, B.Adj (f a) (f b) ↔ (residualRootGraph s d outside near masks).Adj a b)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hTarget, fun _ _ he => hInjective he⟩, hSurj⟩, hAdj⟩

theorem iso_checks_atlas_rows_sound {s d : Nat} {outside near : Array Nat} {catalogue : List (Array Nat)}
    {witnesses : Array IsoWitness} (h : witnesses.all (isoCheck s d outside near catalogue) = true) :
    (witnesses.map (IsoWitness.toAtlasRow s d)).all (residualTwelveAtlasRowCheck s d outside near catalogue) = true := by
  apply Array.all_eq_true'.mpr
  intro row hr
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp hr
  exact iso_check_atlas_row_sound (Array.all_eq_true'.mp h w hw)

theorem width_options_check_sound {s : Nat} {outside : Array Nat} {options : Array (List Nat)}
    (h : widthOptionsCheck s outside options = true) : ResidualRootWidthOptionsValid s outside options := by
  intro w
  change options[w.val]?.getD [] = widthMasks s outside w.val
  exact of_decide_eq_true (List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt))

end Erdos151.Order67.ResidualTwelveTwentySeven


/- Connect the literal exterior rows to the existing crossing replay labels. -/
namespace Erdos151.Order67.ResidualTwelveTwentySeven

theorem iso_target_rows_eq : IsoTargets.rows = eighteenEdge49Far27Labels := by
  decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven
