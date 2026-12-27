import LayerDual
import Layers177
import LayerBands177
import StageObstruction177

/-! Exact count obstructions at the residual cell. Each admissible pair
    in the stated ranges uses one assignment for the entire price list. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers
open Erdos151.Cap19 (Bounds)

def obstructed (b : Branch) : Bool :=
  decide (b.light ≤ b.broad ∧ b.broad ≤ 32 ∧ b.broad ≤ 18 + 7*b.light)

theorem nodup_branches (k : ℕ) : (branches k).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => List.nodup_range.map ?_,?_⟩
  · intro i i' h
    exact congrArg Branch.light h
  · refine List.Pairwise.imp ?_ (List.nodup_range (n:=k+2))
    intro j j' ne
    apply List.disjoint_iff_ne.mpr
    rintro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Branch.broad eq)

set_option maxRecDepth 8192 in
theorem gridSize177 :
    (branches 35).length = 703 ∧ (branches 35).Nodup ∧
    ((branches 35).filter obstructed).length = 540 := by
  exact ⟨by decide +kernel,nodup_branches 35,by decide +kernel⟩

private theorem supports {lo hi : ℕ} {D : ℤ} {L : Limit.Profile} {U : Entries}
    (h : jointStage 177 D L U true ∧ layerChecks lo hi D L U)
    {b : Branch} (left : lo ≤ b.light) (v : b.light ≤ b.broad) (right : b.broad ≤ hi)
    (sharp : Bool) : jointLayers b 177 D L U sharp :=
  ⟨stageBoth177 h.2.1.le h.1 sharp,h.2.balance left v right⟩

theorem layersSmall177 (sharp : Bool) :
    jointLayers ⟨3,3⟩ 177 10 Layers177Hosts Layers177Entries sharp ∧
    jointLayers ⟨3,4⟩ 177 12 Nested177Hosts Nested177Entries sharp ∧
    jointLayers ⟨2,2⟩ 177 64 Delay177Hosts Delay177Entries sharp :=
  ⟨supports layersWitness177 (by decide) (by decide) (by decide) sharp,
   supports nestedWitness177 (by decide) (by decide) (by decide) sharp,
   supports delayWitness177 (by decide) (by decide) (by decide) sharp⟩

theorem layersProfile177 {b : Branch} (ok : obstructed b) :
    ∃ D L U, ∀ sharp, jointLayers b 177 D L U sharp := by
  obtain ⟨v,maxi,diag⟩ := of_decide_eq_true ok
  by_cases h : b.broad ≤ 18
  · exact ⟨_,_,_,supports bandZeroWitness177 (Nat.zero_le _) v h⟩
  by_cases g : b.broad ≤ 25
  · exact ⟨_,_,_,supports bandOneWitness177 (by omega) v g⟩
  exact ⟨_,_,_,supports bandTwoWitness177 (by omega) v maxi⟩

theorem layerObstruction177 {b : Branch} (ok : obstructed b)
    (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Layers.Fits b (problem 177) a w 94 35 (-20) l := by
  obtain ⟨_,_,_,h⟩ := layersProfile177 ok
  exact layerObstruction a w (h _) l

theorem layerRejects177 (d : PriceCheck.Paired.Live.Layers.Direction) (ok : obstructed d.branch) :
    accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => layerObstruction177 ok _ _ _ (sound h)

/-- The small denominator-10 assignment alone rules out the whole cell,
    including the scalar shortcut. -/
theorem layersCell177 : ¬ Cell (problem 177) 94 35 (-20) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h.branch ⟨3,3⟩ (by unfold Branch.valid; decide)
  exact layerObstruction a w (layersSmall177 _).1 l fit

theorem layersCheck177 (old : List PriceCheck.Paired.Live.Stage.Direction) (ds : List PriceCheck.Paired.Live.Layers.Direction) :
    checkCell (problem 177) old ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => layersCell177 (checkCell_sound ok)

theorem layersNotCovered177 : ¬ PriceCheck.Paired.Live.Layers.Covered (problem 177) := by
  intro h
  exact layersCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem layersCovered178 : PriceCheck.Paired.Live.Layers.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Or.inl (stageCovered178 s k lo hi m bot top)

#print axioms nodup_branches
#print axioms gridSize177
#print axioms layersSmall177
#print axioms layersProfile177
#print axioms layerObstruction177
#print axioms layerRejects177
#print axioms layersCell177
#print axioms layersCheck177
#print axioms layersNotCovered177
#print axioms layersCovered178
end Erdos151.Cap21.Paired
