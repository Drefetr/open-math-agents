import SharedDiagnostics177
import SharedCorners177
import SharedHull

/-! A full-domain obstruction at the residual cell. A single small
    profile suffices for the cell. The polygon gives the wider result. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch branches)
open Erdos151.PriceCheck.Paired.Live.Shared
open Erdos151.Cap19 (Bounds)

set_option maxRecDepth 65536 in
theorem sharedGrid177 :
    (branches 35).length = 703 ∧ (branches 35).Nodup ∧
    ((branches 35).filter region).length = 289 ∧
    ((branches 35).filter fun b => region b && b.light == b.broad).length = 28 := by
  exact ⟨gridSize177.1,gridSize177.2.1,by decide +kernel,by decide +kernel⟩

theorem cornerProfile177 {c : Branch} (hc : c ∈ vertices) :
    ∃ D L U, ∀ sharp, jointShared c 177 D L U sharp := by
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,corner1_1.all⟩
  · exact ⟨_,_,_,corner1_16.all⟩
  · exact ⟨_,_,_,corner2_18.all⟩
  · exact ⟨_,_,_,corner3_19.all⟩
  · exact ⟨_,_,_,corner13_24.all⟩
  · exact ⟨_,_,_,corner20_27.all⟩
  · exact ⟨_,_,_,corner23_28.all⟩
  · exact ⟨_,_,_,corner28_28.all⟩

theorem sharedObstruction177 {b : Branch} (ok : region b)
    (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Shared.Fits b (problem 177) a w 94 35 (-20) l := by
  intro fit
  obtain ⟨_,hc,other⟩ := fits_vertex ok fit
  obtain ⟨_,_,_,h⟩ := cornerProfile177 hc
  exact sharedObstruction a w (h _) l other

theorem sharedRejects177 (d : PriceCheck.Paired.Live.Shared.Direction) (ok : region d.branch) :
    accepts (problem 177) d 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun h => sharedObstruction177 ok _ _ _ (sound h)

/-- Independent of the large corner assignments. -/
theorem sharedCell177 : ¬ Cell (problem 177) 94 35 (-20) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h.branch ⟨3,3⟩ (by unfold Branch.valid; decide)
  exact sharedObstruction a w (nestedDiagonal177 _).1 l fit

theorem sharedCheck177 (old : List PriceCheck.Paired.Live.Stage.Direction)
    (ds : List PriceCheck.Paired.Live.Shared.Direction) :
    checkCell (problem 177) old ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => sharedCell177 (checkCell_sound ok)

theorem sharedNotCovered177 : ¬ PriceCheck.Paired.Live.Shared.Covered (problem 177) := by
  intro h
  exact sharedCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem sharedCovered178 : PriceCheck.Paired.Live.Shared.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Or.inl (stageCovered178 s k lo hi m bot top)

#print axioms sharedGrid177
#print axioms cornerProfile177
#print axioms sharedObstruction177
#print axioms sharedRejects177
#print axioms sharedCell177
#print axioms sharedCheck177
#print axioms sharedNotCovered177
#print axioms sharedCovered178
end Erdos151.Cap21.Paired
