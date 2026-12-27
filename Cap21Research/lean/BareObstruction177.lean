import BareBlocks177
import BareDual
import BareTrial
import BareGenerator
import BareRepair177

/-! Classification and checker obstruction for integer bare crossings
    at the order-177 cell. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support Prices choices)
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support}

/-- Inside the 123 first-host branches the integer crossing condition
    preserves exactly the previous degree-eight region. -/
theorem bareClassification177 (vb : b.valid 35) (region : First.region f b) (sharp : Bool) :
    (∃ h a X D L U, jointBare b f h a X 177 D L U sharp) ↔ retained f b := by
  constructor
  · rintro ⟨h,a,X,D,L,U,ok⟩
    have keep := (eightClassification177 vb region sharp).mp ⟨h,a,D,L,U,ok.1⟩
    simp [retained,region]
    exact not_and_or.mp keep
  · intro keep
    obtain ⟨_,_,_,_,_,profile⟩ := bareProfile177 vb keep
    exact ⟨_,_,_,_,_,_,profile sharp⟩

theorem bareGrid177 :
    (choices.map fun f => ((branches 35).filter (retained f)).length) = [10,10,51,51] ∧
    ((branches 35).filter fun b => choices.any fun f => retained f b).length = 52 ∧
    ∀ b : Branch, b.valid 35 → ∀ f, retained f b →
      ∃ D L U, ∀ sharp, jointBare b f (Fringe.floor b f) (38-Fringe.floor b f) 0 177 D L U sharp := by
  refine ⟨eightGrid177.1,eightGrid177.2.1,?_⟩
  intro b vb f ok
  obtain ⟨_,D,L,U,_,profile⟩ := bareProfile177 vb ok
  exact ⟨D,L,U,profile⟩

/-- Coordinatewise minimum, with one simultaneous witness for H and X. -/
theorem bareMinimum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    IsLeast {p : ℕ × ℕ | ∃ a D L U, jointBare b f p.1 a p.2 177 D L U sharp}
      (Fringe.floor b f,0) := by
  obtain ⟨_,D,L,U,_,profile⟩ := bareProfile177 vb ok
  refine ⟨⟨_,D,L,U,profile sharp⟩,?_⟩
  rintro p ⟨_,_,_,_,witness⟩
  exact ⟨witness.1.1.lower,Nat.zero_le _⟩

theorem bareObstruction177 (vb : b.valid 35) (ok : retained f b)
    (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee : ℤ) (l : Bounds) (c : ℕ) :
    let h := Fringe.floor b f
    ¬ Bare.Fits b f h (38-h) 0 (First.root f) (problem 177)
        o w rate price fee 94 35 (-20) l c := by
  obtain ⟨_,_,_,_,unit,all⟩ := bareProfile177 vb ok
  exact bareObstruction unit (all _)

theorem bareCell177 : ¬ Bare.Cell (problem 177) 94 35 (-20) := by
  intro h
  rw [Bare.Cell,if_neg (by decide)] at h
  let f : Support := ⟨true,false⟩
  obtain ⟨_,_,_,_,_,_,_,fit⟩ := h ⟨3,4⟩ (by unfold Branch.valid; decide)
    f 1 37 (by decide) 0 (Nat.zero_le _) _ (firstCandidate177 f)
  obtain ⟨unit,ok⟩ := dryProfile177 (b:=⟨3,4⟩) (by decide)
  exact bareObstruction unit (ok _) fit

theorem bareCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (ds : List Bare.Direction) :
    Bare.checkCell (problem 177) old first prior eight ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => bareCell177 (Bare.checkCell_sound ok)

theorem bareNotCovered177 : ¬ Bare.Covered (problem 177) := by
  intro h
  exact bareCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem bareCovered178 : Bare.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Bare.inherit_cell (eightCovered178 s k lo hi m bot top)

#print axioms bareClassification177
#print axioms bareGrid177
#print axioms bareMinimum177
#print axioms bareObstruction177
#print axioms bareCell177
#print axioms bareCheck177
#print axioms bareNotCovered177
#print axioms bareCovered178
end Erdos151.Cap21.Paired
