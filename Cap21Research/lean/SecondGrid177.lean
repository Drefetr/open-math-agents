import SecondQuotes
import SpectrumGrid

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072


def secondEnds : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,25⟩,⟨⟨false,false⟩,⟨2,2⟩,34⟩,⟨⟨false,false⟩,⟨3,3⟩,33⟩,⟨⟨false,false⟩,⟨4,4⟩,32⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,29⟩,⟨⟨false,false⟩,⟨6,6⟩,25⟩,⟨⟨false,false⟩,⟨7,7⟩,22⟩,⟨⟨false,false⟩,⟨8,8⟩,17⟩,
  ⟨⟨false,false⟩,⟨9,9⟩,11⟩,⟨⟨false,true⟩,⟨1,1⟩,28⟩,⟨⟨false,true⟩,⟨2,2⟩,35⟩,⟨⟨false,true⟩,⟨3,3⟩,33⟩,
  ⟨⟨false,true⟩,⟨4,4⟩,31⟩,⟨⟨false,true⟩,⟨5,5⟩,29⟩,⟨⟨false,true⟩,⟨6,6⟩,27⟩,⟨⟨false,true⟩,⟨7,7⟩,23⟩,
  ⟨⟨false,true⟩,⟨8,8⟩,17⟩,⟨⟨false,true⟩,⟨9,9⟩,11⟩,⟨⟨false,true⟩,⟨10,10⟩,3⟩,⟨⟨true,false⟩,⟨1,1⟩,23⟩,
  ⟨⟨true,false⟩,⟨1,2⟩,22⟩,⟨⟨true,false⟩,⟨1,3⟩,21⟩,⟨⟨true,false⟩,⟨1,4⟩,18⟩,⟨⟨true,false⟩,⟨1,5⟩,14⟩,
  ⟨⟨true,false⟩,⟨1,6⟩,10⟩,⟨⟨true,false⟩,⟨1,7⟩,6⟩,⟨⟨true,false⟩,⟨1,8⟩,0⟩,⟨⟨true,false⟩,⟨2,2⟩,32⟩,
  ⟨⟨true,false⟩,⟨2,3⟩,31⟩,⟨⟨true,false⟩,⟨2,4⟩,29⟩,⟨⟨true,false⟩,⟨2,5⟩,25⟩,⟨⟨true,false⟩,⟨2,6⟩,21⟩,
  ⟨⟨true,false⟩,⟨2,7⟩,16⟩,⟨⟨true,false⟩,⟨2,8⟩,10⟩,⟨⟨true,false⟩,⟨2,9⟩,4⟩,⟨⟨true,false⟩,⟨3,3⟩,31⟩,
  ⟨⟨true,false⟩,⟨3,4⟩,30⟩,⟨⟨true,false⟩,⟨3,5⟩,27⟩,⟨⟨true,false⟩,⟨3,6⟩,22⟩,⟨⟨true,false⟩,⟨3,7⟩,17⟩,
  ⟨⟨true,false⟩,⟨3,8⟩,12⟩,⟨⟨true,false⟩,⟨3,9⟩,6⟩,⟨⟨true,false⟩,⟨4,4⟩,30⟩,⟨⟨true,false⟩,⟨4,5⟩,28⟩,
  ⟨⟨true,false⟩,⟨4,6⟩,23⟩,⟨⟨true,false⟩,⟨4,7⟩,18⟩,⟨⟨true,false⟩,⟨4,8⟩,13⟩,⟨⟨true,false⟩,⟨4,9⟩,7⟩,
  ⟨⟨true,false⟩,⟨4,10⟩,0⟩,⟨⟨true,false⟩,⟨5,5⟩,28⟩,⟨⟨true,false⟩,⟨5,6⟩,24⟩,⟨⟨true,false⟩,⟨5,7⟩,19⟩,
  ⟨⟨true,false⟩,⟨5,8⟩,15⟩,⟨⟨true,false⟩,⟨5,9⟩,8⟩,⟨⟨true,false⟩,⟨5,10⟩,1⟩,⟨⟨true,false⟩,⟨6,6⟩,24⟩,
  ⟨⟨true,false⟩,⟨6,7⟩,21⟩,⟨⟨true,false⟩,⟨6,8⟩,16⟩,⟨⟨true,false⟩,⟨6,9⟩,9⟩,⟨⟨true,false⟩,⟨6,10⟩,2⟩,
  ⟨⟨true,false⟩,⟨7,7⟩,21⟩,⟨⟨true,false⟩,⟨7,8⟩,16⟩,⟨⟨true,false⟩,⟨7,9⟩,10⟩,⟨⟨true,false⟩,⟨7,10⟩,3⟩,
  ⟨⟨true,false⟩,⟨8,8⟩,16⟩,⟨⟨true,false⟩,⟨8,9⟩,11⟩,⟨⟨true,false⟩,⟨8,10⟩,4⟩,⟨⟨true,false⟩,⟨9,9⟩,10⟩,
  ⟨⟨true,false⟩,⟨9,10⟩,5⟩,⟨⟨true,false⟩,⟨10,10⟩,1⟩,⟨⟨true,true⟩,⟨1,1⟩,27⟩,⟨⟨true,true⟩,⟨1,2⟩,27⟩,
  ⟨⟨true,true⟩,⟨1,3⟩,25⟩,⟨⟨true,true⟩,⟨1,4⟩,22⟩,⟨⟨true,true⟩,⟨1,5⟩,19⟩,⟨⟨true,true⟩,⟨1,6⟩,16⟩,
  ⟨⟨true,true⟩,⟨1,7⟩,12⟩,⟨⟨true,true⟩,⟨1,8⟩,7⟩,⟨⟨true,true⟩,⟨1,9⟩,1⟩,⟨⟨true,true⟩,⟨2,2⟩,33⟩,
  ⟨⟨true,true⟩,⟨2,3⟩,31⟩,⟨⟨true,true⟩,⟨2,4⟩,28⟩,⟨⟨true,true⟩,⟨2,5⟩,24⟩,⟨⟨true,true⟩,⟨2,6⟩,20⟩,
  ⟨⟨true,true⟩,⟨2,7⟩,16⟩,⟨⟨true,true⟩,⟨2,8⟩,11⟩,⟨⟨true,true⟩,⟨2,9⟩,5⟩,⟨⟨true,true⟩,⟨3,3⟩,31⟩,
  ⟨⟨true,true⟩,⟨3,4⟩,30⟩,⟨⟨true,true⟩,⟨3,5⟩,26⟩,⟨⟨true,true⟩,⟨3,6⟩,22⟩,⟨⟨true,true⟩,⟨3,7⟩,18⟩,
  ⟨⟨true,true⟩,⟨3,8⟩,13⟩,⟨⟨true,true⟩,⟨3,9⟩,6⟩,⟨⟨true,true⟩,⟨4,4⟩,30⟩,⟨⟨true,true⟩,⟨4,5⟩,28⟩,
  ⟨⟨true,true⟩,⟨4,6⟩,24⟩,⟨⟨true,true⟩,⟨4,7⟩,19⟩,⟨⟨true,true⟩,⟨4,8⟩,14⟩,⟨⟨true,true⟩,⟨4,9⟩,8⟩,
  ⟨⟨true,true⟩,⟨5,5⟩,28⟩,⟨⟨true,true⟩,⟨5,6⟩,25⟩,⟨⟨true,true⟩,⟨5,7⟩,21⟩,⟨⟨true,true⟩,⟨5,8⟩,15⟩,
  ⟨⟨true,true⟩,⟨5,9⟩,9⟩,⟨⟨true,true⟩,⟨5,10⟩,1⟩,⟨⟨true,true⟩,⟨6,6⟩,25⟩,⟨⟨true,true⟩,⟨6,7⟩,22⟩,
  ⟨⟨true,true⟩,⟨6,8⟩,16⟩,⟨⟨true,true⟩,⟨6,9⟩,10⟩,⟨⟨true,true⟩,⟨6,10⟩,2⟩,⟨⟨true,true⟩,⟨7,7⟩,22⟩,
  ⟨⟨true,true⟩,⟨7,8⟩,17⟩,⟨⟨true,true⟩,⟨7,9⟩,11⟩,⟨⟨true,true⟩,⟨7,10⟩,3⟩,⟨⟨true,true⟩,⟨8,8⟩,17⟩,
  ⟨⟨true,true⟩,⟨8,9⟩,11⟩,⟨⟨true,true⟩,⟨8,10⟩,4⟩,⟨⟨true,true⟩,⟨9,9⟩,10⟩,⟨⟨true,true⟩,⟨9,10⟩,5⟩,
  ⟨⟨true,true⟩,⟨10,10⟩,3⟩]

def secondTable := spectrumTable.filter fun u =>
  decide ((⟨u.1.1,u.1.2,u.2⟩ : Point) ∉ blocked)

theorem secondGrid177 :
    secondEnds.length = 121 ∧ blocked.length = 5 ∧
    (blocked.all fun p => decide (((p.flags,p.pair),p.bound) ∈ spectrumTable)) = true ∧
    (retainedBranches.all fun u =>
      let X := maxCrossing u.1 u.2
      if (⟨u.1,u.2,X⟩ : Point) ∈ blocked then
        decide (X = 0 ∨ (⟨u.1,u.2,X-1⟩ : Point) ∈ secondEnds)
      else decide ((⟨u.1,u.2,X⟩ : Point) ∈ secondEnds)) = true := by
  decide +kernel

theorem secondSize177 :
    secondTable.Nodup ∧ secondTable.length = 2266 ∧
    (Fork.choices.map fun f => (secondTable.filter fun u => u.1.1 == f).length) =
      [237,247,861,921] := by
  exact ⟨spectrumSize177.1.filter _,by decide +kernel⟩

theorem secondLookup177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ secondTable ↔ b.valid 35 ∧ retained f b ∧ X ≤ maxCrossing f b ∧
      (⟨f,b,X⟩ : Point) ∉ blocked := by
  simp [secondTable,spectrumLookup177,and_assoc]

theorem endFor177 {f : Support} {b : Branch} {X : ℕ} (ok : ((f,b),X) ∈ secondTable) :
    ∃ hi, (⟨f,b,hi⟩ : Point) ∈ secondEnds ∧ X ≤ hi := by
  obtain ⟨vb,ret,le,no⟩ := (secondLookup177 f b X).mp ok
  have grid := List.all_eq_true.mp secondGrid177.2.2.2 (f,b) (mem_retained.mpr ⟨vb,ret⟩)
  dsimp only at grid
  split at grid
  · rename_i bad
    have ne : X ≠ maxCrossing f b := by rintro rfl; contradiction
    exact ⟨_,(of_decide_eq_true grid).resolve_left (by omega),by omega⟩
  · exact ⟨_,of_decide_eq_true grid,le⟩

#print axioms secondGrid177
#print axioms secondSize177
#print axioms secondLookup177
#print axioms endFor177
end Erdos151.Cap21.Paired
