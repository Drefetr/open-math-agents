import FourthBounds177
import ThirdGrid177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072


def fourthEnds : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,22⟩,⟨⟨false,false⟩,⟨2,2⟩,31⟩,⟨⟨false,false⟩,⟨3,3⟩,30⟩,⟨⟨false,false⟩,⟨4,4⟩,29⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,27⟩,⟨⟨false,false⟩,⟨6,6⟩,23⟩,⟨⟨false,false⟩,⟨7,7⟩,19⟩,⟨⟨false,false⟩,⟨8,8⟩,13⟩,
  ⟨⟨false,false⟩,⟨9,9⟩,6⟩,⟨⟨false,true⟩,⟨1,1⟩,24⟩,⟨⟨false,true⟩,⟨2,2⟩,30⟩,⟨⟨false,true⟩,⟨3,3⟩,29⟩,
  ⟨⟨false,true⟩,⟨4,4⟩,27⟩,⟨⟨false,true⟩,⟨5,5⟩,26⟩,⟨⟨false,true⟩,⟨6,6⟩,23⟩,⟨⟨false,true⟩,⟨7,7⟩,20⟩,
  ⟨⟨false,true⟩,⟨8,8⟩,15⟩,⟨⟨false,true⟩,⟨9,9⟩,9⟩,⟨⟨false,true⟩,⟨10,10⟩,0⟩,⟨⟨true,false⟩,⟨1,1⟩,21⟩,
  ⟨⟨true,false⟩,⟨1,2⟩,20⟩,⟨⟨true,false⟩,⟨1,3⟩,19⟩,⟨⟨true,false⟩,⟨1,4⟩,16⟩,⟨⟨true,false⟩,⟨1,5⟩,12⟩,
  ⟨⟨true,false⟩,⟨1,6⟩,8⟩,⟨⟨true,false⟩,⟨1,7⟩,2⟩,⟨⟨true,false⟩,⟨2,2⟩,29⟩,⟨⟨true,false⟩,⟨2,3⟩,28⟩,
  ⟨⟨true,false⟩,⟨2,4⟩,25⟩,⟨⟨true,false⟩,⟨2,5⟩,22⟩,⟨⟨true,false⟩,⟨2,6⟩,18⟩,⟨⟨true,false⟩,⟨2,7⟩,14⟩,
  ⟨⟨true,false⟩,⟨2,8⟩,7⟩,⟨⟨true,false⟩,⟨3,3⟩,28⟩,⟨⟨true,false⟩,⟨3,4⟩,27⟩,⟨⟨true,false⟩,⟨3,5⟩,24⟩,
  ⟨⟨true,false⟩,⟨3,6⟩,20⟩,⟨⟨true,false⟩,⟨3,7⟩,15⟩,⟨⟨true,false⟩,⟨3,8⟩,8⟩,⟨⟨true,false⟩,⟨3,9⟩,1⟩,
  ⟨⟨true,false⟩,⟨4,4⟩,27⟩,⟨⟨true,false⟩,⟨4,5⟩,25⟩,⟨⟨true,false⟩,⟨4,6⟩,21⟩,⟨⟨true,false⟩,⟨4,7⟩,16⟩,
  ⟨⟨true,false⟩,⟨4,8⟩,10⟩,⟨⟨true,false⟩,⟨4,9⟩,2⟩,⟨⟨true,false⟩,⟨5,5⟩,25⟩,⟨⟨true,false⟩,⟨5,6⟩,22⟩,
  ⟨⟨true,false⟩,⟨5,7⟩,16⟩,⟨⟨true,false⟩,⟨5,8⟩,11⟩,⟨⟨true,false⟩,⟨5,9⟩,4⟩,⟨⟨true,false⟩,⟨6,6⟩,22⟩,
  ⟨⟨true,false⟩,⟨6,7⟩,18⟩,⟨⟨true,false⟩,⟨6,8⟩,12⟩,⟨⟨true,false⟩,⟨6,9⟩,5⟩,⟨⟨true,false⟩,⟨7,7⟩,18⟩,
  ⟨⟨true,false⟩,⟨7,8⟩,13⟩,⟨⟨true,false⟩,⟨7,9⟩,6⟩,⟨⟨true,false⟩,⟨8,8⟩,13⟩,⟨⟨true,false⟩,⟨8,9⟩,7⟩,
  ⟨⟨true,false⟩,⟨9,9⟩,5⟩,⟨⟨true,false⟩,⟨9,10⟩,0⟩,⟨⟨true,true⟩,⟨1,1⟩,23⟩,⟨⟨true,true⟩,⟨1,2⟩,23⟩,
  ⟨⟨true,true⟩,⟨1,3⟩,20⟩,⟨⟨true,true⟩,⟨1,4⟩,18⟩,⟨⟨true,true⟩,⟨1,5⟩,15⟩,⟨⟨true,true⟩,⟨1,6⟩,12⟩,
  ⟨⟨true,true⟩,⟨1,7⟩,8⟩,⟨⟨true,true⟩,⟨1,8⟩,3⟩,⟨⟨true,true⟩,⟨2,2⟩,29⟩,⟨⟨true,true⟩,⟨2,3⟩,27⟩,
  ⟨⟨true,true⟩,⟨2,4⟩,24⟩,⟨⟨true,true⟩,⟨2,5⟩,20⟩,⟨⟨true,true⟩,⟨2,6⟩,17⟩,⟨⟨true,true⟩,⟨2,7⟩,13⟩,
  ⟨⟨true,true⟩,⟨2,8⟩,8⟩,⟨⟨true,true⟩,⟨2,9⟩,0⟩,⟨⟨true,true⟩,⟨3,3⟩,27⟩,⟨⟨true,true⟩,⟨3,4⟩,25⟩,
  ⟨⟨true,true⟩,⟨3,5⟩,22⟩,⟨⟨true,true⟩,⟨3,6⟩,19⟩,⟨⟨true,true⟩,⟨3,7⟩,14⟩,⟨⟨true,true⟩,⟨3,8⟩,10⟩,
  ⟨⟨true,true⟩,⟨3,9⟩,3⟩,⟨⟨true,true⟩,⟨4,4⟩,25⟩,⟨⟨true,true⟩,⟨4,5⟩,24⟩,⟨⟨true,true⟩,⟨4,6⟩,20⟩,
  ⟨⟨true,true⟩,⟨4,7⟩,16⟩,⟨⟨true,true⟩,⟨4,8⟩,11⟩,⟨⟨true,true⟩,⟨4,9⟩,4⟩,⟨⟨true,true⟩,⟨5,5⟩,24⟩,
  ⟨⟨true,true⟩,⟨5,6⟩,22⟩,⟨⟨true,true⟩,⟨5,7⟩,17⟩,⟨⟨true,true⟩,⟨5,8⟩,12⟩,⟨⟨true,true⟩,⟨5,9⟩,5⟩,
  ⟨⟨true,true⟩,⟨6,6⟩,22⟩,⟨⟨true,true⟩,⟨6,7⟩,19⟩,⟨⟨true,true⟩,⟨6,8⟩,13⟩,⟨⟨true,true⟩,⟨6,9⟩,6⟩,
  ⟨⟨true,true⟩,⟨7,7⟩,19⟩,⟨⟨true,true⟩,⟨7,8⟩,14⟩,⟨⟨true,true⟩,⟨7,9⟩,7⟩,⟨⟨true,true⟩,⟨8,8⟩,14⟩,
  ⟨⟨true,true⟩,⟨8,9⟩,8⟩,⟨⟨true,true⟩,⟨8,10⟩,1⟩,⟨⟨true,true⟩,⟨9,9⟩,8⟩,⟨⟨true,true⟩,⟨9,10⟩,2⟩,
  ⟨⟨true,true⟩,⟨10,10⟩,0⟩]

def fourthTable := thirdTable.filter fun u => blocked.all fun p =>
  decide (p.flags = u.1.1 → p.pair = u.1.2 → u.2 < p.bound)

theorem fourthGrid177 :
    fourthEnds.length = 109 ∧ blocked.length = 92 ∧
    (blocked.all fun p => decide (((p.flags,p.pair),p.bound) ∈ thirdTable)) = true ∧
    (thirdEnds.all fun u =>
      decide (u ∈ fourthEnds) || blocked.any fun p =>
        decide (p.flags = u.flags ∧ p.pair = u.pair ∧
          (p.bound = 0 ∨ (⟨u.flags,u.pair,p.bound-1⟩ : Point) ∈ fourthEnds))) = true := by
  decide +kernel

theorem fourthSize177 :
    fourthTable.Nodup ∧ fourthTable.length = 1867 ∧
    (Fork.choices.map fun f => (fourthTable.filter fun u => u.1.1 == f).length) =
      [209,213,705,740] := by
  exact ⟨thirdSize177.1.filter _,by decide +kernel⟩

theorem fourthLookup177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ fourthTable ↔ ((f,b),X) ∈ thirdTable ∧
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  simp only [fourthTable,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem fourthEndFor177 {f : Support} {b : Branch} {X : ℕ} (ok : ((f,b),X) ∈ fourthTable) :
    ∃ hi, (⟨f,b,hi⟩ : Point) ∈ fourthEnds ∧ X ≤ hi := by
  obtain ⟨old,below⟩ := (fourthLookup177 f b X).mp ok
  obtain ⟨hi,mem,le⟩ := thirdEndFor177 old
  have grid := List.all_eq_true.mp fourthGrid177.2.2.2 _ mem
  rcases Bool.or_eq_true_iff.mp grid with kept|cut
  · exact ⟨_,of_decide_eq_true kept,le⟩
  obtain ⟨p,hp,test⟩ := List.any_eq_true.mp cut
  obtain ⟨hf,hb,zero⟩ := of_decide_eq_true test
  have h := below p hp hf hb
  exact ⟨_,zero.resolve_left (by omega),by omega⟩

#print axioms fourthGrid177
#print axioms fourthSize177
#print axioms fourthLookup177
#print axioms fourthEndFor177
end Erdos151.Cap21.Paired
