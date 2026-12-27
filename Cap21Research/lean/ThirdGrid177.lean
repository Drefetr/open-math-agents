import ThirdBounds177
import SecondGrid177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072


def thirdEnds : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,25⟩,⟨⟨false,false⟩,⟨2,2⟩,34⟩,⟨⟨false,false⟩,⟨3,3⟩,33⟩,⟨⟨false,false⟩,⟨4,4⟩,31⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,29⟩,⟨⟨false,false⟩,⟨6,6⟩,24⟩,⟨⟨false,false⟩,⟨7,7⟩,19⟩,⟨⟨false,false⟩,⟨8,8⟩,13⟩,
  ⟨⟨false,false⟩,⟨9,9⟩,6⟩,⟨⟨false,true⟩,⟨1,1⟩,28⟩,⟨⟨false,true⟩,⟨2,2⟩,35⟩,⟨⟨false,true⟩,⟨3,3⟩,33⟩,
  ⟨⟨false,true⟩,⟨4,4⟩,31⟩,⟨⟨false,true⟩,⟨5,5⟩,29⟩,⟨⟨false,true⟩,⟨6,6⟩,27⟩,⟨⟨false,true⟩,⟨7,7⟩,23⟩,
  ⟨⟨false,true⟩,⟨8,8⟩,17⟩,⟨⟨false,true⟩,⟨9,9⟩,11⟩,⟨⟨false,true⟩,⟨10,10⟩,2⟩,⟨⟨true,false⟩,⟨1,1⟩,23⟩,
  ⟨⟨true,false⟩,⟨1,2⟩,22⟩,⟨⟨true,false⟩,⟨1,3⟩,21⟩,⟨⟨true,false⟩,⟨1,4⟩,18⟩,⟨⟨true,false⟩,⟨1,5⟩,14⟩,
  ⟨⟨true,false⟩,⟨1,6⟩,10⟩,⟨⟨true,false⟩,⟨1,7⟩,3⟩,⟨⟨true,false⟩,⟨2,2⟩,32⟩,⟨⟨true,false⟩,⟨2,3⟩,31⟩,
  ⟨⟨true,false⟩,⟨2,4⟩,29⟩,⟨⟨true,false⟩,⟨2,5⟩,25⟩,⟨⟨true,false⟩,⟨2,6⟩,21⟩,⟨⟨true,false⟩,⟨2,7⟩,15⟩,
  ⟨⟨true,false⟩,⟨2,8⟩,8⟩,⟨⟨true,false⟩,⟨3,3⟩,31⟩,⟨⟨true,false⟩,⟨3,4⟩,30⟩,⟨⟨true,false⟩,⟨3,5⟩,27⟩,
  ⟨⟨true,false⟩,⟨3,6⟩,22⟩,⟨⟨true,false⟩,⟨3,7⟩,16⟩,⟨⟨true,false⟩,⟨3,8⟩,9⟩,⟨⟨true,false⟩,⟨3,9⟩,1⟩,
  ⟨⟨true,false⟩,⟨4,4⟩,30⟩,⟨⟨true,false⟩,⟨4,5⟩,28⟩,⟨⟨true,false⟩,⟨4,6⟩,23⟩,⟨⟨true,false⟩,⟨4,7⟩,17⟩,
  ⟨⟨true,false⟩,⟨4,8⟩,10⟩,⟨⟨true,false⟩,⟨4,9⟩,2⟩,⟨⟨true,false⟩,⟨5,5⟩,28⟩,⟨⟨true,false⟩,⟨5,6⟩,23⟩,
  ⟨⟨true,false⟩,⟨5,7⟩,17⟩,⟨⟨true,false⟩,⟨5,8⟩,11⟩,⟨⟨true,false⟩,⟨5,9⟩,4⟩,⟨⟨true,false⟩,⟨6,6⟩,23⟩,
  ⟨⟨true,false⟩,⟨6,7⟩,18⟩,⟨⟨true,false⟩,⟨6,8⟩,12⟩,⟨⟨true,false⟩,⟨6,9⟩,5⟩,⟨⟨true,false⟩,⟨7,7⟩,18⟩,
  ⟨⟨true,false⟩,⟨7,8⟩,13⟩,⟨⟨true,false⟩,⟨7,9⟩,6⟩,⟨⟨true,false⟩,⟨8,8⟩,13⟩,⟨⟨true,false⟩,⟨8,9⟩,7⟩,
  ⟨⟨true,false⟩,⟨9,9⟩,5⟩,⟨⟨true,false⟩,⟨9,10⟩,0⟩,⟨⟨true,true⟩,⟨1,1⟩,27⟩,⟨⟨true,true⟩,⟨1,2⟩,27⟩,
  ⟨⟨true,true⟩,⟨1,3⟩,25⟩,⟨⟨true,true⟩,⟨1,4⟩,22⟩,⟨⟨true,true⟩,⟨1,5⟩,19⟩,⟨⟨true,true⟩,⟨1,6⟩,15⟩,
  ⟨⟨true,true⟩,⟨1,7⟩,11⟩,⟨⟨true,true⟩,⟨1,8⟩,6⟩,⟨⟨true,true⟩,⟨2,2⟩,33⟩,⟨⟨true,true⟩,⟨2,3⟩,31⟩,
  ⟨⟨true,true⟩,⟨2,4⟩,28⟩,⟨⟨true,true⟩,⟨2,5⟩,24⟩,⟨⟨true,true⟩,⟨2,6⟩,20⟩,⟨⟨true,true⟩,⟨2,7⟩,16⟩,
  ⟨⟨true,true⟩,⟨2,8⟩,11⟩,⟨⟨true,true⟩,⟨2,9⟩,3⟩,⟨⟨true,true⟩,⟨3,3⟩,31⟩,⟨⟨true,true⟩,⟨3,4⟩,30⟩,
  ⟨⟨true,true⟩,⟨3,5⟩,26⟩,⟨⟨true,true⟩,⟨3,6⟩,22⟩,⟨⟨true,true⟩,⟨3,7⟩,18⟩,⟨⟨true,true⟩,⟨3,8⟩,13⟩,
  ⟨⟨true,true⟩,⟨3,9⟩,5⟩,⟨⟨true,true⟩,⟨4,4⟩,30⟩,⟨⟨true,true⟩,⟨4,5⟩,28⟩,⟨⟨true,true⟩,⟨4,6⟩,24⟩,
  ⟨⟨true,true⟩,⟨4,7⟩,19⟩,⟨⟨true,true⟩,⟨4,8⟩,14⟩,⟨⟨true,true⟩,⟨4,9⟩,7⟩,⟨⟨true,true⟩,⟨5,5⟩,28⟩,
  ⟨⟨true,true⟩,⟨5,6⟩,25⟩,⟨⟨true,true⟩,⟨5,7⟩,21⟩,⟨⟨true,true⟩,⟨5,8⟩,15⟩,⟨⟨true,true⟩,⟨5,9⟩,8⟩,
  ⟨⟨true,true⟩,⟨6,6⟩,25⟩,⟨⟨true,true⟩,⟨6,7⟩,22⟩,⟨⟨true,true⟩,⟨6,8⟩,16⟩,⟨⟨true,true⟩,⟨6,9⟩,9⟩,
  ⟨⟨true,true⟩,⟨7,7⟩,22⟩,⟨⟨true,true⟩,⟨7,8⟩,17⟩,⟨⟨true,true⟩,⟨7,9⟩,10⟩,⟨⟨true,true⟩,⟨7,10⟩,0⟩,
  ⟨⟨true,true⟩,⟨8,8⟩,16⟩,⟨⟨true,true⟩,⟨8,9⟩,11⟩,⟨⟨true,true⟩,⟨8,10⟩,2⟩,⟨⟨true,true⟩,⟨9,9⟩,9⟩,
  ⟨⟨true,true⟩,⟨9,10⟩,3⟩,⟨⟨true,true⟩,⟨10,10⟩,2⟩]

def thirdTable := secondTable.filter fun u => blocked.all fun p =>
  decide (p.flags = u.1.1 → p.pair = u.1.2 → u.2 < p.bound)

theorem thirdGrid177 :
    thirdEnds.length = 110 ∧ blocked.length = 56 ∧
    (blocked.all fun p => decide (((p.flags,p.pair),p.bound) ∈ secondTable)) = true ∧
    (secondEnds.all fun u =>
      decide (u ∈ thirdEnds) || blocked.any fun p =>
        decide (p.flags = u.flags ∧ p.pair = u.pair ∧
          (p.bound = 0 ∨ (⟨u.flags,u.pair,p.bound-1⟩ : Point) ∈ thirdEnds))) = true := by
  decide +kernel

theorem thirdSize177 :
    thirdTable.Nodup ∧ thirdTable.length = 2127 ∧
    (Fork.choices.map fun f => (thirdTable.filter fun u => u.1.1 == f).length) =
      [223,246,764,894] := by
  exact ⟨secondSize177.1.filter _,by decide +kernel⟩

theorem thirdLookup177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ thirdTable ↔ ((f,b),X) ∈ secondTable ∧
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  simp only [thirdTable,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem thirdEndFor177 {f : Support} {b : Branch} {X : ℕ} (ok : ((f,b),X) ∈ thirdTable) :
    ∃ hi, (⟨f,b,hi⟩ : Point) ∈ thirdEnds ∧ X ≤ hi := by
  obtain ⟨old,below⟩ := (thirdLookup177 f b X).mp ok
  obtain ⟨hi,mem,le⟩ := endFor177 old
  have grid := List.all_eq_true.mp thirdGrid177.2.2.2 _ mem
  rcases Bool.or_eq_true_iff.mp grid with kept|cut
  · exact ⟨_,of_decide_eq_true kept,le⟩
  obtain ⟨p,hp,test⟩ := List.any_eq_true.mp cut
  obtain ⟨hf,hb,zero⟩ := of_decide_eq_true test
  have h := below p hp hf hb
  exact ⟨_,zero.resolve_left (by omega),by omega⟩

#print axioms thirdGrid177
#print axioms thirdSize177
#print axioms thirdLookup177
#print axioms thirdEndFor177
end Erdos151.Cap21.Paired
