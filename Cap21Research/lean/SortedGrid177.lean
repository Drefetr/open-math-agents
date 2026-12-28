import SortedBounds177
import SixthRanges177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072


def sortedEnds : List Point := [
  ⟨⟨false,false⟩,⟨1,1⟩,8⟩,⟨⟨false,false⟩,⟨2,2⟩,19⟩,⟨⟨false,false⟩,⟨3,3⟩,20⟩,⟨⟨false,false⟩,⟨4,4⟩,17⟩,
  ⟨⟨false,false⟩,⟨5,5⟩,15⟩,⟨⟨false,false⟩,⟨6,6⟩,10⟩,⟨⟨false,false⟩,⟨7,7⟩,5⟩,⟨⟨false,true⟩,⟨1,1⟩,2⟩,
  ⟨⟨false,true⟩,⟨2,2⟩,12⟩,⟨⟨false,true⟩,⟨3,3⟩,11⟩,⟨⟨false,true⟩,⟨4,4⟩,7⟩,⟨⟨false,true⟩,⟨5,5⟩,4⟩,
  ⟨⟨false,true⟩,⟨6,6⟩,0⟩,⟨⟨true,false⟩,⟨1,1⟩,6⟩,⟨⟨true,false⟩,⟨1,2⟩,6⟩,⟨⟨true,false⟩,⟨1,3⟩,4⟩,
  ⟨⟨true,false⟩,⟨1,4⟩,0⟩,⟨⟨true,false⟩,⟨2,2⟩,18⟩,⟨⟨true,false⟩,⟨2,3⟩,18⟩,⟨⟨true,false⟩,⟨2,4⟩,15⟩,
  ⟨⟨true,false⟩,⟨2,5⟩,12⟩,⟨⟨true,false⟩,⟨2,6⟩,6⟩,⟨⟨true,false⟩,⟨3,3⟩,18⟩,⟨⟨true,false⟩,⟨3,4⟩,16⟩,
  ⟨⟨true,false⟩,⟨3,5⟩,14⟩,⟨⟨true,false⟩,⟨3,6⟩,6⟩,⟨⟨true,false⟩,⟨3,7⟩,0⟩,⟨⟨true,false⟩,⟨4,4⟩,16⟩,
  ⟨⟨true,false⟩,⟨4,5⟩,15⟩,⟨⟨true,false⟩,⟨4,6⟩,8⟩,⟨⟨true,false⟩,⟨4,7⟩,1⟩,⟨⟨true,false⟩,⟨5,5⟩,15⟩,
  ⟨⟨true,false⟩,⟨5,6⟩,9⟩,⟨⟨true,false⟩,⟨5,7⟩,2⟩,⟨⟨true,false⟩,⟨6,6⟩,9⟩,⟨⟨true,false⟩,⟨6,7⟩,4⟩,
  ⟨⟨true,false⟩,⟨7,7⟩,4⟩,⟨⟨true,true⟩,⟨1,1⟩,1⟩,⟨⟨true,true⟩,⟨1,2⟩,0⟩,⟨⟨true,true⟩,⟨2,2⟩,10⟩,
  ⟨⟨true,true⟩,⟨2,3⟩,8⟩,⟨⟨true,true⟩,⟨2,4⟩,3⟩,⟨⟨true,true⟩,⟨3,3⟩,8⟩,⟨⟨true,true⟩,⟨3,4⟩,5⟩,
  ⟨⟨true,true⟩,⟨3,5⟩,0⟩,⟨⟨true,true⟩,⟨4,4⟩,5⟩,⟨⟨true,true⟩,⟨4,5⟩,2⟩,⟨⟨true,true⟩,⟨5,5⟩,2⟩]

def sortedRows (p : Point) :=
  (List.range (p.bound + 1)).map fun x => ((p.flags,p.pair),x)

def sortedTable := sortedEnds.flatMap sortedRows

theorem sortedIntervals177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ sortedTable ↔ ∃ hi, (⟨f,b,hi⟩ : Point) ∈ sortedEnds ∧ X ≤ hi := by
  simp only [sortedTable,sortedRows,List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨j,p,m⟩,mem,u,le,eq⟩
    change ((j,p),u) = ((f,b),X) at eq
    cases eq
    exact ⟨m,mem,le⟩
  · rintro ⟨hi,mem,le⟩
    exact ⟨_,mem,_,le,rfl⟩

theorem sortedGrid177 :
    sortedEnds.length = 48 ∧ blocked.length = 107 ∧
    (branchKeys177 sortedEnds).Nodup ∧
    (sortedEnds.all fun p => (sixthEnds.any fun u =>
      decide (p.flags = u.flags ∧ p.pair = u.pair ∧ p.bound ≤ u.bound)) &&
      blocked.all fun v => decide (v.flags = p.flags → v.pair = p.pair → p.bound < v.bound)) = true ∧
    (sixthEnds.all fun u => blocked.any fun p =>
      decide (p.flags = u.flags ∧ p.pair = u.pair ∧ p.bound ≤ u.bound ∧
        (p.bound = 0 ∨ (⟨u.flags,u.pair,p.bound-1⟩ : Point) ∈ sortedEnds))) = true := by
  decide +kernel

theorem sortedSize177 :
    sortedTable.Nodup ∧ sortedTable.length = 444 ∧
    (Fork.choices.map fun f => (sortedTable.filter fun u => u.1.1 == f).length) =
      [101,42,246,55] := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro p _
      exact List.nodup_range.map (fun _ _ e => congrArg Prod.snd e)
    · have keys := List.nodup_iff_pairwise_ne.mp sortedGrid177.2.2.1
      rw [branchKeys177,List.pairwise_map] at keys
      apply keys.imp
      intro t u ne
      apply List.disjoint_iff_ne.mpr
      intro v hv w hw eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact ne (congrArg Prod.fst eq)
  · decide +kernel

theorem sortedLookup177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ sortedTable ↔ ((f,b),X) ∈ sixthTable ∧
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  rw [sortedIntervals177,sixthIntervals177]
  constructor
  · rintro ⟨hi,mem,le⟩
    obtain ⟨prev,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sortedGrid177.2.2.2.1 _ mem)
    obtain ⟨⟨i,j,t⟩,ok,valid⟩ := List.any_eq_true.mp prev
    obtain ⟨e,h,ub⟩ := of_decide_eq_true valid
    change f = i at e
    change b = j at h
    subst i j
    exact ⟨⟨t,ok,le.trans ub⟩,fun p hp hf hb =>
      lt_of_le_of_lt le (of_decide_eq_true (List.all_eq_true.mp all p hp) hf hb)⟩
  · rintro ⟨⟨hi,mem,_⟩,below⟩
    obtain ⟨p,hp,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp sortedGrid177.2.2.2.2 _ mem)
    obtain ⟨hf,hb,_,zero⟩ := of_decide_eq_true test
    have h := below p hp hf hb
    exact ⟨_,zero.resolve_left (by omega),by omega⟩

theorem sortedEndFor177 {f : Support} {b : Branch} {X : ℕ} (ok : ((f,b),X) ∈ sortedTable) :
    ∃ hi, (⟨f,b,hi⟩ : Point) ∈ sortedEnds ∧ X ≤ hi := (sortedIntervals177 _ _ _).mp ok

#print axioms sortedGrid177
#print axioms sortedSize177
#print axioms sortedIntervals177
#print axioms sortedLookup177
end Erdos151.Cap21.Paired
