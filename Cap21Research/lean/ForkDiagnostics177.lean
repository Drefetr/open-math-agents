import ForkProfiles
import SharedDiagnostics177
import SharedCorners177

/-! Recheck the old assignments independently of the new polygons. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork
open Erdos151.Adaptive
open Erdos151.GeneralLower.PaidDeletion.DirectBand

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- A zero high support puts a ceiling on the first step and hence
    every initial score. This justifies filtering the sharp search. -/
theorem initial_ceiling {n D L U} (h : joint n D L (tags U))
    (off : (supportMass L U).2 = 0) {y} (hy : y ∈ L) (live : y.2.onSet) :
    Trial.initial y.2.x ≤ 37 := by
  obtain ⟨a,ha,both⟩ := List.any_eq_true.mp h.2.2.2.2.1
  obtain ⟨hit,all⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨pre,e,_⟩ := of_decide_eq_true hit
  apply le_trans (of_decide_eq_true (List.all_eq_true.mp all y hy) live)
  have ga : a.2.gone := Or.inl pre
  have graph : a.2.graph := by simp [Sample.graph,pre]
  have mem : a ∈ withTags L (tags U) := by
    simp [withTags,ha,graph]
  obtain ⟨v,eq⟩ := (of_decide_eq_true (List.all_eq_true.mp h.2.1.2.1 a mem)).1 graph
  have pos := (of_decide_eq_true (List.all_eq_true.mp h.1 a ha)).1
  have low : a.2.e < 12 := by
    by_contra! ge
    let f := fun i : ℕ × Sample => (i.1:ℤ)*(if i.2.gone then high i.2.e else 0)
    have le : f a ≤ (L.map f).sum := by
      apply List.single_le_sum _ _ (List.mem_map_of_mem ha)
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      dsimp only [f,high]
      split_ifs <;> simp
    change (L.map f).sum = 0 at off
    rw [off] at le
    simp [f,ga,high,ge] at le
    omega
  have on : a.2.onSet := Or.inr ga
  simp only [Trial.initial,← e]
  simp [ValidRow,CutRow.d,eq,on,CutRow.excess] at v e
  omega

abbrev Pinned := Branch × ℤ × Profile × Entries

def pinned : List Pinned := [
  (⟨1,1⟩,3264707181610471095600,BandOne177Hosts,BandOne177Entries),
  (⟨1,16⟩,29740810334916477417840,Corner1_16_177Hosts,Corner1_16_177Entries),
  (⟨2,18⟩,1512724849219760450449920,Corner2_18_177Hosts,Corner2_18_177Entries),
  (⟨3,19⟩,673553701368175756151352,Corner3_19_177Hosts,Corner3_19_177Entries),
  (⟨13,24⟩,21429248307221652075360,Corner13_24_177Hosts,Corner13_24_177Entries),
  (⟨20,27⟩,2708605886948536162560,Corner20_27_177Hosts,Corner20_27_177Entries),
  (⟨23,28⟩,135389636354123510949840,Corner23_28_177Hosts,Corner23_28_177Entries),
  (⟨28,28⟩,136777435621043348927264,Corner28_28_177Hosts,Corner28_28_177Entries)]

def fractionalHigh (a : Pinned) :=
  let (_,D,L,U) := a
  let Z := (supportMass L U).2
  let P := ws L fun y => if y.gone then max 0 (y.e-11) else 0
  decide (0 < Z ∧ P = 2*Z ∧ P < D)

def outerPass (ext : Bool) (a : Pinned) :=
  let (b,D,L,U) := a
  decide (∀ w, 0 ≤ forkBalance b ⟨false,false⟩ (.outside w ext) D L U)

theorem pinnedMass177 : pinned.all fractionalHigh = true := by decide +kernel

theorem pinnedOutside177 (ext : Bool) :
    (pinned.filter (outerPass ext)).map Prod.fst = [⟨1,1⟩] := by
  cases ext <;> decide +kernel

theorem pinnedRejected177 {b D L U} (mem : (b,D,L,U) ∈ pinned)
    (c : Branch) (f : Support) (sharp : Bool) : ¬ jointFork c f 177 D L U sharp := by
  intro h
  have bad := List.all_eq_true.mp pinnedMass177 _ mem
  simp only [fractionalHigh,decide_eq_true_eq] at bad
  have ok := h.2.1.2
  unfold Erdos151.PriceCheck.Paired.Live.Fork.passes at ok
  split at ok <;> omega

theorem nestedMass177 : supportMass Nested177Hosts Nested177Entries = (8,0) := by
  decide +kernel

theorem nestedRejected177 (c : Branch) (f : Support) (sharp : Bool) :
    ¬ jointFork c f 177 12 Nested177Hosts Nested177Entries sharp := by
  intro h
  have ok := h.2.1.1
  rw [nestedMass177] at ok
  unfold Erdos151.PriceCheck.Paired.Live.Fork.passes at ok
  split at ok <;> norm_num at ok

#print axioms initial_ceiling
#print axioms pinnedMass177
#print axioms pinnedOutside177
#print axioms pinnedRejected177
#print axioms nestedMass177
#print axioms nestedRejected177
end Erdos151.Cap21.Limit.LiveCell
