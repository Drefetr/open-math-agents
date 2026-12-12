import Order67ThirteenHighTwelveCutEnumeration
import Mathlib.Logic.Equiv.Embedding

/-! Cycle witnesses for sorted two-regular bipartite incidence matrices of order ten. -/
namespace Erdos151.Order67.ThreeMarkCycles
open RankTwelveWord
open RankTwelveSupport (columnCount packMasks)

def pairMasks : List Nat := [3,5,6,9,10,12,17,18,20,24]

private def pattern : Nat → Bool × Array Nat
  | 25833571 => (true, #[0,5,1,6,2,7,3,9,4,8])
  | 25958563 => (true, #[3,8,4,9,0,5,1,7,2,6])
  | 25831587 => (false, #[0,5,1,7,3,9,4,8,2,6])
  | 25768099 => (false, #[0,5,1,8,4,9,3,7,2,6])
  | 25830595 => (false, #[0,5,1,6,2,8,4,9,3,7])
  | 25735363 => (false, #[0,5,1,6,2,7,3,9,4,8])
  | 21637411 => (true, #[2,8,4,9,0,5,1,7,3,6])
  | 21573923 => (false, #[0,5,1,8,4,9,2,7,3,6])
  | 21541187 => (false, #[0,5,1,6,3,7,2,9,4,8])
  | 19444099 => (true, #[2,6,3,7,0,5,1,9,4,8])
  | 25766053 => (true, #[0,5,2,6,1,7,3,9,4,8])
  | 25765061 => (false, #[0,5,2,6,1,8,4,9,3,7])
  | 25733317 => (false, #[0,5,2,6,1,7,3,9,4,8])
  | 21571877 => (false, #[0,5,2,9,4,8,1,7,3,6])
  | 19476773 => (true, #[1,8,4,9,0,5,2,7,3,6])
  | 21539141 => (true, #[1,6,3,7,0,5,2,9,4,8])
  | 19444037 => (false, #[0,5,2,7,3,6,1,9,4,8])
  | 25732294 => (true, #[1,5,2,6,0,7,3,9,4,8])
  | 21570854 => (true, #[0,6,3,7,1,5,2,9,4,8])
  | 21539110 => (false, #[0,6,3,7,1,5,2,9,4,8])
  | 19444006 => (false, #[0,6,3,7,2,5,1,9,4,8])
  | 18395462 => (true, #[0,8,4,9,1,5,2,7,3,6])
  | _ => (false,#[])

def pairLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, lo => (pairMasks.filter (fun v => decide (lo ≤ v))).flatMap
    (fun v => (pairLists k v).map (List.cons v))

def step (split : Bool) (i : Fin 10) : Fin 10 :=
  if split && (i.val == 3) then 0 else if split && (i.val == 9) then 4 else i+1

def label (a : Array Nat) (i : Fin 10) : Fin 10 := Fin.ofNat 10 (row a i)

def edge (m : List Nat) (i j : Fin 10) : Bool :=
  if i.val < 5 then decide (5 ≤ j.val) && (m[j.val-5]?.getD 0).testBit i.val
  else decide (j.val < 5) && (m[i.val-5]?.getD 0).testBit j.val

def cycleCheck (m : List Nat) : Bool :=
  let (split,a) := pattern (packMasks m)
  decide ((∀ i j : Fin 10, label a i = label a j → i = j) ∧
    ∀ i : Fin 10, edge m (label a i) (label a (step split i)) = true)

def columnCheck (m : List Nat) : Bool :=
  (List.range 5).all (fun j => columnCount m j == 2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem all_patterns :
    (pairLists 5 0).all (fun m => !columnCheck m || cycleCheck m) = true := by decide +kernel

theorem two_bit_mask_mem_pairMasks : ∀ v : Fin 32, pop13 v = 2 → v.val ∈ pairMasks := by decide +kernel

theorem mem_pairLists (m : List Nat) (lo : Nat) (hm : m.Pairwise (· ≤ ·))
    (hLo : ∀ v ∈ m, lo ≤ v) (hPair : ∀ v ∈ m, v ∈ pairMasks) : m ∈ pairLists m.length lo := by
  induction m generalizing lo with
  | nil => simp [pairLists]
  | cons v vs ih =>
    obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hm
    apply List.mem_flatMap.mpr
    exact ⟨v,List.mem_filter.mpr ⟨hPair v (by simp),decide_eq_true (hLo v (by simp))⟩,
      List.mem_map.mpr ⟨vs,ih v hTail hNext (fun y hy => hPair y (by simp [hy])),rfl⟩⟩

theorem regular_rows_cycle_labels (m : List Nat) (hSize : m.length = 5) (hm : m.Pairwise (· ≤ ·))
    (hPair : ∀ v ∈ m, v ∈ pairMasks) (hCol : ∀ j : Fin 5, columnCount m j = 2) :
    ∃ (split : Bool) (f : Fin 10 ↪ Fin 10), ∀ i, edge m (f i) (f (step split i)) = true := by
  have hMem := mem_pairLists m 0 hm (fun _ _ => Nat.zero_le _) hPair
  rw [hSize] at hMem
  have h := List.all_eq_true.mp all_patterns m hMem
  have hc : columnCheck m = true := List.all_eq_true.mpr (fun j hj =>
    beq_iff_eq.mpr (hCol ⟨j,List.mem_range.mp hj⟩))
  simp only [hc,Bool.not_true,Bool.false_or] at h
  unfold cycleCheck at h
  obtain ⟨hi,he⟩ := of_decide_eq_true h
  exact ⟨_,⟨_,hi⟩,he⟩

#print axioms regular_rows_cycle_labels
end Erdos151.Order67.ThreeMarkCycles
