import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveEightTenComponentEnumeration

/-! The finite profile locator recovers the component and offset of each flattened label. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

theorem eight_ten_locate_sigma_label {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (c : Fin k) (i : Fin (size c)) (start : ℕ) :
    eightTenComponentLocateFrom start (List.ofFn (fun j => (size j,cycle j)))
      (finSigmaFinEquiv (n := size) ⟨c,i⟩).val =
      some ⟨start + c.val,size c,cycle c,i.val⟩ := by
  induction k generalizing start with
  | zero => exact c.elim0
  | succ k ih =>
    revert i
    refine Fin.cases ?_ (fun a => ?_) c
    · intro i
      rw [component_block_offset, List.ofFn_succ]
      simp [eightTenComponentLocateFrom, i.isLt]
    · intro i
      let size' : Fin k → ℕ := fun j => size j.succ
      let cycle' : Fin k → Bool := fun j => cycle j.succ
      let v := (finSigmaFinEquiv (n := size') ⟨a,i⟩).val
      have hv : (finSigmaFinEquiv (n := size) ⟨a.succ,i⟩).val = size 0 + v := by
        change (finSigmaFinEquiv (n := size) ⟨a.succ,i⟩).val =
          size 0 + (finSigmaFinEquiv (n := size') ⟨a,i⟩).val
        rw [component_block_offset size cycle,component_block_offset size' cycle']
        simp only [Fin.val_succ,List.ofFn_succ,List.take_succ_cons,List.map_cons,List.sum_cons,add_assoc]
        rfl
      rw [List.ofFn_succ,hv]
      change (if size 0 + v < size 0 then some ⟨start,size 0,cycle 0,size 0 + v⟩
        else eightTenComponentLocateFrom (start+1) (List.ofFn (fun j => (size' j,cycle' j)))
          (size 0 + v - size 0)) = _
      rw [if_neg (by omega),Nat.add_sub_cancel_left]
      have h := ih size' cycle' a i (start+1)
      change eightTenComponentLocateFrom (start+1) (List.ofFn (fun j => (size' j,cycle' j))) v =
        some ⟨start + a.succ.val,size a.succ,cycle a.succ,i.val⟩
      simpa only [v,size',cycle',Fin.val_succ,add_assoc,Nat.add_comm 1 a.val] using h

#print axioms eight_ten_locate_sigma_label
end Erdos151.Order67.RankTwelveCrossing
