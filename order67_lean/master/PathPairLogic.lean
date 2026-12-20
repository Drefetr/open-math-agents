import order67_lean.master.PathCensus
import order67_lean.master.PathDual

namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41
open scoped Classical
variable {L : Graph I} {w d : Nat}

def PairProfile (L : Graph I) (d : Nat) : Prop :=
  ∀ j : I, 0 < j → (L.adj 0 j ↔ 2 ≤ j.val ∧ j.val ≤ d+1)

theorem encodePair (row : PairProfile L d) :
    ∃ w, w < 32768 ∧ Encodes L ((2^d-1) <<< 1) w := by
  letI : ∀ i j, Decidable (L.adj i j) := fun _ _ => Classical.propDecidable _
  let w := pack L % 2^15
  have sm : w < 2^15 := Nat.mod_lt _ (by decide)
  refine ⟨w,sm,?_⟩
  have eq {i j : I} (lt : i < j) :
      (entry ((2^d-1) <<< 1) i j).testBit w = true ↔ L.adj i j := by
    have pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    have nz : j ≠ 0 := fun h => Nat.ne_of_lt pos (congrArg Fin.val h.symm)
    by_cases z : i = 0
    · subst i
      simp only [entry,if_neg (Ne.symm nz),↓reduceIte,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,row j lt]
      split <;> first | omega | simp [big_bit (w := w) sm] <;> omega
    have pi : 0 < i := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    have h := (index_ok i j pi lt).1
    simp only [entry,Fin.ne_of_lt lt,z,nz,lt,if_true,if_false,plane_iff,sm,true_and]
    exact reads pi lt
  intro i j
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · exact eq a
  · have e := Fin.ext a
    subst j
    simp [entry,L.loopless]
  have ji : j < i := a
  have swap : entry ((2^d-1) <<< 1) i j = entry ((2^d-1) <<< 1) j i := by
    have ne : i ≠ 0 := fun h => (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) a)) (congrArg Fin.val h)
    simp [entry,Fin.ne_of_lt ji,Fin.ne_of_lt ji |>.symm,ji,show ¬i < j from Nat.not_lt_of_ge (Nat.le_of_lt a),ne]
  rw [swap,eq ji]
  exact ⟨fun h => L.symm h,fun h => L.symm h⟩



theorem checkedPair {ps : List Nat} {inside : Bool} (enc : Encodes L d w) (k4 : K4Free L)
    (small : w < 32768) (edge : inside = true → L.adj 1 2) (ok : dualCheck d inside ps = true) :
    ∃ p, request inside p = true ∧ Valid L p := by
  have r := big_bit small
  have side : (if inside then big ^^^ entry d 1 2 else 0).testBit w = false := by
    cases inside
    · simp
    simp only [if_true,Nat.testBit_xor,big_bit small,(enc 1 2).mpr (edge rfl)]
    rfl
  rw [show big = _ from beq_iff_eq.mp ok,Nat.testBit_or,Nat.testBit_or,side,notfour enc k4,
    Bool.false_or,Bool.false_or] at r
  obtain ⟨p,_,hp⟩ := union_iff.mp r
  split at hp
  · rename_i pt
    simp only [Nat.testBit_xor,big_bit small,Nat.testBit_or] at hp
    exact ⟨p,pt,accept enc small hp⟩
  simp at hp
end Erdos151.Order67.Master.Heads
