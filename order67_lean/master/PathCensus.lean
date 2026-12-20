import order67_lean.master.PathLogic
import order67_lean.master.PathRows

namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41
open scoped Classical
variable {L : Graph I} {d : Nat}

theorem index_ok : ∀ i j : I, 0 < i → i < j → index i j < 15 ∧
    ∀ a b : I, 0 < a → a < b → index i j = index a b → i = a ∧ j = b :=
  by decide +kernel

def pack (L : Graph I) [∀ i j, Decidable (L.adj i j)] : Nat :=
  union pairs fun (i,j) => if 0 < i ∧ L.adj i j then 2^index i j else 0

theorem reads [∀ i j, Decidable (L.adj i j)] {i j : I} (lo : 0 < i) (lt : i < j) :
    (pack L % 2^15).testBit (index i j) = true ↔ L.adj i j := by
  simp only [Nat.testBit_mod_two_pow, (index_ok i j lo lt).1,decide_true,Bool.true_and]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,in',t⟩ := union_iff.mp h
    have ab : a < b := by simpa [pairs,all] using in'
    change (if 0 < a ∧ L.adj a b then 2^index a b else 0 : Nat).testBit (index i j) = true at t
    by_cases hi : 0 < a ∧ L.adj a b
    · rw [if_pos hi] at t
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at t
      obtain ⟨rfl,rfl⟩ := (index_ok i j lo lt).2 a b hi.1 ab t.symm
      exact hi.2
    rw [if_neg hi] at t
    simp at t
  intro e
  exact union_iff.mpr ⟨(i,j),by simp [pairs,all,lt],by simp [e,lo]⟩

def Profile (L : Graph I) (d : Nat) : Prop :=
  ∀ j : I, 0 < j → (L.adj 0 j ↔ j.val ≤ d)

private theorem encode (_bound : d ≤ 6) (row : Profile L d) :
    ∃ w, w < 32768 ∧ Encodes L (2^d-1) w := by
  letI : ∀ i j, Decidable (L.adj i j) := fun _ _ => Classical.propDecidable _
  let w := pack L % 2^15
  have sm : w < 2^15 := Nat.mod_lt _ (by decide)
  refine ⟨w,sm,?_⟩
  have eq {i j : I} (lt : i < j) :
      (entry (2^d-1) i j).testBit w = true ↔ L.adj i j := by
    have pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    have nz : j ≠ 0 := fun h => Nat.ne_of_lt pos (congrArg Fin.val h.symm)
    by_cases z : i = 0
    · subst i
      simp only [entry,if_neg (Ne.symm nz),↓reduceIte,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,row j lt]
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
  have swap : entry (2^d-1) i j = entry (2^d-1) j i := by
    have ne : i ≠ 0 := fun h => (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) a)) (congrArg Fin.val h)
    simp [entry,Fin.ne_of_lt ji,Fin.ne_of_lt ji |>.symm,ji,show ¬i < j from Nat.not_lt_of_ge (Nat.le_of_lt a),ne]
  rw [swap,eq ji]
  exact ⟨fun h => L.symm h,fun h => L.symm h⟩


theorem certify (k4 : K4Free L) (bound : d ≤ 6) (row : Profile L d) (mark : Bool)
    (need : mark = true → 0 < d) :
    ∃ p, head p 0 = (if mark then 1 else 0) ∧ Valid L p := by
  obtain ⟨w,sm,e⟩ := encode bound row
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  cases mark
  · rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checked e k4 sm checked00
    · exact checked e k4 sm checked01
    · exact checked e k4 sm checked02
    · exact checked e k4 sm checked03
    · exact checked e k4 sm checked04
    · exact checked e k4 sm checked05
    · exact checked e k4 sm checked06
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Nat.lt_irrefl _ (need rfl)).elim
  · exact checked e k4 sm checked11
  · exact checked e k4 sm checked12
  · exact checked e k4 sm checked13
  · exact checked e k4 sm checked14
  · exact checked e k4 sm checked15
  · exact checked e k4 sm checked16

end Erdos151.Order67.Master.Heads

