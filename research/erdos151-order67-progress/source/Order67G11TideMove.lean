import Order67G11TideBank
import Order67G11TideChoices

/-! A single move can certify several possible choices of the deleted
vertex. It uses lower bounds for its excess, bare shortfall and price. -/
namespace Erdos151.Order67.G11Core.Tide

structure Move where
  q : Nat
  y : Nat
  price : Nat
  links : Nat
  deriving Inhabited

def Move.backs (m : Move) (q y : Nat) : Bool :=
  decide (m.q ≤ q ∧ m.y ≤ y ∧ m.price ≤ 36-4*y+2*q)

/-- Each loss range is indexed by its lower endpoint. -/
def slot : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | _ => 6

def Move.target (m : Move) (p : Cell) (a b z : Nat) : Cell :=
  ⟨p.i+1,max 21 (p.t-b),p.T-a,8,p.E-z,p.U,p.D+5-2*m.y,p.v-m.price⟩

def Move.check (m : Move) (B : Bank) (p : Cell) (r : Nat) : Bool :=
  decide (p.v ≤ m.price+4*triangle (p.i+1)) &&
    (ranges m.q).all fun s =>
      let a := s.1
      let b := s.2.1
      let z := s.2.2
      if r+1 ≤ b ∧ a+21 ≤ p.T ∧ z+8 ≤ p.E then
        B.hit ((m.links >>> (20*slot a)) &&& 1048575) (m.target p a b z)
      else true

private theorem ranges_mono {q' q a b z : Nat} (lt : q' ≤ q) (mem : (a,b,z) ∈ ranges q) :
    ∃ z', (a,b,z') ∈ ranges q' ∧ z' ≤ z := by
  simp only [ranges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact ⟨8+2*q',by simp [ranges],by omega⟩
  · exact ⟨14+2*q',by simp [ranges],by omega⟩
  · exact ⟨18+2*q',by simp [ranges],by omega⟩
  · exact ⟨14+2*q',by simp [ranges],by omega⟩
  · exact ⟨8+2*q',by simp [ranges],by omega⟩
  · exact ⟨8+q',by simp [ranges],by omega⟩
  · exact ⟨8,by simp [ranges],Nat.le_refl _⟩

theorem Move.step {m : Move} {B : Bank} {p : Cell} {r q y : Nat}
    (sound : B.Sound) (check : m.check B p r = true) (backs : m.backs q y = true) :
    Step p q y r := by
  obtain ⟨mq,my,price⟩ := of_decide_eq_true backs
  obtain ⟨endpt,all⟩ := Bool.and_eq_true_iff.mp check
  have last := of_decide_eq_true endpt
  refine ⟨by omega,?_⟩
  intro a b z mem rlo size energy
  obtain ⟨z',mem',le⟩ := ranges_mono mq mem
  have hit := List.all_eq_true.mp all _ mem'
  dsimp only at hit
  rw [if_pos (show r+1 ≤ b ∧ a+21 ≤ p.T ∧ z'+8 ≤ p.E from ⟨rlo,size,by omega⟩)] at hit
  have lower : Paid (m.target p a b z') := Bank.paid_of_hit sound hit
  intro u' t' e' d' v'
  exact Paid.weaken (p' := child p q y a b z) lower rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.sub_le_sub_left le _) (Nat.le_refl _) (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 my) _)
    (Nat.sub_le_sub_left price _)

def sweep (B : Bank) (p : Cell) (w : Choice) (ms : List Move) : Bool :=
  w.test p && ms.all (fun m => m.check B p w.r) &&
    (List.range 6).all fun y => (List.range (y+1)).all fun q =>
      !(w.need p q y) || ms.any fun m => m.backs q y

theorem paid_of_sweep {B : Bank} {p : Cell} {w : Choice} {ms : List Move}
    (sound : B.Sound) (ok : sweep B p w ms = true) : Paid p := by
  simp only [sweep,Bool.and_eq_true] at ok
  obtain ⟨⟨test,checked⟩,covered⟩ := ok
  apply paid_of_choice test
  intro q y qy y5 need
  have row := List.all_eq_true.mp covered y (List.mem_range.mpr (by omega))
  have hit := List.all_eq_true.mp row q (List.mem_range.mpr (by omega))
  simp only [need,Bool.not_true,Bool.false_or] at hit
  obtain ⟨m,mem,backs⟩ := List.any_eq_true.mp hit
  exact Move.step sound (List.all_eq_true.mp checked _ mem) backs

#print axioms Move.step
#print axioms paid_of_sweep
end Erdos151.Order67.G11Core.Tide
