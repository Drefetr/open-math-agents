import order67_lean.r13survival.Restore
import order67_lean.r13survival.Loss
import order67_lean.r13survival.Closure

/-! The second closure test is a hypothetical deletion of one additional position. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

def shared (Q : Host) (x y z : V) : Prop := Q.adj x z ∧ Q.adj y z
def dropOne (Q : Host) (x v y : V) : Prop := Q.adj x y ∧ y ≠ v
def initial (Q : Host) (x v y : V) : Prop :=
  dropOne Q x v y ∧ (Q.adj v y → 9 ≤ degree Q y)
def Trigger (Q : Host) (x v : V) : Prop :=
  Q.adj x v ∧ ¬ Strong Q (initial Q x v)

def omitted (Q : Host) (x v : V) := gone Q x (fun z => z = v)
def extra (Q : Host) (x v y : V) := gone Q x (fun z => omitted Q x v z ∨ z = y)

def Forced (Q : Host) (x v y : V) : Prop :=
  Trigger Q x v ∧ Q.adj x y ∧ ¬ omitted Q x v y ∧ 58 < loss Q x (extra Q x v y)

structure Remains (Q : Host) (x v : V) (S : Set67) : Prop where
  start : ¬ S v
  root : ¬ S x
  budget : twice Q - twice (cut Q S) ≤ 116
  strong : ∀ y, Q.adj x y → S y → Strong Q (fun z => Q.adj y z ∧ S z)
  eight : ∀ y, Q.adj x y → S y → 8 ≤ degree (cut Q S) y

variable {Q : Host} {x v y z : V} {S : Set67}

theorem small_trigger (e : Q.adj x v) (small : degree Q x ≤ 9) :
    Trigger Q x v ↔ ¬ Strong Q (dropOne Q x v) ∨
      ∃ y, shared Q x v y ∧ degree Q y < 9 := by
  constructor
  · intro h
    by_cases yes : ∃ y, shared Q x v y ∧ degree Q y < 9
    · exact .inr yes
    exact .inl fun st => h.2 (st.mono fun y hy =>
      ⟨hy,fun vy => Nat.le_of_not_gt fun lt => yes ⟨y,⟨hy.1,vy⟩,lt⟩⟩)
  · refine fun test => ⟨e,fun st => ?_⟩
    rcases test with bad|⟨y,⟨xy,vy⟩,lo⟩
    · exact bad (st.mono fun _ h => h.1)
    have a := count_lt (S := initial Q x v) (T := dropOne Q x v) (fun _ h => h.1)
      (show dropOne Q x v y from ⟨xy,fun eq => Q.loopless _ (eq ▸ vy)⟩)
      (fun h => Nat.not_le_of_gt lo (h.2 vy))
    have b := count_lt (S := dropOne Q x v) (T := Q.adj x) (fun _ h => h.1) e
      (fun h => h.2 rfl)
    have := st.1
    unfold degree at small
    omega

theorem eight_trigger (e : Q.adj x v) (d : degree Q x = 8) : Trigger Q x v := by
  refine ⟨e,fun h => ?_⟩
  have := count_lt (S := initial Q x v) (T := Q.adj x) (fun _ a => a.1.1) e
    (fun a => a.1.2 rfl)
  have := h.1
  unfold degree at d
  omega

theorem disappearance (k : K4Free Q) (starts : Starts Q) (t : Trigger Q x v) :
    ∃ S, Remains Q x v S := by
  obtain ⟨S,out,budget,strong⟩ := retained k starts t.1
  have stars (y) (e : Q.adj x y) (hy : S y) :=
    strong y hy (fun h => h.2.2 e)
  have eight (y) (e : Q.adj x y) (hy : S y) : 8 ≤ degree (cut Q S) y :=
    Nat.le_trans (stars y e hy).1 (count_mono fun _ h => ⟨h.1,hy,h.2⟩)
  refine ⟨S,out,?_,budget,stars,eight⟩
  intro sx
  apply t.2
  apply (strong x sx (fun h => h.2.1 rfl)).mono
  rintro y ⟨xy,sy⟩
  refine ⟨⟨xy,fun eq => out (eq ▸ sy)⟩,?_⟩
  intro vy
  have := count_lt (S := (cut Q S).adj y) (T := Q.adj y) (fun _ h => h.1)
    (Q.symm vy) (fun h => out h.2.2)
  exact Nat.lt_of_le_of_lt (eight y xy sy) this

theorem Remains.closed (a : Remains Q x v S) : Closed Q x (lostAt Q x S) := by
  intro y xy enough
  refine ⟨xy,fun sy => ?_⟩
  have := retained_bound (Z := lostAt Q x S) a.root (fun _ h => h.1)
    (fun _ h => h.2) xy sy (a.eight y xy sy)
  omega

theorem Remains.lost (a : Remains Q x v S) (e : Q.adj x v) :
    ∀ z, omitted Q x v z → lostAt Q x S z :=
  gone_least a.closed (by rintro _ rfl; exact ⟨e,a.start⟩)

theorem Remains.survives (a : Remains Q x v S) (f : Forced Q x v y) : S y := by
  apply Classical.byContradiction
  intro ny
  have extraLost : ∀ z, extra Q x v y z → lostAt Q x S z := by
    apply gone_least a.closed
    rintro z (hz|rfl)
    · exact a.lost f.1.1 z hz
    · exact ⟨f.2.1,ny⟩
  exact Int.not_le_of_gt f.2.2.2 (loss_le (fun z h => (extraLost z h).1)
    (fun z h => (extraLost z h).2) a.root a.budget)

theorem screens (k : K4Free Q) (caps : AllCaps Q) (starts : Starts Q)
    (t : Trigger Q x v) :
    (∃ S, ¬ S v ∧ Preliminary Q x S) ∧ loss Q x (omitted Q x v) ≤ 58 := by
  obtain ⟨S,a⟩ := disappearance k starts t
  have lost := a.lost t.1
  exact ⟨⟨S,a.start,preliminary caps a.root a.budget a.eight⟩,
    loss_le (fun z h => (lost z h).1) (fun z h => (lost z h).2) a.root a.budget⟩

/-- The bitwise OR in dual[j] counts a position once, regardless of
how many starts witness its omission. -/
def needed (Q : Host) (x y : V) : Prop := ∃ v, Forced Q x v y
def missing (Q : Host) (x y z : V) : Prop :=
  Q.adj y z ∧ ∃ v, Forced Q x v y ∧ omitted Q x v z
def spare (Q : Host) (x y z : V) : Prop :=
  shared Q x y z ∧ Strong Q (fun i => dropOne Q x y i ∧ i ≠ z)

noncomputable def ask (Q : Host) (x y : V) : Nat :=
  (if needed Q x y then 1 else 0) + count (missing Q x y)
noncomputable def give (Q : Host) (x y : V) : Nat :=
  if Strong Q (dropOne Q x y) then 1 + count (spare Q x y) else 0

theorem missing_spare (k : K4Free Q) (starts : Starts Q) (h : missing Q x y z) :
    spare Q y x z := by
  obtain ⟨yz,v,f,hz⟩ := h
  obtain ⟨S,a⟩ := disappearance k starts f.1
  obtain ⟨xz,nz⟩ := a.lost f.1.1 z hz
  exact ⟨⟨yz,xz⟩,(a.strong y f.2.1 (a.survives f)).mono fun _ i =>
    ⟨⟨i.1,fun eq => a.root (eq ▸ i.2)⟩,fun eq => nz (eq ▸ i.2)⟩⟩

theorem reverse_offer (k : K4Free Q) (starts : Starts Q) (x y : V) :
    ask Q x y ≤ give Q y x := by
  by_cases req : needed Q x y
  · obtain ⟨v,f⟩ := req
    obtain ⟨S,a⟩ := disappearance k starts f.1
    have st : Strong Q (dropOne Q y x) := (a.strong y f.2.1 (a.survives f)).mono
      fun _ i => ⟨i.1,fun eq => a.root (eq ▸ i.2)⟩
    rw [ask,give,if_pos st,if_pos (show needed Q x y from ⟨v,f⟩)]
    exact Nat.add_le_add_left (count_mono fun _ h => missing_spare k starts h) _
  · have empty : count (missing Q x y) = 0 := by
      apply count_empty
      rintro _ ⟨_,v,f,_⟩
      exact req ⟨v,f⟩
    rw [ask,if_neg req,empty]
    exact Nat.zero_le _

theorem shared_comm (Q : Host) (x y : V) : shared Q x y = shared Q y x :=
  funext fun _ => propext And.comm

theorem shared_bound (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q)
    (e : Q.adj x y) : count (shared Q x y) ≤ 8 := by
  have co : count (shared Q x y) + 4 ≤ degree Q x := (root_strong k m ⟨y,e⟩).codegree k e
  have := (caps x ⟨y,e⟩).range
  omega

theorem give_le (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q)
    (e : Q.adj x y) : give Q x y ≤ 9 := by
  have := shared_bound k m caps e
  have := count_mono (S := spare Q x y) (T := shared Q x y) (fun _ a => a.1)
  unfold give
  split <;> omega

theorem ask_le (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (e : Q.adj x y) : ask Q x y ≤ 9 :=
  Nat.le_trans (reverse_offer k starts x y) (give_le k m caps (Q.symm e))

end Erdos151.Order67.R13
