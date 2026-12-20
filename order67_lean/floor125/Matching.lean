import order67_lean.floor125.Prices
import order67_lean.floor125.Joint

/-! A token records an actual ordered edge of the witness. Its two
thresholds need not be equal. Pruning uses both reverse inequalities. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

variable {Q : Host} {joint : Bool} {x y : V}

noncomputable def label (Q : Host) (x y : V) : Nat :=
  ((commons Q x y).map fun z => 16 ^ (degree Q z - 8)).sum

theorem label_swap (Q : Host) (x y : V) : label Q x y = label Q y x := by
  have e : commons Q x y = commons Q y x := by
    unfold commons
    congr 1
    funext t
    exact decide_eq_decide.mpr and_comm
  unfold label
  rw [e]

noncomputable def ticket (joint : Bool) (Q : Host) (x y : V) : Ticket :=
  ⟨degree Q y - 8, label Q x y, count (fun z => Q.adj x z ∧ Q.adj y z),
    supply joint Q x y, demand joint Q x y⟩

noncomputable def tickets (joint : Bool) (Q : Host) (x : V) :=
  ((List.finRange 67).filter (fun y => decide (Q.adj x y))).map (ticket joint Q x)

theorem in_tickets {t : Ticket} :
    t ∈ tickets joint Q x ↔ ∃ y, Q.adj x y ∧ ticket joint Q x y = t := by
  simp [tickets]

abbrev Rows := Nat → Raw → Prop

def Realised (rows : Rows) (joint : Bool) (Q : Host) : Prop :=
  ∀ x, support Q x → ∃ r, rows (degree Q x) r ∧ (r.map unpack).Perm (tickets joint Q x)

def ExactMatch (a : Nat) (t u : Ticket) : Prop :=
  u.b = a ∧ t.h = u.h ∧ t.need ≤ u.give ∧ u.need ≤ t.give

def prune (rows : Rows) : Rows := fun d r =>
  rows d r ∧ ∀ t ∈ r.map unpack,
    ∃ s, rows (8 + t.b) s ∧ ∃ u ∈ s.map unpack, ExactMatch (d-8) t u

def iterate (rows : Rows) : Nat → Rows
  | 0 => rows
  | n+1 => prune (iterate rows n)

def Balanced (joint : Bool) (Q : Host) : Prop :=
  ∀ x y, Q.adj x y → demand joint Q x y ≤ supply joint Q y x

theorem survives {rows : Rows} (lo : MinEight Q) (bal : Balanced joint Q)
    (real : Realised rows joint Q) (n : Nat) : Realised (iterate rows n) joint Q := by
  induction n with
  | zero => exact real
  | succ n ih =>
    intro x hx
    obtain ⟨r,hr,p⟩ := ih x hx
    refine ⟨r,⟨hr,?_⟩,p⟩
    intro t ht
    obtain ⟨y,e,rfl⟩ := in_tickets.mp (p.mem_iff.mp ht)
    have hy : support Q y := ⟨x,Q.symm e⟩
    obtain ⟨s,hs,q⟩ := ih y hy
    have de : 8 + (ticket joint Q x y).b = degree Q y := Nat.add_sub_of_le (lo y hy)
    rw [de]
    exact ⟨s,hs,ticket joint Q y x,q.mem_iff.mpr (in_tickets.mpr ⟨x,Q.symm e,rfl⟩),
      rfl,label_swap Q x y,bal x y e,bal y x (Q.symm e)⟩

noncomputable def offersAt (book : Book) (joint : Bool) (Q : Host) : Exterior41.Offers where
  skew x y := transfer book (degree Q x - 8) (degree Q y - 8) (label Q x y)
  pay x y := payment book (degree Q x - 8) (degree Q y - 8) (label Q x y)
  supply := supply joint Q
  demand := demand joint Q

theorem rates_ok (book : Book) (bal : Balanced joint Q) :
    Reciprocal Q (offersAt book joint Q) := by
  intro x y e
  refine ⟨bal x y e,?_,fun _ _ le => cumulative_mono _ le⟩
  simp only [offersAt,label_swap Q y x]
  exact opposite ..

private theorem perm_sum {a b : List Int} (perm : a.Perm b) : a.sum = b.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ p q => exact p.trans q

theorem tickets_sum (f : Ticket → Int) :
    ((tickets joint Q x).map f).sum = neighbours Q (fun y => f (ticket joint Q x y)) x := by
  unfold tickets neighbours Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons y ys ih => by_cases e : Q.adj x y <;> simp [e,keep] at ih ⊢ <;> exact ih

theorem link_eq {r : Raw} (perm : (r.map unpack).Perm (tickets joint Q x)) :
    linkOf r = linkPairs Q x := by
  unfold linkOf linkPairs
  rw [perm_sum (perm.map _),tickets_sum,← sum_degree]
  apply total_congr
  intro y
  by_cases xy : Q.adj x y
  · simp only [ticket,keep,if_pos xy,degree]
    congr 2
    funext z
    change (Q.adj x z ∧ Q.adj y z) = (Q.adj y z ∧ Q.adj x y ∧ Q.adj x z)
    simp [xy,and_comm]
  · simp [keep,xy,show degree (cut Q (Q.adj x)) y = 0 from
        count_empty (fun _ e => xy e.2.1)]

theorem net_eq (b : Book) {r : Raw} (perm : (r.map unpack).Perm (tickets joint Q x)) :
    netOf b (degree Q x) r = adjustment Q (offersAt b joint Q) x := by
  unfold netOf adjustment
  rw [perm_sum (perm.map _),tickets_sum]
  apply total_congr
  intro y
  simp only [net,ticket,price,offersAt,label_swap Q y x]

end Erdos151.Order67.Floor125
