import order67_lean.master.LateTree

/-! Each plan splits the possible contact set along edges. A successful
trial search forces a position into both rows. If its degree is seven
this suffices, while at degree six this removes a possible contact. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

inductive Plan where
  | split (i j : Nat) (l r : Plan)
  | both (i : Nat) (tr : Tree) (rest : Plan)
  | empty

def base (r : Rows) (l : List Nat) : Nat :=
  l.foldr (fun i z => if pop (row r i) ≤ 6 then 2^i ||| z else z) 0

def cutPos (p i : Nat) := Panel.except p (2^i)

def plan (r : Rows) (p : Nat) : Plan → Bool
  | .split i j l t => i < 14 && j < 14 && (row r i).testBit j &&
      plan r (cutPos p i) l && plan r (cutPos p j) t
  | .both i tr rest => i < 14 && 6 ≤ pop (row r i) && solve r p i tr &&
      (7 ≤ pop (row r i) || plan r (cutPos p i) rest)
  | .empty => p == 0

def pass (r : Rows) (b : Plan) := plan r (base r (List.range 14)) b

variable {G : Host} {D I S T : Set67} {p : Nat} {r : Rows} {a : Panel G D r}

theorem base_mem {i : Pos} (d : pop (row r i.val) ≤ 6) {l : List Nat}
    (e : i.val ∈ l) : bit (base r l) i := by
  induction l with
  | nil => cases e
  | cons j l ih =>
    simp only [base,List.foldr_cons]
    rcases List.mem_cons.mp e with rfl|h
    · rw [if_pos d]
      exact (bit_or _ _ _).mpr (.inl ((bit_single i i).mpr rfl))
    have z := ih h
    split
    · exact (bit_or _ _ _).mpr (.inr z)
    exact z

theorem Covers.cutPos_one (h : Covers a p I) {i : Pos} (e : ¬ I (a.f i)) :
    Covers a (cutPos p i.val) I := by
  intro j s
  have u := h j s
  have v : ¬ bit (2^i.val) j := fun b => e ((bit_single i j |>.mp b).symm ▸ s)
  unfold bit at *
  simp [cutPos,Panel.except,Nat.testBit_xor,Nat.testBit_and,u,v]

theorem plan_ok (pr : Pair G D I S T) (up : Covers a p I)
    {b : Plan} (ok : plan r p b = true) : False := by
  induction b generalizing p with
  | empty =>
    have e : p = 0 := eq_of_beq ok
    obtain ⟨x,h,i⟩ := pr.left.touch
    obtain ⟨j,rfl⟩ := (a.ran x).mp (pr.left.sub x h)
    exact bit_zero _ (e ▸ up j i)
  | split i j l t il it =>
    simp only [plan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨li,lj⟩,ij⟩,ol⟩,ot⟩ := ok
    by_cases e : I (a.f ⟨i,li⟩)
    · have h : ¬ I (a.f ⟨j,lj⟩) :=
        fun x => pr.independent _ _ e x ((a.adj _ _).mpr ij)
      exact it (up.cutPos_one h) ot
    exact il (up.cutPos_one e) ol
  | both i tr rest ih =>
    simp only [plan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨li,low⟩,ok⟩,z⟩ := ok
    have si := required (i := ⟨i,li⟩) pr.left up ok
    have ti := required (i := ⟨i,li⟩) pr.right up ok
    have f := pr.unit _ si ti
    rw [a.degree] at f
    change pop (row r i) ≤ 6 ∧ (_ → pop (row r i) ≤ 5) at f
    have e : ¬ I (a.f ⟨i,li⟩) := fun x => Nat.not_succ_le_self _ (Nat.le_trans low (f.2 x))
    exact ih (up.cutPos_one e) (z.resolve_left (fun d => Nat.not_succ_le_self _ (Nat.le_trans d f.1)))

theorem pass_ok (a : Panel G D r) {b : Plan} (ok : pass r b = true) (pr : Pair G D I S T) :
    False := by
  apply plan_ok pr (a := a) _ ok
  intro i h
  have lo := (pr.eligible _ h).2
  rw [a.degree] at lo
  exact base_mem lo (List.mem_range.mpr i.isLt)

def excluded (r : Rows) := ∀ G D, Panel G D r → ∀ I S T, Pair G D I S T → False

theorem checked (r : Rows) (b : Plan) (ok : pass r b = true) : excluded r :=
  fun _ _ a _ _ _ pr => pass_ok a ok pr

end Erdos151.Order67.Master.Region14
