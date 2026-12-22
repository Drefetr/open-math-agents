import order67_lean.exterior41.Exterior41

/-! Least omitted set and the sequential closure loop of Round 13. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

/-- After losing the root, any remaining neighbour must have lost strictly
fewer further neighbours than its excess. -/
def Closed (Q : Host) (x : V) (Z : Set67) : Prop :=
  ∀ y, Q.adj x y → degree Q y - 8 ≤ into Q Z y → Z y

def gone (Q : Host) (x : V) (B : Set67) : Set67 :=
  fun y => ∀ Z, Closed Q x Z → (∀ z, B z → Z z) → Z y

variable {Q : Host} {x y : V} {B Z : Set67}

theorem gone_seed (hy : B y) : gone Q x B y := fun _ _ sub => sub y hy

theorem gone_least (cl : Closed Q x Z) (sub : ∀ z, B z → Z z) :
    ∀ z, gone Q x B z → Z z := fun _ hz => hz _ cl sub

theorem gone_sub (sub : ∀ z, B z → Q.adj x z) :
    ∀ z, gone Q x B z → Q.adj x z := gone_least (fun _ e _ => e) sub

private theorem grow_into (sub : ∀ z, B z → Z z) :
    into Q B y ≤ into Q Z y :=
  count_mono (fun z hz => ⟨sub z hz.1,hz.2⟩)

theorem gone_closed (Q : Host) (x : V) (B : Set67) : Closed Q x (gone Q x B) :=
  fun y e h _ cl sub => cl y e (Nat.le_trans h (grow_into (gone_least cl sub)))

theorem gone_idem (Q : Host) (x : V) (B : Set67) :
    gone Q x (gone Q x B) = gone Q x B := by
  funext y
  exact propext ⟨gone_least (gone_closed _ _ _) (fun _ h => h) y, gone_seed⟩

theorem gone_mono (sub : ∀ z, B z → Z z) :
    ∀ z, gone Q x B z → gone Q x Z z :=
  gone_least (gone_closed _ _ _) (fun z h => gone_seed (sub z h))

/-- One in-place bit update. The adjacency guard permits a scan of any
list covering the root's neighbourhood, even with repetitions. -/
def addGone (Q : Host) (x : V) (S : Set67) (y : V) : Set67 :=
  fun z => S z ∨ z = y ∧ Q.adj x y ∧ degree Q y - 8 ≤ into Q S y

def scan (Q : Host) (x : V) (l : List V) (S : Set67) : Set67 :=
  l.foldl (addGone Q x) S

def scanMany (Q : Host) (x : V) (l : List V) : Nat → Set67 → Set67
  | 0, S => S
  | n+1, S => scanMany Q x l n (scan Q x l S)

variable {l : List V} {n : Nat}

theorem scan_seed (hy : B y) : scan Q x l B y := by
  induction l generalizing B with
  | nil => exact hy
  | cons a l ih => exact ih (B := addGone Q x B a) (.inl hy)

theorem scan_le (cl : Closed Q x Z) (sub : ∀ z, B z → Z z) :
    ∀ z, scan Q x l B z → Z z := by
  induction l generalizing B with
  | nil => exact sub
  | cons a l ih =>
    apply ih (B := addGone Q x B a)
    rintro z (hz|⟨rfl,e,h⟩)
    · exact sub z hz
    · exact cl _ e (Nat.le_trans h (grow_into sub))

theorem scan_adds (mem : y ∈ l) (e : Q.adj x y) (h : degree Q y - 8 ≤ into Q B y) :
    scan Q x l B y := by
  induction l generalizing B with
  | nil => cases mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with eq|mem
    · subst a
      exact scan_seed (B := addGone Q x B y) (l := l) (.inr ⟨rfl,e,h⟩)
    · exact ih (B := addGone Q x B a) mem
        (Nat.le_trans h (grow_into (fun _ hz => .inl hz)))

theorem scan_fixed (all : ∀ z, Q.adj x z → z ∈ l) :
    scan Q x l B = B ↔ Closed Q x B := by
  constructor
  · intro eq y e h
    have hy := scan_adds (all y e) e h
    rwa [eq] at hy
  · intro cl
    funext y
    exact propext ⟨scan_le cl (fun _ hz => hz) y,scan_seed⟩

theorem scanMany_seed (hy : B y) : scanMany Q x l n B y := by
  induction n generalizing B with
  | zero => exact hy
  | succ n ih => exact ih (B := scan Q x l B) (scan_seed hy)

theorem scanMany_le (cl : Closed Q x Z) (sub : ∀ z, B z → Z z) :
    ∀ z, scanMany Q x l n B z → Z z := by
  induction n generalizing B with
  | zero => exact sub
  | succ n ih => exact ih (scan_le cl sub)

theorem scanMany_closed (all : ∀ z, Q.adj x z → z ∈ l)
    (sub : ∀ z, B z → Q.adj x z) (fuel : degree Q x ≤ count B + n) :
    Closed Q x (scanMany Q x l n B) := by
  induction n generalizing B with
  | zero =>
    intro y e _
    apply Classical.byContradiction
    intro no
    have := count_lt sub e (show ¬ B y from no)
    unfold degree at fuel
    omega
  | succ n ih =>
    by_cases cl : Closed Q x B
    · have eq : scanMany Q x l (n+1) B = B := by
        funext y
        exact propext ⟨scanMany_le cl (fun _ hz => hz) y,scanMany_seed⟩
      rwa [eq]
    · have strict : count B < count (scan Q x l B) := by
        obtain ⟨y,hy⟩ := Classical.not_forall.mp cl
        obtain ⟨e,hy⟩ := Classical.not_imp.mp hy
        obtain ⟨h,no⟩ := Classical.not_imp.mp hy
        exact count_lt (fun _ h => scan_seed h) (scan_adds (all y e) e h) no
      exact ih (B := scan Q x l B) (scan_le (fun _ e _ => e) sub) (by omega)

/-- The first unchanged pass is conclusive, irrespective of scan order. -/
theorem scan_stopped (all : ∀ z, Q.adj x z → z ∈ l)
    (stop : scan Q x l (scanMany Q x l n B) = scanMany Q x l n B) :
    scanMany Q x l n B = gone Q x B := by
  funext y
  exact propext ⟨scanMany_le (gone_closed _ _ _) (fun _ h => gone_seed h) y,
    gone_least ((scan_fixed all).mp stop) (fun _ h => scanMany_seed h) y⟩

/-- Twelve passes suffice to reach the final set. A subsequent comparison
pass may be needed to detect termination. -/
theorem scan_twelve (all : ∀ z, Q.adj x z → z ∈ l)
    (sub : ∀ z, B z → Q.adj x z) (cap : degree Q x ≤ 12) :
    scanMany Q x l 12 B = gone Q x B :=
  scan_stopped all ((scan_fixed all).mpr (scanMany_closed all sub (by omega)))

end Erdos151.Order67.R13
