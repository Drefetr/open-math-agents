import order67_lean.master.Validity125

/-! Split catalogue rows into independently checked lists of masks. -/
namespace Erdos151.Order67.Master.Price125
open PathRank
open Price124 (base ceil good)

def Covered (g : Group) (ms : List Nat) : Prop :=
  ∀ m ∈ ms, good g m = true → ∃ t, test g m (base g m) (ceil g m) t = true

theorem combine {g : Group} {l r : List Nat} (a : Covered g l) (b : Covered g r) :
    Covered g (l ++ r) := by
  intro m h
  exact (List.mem_append.mp h).elim (a m) (b m)

theorem extend {g : Group} {l : List Group} (h : Valid g)
    (a : ∀ m ∈ l, Valid m) : ∀ m ∈ g :: l, Valid m := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|hm
  · exact h
  exact a _ hm

def grp (gs : List Group) (i : Nat) : Group := gs.getD i ⟨[],[],[]⟩

end Erdos151.Order67.Master.Price125
