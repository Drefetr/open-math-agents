import order67_lean.master.Test125

namespace Erdos151.Order67.Master.Price125
open PathRank
open Price124 (base ceil good)
theorem run_ok (g : Group) (ms : List Nat) (ts : List Tree) (ok : run g ms ts = true) :
    ∀ m ∈ ms, good g m = true → ∃ t, test g m (base g m) (ceil g m) t = true := by
  induction ms generalizing ts with
  | nil => simp
  | cons x xs ih =>
    rw [run.eq_def] at ok
    simp only at ok
    intro m mem h
    split at ok
    · cases ts with
      | nil => contradiction
      | cons t rest =>
        rw [Bool.and_eq_true] at ok
        rcases List.mem_cons.mp mem with rfl|tail
        · exact ⟨_,ok.1⟩
        exact ih _ ok.2 _ tail h
    rcases List.mem_cons.mp mem with rfl|tail
    · contradiction
    exact ih _ ok _ tail h

theorem batch_ok (gs : List Group) (ts : List (List Tree)) (ok : batch gs ts = true) :
    ∀ g ∈ gs, Valid g := by
  induction gs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t rest =>
      rw [batch,Bool.and_eq_true] at ok
      intro g mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact run_ok _ _ _ ok.1
      exact ih _ ok.2 _ tail

end Erdos151.Order67.Master.Price125
