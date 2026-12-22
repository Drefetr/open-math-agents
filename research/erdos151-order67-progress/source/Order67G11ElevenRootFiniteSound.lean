import Order67G11ElevenRootFinitePay
import Order67G11TenRootFiniteDual

/-! Applying the exact search or a dual to the same physical anchor family. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {s : State n} {P : Finset V}

theorem terminal_sound {D : Data 6} {g : Link 6} {s : State 6} {W : List (Fin 6)}
    (good : D.Valid g) (size : D.S.card = 11) (h : Run D g s (positive D))
    (cover : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    (pay : V → Nat)
    (forced : ∀ y ∈ D.S, (univ.filter (Forced D g y)).card ≤ pay y)
    (one : ∀ y ∈ D.S, D.cost y = 1 → 3 ≤ pay y)
    (cap : (∑ y ∈ D.S, ((D.nodes y).length + pay y)) +
      (∑ i, (univ.filter fun j => g i j).card) ≤ 78)
    (empty : s.tickets = []) (nd : W.Nodup) (ok : terminal g W s = true) :
    Unmatched D g ∧ ¬ (∀ y ∈ D.S, D.cost y = 0 → 7 ≤ pay y) := by
  have bound (k : Nat) (full : ∀ y ∈ D.S, D.cost y = 0 → k ≤ pay y) :
      (s.picked.map (payAt g s.twice)).sum + degreeSum g + k*(11-s.picked.length) ≤ 78 := by
    have charge : (∑ y ∈ positive D, payAt g s.twice (anchor D g y)) ≤
        ∑ y ∈ positive D, ((D.nodes y).length + pay y) := by
      refine sum_le_sum fun y hy => Nat.add_le_add_left ?_ _
      have sy := (mem_filter.mp hy).1
      apply max_le
      · change (if D.cost y == 1 then 3 else 0) ≤ _
        split
        · exact one y sy (eq_of_beq (by assumption))
        · omega
      exact (h.force good y).trans (forced y sy)
    have cheap : (∑ _y ∈ D.S \ positive D, k) ≤
        ∑ y ∈ D.S \ positive D, ((D.nodes y).length + pay y) := by
      rw [leftover]
      exact sum_le_sum fun y hy => le_add_left (full y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    rw [sum_const,smul_eq_mul,h.count size,mul_comm] at cheap
    rw [h.total,degreeSum_eq]
    rw [←sum_sdiff (show positive D ⊆ D.S from filter_subset _ _)] at cap
    omega
  have six : ∀ y ∈ D.S, D.cost y = 0 → 6 ≤ pay y := by
    intro y hy zero
    have e : univ.filter (Forced D g y) = univ := by
      ext i; simp [forcedZero good hy i zero]
    simpa [e] using forced y hy
  simp only [terminal,empty,List.isEmpty_nil,Bool.not_true,h.no_missing good cover,
    Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lt,un⟩ := ok.resolve_left (not_lt_of_ge (bound 6 six))
  exact ⟨h.unmatched good nd un,fun seven => lt.not_ge (bound 7 seven)⟩

theorem entry_sound (p : Entry) (checked : p.valid = true) : Test p.code := by
  intro D good size budget cover pay forced one cap
  obtain ⟨plan,tests⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bits,mem,cov⟩ := Data.apply_check plan (by decide) good budget.le
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have valid := List.all_eq_true.mp tests k hk
  unfold Case.valid at valid
  split at valid
  · next d _ =>
    have large : 9 ≤ ∑ y ∈ D.S, D.cost y :=
      Ten.Finite.lower good cov d (by simp) (by simp) valid
    omega
  next W _ =>
    obtain ⟨nd,test⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨s,h,t,ok⟩ := (Run.beginning good cov budget).finish good test
    exact terminal_sound good size h cover pay forced one cap t (of_decide_eq_true nd) ok

end Erdos151.Order67.G11.PureAnchor.Eleven
