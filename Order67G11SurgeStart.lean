import Order67G11TideGuide

/-! The order-67 initial payment is selected by the original excess.
The child recurrence and branching rules are exactly Tide's. Each
quoted cell must cover the full legal initial interval of internal excesses. -/
namespace Erdos151.Order67.G11Core.Surge
open Tide

def Reach (t E D u : Nat) : Prop :=
  ∃ v, Quoted t E D u v ∧
    (E ≤ 27 → 131604 ≤ 100*v + 42*(t+E) + 55*E + 48*u + 82*D) ∧
    (28 ≤ E → E ≤ 49 → 134020 ≤ 100*v + 62*(t+E) + 90*E + 83*u + 63*D) ∧
    (50 ≤ E → 40826 ≤ 30*v + 20*(t+E) + 36*E + 17*u + 22*D)

def target (s : Start) : Nat :=
  max (if s.e ≤ 27 then (131703-(42*(s.t+s.e)+55*s.e+48*s.u+82*s.d))/100 else 0)
    (max (if 28 ≤ s.E ∧ s.e ≤ 49 then (134119-(62*(s.t+s.e)+90*s.e+83*s.u+63*s.d))/100 else 0)
      (if 50 ≤ s.E then (40855-(20*(s.t+s.e)+36*s.e+17*s.u+22*s.d))/30 else 0))

def quote (s : Start) : Cell := ⟨0,s.t,s.T,8,s.E,s.U,s.D,target s⟩

def Covers (s : Start) : Prop :=
  ∀ ⦃t E D u⦄, Initial t E D u → s.Inside t E D u → Reach t E D u

theorem of_paid {s : Start} (h : Paid (quote s)) : Covers s := by
  intro t E D u _ inside
  obtain ⟨ht,hT,he,hE,hd,hD,hu,hU⟩ := inside
  refine ⟨target s,?_,?_,?_,?_⟩
  · intro e bound ok
    exact h hU ht hT ok.minimum (Nat.le_trans bound hE) hD (Nat.le_refl _) ok
  · intro lo
    have : (131703-(42*(s.t+s.e)+55*s.e+48*s.u+82*s.d))/100 ≤ target s := by
      unfold target
      rw [if_pos (show s.e ≤ 27 by omega)]
      exact Nat.le_max_left _ _
    omega
  · intro lo hi
    have : (134119-(62*(s.t+s.e)+90*s.e+83*s.u+63*s.d))/100 ≤ target s := by
      unfold target
      rw [if_pos (show 28 ≤ s.E ∧ s.e ≤ 49 by omega)]
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  · intro hi
    have : (40855-(20*(s.t+s.e)+36*s.e+17*s.u+22*s.d))/30 ≤ target s := by
      unfold target
      rw [if_pos (show 50 ≤ s.E by omega)]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    omega

theorem of_narrow {s : Start} (h : Covers s.narrow) : Covers s := by
  intro t E D u init mem
  exact h init (mem.narrow init)

theorem of_empty {s : Start} (h : s.empty = true) : Covers s := by
  intro t E D u _ mem
  unfold Start.empty at h
  have := of_decide_eq_true h
  unfold Start.Inside at mem
  omega

theorem cut {s : Start} (j k : Nat) (l : Covers (s.left j k))
    (r : Covers (s.right j k)) : Covers s := by
  intro t E D u init mem
  unfold Start.Inside at mem
  match j with
  | 0 =>
    by_cases h : t ≤ k
    · exact l init (by simp only [Start.Inside,Start.left]; omega)
    · exact r init (by simp only [Start.Inside,Start.right]; omega)
  | 1 =>
    by_cases h : E ≤ k
    · exact l init (by simp only [Start.Inside,Start.left]; omega)
    · exact r init (by simp only [Start.Inside,Start.right]; omega)
  | 2 =>
    by_cases h : D ≤ k
    · exact l init (by simp only [Start.Inside,Start.left]; omega)
    · exact r init (by simp only [Start.Inside,Start.right]; omega)
  | _+3 =>
    by_cases h : u ≤ k
    · exact l init (by simp only [Start.Inside,Start.left]; omega)
    · exact r init (by simp only [Start.Inside,Start.right]; omega)

def first : Start := ⟨21,42,16,51,16,210,3,42⟩

theorem first_reach (cover : Covers first) (prior : Tide.firstStart.Covers)
    {t E D u} (init : Initial t E D u)
    (num : t ≤ 42) (lo : 16 ≤ E) : Reach t E D u := by
  by_cases large : 52 ≤ E
  · obtain ⟨v,w,choice⟩ := Tide.first_reach prior init
    refine ⟨v,w,by omega,by omega,?_⟩
    unfold Initial at init
    omega
  apply cover init
  simp only [Start.Inside,first]
  unfold Initial at init
  omega

def run (B : Bank) (s : Start) : Guide → Bool
  | .empty => s.narrow.empty
  | .pay g => g.run B (quote s.narrow)
  | .cut j k l r =>
    run B (s.narrow.left j k) l && run B (s.narrow.right j k) r

theorem covers {B : Bank} {s : Start} {g : Guide} (sound : B.Sound)
    (ok : run B s g = true) : Covers s := by
  induction g generalizing s with
  | empty =>
    rw [run] at ok
    exact of_narrow (of_empty ok)
  | pay g =>
    rw [run] at ok
    exact of_narrow (of_paid (Plan.paid sound ok))
  | cut j k l r ih jh =>
    rw [run,Bool.and_eq_true] at ok
    exact of_narrow (cut j k (ih ok.1) (jh ok.2))

theorem join {s left right : Start} (j k : Nat)
    (l : Covers left) (r : Covers right)
    (split : s.narrow.left j k = left ∧ s.narrow.right j k = right) :
    Covers s := by
  rw [← split.1] at l
  rw [← split.2] at r
  exact of_narrow (cut j k l r)

#print axioms first_reach
#print axioms covers
#print axioms join
end Erdos151.Order67.G11Core.Surge
