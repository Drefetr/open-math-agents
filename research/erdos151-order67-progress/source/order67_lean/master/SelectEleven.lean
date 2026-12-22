import order67_lean.master.PlanEleven
import order67_lean.master.PairLight
import order67_lean.master.Total11

/-! Choose the price by the number of heavy vertices. For eight light
vertices, equality at sixteen edges forces a triangle-free light graph. -/
namespace Erdos151.Order67.Master.ElevenLP
open Reduction Exterior41 PathRank
open scoped Classical

private theorem selectPlan {f t : Nat} {a : Int} (sum : f+t = 11)
    (small : f ≤ 3 → 2*a ≤ 9) (large : 4 ≤ f → 4*a ≤ (f:Int)*f) :
    ∃ p free lim, Valid p f t free lim ∧ 2*a ≤ lim ∧ (free = true → f = 8 ∧ 15 < a) := by
  have opts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have n : f = 11 := by omega
    subst f
    obtain ⟨p,u⟩ := plan0
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 10 := by omega
    subst f
    obtain ⟨p,u⟩ := plan1
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 9 := by omega
    subst f
    obtain ⟨p,u⟩ := plan2
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 8 := by omega
    subst f
    by_cases e : 15 < a
    · obtain ⟨p,u⟩ := plan3
      exact ⟨p,_,_,u,by omega,fun _ => ⟨rfl,e⟩⟩
    obtain ⟨p,u⟩ := plan3s
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 7 := by omega
    subst f
    obtain ⟨p,u⟩ := plan4
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 6 := by omega
    subst f
    obtain ⟨p,u⟩ := plan5
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 5 := by omega
    subst f
    obtain ⟨p,u⟩ := plan6
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 4 := by omega
    subst f
    obtain ⟨p,u⟩ := plan7
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 3 := by omega
    subst f
    obtain ⟨p,u⟩ := plan8
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 2 := by omega
    subst f
    obtain ⟨p,u⟩ := plan9
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 1 := by omega
    subst f
    obtain ⟨p,u⟩ := plan10
    exact ⟨p,_,_,u,by omega,by simp⟩
  · have n : f = 0 := by omega
    subst f
    obtain ⟨p,u⟩ := plan11
    exact ⟨p,_,_,u,by omega,by simp⟩

def Ready (Q : Host) (L H : Set67) (p : Rates) (free : Bool) (lim : Int) : Prop :=
  Valid p (count L) (count H) free lim ∧ mass Q L L ≤ lim ∧
    (free = true → ∀ i j k, ¬ Tri (cut Q L) i j k)

theorem ready {Q : Host} {L H : Set67} (diamond : LightDiamond Q)
    (lightL : ∀ i, L i → degree Q i = 8) (sum : count L + count H = 11) :
    ∃ p free lim, Ready Q L H p free lim := by
  have small (s : count L ≤ 3) : 2 * edges (cut Q L) ≤ 9 := by
    have high : mass Q L L ≤ (count L : Int)*3 := by
      rw [← total_keep]
      apply total_le
      intro i
      have : into Q L i ≤ count L := count_mono fun _ h => h.1
      by_cases a : L i
      · simp only [keep,if_pos a]
        omega
      simp [keep,a]
    rw [mass_eq] at high
    omega
  obtain ⟨p,r,b,ok,cap,tri⟩ := selectPlan sum small (light_edges diamond lightL)
  refine ⟨p,r,b,ok,?_,?_⟩
  · rwa [mass_eq]
  intro a
  exact no_tri_L diamond lightL (tri a).1 (tri a).2

end Erdos151.Order67.Master.ElevenLP
