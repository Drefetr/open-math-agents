import order67_lean.master.Seven36
import order67_lean.master.Signing

/-! At an anchor opposite five repeated users, eleven marked positions
are already prescribed. A twelfth must avoid the two adjacent zeros,
since otherwise the marked link is bipartite. -/
namespace Erdos151.Order67.Master.Spend36.Seven
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {x a b c p q r i : V}

def region (G : Host) (x a b c p q r : V) : Set67 :=
  fun i => pair b c i ∨ again G x a b c i ∨ twin G b r p i ∨ twin G c p q i

namespace Frame
variable (h : Frame G x a b c p q r)
include h

theorem tally :
    count (again G x a b c) + count (again G x b c a) + count (again G x c a b)
      = 2 * count (shared G x a b c) := by
  have eq : (count (again G x a b c) : Int) + count (again G x b c a) + count (again G x c a b)
      = 2 * (count (shared G x a b c) : Int) := by
    rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add,← total_mul]
    apply total_congr
    intro i
    by_cases u : users G x a i
    · by_cases v : users G x b i
      · have w : ¬ users G x c i := fun t =>
          h.f.free i a b c (G.symm u.1.1) (G.symm v.1.1) (G.symm t.1.1) h.tri
        simp [again,shared,keep,u,v,w]
      by_cases w : users G x c i <;> simp [again,shared,keep,u,v,w]
    by_cases v : users G x b i <;> by_cases w : users G x c i <;>
      simp [again,shared,keep,u,v,w]
  omega

theorem counts :
    count (again G x a b c) + count (again G x b c a) + count (again G x c a b) = 14 := by
  have := h.tally
  have := h.bound
  have := h.rot.bound
  have := h.rot.rot.bound
  have := h.k
  have := many_shared h.f.cap h.d h.ha h.hb h.hc
  omega

theorem repeatMark (u : again G x a b c i) : (marked G).adj a i := by
  rcases u.2 with v|v
  · exact ⟨u.1.1.1,b,G.symm h.tri.1,v.1.1⟩
  exact ⟨u.1.1.1,c,h.tri.2.2,v.1.1⟩

theorem repeatOpposite (u : again G x a b c i) : (marked G).adj p i := by
  rcases u.2 with v|v
  · have m := h.rot.repeatMark (i := i) ⟨v,.inr u.1⟩
    have nr : ¬ G.adj i r := fun e =>
      h.f.free i a b r (G.symm u.1.1.1) (G.symm v.1.1) e ⟨h.tri.1,G.symm h.rb,h.ra⟩
    exact ⟨G.symm ((h.rot.touch v m).resolve_left nr),b,G.symm h.pb,v.1.1⟩
  have m := h.rot.rot.repeatMark (i := i) ⟨v,.inl u.1⟩
  have nq : ¬ G.adj i q := fun e =>
    h.f.free i a c q (G.symm u.1.1.1) (G.symm v.1.1) e ⟨G.symm h.tri.2.2,G.symm h.qc,h.qa⟩
  exact ⟨G.symm ((h.rot.rot.touch v m).resolve_right nq),c,G.symm h.pc,v.1.1⟩

theorem regionCount :
    count (region G x a b c p q r) = 2 +
      (count (again G x a b c) + (count (twin G b r p) + count (twin G c p q))) := by
  let R := again G x a b c
  let T := twin G b r p
  let S := twin G c p q
  have ts : ∀ i, T i → ¬ S i := fun _ t s => (h.rot.twinAway t).1 (G.symm s.1.1)
  have rt : ∀ i, R i → ¬ (T i ∨ S i) := by
    rintro i u (t|s)
    · exact (h.rot.twinAway t).2 (G.symm u.1.1.1)
    exact (h.rot.rot.twinAway s).1 (G.symm u.1.1.1)
  have pairDis : ∀ i, pair b c i → ¬ (R i ∨ T i ∨ S i) := by
    have off : ∀ i, R i ∨ T i ∨ S i → ¬ zeros G x i := by
      rintro i (u|t|s)
      · exact (user_off u.1).2.2
      · exact (user_off (h.rot.twinUser t)).2.2
      exact (user_off (h.rot.rot.twinUser s)).2.2
    rintro i (rfl|rfl) u
    · exact off _ u h.hb
    exact off _ u h.hc
  have bc : b ≠ c := fun e => G.loopless _ (e ▸ h.tri.2.1)
  change count (fun i => pair b c i ∨ R i ∨ T i ∨ S i) = _
  rw [sumOr pairDis,sumOr rt,sumOr ts,pairCount bc]

theorem regionMark (u : region G x a b c p q r i) : (marked G).adj p i := by
  rcases u with (rfl|rfl)|u|t|s
  · exact (marked G).symm h.rot.ar
  · exact (marked G).symm h.rot.rot.aq
  · exact h.repeatOpposite u
  · exact ⟨G.symm t.2.2,b,G.symm h.pb,t.1.1⟩
  exact ⟨G.symm s.2.1,c,G.symm h.pc,s.1.1⟩

theorem regionSees (u : region G x a b c p q r i) : G.adj i b ∨ G.adj i c := by
  rcases u with (rfl|rfl)|⟨_,v|v⟩|t|s
  · exact .inr h.tri.2.1
  · exact .inl (G.symm h.tri.2.1)
  · exact .inl (G.symm v.1.1)
  · exact .inr (G.symm v.1.1)
  · exact .inl (G.symm t.1.1)
  exact .inr (G.symm s.1.1)

theorem missing :
    ∃ i, (marked G).adj p i ∧ ¬ G.adj i b ∧ ¬ G.adj i c := by
  apply Classical.byContradiction
  intro no
  apply sign_link h.stop ⟨b,(marked G).symm h.rot.ar⟩ (fun i => decide (G.adj i b))
  intro i j pi pj ij eq
  have same : G.adj i b ↔ G.adj j b := by
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
  by_cases e : G.adj i b
  · exact h.f.free p i j b pi.1 pj.1 h.pb ⟨ij,same.mp e,G.symm e⟩
  have ic : G.adj i c := Classical.byContradiction fun t => no ⟨i,pi,e,t⟩
  have jc : G.adj j c := Classical.byContradiction fun t => no ⟨j,pj,fun u => e (same.mpr u),t⟩
  exact h.f.free p i j c pi.1 pj.1 h.pc ⟨ij,jc,G.symm ic⟩

theorem saturation (five : count (again G x a b c) = 5) :
    4 ≤ loss G p ∧ count (twin G b r p) = 2 ∧ count (twin G c p q) = 2 ∧
      ∀ i, (marked G).adj p i → G.adj i b ∨ G.adj i c → region G x a b c p q r i := by
  let B := fun i => (marked G).adj p i ∧ (G.adj i b ∨ G.adj i c)
  have inc : ∀ i, region G x a b c p q r i → B i := fun _ t => ⟨h.regionMark t,h.regionSees t⟩
  obtain ⟨w,w1,w2,w3⟩ := h.missing
  have l : count B < degree (marked G) p :=
    count_lt (fun _ t => t.1) w1 (fun e => e.2.elim w2 w3)
  have b : count (fun i => i = x) ≤ Reduction.bareDegree G p := by
    apply count_mono
    rintro i rfl
    exact ⟨G.symm h.xp.1,fun ⟨_,s,t⟩ => h.xp.2 ⟨_,t,s⟩⟩
  rw [count_singleton] at b
  have := degree_split G p
  have := degree_le h.f.free h.f.cap p
  have := h.regionCount
  have := h.rot.spread
  have := h.rot.rot.spread
  have := count_mono inc
  refine ⟨by unfold loss; omega,by omega,by omega,?_⟩
  intro i m e
  apply Classical.byContradiction
  intro no
  have := count_lt inc ⟨m,e⟩ no
  omega

end Frame
end Erdos151.Order67.Master.Spend36.Seven
