import FourthBand
import FifthProfile177

/-! All five copies can be reserved simultaneously. Strictly above the
    fifth score, every subcount is determined by these copies. -/
namespace Erdos151.Cap21.Limit.StepFive
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open LiveCell hiding tally
open StepFour (tally observe Reserves cancel exact_sub hits high)
open scoped Classical
noncomputable section

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r : State} {xs : List State}

private theorem decompose {p q : State → Prop} (h : ∀ i, q i → p i) :
    ws L (observe (fun i => p i ∧ ¬q i)) + ws L (observe q) = ws L (observe p) := by
  rw [← At178.ws_plus]
  congr 1
  funext y
  by_cases b : q ⟨y.x,y.e,y.B⟩
  · simp [observe,b,h _ b]
  · simp [observe,b]

private theorem extend (ok : Reserves D L xs)
    (mass : D*(1+(tally (hits v) xs:ℤ)) ≤ ws L (stepWeight v)) :
    Reserves D L (v::xs) := by
  intro p
  by_cases a : p v
  · have h : ∀ i, hits v i → p i := by
      rintro ⟨x,e,B⟩ ⟨r,h,k⟩
      change e = v.e at h
      change B = v.B at k
      have r : v.x = x := First.same_iff.mp r
      subst x e B
      exact a
    have eq : tally p (v::xs) = tally p xs + 1 := by simp [tally,a]
    rw [eq,← cancel h,← decompose h,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have hs : stepWeight v = observe (hits v) := by
      funext i
      unfold stepWeight observe hits
      split <;> rfl
    rw [hs] at mass
    linear_combination mass + ok (fun i => p i ∧ ¬hits v i)
  · simpa [tally,a] using ok p

def selected (z : CutRow) (v w t r : State) : List State :=
  r :: StepFour.selected z v w t

private theorem cons_tally (x : State) (p : State → Prop) (l : List State) :
    (tally p (x::l):ℤ) = (if p x then 1 else 0) + (tally p l:ℤ) := by
  by_cases h : p x <;> simp [tally,h,add_comm]

private theorem hit_tally (x v : State) (l : List State) :
    (tally (hits v) (x::l):ℤ) = (if v.hit x.x x.e x.B then 1 else 0) + (tally (hits v) l:ℤ) := by
  by_cases h : v.hit x.x x.e x.B <;> simp [tally,hits,h,add_comm]

theorem reserve (u : fifthUnit D L z v w t r) : Reserves D L (selected z v w t r) := by
  have empty (p) : tally p [] = 0 := rfl
  apply extend
  · exact StepFour.reserve u.1
  · have h := u.2.2.1
    simp only [StepFour.selected,hit_tally,empty,Nat.cast_zero,add_zero]
    unfold Fifth.copies Fourth.copies Third.copies at h
    convert h using 2
    ring

theorem exact_above (u : fifthUnit D L z v w t r) {q : State → Prop}
    (h : ∀ i, q i → r.score < i.score) :
    ws L (observe q) = D*(tally q (selected z v w t r):ℤ) := by
  apply exact_sub h (reserve u)
  have empty (p) : tally p [] = 0 := rfl
  have eq : observe (fun i => r.score < i.score) = above r := by
    funext y
    unfold observe above State.score
    split <;> rfl
  rw [eq,u.2.2.2]
  simp only [selected,StepFour.selected,cons_tally,empty,Nat.cast_zero,add_zero,lt_self_iff_false,if_false,
    zero_add,Fifth.higher,Fourth.higher,Third.higher]
  dsimp only [initial,State.score]
  ac_rfl
/-- At every integer threshold either the mass is at least five units
    or it is exactly the count in the selected prefix. -/
theorem threshold (u : fifthUnit D L z v w t r) (g : ℤ) :
    5*D ≤ ws L (bandWeight g) ∨
      ∃ n : ℕ, n ≤ 4 ∧ ws L (bandWeight g) = D*n := by
  have eq : bandWeight g = observe (high g) := by
    funext i
    unfold bandWeight observe high State.score
    split <;> rfl
  rw [eq]
  by_cases low : high g r
  · have a := u.2.1.1
    have b := u.1.2.1.1
    have c := u.1.1.2.1.1
    have d := u.1.1.1.2.1.2.2
    have hr := low
    unfold high at hr
    have p : high g t := by unfold high; omega
    have q : high g w := by unfold high; omega
    have i : high g v := by unfold high; omega
    have j : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
    left
    simpa [selected,StepFour.selected,tally,low,p,q,i,j,mul_comm] using reserve u (high g)
  · right
    refine ⟨tally (high g) (selected z v w t r),?_,exact_above u ?_⟩
    · have h : tally (high g) (StepFour.selected z v w t) ≤ 4 := List.length_filter_le _ _
      simpa [selected,tally,low] using h
    · intro i hi
      unfold high at hi low
      omega

#print axioms reserve
#print axioms exact_above
#print axioms threshold
end
end Erdos151.Cap21.Limit.StepFive
