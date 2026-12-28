import FifthBand
import SixthProfile177

/-! All six copies can be reserved simultaneously. Strictly above the
    sixth score, every subcount is determined by these copies. -/
namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open LiveCell hiding tally
open StepFour (tally observe Reserves cancel exact_sub hits high)
open scoped Classical
noncomputable section

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r y : State} {xs : List State}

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

def selected (z : CutRow) (v w t r y : State) : List State :=
  y :: StepFive.selected z v w t r

private theorem cons_tally (x : State) (p : State → Prop) (l : List State) :
    (tally p (x::l):ℤ) = (if p x then 1 else 0) + (tally p l:ℤ) := by
  by_cases h : p x <;> simp [tally,h,add_comm]

private theorem hit_tally (x v : State) (l : List State) :
    (tally (hits v) (x::l):ℤ) = (if v.hit x.x x.e x.B then 1 else 0) + (tally (hits v) l:ℤ) := by
  by_cases h : v.hit x.x x.e x.B <;> simp [tally,hits,h,add_comm]

theorem reserve (u : sixthUnit D L z v w t r y) : Reserves D L (selected z v w t r y) := by
  have empty (p) : tally p [] = 0 := rfl
  apply extend
  · exact StepFive.reserve u.1
  · have h := u.2.2.1
    simp only [StepFive.selected,StepFour.selected,hit_tally,empty,Nat.cast_zero,add_zero]
    unfold Sixth.copies Fifth.copies Fourth.copies Third.copies at h
    convert h using 2
    ring

theorem exact_above (u : sixthUnit D L z v w t r y) {q : State → Prop}
    (h : ∀ i, q i → y.score < i.score) :
    ws L (observe q) = D*(tally q (selected z v w t r y):ℤ) := by
  apply exact_sub h (reserve u)
  have empty (p) : tally p [] = 0 := rfl
  have eq : observe (fun i => y.score < i.score) = above y := by
    funext y
    unfold observe above State.score
    split <;> rfl
  rw [eq,u.2.2.2]
  simp only [selected,StepFive.selected,StepFour.selected,cons_tally,empty,Nat.cast_zero,add_zero,lt_self_iff_false,if_false,
    zero_add,Sixth.higher,Fifth.higher,Fourth.higher,Third.higher]
  dsimp only [initial,State.score]
  ac_rfl

end

structure Counts where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ

def Counts.ordered (c : Counts) :=
  c.c1 ≤ 6 ∧ c.c2 ≤ c.c1 ∧ c.c3 ≤ c.c2 ∧ c.c4 ≤ c.c3 ∧ c.c5 ≤ c.c4 ∧ c.c6 ≤ c.c5

def Clip (D W : ℤ) (i : ℕ) := D*i ≤ W ∧ (i < 6 → W = D*i)

structure Band (D : ℤ) (L : Profile) (c : Counts) : Prop where
  ord : c.ordered
  one : Clip D (ws L (bandWeight 1)) c.c1
  two : Clip D (ws L (bandWeight 2)) c.c2
  three : Clip D (ws L (bandWeight 3)) c.c3
  four : Clip D (ws L (bandWeight 4)) c.c4
  five : Clip D (ws L (bandWeight 5)) c.c5
  six : Clip D (ws L (bandWeight 6)) c.c6

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r y : State}

private theorem clips (u : sixthUnit D L z v w t r y) (g : ℤ) :
    Clip D (ws L (bandWeight g)) (tally (high g) (selected z v w t r y)) := by
  have eq : bandWeight g = observe (high g) := by
    funext i
    unfold bandWeight observe high State.score
    split <;> rfl
  have low (h : tally (high g) (selected z v w t r y) < 6) : y.score-26 < g := by
    by_contra! h'
    have l1 := u.2.1.1
    have l2 := u.1.2.1.1
    have l3 := u.1.1.2.1.1
    have l4 := u.1.1.1.2.1.1
    have l5 := u.1.1.1.1.2.1.2.2
    have a : high g y := h'
    have b : high g r := by unfold high; omega
    have c : high g t := by unfold high; omega
    have d : high g w := by unfold high; omega
    have e : high g v := by unfold high; omega
    have f : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
    simp [tally,selected,StepFive.selected,StepFour.selected,a,b,c,d,e,f] at h
  rw [eq]
  refine ⟨reserve u _,?_⟩
  intro lt
  exact exact_above u (fun i hi => by unfold high at hi; have := low lt; omega)

theorem toBand (u : sixthUnit D L z v w t r y) : ∃ c, Band D L c := by
  let xs := selected z v w t r y
  let count := fun g => tally (high g) xs
  have sub {p q : State → Prop} (h : ∀ i, q i → p i) : tally q xs ≤ tally p xs :=
    (cancel h).symm ▸ Nat.le_add_left _ _
  have mono {a b : ℤ} (h : a ≤ b) : count b ≤ count a :=
    sub fun _ hi => h.trans hi

  have tot : count 1 ≤ 6 := List.length_filter_le _ _
  exact ⟨⟨count 1,count 2,count 3,count 4,count 5,count 6⟩,
    ⟨tot,mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide)⟩,
    clips u _,clips u _,clips u _,clips u _,clips u _,clips u _⟩

#print axioms reserve
#print axioms exact_above
#print axioms toBand
end Erdos151.Cap21.Limit.StepSix
