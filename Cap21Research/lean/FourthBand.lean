import FourthProfile177
import SecondBand

/-! Integral prefixes of a rational profile. A threshold can cut through
    a tie, so only counts strictly above the last reserved score are exact.
    This also applies to any further restriction on the rows above it. -/
namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial LiveCell
open scoped Classical
noncomputable section

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t : State} {xs : List State}

def tally (p : State → Prop) (xs : List State) : ℕ := (xs.filter fun u => decide (p u)).length

def observe (p : State → Prop) (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ p ⟨y.x,y.e,y.B⟩ then 1 else 0

def Reserves (D : ℤ) (L : Profile) (xs : List State) : Prop :=
  ∀ p, D*(tally p xs:ℤ) ≤ ws L (observe p)

theorem cancel {p q : State → Prop} (h : ∀ i, q i → p i) :
    tally (fun i => p i ∧ ¬q i) xs + tally q xs = tally p xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases b : q i
    · simp [tally,b,h i b] at ih ⊢
      omega
    · by_cases a : p i <;> simp [tally,a,b] at ih ⊢ <;> omega

private theorem decompose {p q : State → Prop} (h : ∀ i, q i → p i) :
    ws L (observe (fun i => p i ∧ ¬q i)) + ws L (observe q) = ws L (observe p) := by
  rw [← At178.ws_plus]
  congr 1
  funext y
  by_cases b : q ⟨y.x,y.e,y.B⟩
  · simp [observe,b,h _ b]
  · simp [observe,b]

theorem exact_sub {p q : State → Prop} (h : ∀ i, q i → p i)
    (ok : Reserves D L xs) (sat : ws L (observe p) = D*(tally p xs:ℤ)) :
    ws L (observe q) = D*(tally q xs:ℤ) := by
  rw [← decompose h,← cancel h,Nat.cast_add,mul_add] at sat
  have := ok q
  have := ok (fun i => p i ∧ ¬q i)
  omega

def hits (v i : State) := v.hit i.x i.e i.B

private theorem add (ok : Reserves D L xs)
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

def selected (z : CutRow) (v w t : State) : List State :=
  [t,w,v,⟨z,z.excess,z.b⟩]

private theorem cons_tally (x : State) (p : State → Prop) (l : List State) :
    (tally p (x::l):ℤ) = (if p x then 1 else 0) + (tally p l:ℤ) := by
  by_cases h : p x <;> simp [tally,h,add_comm]

private theorem hit_tally (x v : State) (l : List State) :
    (tally (hits v) (x::l):ℤ) = (if v.hit x.x x.e x.B then 1 else 0) + (tally (hits v) l:ℤ) := by
  by_cases h : v.hit x.x x.e x.B <;> simp [tally,hits,h,add_comm]

def prior (z : CutRow) (v w : State) : List State :=
  [w,v,⟨z,z.excess,z.b⟩]

theorem reserve_three (u : thirdUnit D L z v w) : Reserves D L (prior z v w) := by
  have none : Reserves D L [] := by
    intro p
    have h : ws L (fun _ => 0) ≤ ws L (observe p) := by
      apply Seven.ws_mono
      intro i _
      unfold observe
      split <;> decide
    simpa [ws,tally] using h
  have empty (p) : tally p [] = 0 := rfl
  unfold prior
  apply add
  · apply add
    · apply add none
      rw [empty,Nat.cast_zero,add_zero,mul_one]
      have eq : stepWeight ⟨z,z.excess,z.b⟩ = firstWeight z := by
        funext i
        unfold stepWeight firstWeight First.matchesRow State.hit
        split <;> rfl
      rw [eq]
      exact u.1.1.1
    · have h := u.1.2.2.1
      simp only [hit_tally,empty,Nat.cast_zero,add_zero,mul_add,mul_one,mul_ite,mul_zero]
      exact h
  · have h := u.2.2.1
    simp only [hit_tally,empty,Nat.cast_zero,add_zero]
    rw [add_comm (if w.hit v.x v.e v.B then (1:ℤ) else 0),← add_assoc]
    exact h

theorem reserve (u : fourthUnit D L z v w t) : Reserves D L (selected z v w t) := by
  have empty (p) : tally p [] = 0 := rfl
  apply add
  · exact reserve_three u.1
  · have h := u.2.2.1
    simp only [hit_tally,empty,Nat.cast_zero,add_zero]
    unfold Fourth.copies Third.copies at h
    convert h using 2
    ring

def high (g : ℤ) (i : State) : Prop := g ≤ i.score-26
def wide (i : State) : Prop := 4 ≤ i.x.a ∧ high 4 i

theorem exact_above (u : fourthUnit D L z v w t) {q : State → Prop}
    (h : ∀ i, q i → t.score < i.score) :
    ws L (observe q) = D*(tally q (selected z v w t):ℤ) := by
  apply exact_sub h (reserve u)
  have empty (p) : tally p [] = 0 := rfl
  have eq : observe (fun i => t.score < i.score) = above t := by
    funext y
    unfold observe above State.score
    split <;> rfl
  rw [eq,u.2.2.2]
  simp only [selected,cons_tally,empty,Nat.cast_zero,add_zero,lt_self_iff_false,if_false,
    zero_add,Fourth.higher,Third.higher]
  unfold initial State.score
  grind

end

structure Counts where
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  a : ℕ

def Counts.ordered (c : Counts) :=
  c.c2 ≤ 4 ∧ c.c3 ≤ c.c2 ∧ c.c4 ≤ c.c3 ∧ c.c5 ≤ c.c4 ∧ c.c6 ≤ c.c5 ∧ c.a ≤ c.c4

def Clip (D W : ℤ) (i : ℕ) := D*i ≤ W ∧ (i < 4 → W = D*i)

def wideWeight (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ 4 ≤ y.x.a ∧ 4 ≤ 3*y.e+2*y.B-26 then 1 else 0

structure Band (D : ℤ) (L : Profile) (c : Counts) : Prop where
  ord : c.ordered
  two : Clip D (ws L (bandWeight 2)) c.c2
  three : Clip D (ws L (bandWeight 3)) c.c3
  four : Clip D (ws L (bandWeight 4)) c.c4
  five : Clip D (ws L (bandWeight 5)) c.c5
  six : Clip D (ws L (bandWeight 6)) c.c6
  tagged : c.c4 < 4 → ws L wideWeight = D*c.a

private theorem clips (u : fourthUnit D L z v w t) (g : ℤ) :
    Clip D (ws L (bandWeight g)) (tally (high g) (selected z v w t)) ∧
    (tally (high g) (selected z v w t) < 4 → t.score-26 < g) := by
  have eq : bandWeight g = observe (high g) := by
    funext i
    unfold bandWeight observe high State.score
    split <;> rfl
  have low (h : tally (high g) (selected z v w t) < 4) : t.score-26 < g := by
    by_contra! h'
    have l1 := u.2.1.1
    have l2 := u.1.2.1.1
    have l3 := u.1.1.2.1.2.2
    have a : high g t := h'
    have b : high g w := by unfold high; omega
    have c : high g v := by unfold high; omega
    have d : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
    simp [tally,selected,a,b,c,d] at h
  rw [eq]
  refine ⟨⟨reserve u _,?_⟩,low⟩
  intro lt
  exact exact_above u (fun i hi => by unfold high at hi; have := low lt; omega)

theorem toBand (u : fourthUnit D L z v w t) : ∃ c, Band D L c := by
  let xs := selected z v w t
  let count := fun g => tally (high g) xs
  have sub {p q : State → Prop} (h : ∀ i, q i → p i) : tally q xs ≤ tally p xs :=
    (cancel h).symm ▸ Nat.le_add_left _ _
  have mono {a b : ℤ} (h : a ≤ b) : count b ≤ count a :=
    sub fun _ hi => h.trans hi
  have tot : count 2 ≤ 4 := List.length_filter_le _ _
  refine ⟨⟨count 2,count 3,count 4,count 5,count 6,tally wide xs⟩,
    ⟨tot,mono (by decide),mono (by decide),mono (by decide),mono (by decide),
      sub (fun i hi => hi.2)⟩,(clips u _).1,(clips u _).1,(clips u _).1,(clips u _).1,
    (clips u _).1,?_⟩
  intro lt
  have eq : wideWeight = observe wide := by
    funext i
    unfold wideWeight observe wide high State.score
    split <;> rfl
  rw [eq]
  refine exact_above u ?_
  intro i h
  have := (clips u 4).2 lt
  have a := h.2
  unfold high at a
  omega

#print axioms reserve_three
#print axioms reserve
#print axioms exact_above
#print axioms toBand
end Erdos151.Cap21.Limit.StepFour
