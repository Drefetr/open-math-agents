import PositiveExclusion177

/-! Positive integral bare crossings at (94,35,-20). The existential
    permits every denominator and every admissible first host. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap21.Limit.PositiveScreen (forcedZero)
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support Prices choices)
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support}

/-- Among the 122 retained branches, precisely the three listed
    exceptions force X = 0. The other 119 already work at X = 1. -/
theorem positiveClassification177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    (∃ h a X D L U, 0 < X ∧ jointBare b f h a X 177 D L U sharp) ↔ dryOnly f b = false := by
  constructor
  · rintro ⟨_,_,_,_,_,_,pos,profile⟩
    cases test : dryOnly f b
    · rfl
    · exact absurd (forcedZero test profile) (Nat.ne_of_gt pos)
  · intro yes
    obtain ⟨_,_,_,_,_,profile⟩ := positiveProfile177 (f:=f) vb (by simp [positive,ok,yes])
    exact ⟨_,_,1,_,_,_,by decide,profile sharp⟩

/-- One assignment simultaneously minimises H and positive integral X. -/
theorem positiveMinimum177 (vb : b.valid 35) (ok : positive f b) (sharp : Bool) :
    IsLeast {p : ℕ × ℕ | 0 < p.2 ∧ ∃ a D L U, jointBare b f p.1 a p.2 177 D L U sharp}
      (Fringe.floor b f,1) := by
  obtain ⟨_,D,L,U,_,profile⟩ := positiveProfile177 vb ok
  refine ⟨⟨Nat.one_pos,_,D,L,U,profile sharp⟩,?_⟩
  rintro p ⟨pos,_,_,_,_,witness⟩
  exact ⟨witness.1.1.lower,pos⟩

theorem positiveCount177 :
    (choices.map fun f => ((branches 35).filter (positive f)).length).sum = 119 ∧
    ((branches 35).filter fun b => choices.any fun f => positive f b).length = 51 ∧
    ∀ b : Branch, b.valid 35 → ∀ f, retained f b → ∀ sharp,
      ((∃ h a X D L U, 0 < X ∧ jointBare b f h a X 177 D L U sharp) ↔ positive f b) := by
  refine ⟨by rw [positiveGrid177.1]; decide,positiveGrid177.2.1,?_⟩
  intro b vb f ok sharp
  rw [positiveClassification177 vb ok sharp]
  simp [positive,ok]

/-- The positive assignments obstruct every signed price at X = 1. -/
theorem positiveObstruction177 (vb : b.valid 35) (ok : positive f b)
    (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee : ℤ) (l : Bounds) (c : ℕ) :
    let h := Fringe.floor b f
    ¬ Bare.Fits b f h (38-h) 1 (First.root f) (problem 177)
        o w rate price fee 94 35 (-20) l c := by
  obtain ⟨_,_,_,_,unit,all⟩ := positiveProfile177 vb ok
  exact bareObstruction unit (all _)

#print axioms positiveClassification177
#print axioms positiveMinimum177
#print axioms positiveCount177
#print axioms positiveObstruction177
end Erdos151.Cap21.Paired
