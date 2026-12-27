import EightDual

/-! The crossing is counted on deleted hosts, independently of how the
    survivor weights are split into paired labels. The budget equates
    it to the sum of their bare losses. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Fork (Support)
open Layers (Branch)
open Fringe (Block)

def bareMass (L : Profile) (U : Entries) : ℤ := (jointSeven L (tags U)).crossing

def jointBare (b : Branch) (f : Support) (h a X n : ℕ) (D : ℤ) (L : Profile)
    (U : Entries) (sharp : Bool) : Prop :=
  jointEight b f h a n D L U sharp ∧ bareMass L U = D*X

variable {b : Branch} {f : Support} {h a X n : ℕ} {D : ℤ} {L : Profile}
    {U : Entries} {sharp : Bool}

theorem jointBare.loss (ok : jointBare b f h a X n D L U sharp) :
    tally L U (fun _ _ l => l.loss) = D*X :=
  ok.1.live.2.2.1.trans ok.2

/-- The value X is fixed by the host weights alone. -/
theorem sameBareMass (L : Profile) (U V : Entries) : bareMass L U = bareMass L V := rfl

theorem jointBare.unique {Y : ℕ} {V : Entries}
    (ok : jointBare b f h a X n D L U sharp)
    (other : jointBare b f h a Y n D L V sharp) : X = Y := by
  have pos := ok.1.live.1.1.1.2.1.1
  have eq : D*(X:ℤ) = D*Y := ok.2.symm.trans ((sameBareMass L U V).trans other.2)
  exact_mod_cast mul_left_cancel₀ (ne_of_gt pos) eq

/-- Keep the concrete host list, entries and denominator of each
    degree-eight certificate when checking the new constraint. -/
def backsZero (t : Block) : Prop :=
  ∃ D L U, eightChecks t (38-t.amount) D L U ∧ bareMass L U = 0

theorem backsZero.profile {t : Block} (ok : backsZero t) (inside : t.contains b f) :
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f (Fringe.floor b f) (38-Fringe.floor b f) 0 177 D L U sharp := by
  obtain ⟨D,L,U,test,zero⟩ := ok
  simp only [Block.contains,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at inside
  obtain ⟨⟨rfl,amount⟩,mem⟩ := inside
  refine ⟨D,L,U,?_⟩
  rw [← amount]
  obtain ⟨unit,both⟩ := test.profile mem
  exact ⟨unit,fun sharp => ⟨both sharp,by simpa using zero⟩⟩

#print axioms jointBare.loss
#print axioms sameBareMass
#print axioms jointBare.unique
#print axioms backsZero.profile
end Erdos151.Cap21.Limit.LiveCell
