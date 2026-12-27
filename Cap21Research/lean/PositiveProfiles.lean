import BareProfiles

/-! A positive crossing certificate at the minimum H. The choice
    A + H = 38 and X = 1 is only used to construct witnesses. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Fringe (Block)
open Layers (Branch)
open Fork (Support)

def backsOne (t : Block) : Prop :=
  ∃ D L U, eightChecks t (38-t.amount) D L U ∧ bareMass L U = D

theorem backsOne.profile {t : Block} {b : Branch} {f : Support}
    (ok : backsOne t) (inside : t.contains b f) :
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f (Fringe.floor b f) (38-Fringe.floor b f) 1 177 D L U sharp := by
  obtain ⟨D,L,U,test,one⟩ := ok
  simp only [Block.contains,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at inside
  obtain ⟨⟨rfl,amount⟩,mem⟩ := inside
  refine ⟨D,L,U,?_⟩
  rw [← amount]
  obtain ⟨unit,both⟩ := test.profile mem
  exact ⟨unit,fun sharp => ⟨both sharp,by simpa using one⟩⟩

#print axioms backsOne.profile
end Erdos151.Cap21.Limit.LiveCell
