import FirstProfiles

/-! Fix the broad-only mass in the same profile as the exact first host. -/
namespace Erdos151.PriceCheck.Paired.Live.Fringe
open Fork (Support)
open Layers (Branch)

def floor (b : Branch) (f : Support) : ℕ :=
  max (if f.fringe then 1 else 0) (b.broad - b.light)

structure Block where
  support : Support
  amount : ℕ
  points : List Branch

def Block.contains (t : Block) (b : Branch) (f : Support) : Bool :=
  t.support == f && t.amount == floor b f && t.points.contains b

end Erdos151.PriceCheck.Paired.Live.Fringe

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Fringe (Block)
open Fork (Support)
open Layers (Branch)

def jointFringe (b : Branch) (f : Support) (h n : ℕ) (D : ℤ) (L : Profile) (U : Entries)
    (sharp : Bool) : Prop :=
  jointFirst b f n D L U sharp ∧ (supportMass L U).1 = D*h

def fringeChecks (t : Block) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  (supportMass L U).1 = D*t.amount ∧
  (t.points.all fun b => decide (firstChecks b t.support D L U)) = true

instance (t : Block) (D : ℤ) (L : Profile) (U : Entries) : Decidable (fringeChecks t D L U) := by
  unfold fringeChecks
  infer_instance

def backed (t : Block) : Prop := ∃ D L U, fringeChecks t D L U

theorem backed.profile {t : Block} {b : Branch} {f : Support}
    (ok : backed t) (inside : t.contains b f) :
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointFringe b f (Fringe.floor b f) 177 D L U sharp := by
  obtain ⟨D,L,U,eq,all⟩ := ok
  simp only [Block.contains,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at inside
  obtain ⟨⟨rfl,amount⟩,mem⟩ := inside
  have h := of_decide_eq_true (List.all_eq_true.mp all b mem)
  exact ⟨D,L,U,h.2,fun sharp => ⟨h.all sharp,amount ▸ eq⟩⟩

#print axioms backed.profile
end Erdos151.Cap21.Limit.LiveCell
