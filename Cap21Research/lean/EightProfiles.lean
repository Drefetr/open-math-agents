import FringeProfiles

/-! Count the nonlive survivors of initial marked degree eight on exactly
    the same attached rows as the broad-only count and first deletion. -/
namespace Erdos151.PriceCheck.Paired.Live.Eight

abbrev indicator := Nine.selectedSize (Layers.pickRows false)

end Erdos151.PriceCheck.Paired.Live.Eight

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Fringe (Block)
open Fork (Support)
open Layers (Branch)

def eightMass (L : Profile) (U : Entries) := tally L U Eight.indicator

def jointEight (b : Branch) (f : Support) (h a n : ℕ) (D : ℤ) (L : Profile) (U : Entries)
    (sharp : Bool) : Prop :=
  jointFringe b f h n D L U sharp ∧ eightMass L U = D*a

def eightChecks (t : Block) (a : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  fringeChecks t D L U ∧ eightMass L U = D*a

instance (t : Block) (a : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (eightChecks t a D L U) := by unfold eightChecks; infer_instance

theorem eightChecks.profile {t : Block} {a : ℕ} {D L U} {b : Branch}
    (ok : eightChecks t a D L U) (mem : b ∈ t.points) :
    firstUnit D L (First.root t.support) ∧
      ∀ sharp, jointEight b t.support t.amount a 177 D L U sharp := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok.1.2 b mem)
  exact ⟨h.2,fun sharp => ⟨⟨h.all sharp,ok.1.1⟩,ok.2⟩⟩

/-- A sufficient construction for the surviving region. The sum 38
    is a choice of witnesses, never a restriction on the checker. -/
def backs38 (t : Block) : Prop := ∃ D L U, eightChecks t (38-t.amount) D L U

theorem backs38.profile {t : Block} {b : Branch} {f : Support}
    (ok : backs38 t) (inside : t.contains b f) :
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointEight b f (Fringe.floor b f) (38-Fringe.floor b f) 177 D L U sharp := by
  obtain ⟨D,L,U,test⟩ := ok
  simp only [Block.contains,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at inside
  obtain ⟨⟨rfl,amount⟩,mem⟩ := inside
  refine ⟨D,L,U,?_⟩
  rw [← amount]
  exact test.profile mem

#print axioms eightChecks.profile
#print axioms backs38.profile
end Erdos151.Cap21.Limit.LiveCell
