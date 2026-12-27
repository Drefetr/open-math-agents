import ForkPrices
import SharedCorner

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork

def supportMass (L : Profile) (U : Entries) :=
  (tally L U fringe, ws L fun y => if y.gone then high y.e else 0)

def supportOK (f : Support) (D : ℤ) (L : Profile) (U : Entries) :=
  Erdos151.PriceCheck.Paired.Live.Fork.passes f.fringe D (supportMass L U).1 ∧ Erdos151.PriceCheck.Paired.Live.Fork.passes f.high D (supportMass L U).2

instance (f : Support) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (supportOK f D L U) := by unfold supportOK; infer_instance

def forkOver (f : Support) (t : Test) (L : Profile) :=
  ws L fun y => if y.gone then overflow f t y.e else 0

def forkBase (f : Support) (t : Test) (L : Profile) (U : Entries) :=
  tally L U (gain f t) + (share t:ℤ)*(jointSeven L (tags U)).slack2

def forkBalance (b : Branch) (f : Support) (t : Test) (D : ℤ) (L : Profile) (U : Entries) :=
  forkBase f t L U + forkOver f t L - D*target b f t

def jointFork (b : Branch) (f : Support) (n : ℕ) (D : ℤ) (L : Profile) (U : Entries)
    (sharp : Bool) : Prop :=
  jointShared b n D L U sharp ∧ supportOK f D L U ∧ ∀ t, 0 ≤ forkBalance b f t D L U

def forkChecks (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  cornerChecks b D L U ∧ supportOK f D L U ∧
  0 ≤ forkBalance b f .survivor D L U ∧ 0 ≤ forkBalance b f .deletion D L U ∧
  ∀ w, (∀ ext, 0 ≤ forkBalance b f (.outside w ext) D L U) ∧
    (∀ m : Fin 22, 0 ≤ forkBalance b f (.delayed w m.val) D L U) ∧
    D*target b f (.delayed w 22) ≤ forkBase f (.delayed w 22) L U

instance (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (forkChecks b f D L U) := by unfold forkChecks; infer_instance

theorem forkChecks.all {b : Branch} {f : Support} {D : ℤ} {L : Profile} {U : Entries}
    (h : forkChecks b f D L U) (sharp : Bool) : jointFork b f 177 D L U sharp := by
  obtain ⟨prior,ok,a,c,tests⟩ := h
  refine ⟨prior.all sharp,ok,fun t => ?_⟩
  cases t with
  | survivor => exact a
  | deletion => exact c
  | outside w ext => exact (tests w).1 ext
  | delayed w m =>
    obtain ⟨_,small,large⟩ := tests w
    by_cases lt : m < 22
    · exact small ⟨m,lt⟩
    have le : target b f (.delayed w m) ≤ target b f (.delayed w 22) := by
      simp only [target]
      apply mul_le_mul_of_nonneg_right <;> omega
    have nn : 0 ≤ forkOver f (.delayed w m) L := by
      unfold forkOver ws
      apply List.sum_nonneg
      intro i hi
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
      apply mul_nonneg (Int.natCast_nonneg _)
      dsimp only
      split
      · simp only [overflow]; positivity
      · exact le_rfl
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le prior.2.1.1.le).trans
      (large.trans (le_add_of_nonneg_right nn)))

#print axioms forkChecks.all
end Erdos151.Cap21.Limit.LiveCell
