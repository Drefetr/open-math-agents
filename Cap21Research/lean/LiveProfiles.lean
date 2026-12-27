import LiveModel
import SevenProfiles

/-! Weighted tests at the obstruction cell. Repeated indices allow a row
    or even the same pair to split between different labels. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

abbrev Entries := List (Tag × Label)
def tags (U : Entries) := U.map Prod.fst
def lastExtra (L : Profile) := ws L fun y => if y.role = Role.last then y.e else 0

def tally (L : Profile) (U : Entries) (f : CutRow → ℤ → Label → ℤ) : ℤ :=
  (U.map fun u => match (stayRows L)[u.1.index]? with
    | none => 0
    | some (_,x) => (u.1.count:ℤ)*f x ((u.1.left:ℤ)+u.1.right) u.2).sum

def localOK (L : Profile) (u : Tag × Label) : Bool :=
  match (stayRows L)[u.1.index]? with
  | none => false
  | some (_,x) => decide (x.q ≤ x.m ∧ Valid 6 x ((u.1.left:ℤ)+u.1.right) u.2)

def certificates (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  (U.all (localOK L)) ∧
  Budget (atOrder n) D (lastExtra L) (jointSeven L (tags U)).crossing
    (jointSeven L (tags U)).slack2 (tally L U fun _ _ l => l.loss)
    (tally L U fun x d l => gap x d l.loss) (tally L U fun _ _ l => l.onSet)
    (tally L U fun _ _ l => l.link) (tally L U fun _ _ l => l.extra)

def jointLive (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointWithSeven n D L (tags U) ∧ certificates n D L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Decidable (jointLive n D L U) := by
  unfold jointLive certificates Budget
  infer_instance

/-- Projections independent of the assignment of losses and live labels.
    Preserve the tag counts even when a tag is split further. -/
structure Projection where
  width : ℤ
  seven : ℤ
  eight : ℤ
  rounded : ℤ
  crossing : ℤ
  slack : ℤ
  final : ℤ
  deriving DecidableEq

def project (L : Profile) (ts : List Tag) : Projection :=
  let tally := tagTotals (stayRows L) ts
  let b := jointSeven L ts
  ⟨tally (possible 6), tally (forced 6 7), tally (forced 6 8),
    b.rounded, b.crossing, b.slack2, lastExtra L⟩

def Projection.bounds (a : Projection) (D : ℤ) : ℤ × ℤ × ℤ :=
  let spare := a.crossing + a.slack / 2 - a.rounded
  (a.width, a.seven + spare, a.eight + 8*D + a.final + spare)

private theorem sum_limits (L : Profile) (U : Entries) (ok : U.all (localOK L)) :
    let tot := tagTotals (stayRows L) (tags U)
    let c := tally L U fun _ _ l => l.onSet
    let z := tally L U fun _ _ l => l.link
    let b := tally L U fun _ _ l => l.loss
    let g := tally L U fun x d l => gap x d l.loss
    c ≤ tot (possible 6) ∧
    c + tot roundedGap ≤ tot (forced 6 7) + b + g ∧
    c + tot roundedGap ≤ tot (forced 6 8) + z + b + g := by
  induction U with
  | nil => simp [tags,tally,tagTotals]
  | cons u us ih =>
    obtain ⟨hu,ht⟩ := Bool.and_eq_true_iff.mp ok
    specialize ih ht
    unfold localOK at hu
    cases he : (stayRows L)[u.1.index]? with
    | none => rw [he] at hu; contradiction
    | some p =>
      obtain ⟨n,x⟩ := p
      rw [he] at hu
      obtain ⟨hq,h⟩ := of_decide_eq_true hu
      obtain ⟨i,j,k⟩ := limits h hq
      have nn := Int.natCast_nonneg u.1.count
      have a := mul_le_mul_of_nonneg_left i nn
      have b := mul_le_mul_of_nonneg_left j nn
      have c := mul_le_mul_of_nonneg_left k nn
      simp only [tags,tally,tagTotals,List.map_cons,List.sum_cons] at ih ⊢
      simp only [tagCost,he,mul_add] at ih b c ⊢
      omega

theorem necessary {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : certificates n D L U) :
    let b := (project L (tags U)).bounds D
    19*D ≤ b.1 ∧ 19*D ≤ b.2.1 ∧ 19*D ≤ b.2.2 := by
  have sum := sum_limits L U h.1
  obtain ⟨loss,charge,count,link,_⟩ := h.2
  change D*(19:ℤ) ≤ _ at count
  simp only [Projection.bounds,project,jointSeven,sevenTotals] at loss charge ⊢
  omega

#print axioms necessary
end Erdos151.Cap21.Limit.LiveCell
