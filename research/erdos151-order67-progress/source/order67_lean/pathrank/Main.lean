import order67_lean.pathrank.Partition
import order67_lean.pathrank.Ten
import order67_lean.pathrank.Assemble
import order67_lean.pathrank.Restoration
import order67_lean.pathrank.Eleven
import order67_lean.pathrank.Forcing
import order67_lean.pathrank.Light
import order67_lean.pathrank.LinkCap

/-! Conditional reduction of the individual rank bound to local tests.
In particular there is no ten-position price input on Q. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 Lower33

variable {G Q : Host}

theorem CatalogueCover.nine (cov : CatalogueCover Q) (lo : MinEight Q) :
    NineLocal Q (fun _ => False) := by
  intro w hw top
  obtain ⟨g,hg,m,hm,⟨a⟩⟩ := cov.raw w hw top
  have all := List.all_eq_true.mp checkedSlack g hg
  unfold Group.tenCheck at all
  have test := of_decide_eq_true (List.all_eq_true.mp all m hm)
  rw [a.ordered_transfer,a.ten_transfer hw.2 (fun i h => lo i h.1),a.size] at test
  exact test

def Missed (Q : Host) (v x y z : V) : Prop :=
  ∃ u, Q.adj v u ∧ degree Q u = 8 ∧ ¬ pathSet x y z u

/-- The two tests on prescribed graphs only need to cover genuinely
omitted light neighbours. Every such H satisfies full criticality. -/
structure Inputs (Q : Host) : Prop where
  admission : SeedAdmission Q
  placement : ∀ v x y z H, degree Q v ≤ 9 → Missed Q v x y z → PathCore Q H v x y z →
    Failure.Critical H (pathSet x y z) → PivotCensus H x y z
  prices : ∀ v x y z H, degree Q v ≤ 9 → Missed Q v x y z → PathCore Q H v x y z →
    Failure.Critical H (pathSet x y z) → 19 ≤ order H → order H + 2 ≤ order Q →
    RawCover H (pathSet x y z) ∧ TenFew H (pathSet x y z)

/-- Only an individual minimal witness in the requested range is used.
The proof of light coverage here is local to the strict violation. -/
theorem lightCovered (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (lo : 26 ≤ order Q) (top : order Q ≤ 31) (hi : exc Q ≤ 18)
    (bad : 102 * exc Q < 64 * (order Q : Int)) (input : Inputs Q) : LightCovered Q := by
  intro v d x y z bp u vu du
  apply Classical.byContradiction
  intro out
  obtain ⟨H,p⟩ := bp.core w.2
  have kq := k.mono (w.1.trans (marked_sub G))
  have eight : MinEight Q := minimum k w
  have cov := input.admission.cover kq w.2.1
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((input.placement v x y z H d ⟨u,vu,du,out⟩ p crit).test crit)
  have two := two_omitted (Q := Q) (H := H) ⟨⟨_,vu⟩,p.centre⟩
    ⟨⟨_,Q.symm vu⟩,p.omitted kq vu du out⟩ vu
  have size := omitted_size p.subQ
  obtain ⟨raw,ten⟩ := input.prices v x y z H d ⟨u,vu,du,out⟩ p crit (p.order19 kq tests) (by omega)
  have low : ∀ i, outsideSet H (pathSet x y z) i → 8 ≤ degree H i :=
    fun _ h => p.minimum kq h.1 h.2
  exact reject_omission k cap w lo top hi bad p vu du out (cov.diamond eight)
    (cov.nine eight) (raw.small low (ten.all crit)) tests (raw.outsideDiamond low)
    (fun _ => elevenData kq eight (cov.diamond eight) (cov.pair eight)
      (fun _ eq S sub small => lightLink cov eq S sub small) (by omega))

theorem individual (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (lo : 26 ≤ order Q) (top : order Q ≤ 31) (hi : exc Q ≤ 18) (input : Inputs Q) :
    64 * (order Q : Int) ≤ 102 * exc Q := by
  apply Int.le_of_not_gt
  intro bad
  have cov := input.admission.cover (k.mono (w.1.trans (marked_sub G))) w.2.1
  exact (Int.not_lt_of_ge (endpoints (minimum k w) cov
    (lightCovered k cap w lo top hi bad input))) bad

def Certificates (G : Host) : Prop :=
  ∀ Q, Witness G Q → 26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 → Inputs Q

theorem rankBound (k : K4Free G) (cap : Cap G) (cert : Certificates G) : RankBound G :=
  fun Q w lo top hi => individual k cap w lo top hi (cert Q w lo top hi)

theorem atLeast18 (k : K4Free G) (cap : Cap G) (cert : Certificates G)
    (bad : ¬ Colourable (marked G)) (floor27 : WitnessCore.OrderFloor G 27)
    (density : (supportSize G : Int) < 2 * exc (J G)) : 18 ≤ exc (J G) :=
  Lower33.atLeast18 k bad floor27 (rankBound k cap cert) density

theorem skipMiddle (k : K4Free G) (cap : Cap G) (cert : Certificates G)
    (bad : ¬ Colourable (marked G)) (e : exc (J G) ≤ 18)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  Lower33.skipMiddle k bad (rankBound k cap cert) e span

end Erdos151.Order67.PathRank
