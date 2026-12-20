import order67_lean.r13survival.Census
import order67_lean.r13survival.Endpoint
import order67_lean.r13survival.Sieve

/-! The three finite stages are independent of pricing. Each raw row
depends only on a matrix and an excess vector. No order-specific path
screen is part of the domain. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

variable {G Q : Host} {x : V} {matrices : Matrices} {inputs : InputsList}
  {raw rows : List Row} {r : Rate}

structure RootTests (Q : Host) : Prop where
  four : K4Free Q
  caps : AllCaps Q
  shape : ∀ x, support Q x → ∀ {n} {L : Link n}, Numbering Q x L → Shape L
  light : ∀ x y, Q.adj x y → degree Q x = 8 → degree Q y = 8 →
    count (shared Q x y) ≤ 3
  endpoint : EndpointTest Q
  triangle : TriangleTest Q
  recolour : RecolourTest Q
  sieve : ∀ x, support Q x → SieveTest Q x

theorem root_tests (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) : RootTests Q :=
  ⟨k,caps,fun _ hx _ _ a => a.shape k m hx,fun _ _ => light_codegree k m,
    endpoint m,triangle_test m,recolour_test Q,fun _ => sieve_test m⟩

def DiamondFree (Q : Host) : Prop := ∀ x y, Q.adj x y → degree Q x = 8 → degree Q y = 8 →
  count (fun z => Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8) ≤ 1

/-- At eight and nine only the two masks of a pre-screen seed are
required at this step. -/
def SmallMasks (matrices : Matrices) (inputs : InputsList) (Q : Host) : Prop :=
  ∀ n, 8 ≤ n → n ≤ 9 → ∀ b ∈ matrices n, ∀ w : Fin n → Nat,
    ∀ x, Numbering Q x (⟨matrixEdge b,w⟩ : Link n) →
    ∃ h f, (⟨b,h,f⟩ : Seed n) ∈ inputs n ∧
      ∀ i : Fin n, (h.testBit i.val = true ↔ 1 ≤ w i) ∧ (f.testBit i.val = true → 2 ≤ w i)

def MaskCoverage (matrices : Matrices) (inputs : InputsList) : Prop :=
  ∀ Q, RootTests Q → Minimal Q → SmallMasks matrices inputs Q

/-- A route through the shared four-star certificate. Its bank, combination
checks and seven matrix checks are separate obligations. -/
theorem maskCoverage_of_diamond (census : Census matrices) (d : Diamond.Instance)
    (checks : ∀ b ∈ matrices 8, Diamond.localOK d.bank d.X d.Z
      (Diamond.matrix (⟨matrixEdge b,fun _ => 0⟩ : Link 8)) = true)
    (small : ∀ Q, RootTests Q → DiamondFree Q → SmallMasks matrices inputs Q) :
    MaskCoverage matrices inputs := by
  intro Q tests m
  have cov : Diamond.Coverage Q d := by
    apply Diamond.Coverage.of_numberings
    intro x dx
    have hx : support Q x := Classical.byContradiction fun no => by
      have := isolated no
      omega
    obtain ⟨b,hb,w,num⟩ := representative census tests.four m tests.caps hx dx
    exact ⟨_,num,checks b hb⟩
  exact small Q tests (fun _ _ => Diamond.light_common d cov tests.four m)

/-- The Gen.cpp output obligation quantifies over finite numbered
matrices, masks and degree words only. -/
def Emits (inputs : InputsList) (raw : List Row) : Prop :=
  ∀ n, 8 ≤ n → n ≤ 12 → ∀ s ∈ inputs n, ∀ w,
    s.Allowed w → (s.label w).Screens → (s.label w).row ∈ raw

structure Certificate (rows : List Row) where
  matrices : Matrices
  inputs : InputsList
  raw : List Row
  census : Census matrices
  small : MaskCoverage matrices inputs
  large : ∀ n, 10 ≤ n → n ≤ 12 → ∀ b ∈ matrices n, (⟨b,0,0⟩ : Seed n) ∈ inputs n
  emits : Emits inputs raw
  trace : Prunes raw rows

theorem Certificate.seed (c : Certificate rows) (tests : RootTests Q) (m : Minimal Q)
    (hx : support Q x) :
    ∃ s ∈ c.inputs (degree Q x), Nonempty (Represents Q x s) := by
  have bounds := (tests.caps x hx).range
  obtain ⟨b,hb,w,⟨a⟩⟩ := representative c.census tests.four m tests.caps hx rfl
  by_cases small : degree Q x ≤ 9
  · obtain ⟨h,f,mem,bits⟩ := c.small Q tests m _ bounds.1 small b hb w x a
    refine ⟨_,mem,⟨⟨a.f,a.inj,a.adj,a.onto,a.edge,?_,?_⟩⟩⟩
    · intro _ i
      change h.testBit i.val = true ↔ _
      rw [(bits i).1,a.label]
      change 1 ≤ w i ↔ 9 ≤ 8 + w i
      omega
    · intro _ i hi
      have := (bits i).2 hi
      rw [a.label]
      change 10 ≤ 8 + w i
      omega
  · have big : 10 ≤ degree Q x := by omega
    exact ⟨_,c.large _ big bounds.2 b hb,large_represents a big⟩

theorem actual_guards (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (hx : support Q x) :
    Guards Q x := by
  apply guards caps hx
  intro y xy
  have h : count (shared Q y x) + 4 ≤ degree Q y :=
    (root_strong k m ⟨x,Q.symm xy⟩).codegree k (Q.symm xy)
  rw [shared_comm Q y x] at h
  exact h

theorem Certificate.raw_member (c : Certificate rows) (k : K4Free Q) (m : Minimal Q)
    (caps : AllCaps Q) (starts : Starts Q) (hx : support Q x) : row Q x ∈ c.raw := by
  obtain ⟨s,mem,⟨a⟩⟩ := c.seed (root_tests k m caps) m hx
  have b := a.number caps
  have g := actual_guards k m caps hx
  rw [b.row_eq]
  exact c.emits _ g.range.1 g.range.2 s mem _ (a.allowed caps g) (b.screens k caps starts)

theorem Certificate.member (c : Certificate rows) (k : K4Free Q) (m : Minimal Q)
    (caps : AllCaps Q) (starts : Starts Q) : ∀ x, support Q x → row Q x ∈ rows :=
  c.trace.survive (row_partners k m caps starts) (fun _ => c.raw_member k m caps starts)

/-- Only the host's K₄-freeness is needed to pass to the individual witness.
The numerical rate sign condition is independent of all coverage evidence. -/
theorem survival_of_certificate (k : K4Free G) (c : Certificate rows)
    (ratesOK : PositiveRates r) : Survival G rows r := by
  intro Q w _ caps starts
  have four := k.mono (w.1.trans (marked_sub G))
  exact covers_of_raw four w.2 caps starts ratesOK c.trace
    (fun _ => c.raw_member four w.2 caps starts)

end Erdos151.Order67.R13
