import order67_lean.lowerdensity.PriceTen
import order67_lean.lowerdensity.SmallData
import order67_lean.r13survival.Light

/-! Relabelling and heavy-mask transport for unprescribed prices.
All degrees in the mask are measured in the same individual Q. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 PathRank
open scoped Classical
variable {G Q : Host} {v : V}

namespace Small

def Census : Prop :=
  ∀ n, 8 ≤ n → n ≤ 9 → ∀ L : Graph (Fin n), Ten.Shape L →
    ∃ c ∈ cases89, Nonempty (Ten.Relabel L c.rows)

def ByDegree (c : Case) (s : Nat) : Prop :=
  ∃ i : Fin c.rows.length, s.testBit i.val = true ∧
    c.rows.length - 5 < bits c.rows.length (c.rows.get i)

/-- No local inequality appears here. Each unproved clause asserts
that the designated positions cannot all have degree eight in Q. -/
def Screens (Q : Host) : Prop :=
  ∀ v, support Q v → degree Q v ≤ 9 → ∀ c ∈ cases89, ∀ a : Ten.Frame Q v c.rows,
    ∀ s ∈ c.clauses, ¬ ByDegree c s →
      ∃ i : Fin c.rows.length, s.testBit i.val = true ∧ 9 ≤ degree Q (a.f i)

theorem force {c : Case} {s m : Nat} (k : K4Free Q) (minim : Minimal Q)
    (a : Chart Q v c.group m) (p : ByDegree c s) :
    ∃ i : Fin c.rows.length, s.testBit i.val = true ∧ 9 ≤ degree Q (a.f i) := by
  obtain ⟨i,h,t⟩ := p
  refine ⟨i,h,?_⟩
  have e := a.adj i
  have d : c.rows.length = degree Q v := a.size
  have lo := WitnessCore.minimum_degree k minim (show support Q (a.f i) from ⟨v,Q.symm e⟩)
  have de : bits c.rows.length (c.rows.get i) = count (fun z => Q.adj v z ∧ Q.adj (a.f i) z) := by
    simpa only [joint,and_true,Case.group] using a.codegree i
  have rev : bits c.rows.length (c.rows.get i) = count (fun z => Q.adj (a.f i) z ∧ Q.adj v z) := by
    simpa only [joint,and_true,Case.group] using
      (a.codegree i).trans (joint_swap Q v (a.f i) (fun _ => True))
  have small := (R13.root_strong k minim (show support Q (a.f i) from ⟨v,Q.symm e⟩)).codegree k (Q.symm e)
  have dl := WitnessCore.minimum_degree k minim (show support Q v from ⟨_,e⟩)
  by_cases h8 : degree Q v = 8 ∧ degree Q (a.f i) = 8
  · have := R13.light_codegree k minim e h8.1 h8.2
    omega
  omega

theorem nineLocal (k : K4Free Q) (m : Minimal Q) (census : Census) (screens : Screens Q) :
    NineLocal Q (fun _ => False) := by
  intro v hv hi
  have root := R13.root_strong k m hv.1
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.numberBase Case.rows cases89 k root
    (fun _ e => m.two_triangles e) (census _ root.1 hi)
  let M := Ten.pack ((List.finRange c.rows.length).filter fun i => decide (9 ≤ degree Q (a.f i)))
  let mask := M % 2^c.rows.length
  have sm : mask < 2^c.rows.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  let ch : Chart Q v c.group mask := ⟨a.f,a.inj,a.adj,a.onto,a.row,fun i => by
    have lt : i.val < c.rows.length := i.isLt
    unfold mask M
    rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
      Ten.reads _ (show Fin c.rows.length from i),List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => .inr h.2,fun h => ⟨List.mem_finRange _,h.resolve_left id⟩⟩⟩
  have hits : hit mask c.clauses = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have someHit : ∃ i : Fin c.rows.length, s.testBit i.val = true ∧ 9 ≤ degree Q (ch.f i) := by
      by_cases p : ByDegree c s
      · exact force k m ch p
      exact screens _ hv.1 hi _ hc a s hs p
    obtain ⟨i,si,big⟩ := someHit
    apply bne_iff_ne.mpr
    intro zero
    have h := congrArg (fun t => Nat.testBit t i.val) zero
    simp [Nat.testBit_and,si,(ch.heavy i).mpr big] at h
  exact bound (List.all_eq_true.mp checked c hc) sm hits ch
    (fun _ h => WitnessCore.minimum_degree k m h)

end Small

structure Tables : Prop where
  small : Small.Census
  ten : Ten.Census
  smallScreen : ∀ Q : Host, K4Free Q → Minimal Q → Small.Screens Q
  tenScreen : ∀ Q : Host, K4Free Q → Minimal Q → Ten.Screens Q

theorem Tables.tests (t : Tables) (k : K4Free Q) (m : Minimal Q) : PriceTests Q :=
  ⟨Small.nineLocal k m t.small (t.smallScreen Q k m), Ten.tenTest k m t.ten (t.tenScreen Q k m)⟩

end Erdos151.Order67.LowerDensity
