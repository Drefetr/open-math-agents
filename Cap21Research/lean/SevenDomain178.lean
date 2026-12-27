import SevenUpper178

/-! No joint profile at (94,35,−20) can pass the full bare-degree
    deficit test. The bound scales with any positive denominator. -/
namespace Erdos151.Cap21.Limit
open Erdos151.Adaptive.Trial

variable {L : Profile} {tags : List Tag} {D : ℤ}

/-- With F the sum of the full deficits, even the weaker upper bound
    2F ≤ P + 4X is impossible. Neither the host alphabet nor the
    multiplicities are restricted beyond the given predicates. -/
theorem sevenGap178 (fit : feasible 178 D (withTags L tags))
    (link : attached (stayRows L) tags) :
    106345*D ≤ 1800*(2*(jointSeven L tags).bare -
      ws (withTags L tags) Sample.paid - 4*(jointSeven L tags).crossing) := by
  have cr : ws (withTags L tags) Sample.crossing = (jointSeven L tags).crossing := by
    rw [At178.hostSum_eq L tags (f := Sample.crossing)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.crossing,Sample.gone,Sample.graph])]
    rfl
  have h := (Seven.lower fit).trans (Seven.upper fit link)
  rw [cr] at h
  omega

/-- The second inequality of SevenTotals.Fits fails strictly, even
    after allowing another 59 units per denominator and ignoring R. -/
theorem sevenDeficit178 (h : joint 178 D L tags) :
    (jointSeven L tags).slack2 + 4*(jointSeven L tags).crossing +
      59*D + 2*exteriorMarked L < 2*(jointSeven L tags).bare := by
  have slack : (jointSeven L tags).slack2 =
      ws (withTags L tags) Sample.paid - 2*exteriorMarked L := paid_slack21 h
  have gap := sevenGap178 h.2.1 h.2.2.1
  have pos := h.2.1.1
  omega

theorem failsSeven178 (h : joint 178 D L tags) : ¬ (jointSeven L tags).Fits := by
  have nn : 0 ≤ exteriorMarked L := by
    have z : ws L (fun _ => 0) = 0 := by simp [ws]
    rw [← z,exteriorMarked]
    exact Seven.ws_mono fun a _ => by split <;> simp
  have deficit := sevenDeficit178 h
  have pos := h.2.1.1
  intro ok
  have test := ok.2.1
  omega

/-- Existential quantification over the full host and tag lists. -/
def JointWithSevenAt178 (D : ℤ) : Prop :=
  ∃ (L : Profile) (tags : List Tag), jointWithSeven 178 D L tags

theorem noJointWithSeven178 (D : ℤ) : ¬ JointWithSevenAt178 D := by
  rintro ⟨L,tags,old,tests⟩
  exact failsSeven178 old.1 tests

theorem sevenDenominators178 : ¬ JointWithSevenAt178 1 ∧ ¬ JointWithSevenAt178 2 :=
  ⟨noJointWithSeven178 1,noJointWithSeven178 2⟩

#print axioms sevenGap178
#print axioms sevenDeficit178
#print axioms failsSeven178
#print axioms noJointWithSeven178
#print axioms sevenDenominators178
end Erdos151.Cap21.Limit
