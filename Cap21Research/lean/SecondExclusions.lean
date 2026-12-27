import SecondQuotes
import MaxCertificates
import SecondColumns00
import SecondColumns01
import SecondColumns02
import SecondColumns03
import SecondColumns04
import SecondColumns05
import SecondColumns06
import SecondColumns07
import SecondColumns08
import SecondColumns09
import SecondColumns10

namespace Erdos151.Cap21.Limit.StepTwo
open MaxScreen Maximum LiveCell
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem valid0 : quote0.valid := reuse proved1
theorem valid1 : quote1.valid := reuse proved16
theorem valid2 : quote2.valid := reuse proved24
theorem valid3 : quote3.valid := reuse proved30
theorem valid4 : quote4.valid := reuse proved31
theorem valid5 : quote5.valid := reuse proved48
theorem valid6 : quote6.valid :=
  ⟨caps0,charge0,checked0,reduced0.1,Or.inl signed0,reduced0.2⟩
theorem valid7 : quote7.valid :=
  ⟨caps1,charge1,checked1,reduced1.1,Or.inl signed1,reduced1.2⟩
theorem valid8 : quote8.valid :=
  ⟨caps2,charge2,checked2,reduced2.1,Or.inl signed2,reduced2.2⟩
theorem valid9 : quote9.valid :=
  ⟨caps3,charge3,checked3,reduced3.1,Or.inl signed3,reduced3.2⟩
theorem valid10 : quote10.valid :=
  ⟨caps4,charge4,checked4,reduced4.1,Or.inl signed4,reduced4.2⟩
theorem valid11 : quote11.valid :=
  ⟨caps5,charge5,checked5,reduced5.1,Or.inl signed5,reduced5.2⟩
theorem valid12 : quote12.valid :=
  ⟨caps6,charge6,checked6,reduced6.1,Or.inl signed6,reduced6.2⟩
theorem valid13 : quote13.valid :=
  ⟨caps7,charge7,checked7,reduced7.1,Or.inl signed7,reduced7.2⟩
theorem valid14 : quote14.valid :=
  ⟨caps8,charge8,checked8,reduced8.1,Or.inl signed8,reduced8.2⟩
theorem valid15 : quote15.valid :=
  ⟨caps9,charge9,checked9,reduced9.1,Or.inl signed9,reduced9.2⟩
theorem valid16 : quote16.valid :=
  ⟨caps10,charge10,checked10,reduced10.1,Or.inl signed10,reduced10.2⟩

theorem allQuotes : ∀ r ∈ quotes, r.valid := by
  simp only [quotes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,valid12,valid13,valid14,valid15,valid16,by simp⟩

open Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live

def cutoff (f : Fork.Support) : ℤ := if f.high then 5 else 4

/-- At each excluded point every previous witness has strictly between
    one and two units in this band. Even Z may have fractional mass. -/
theorem forcedGap {v : Point} (bad : v ∈ blocked) {h a D L U sharp}
    (profile : jointBare v.pair v.flags h a v.bound 177 D L U sharp) :
    D < ws L (bandWeight (cutoff v.flags)) ∧
    ws L (bandWeight (cutoff v.flags)) < 2*D := by
  obtain ⟨⟨v,t,steps⟩,mem,rfl⟩ := List.mem_map.mp bad
  have thresholds : (rejected.all fun u => decide (cutoff u.1.flags = u.2.1)) = true := by
    decide +kernel
  have eq : cutoff v.flags = t := of_decide_eq_true (List.all_eq_true.mp thresholds _ mem)
  change D < ws L (bandWeight (cutoff v.flags)) ∧ ws L (bandWeight (cutoff v.flags)) < 2*D
  rw [eq]
  obtain ⟨z,unit,lo,hi⟩ := firstScore profile
  have key : bandOf z ∈ interval 6 (if v.flags.high then 13 else 11) := by
    unfold bandOf
    apply in_interval (by omega)
    dsimp only at hi
    split <;> split at hi <;> first | contradiction | omega
  have ok : screen quotes v t steps := List.all_eq_true.mp tests _ mem
  have both := List.all_eq_true.mp ok _ key
  have fail (large : Bool) (regime : side L D t large) : False := by
    obtain ⟨s,_,hs⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp both large (by cases large <;> simp))
    exact test_sound allQuotes s hs profile unit lo rfl regime
  exact ⟨lt_of_not_ge (fail false),lt_of_not_ge (fail true)⟩

theorem impossible {v : Point} (bad : v ∈ blocked) {h a Z D L U sharp}
    (profile : jointSecond v.pair v.flags h a v.bound Z 177 D L U sharp) : False := by
  obtain ⟨⟨v,t,steps⟩,mem,rfl⟩ := List.mem_map.mp bad
  exact screen_sound (v:=v) (t:=t) (steps:=steps) allQuotes
    (List.all_eq_true.mp tests _ mem) profile

#print axioms allQuotes
#print axioms forcedGap
#print axioms impossible
end Erdos151.Cap21.Limit.StepTwo
