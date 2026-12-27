import SecondScreen
import MaxRates
import SecondSigned0
import SecondSigned1
import SecondSigned2

namespace Erdos151.Cap21.Limit.StepTwo
open MaxScreen Maximum LiveCell
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def quote0 : Quote := ⟨r1,⟨0,0,0⟩⟩
def quote1 : Quote := ⟨r16,⟨0,0,0⟩⟩
def quote2 : Quote := ⟨r24,⟨0,0,0⟩⟩
def quote3 : Quote := ⟨r30,⟨0,0,0⟩⟩
def quote4 : Quote := ⟨r31,⟨0,0,0⟩⟩
def quote5 : Quote := ⟨r48,⟨0,0,0⟩⟩
def quote6 : Quote := ⟨⟨10,10,false,554168016,366417536,0,0,-113774250,604908⟩,charge0⟩
def quote7 : Quote := ⟨⟨13,13,true,-4247237283,-1153735908,0,-201712740,79438633,79444314⟩,charge1⟩
def quote8 : Quote := ⟨⟨13,13,true,-1600380777,-1879691112,0,-217354082,0,136210156⟩,charge2⟩
def quote9 : Quote := ⟨⟨13,13,false,-1670758581,0,71033640,0,0,43409530⟩,charge3⟩
def quote10 : Quote := ⟨⟨-20,8,false,-5510503623,460888496,97260380,0,0,702271⟩,charge4⟩
def quote11 : Quote := ⟨⟨9,9,false,-3144534842,415979146,0,0,0,591917⟩,charge5⟩
def quote12 : Quote := ⟨⟨13,13,false,-1667638271,0,73689300,76466181,0,42874791⟩,charge6⟩
def quote13 : Quote := ⟨⟨13,13,false,-1988576528,0,93372570,101238696,0,57880464⟩,charge7⟩
def quote14 : Quote := ⟨⟨10,10,false,-11019261300,436405016,0,-119893942,175732006,682498⟩,charge8⟩
def quote15 : Quote := ⟨⟨10,10,false,-2589398616,207268806,64438642,23515625,0,642172⟩,charge9⟩
def quote16 : Quote := ⟨⟨10,10,false,-776818307,236018648,139001152,13312878,-80558527,37355620⟩,charge10⟩

def quotes : List Quote := [
  quote0,quote1,quote2,quote3,quote4,quote5,quote6,quote7,quote8,quote9,quote10,quote11,quote12,quote13,quote14,quote15,quote16]

theorem reduced0 : plan0.ready ∧ reduceQuote plan0 charge0 = quote6 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced1 : plan1.ready ∧ reduceQuote plan1 charge1 = quote7 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced2 : plan2.ready ∧ reduceQuote plan2 charge2 = quote8 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced3 : plan3.ready ∧ reduceQuote plan3 charge3 = quote9 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced4 : plan4.ready ∧ reduceQuote plan4 charge4 = quote10 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced5 : plan5.ready ∧ reduceQuote plan5 charge5 = quote11 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced6 : plan6.ready ∧ reduceQuote plan6 charge6 = quote12 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced7 : plan7.ready ∧ reduceQuote plan7 charge7 = quote13 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced8 : plan8.ready ∧ reduceQuote plan8 charge8 = quote14 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced9 : plan9.ready ∧ reduceQuote plan9 charge9 = quote15 := by
  exact ⟨by decide +kernel,rfl⟩
theorem reduced10 : plan10.ready ∧ reduceQuote plan10 charge10 = quote16 := by
  exact ⟨by decide +kernel,rfl⟩

def rejected : List (Point × ℤ × List Step) := [
  ⟨⟨⟨false,false⟩,⟨10,10⟩,0⟩,4,[⟨10,10,0⟩,⟨11,11,0⟩,⟨15,15,0⟩,⟨6,14,37⟩,⟨2,2,0⟩]⟩,
  ⟨⟨⟨false,true⟩,⟨1,1⟩,29⟩,5,[⟨0,0,0⟩,⟨4,4,0⟩,⟨5,7,38⟩,⟨8,8,0⟩]⟩,
  ⟨⟨⟨false,true⟩,⟨4,4⟩,32⟩,5,[⟨0,0,0⟩,⟨3,3,0⟩,⟨9,9,0⟩,⟨13,13,0⟩]⟩,
  ⟨⟨⟨true,false⟩,⟨10,10⟩,2⟩,4,[⟨10,10,0⟩,⟨11,11,0⟩,⟨15,15,0⟩,⟨16,1,38⟩,⟨2,2,0⟩]⟩,
  ⟨⟨⟨true,true⟩,⟨2,5⟩,25⟩,5,[⟨0,0,0⟩,⟨3,3,0⟩,⟨12,12,0⟩,⟨13,13,0⟩]⟩]

def blocked := rejected.map Prod.fst

theorem tests : (rejected.all fun u => screen quotes u.1 u.2.1 u.2.2) = true := by
  decide +kernel

#print axioms tests
end Erdos151.Cap21.Limit.StepTwo
