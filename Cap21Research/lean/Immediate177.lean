import ImmediateFee
import SixthBand

/-! Two exact replacements at the (5,5) branch. The first six states
    are unchanged. The largest remaining preliminary height is 26. -/

namespace Erdos151.Cap21.Limit.ImmediateFee
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Adjusted177Hosts : Profile := [
  (86,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (1434,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (40,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (248,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (428,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (20,⟨stay,⟨20,1,0,19,true⟩,0,0,0⟩),
  (8,⟨stay,⟨20,1,1,19,true⟩,0,0,0⟩),
  (56,⟨stay,⟨18,3,1,18,true⟩,0,0,0⟩),
  (58,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (30,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (118,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (96,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (12,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (34,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (108,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (2,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (6,⟨pre,⟨9,12,4,9,true⟩,0,8,0⟩),
  (34,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (120,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (58,⟨pre,⟨11,10,3,11,true⟩,1,7,0⟩),
  (80,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (26,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (50,⟨pre,⟨14,7,1,14,true⟩,0,7,0⟩),
  (18,⟨pre,⟨15,6,1,15,true⟩,1,5,0⟩),
  (106,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (104,⟨pre,⟨15,6,2,15,true⟩,0,6,0⟩),
  (32,⟨pre,⟨15,6,2,15,true⟩,1,4,0⟩),
  (16,⟨pre,⟨15,6,3,15,true⟩,0,5,0⟩),
  (38,⟨pre,⟨15,6,4,15,true⟩,0,4,0⟩),
  (8,⟨pre,⟨17,3,1,17,true⟩,1,2,0⟩),
  (8,⟨pre,⟨17,3,1,17,true⟩,1,3,0⟩),
  (40,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (96,⟨pre,⟨19,0,0,19,true⟩,2,0,0⟩),
  (102,⟨pre,⟨19,0,0,19,true⟩,3,0,0⟩),
  (12,⟨last,⟨19,0,0,19,true⟩,0,0,0⟩),
  (4,⟨last,⟨19,1,1,19,true⟩,0,0,0⟩),
  (24,⟨last,⟨20,0,0,20,true⟩,0,0,0⟩),
  (50,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (4,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (4,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (1880,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (1324,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (8,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (2,⟨idle,⟨10,5,0,10,false⟩,0,0,10⟩),
  (30,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (10,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩)]

def Adjusted177Entries : Entries := [
  (⟨43,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨43,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨533,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨533,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨368,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨20,2,16,17⟩,⟨0,0,0,0⟩),
  (⟨20,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨146,3,7,7⟩,⟨0,1,0,0⟩),
  (⟨1,4,6,7⟩,⟨0,1,0,0⟩),
  (⟨1,4,7,6⟩,⟨0,1,0,0⟩),
  (⟨6,5,6,6⟩,⟨0,1,0,1⟩),
  (⟨14,5,7,7⟩,⟨0,1,0,1⟩),
  (⟨8,6,6,6⟩,⟨0,1,0,1⟩),
  (⟨79,4,5,6⟩,⟨0,1,0,2⟩),
  (⟨79,4,6,5⟩,⟨0,1,0,2⟩),
  (⟨106,4,6,6⟩,⟨0,1,0,2⟩),
  (⟨56,7,7,7⟩,⟨0,1,1,0⟩),
  (⟨102,3,7,7⟩,⟨0,1,1,0⟩),
  (⟨2,4,5,5⟩,⟨0,1,1,2⟩),
  (⟨160,4,6,6⟩,⟨0,1,1,2⟩)]

open Second Erdos151.Adaptive.Trial

def denom : ℤ := 40
def root : State := ⟨⟨18,3,0,18,true⟩,10,3⟩
def second : State := ⟨⟨12,9,4,12,true⟩,4,9⟩
def third : State := ⟨⟨12,9,4,12,true⟩,4,9⟩
def fourth : State := ⟨⟨9,12,4,9,true⟩,1,12⟩
def fifth : State := ⟨⟨9,12,4,9,true⟩,1,12⟩
def sixth : State := ⟨⟨9,12,4,9,true⟩,1,12⟩
def roots := [root,second,third,fourth,fifth,sixth]

theorem unit : sixthUnit denom Adjusted177Hosts root.x second third fourth fifth sixth := by
  decide +kernel

theorem reweighted (sharp : Bool) :
    jointSixth ⟨5,5⟩ ⟨false,false⟩ 0 38 0 0 177 denom Adjusted177Hosts Adjusted177Entries sharp := by
  have paid : paidFork ⟨5,5⟩ ⟨false,false⟩ denom Adjusted177Hosts Adjusted177Entries := by
    decide +kernel
  refine ⟨⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,unit.1.1.1.1.1⟩⟩,
    ?_⟩,?_⟩,?_⟩,?_⟩,_,_,_,_,_,_,unit⟩ <;> decide +kernel

/-- All six reserved copies have score strictly above 26. No other
    preliminary row is higher, and some unreserved mass attains 26. -/
theorem remaining :
    (roots.all fun x => decide (26 < x.score)) = true ∧
    ws Adjusted177Hosts (bandWeight 1) = 6*denom ∧
    6*denom < ws Adjusted177Hosts (bandWeight 0) := by
  decide +kernel

theorem allFees : prefixTests denom Adjusted177Hosts Adjusted177Entries roots 26 = true := by
  decide +kernel

#print axioms unit
#print axioms reweighted
#print axioms remaining
#print axioms allFees

/-- Integer slack is a stronger requirement than the 28 tests alone.
    The first assignment uses 28 missed contacts at scale 40. -/
theorem fractionalSlack : (jointSeven Adjusted177Hosts (tags Adjusted177Entries)).slack2 = 56 := by
  decide +kernel

def Tight177Hosts : Profile := [
  (360,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (4460,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (44,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (124,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (4,⟨stay,⟨14,7,5,14,true⟩,0,0,0⟩),
  (940,⟨stay,⟨18,3,2,18,true⟩,0,0,0⟩),
  (4,⟨stay,⟨21,0,0,19,true⟩,0,0,0⟩),
  (1408,⟨stay,⟨21,0,0,20,true⟩,0,0,0⟩),
  (80,⟨stay,⟨18,3,1,18,true⟩,0,0,0⟩),
  (156,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (136,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (392,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (44,⟨pre,⟨8,13,3,8,true⟩,0,13,0⟩),
  (296,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (48,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (340,⟨pre,⟨9,12,3,9,true⟩,1,9,0⟩),
  (156,⟨pre,⟨9,12,4,9,true⟩,1,8,0⟩),
  (384,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (108,⟨pre,⟨10,11,4,10,true⟩,1,7,0⟩),
  (256,⟨pre,⟨12,9,4,12,true⟩,4,9,0⟩),
  (48,⟨pre,⟨13,8,1,13,true⟩,1,7,0⟩),
  (156,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (156,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (276,⟨pre,⟨15,6,1,15,true⟩,0,6,0⟩),
  (80,⟨pre,⟨15,6,1,15,true⟩,1,5,0⟩),
  (316,⟨pre,⟨15,6,1,15,true⟩,1,6,0⟩),
  (136,⟨pre,⟨15,6,2,15,true⟩,1,4,0⟩),
  (36,⟨pre,⟨15,6,3,15,true⟩,0,5,0⟩),
  (136,⟨pre,⟨15,6,4,15,true⟩,0,4,0⟩),
  (8,⟨pre,⟨17,3,1,17,true⟩,1,2,0⟩),
  (32,⟨pre,⟨17,3,1,17,true⟩,1,3,0⟩),
  (128,⟨pre,⟨18,3,0,18,true⟩,10,3,0⟩),
  (328,⟨pre,⟨19,0,0,19,true⟩,2,0,0⟩),
  (328,⟨pre,⟨19,0,0,19,true⟩,3,0,0⟩),
  (84,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (44,⟨last,⟨19,0,0,19,true⟩,0,0,0⟩),
  (32,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (160,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (6072,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (4196,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (8,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (20,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (4,⟨idle,⟨10,5,0,10,false⟩,0,0,10⟩),
  (132,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩)]

def Tight177Entries : Entries := [
  (⟨180,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨180,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1618,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨1618,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1224,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨44,2,17,17⟩,⟨0,0,0,0⟩),
  (⟨62,3,16,17⟩,⟨0,0,0,0⟩),
  (⟨62,3,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,4,11,12⟩,⟨0,0,0,0⟩),
  (⟨2,4,12,11⟩,⟨0,0,0,0⟩),
  (⟨512,5,7,7⟩,⟨0,1,0,0⟩),
  (⟨4,6,7,7⟩,⟨0,1,0,2⟩),
  (⟨892,7,6,6⟩,⟨0,1,0,2⟩),
  (⟨80,8,7,7⟩,⟨0,1,1,0⟩),
  (⟨428,5,7,7⟩,⟨0,1,1,0⟩),
  (⟨408,7,5,5⟩,⟨0,1,1,2⟩),
  (⟨108,7,8,8⟩,⟨0,1,1,2⟩)]

def tightDenom : ℤ := 128

theorem tightUnit : sixthUnit tightDenom Tight177Hosts root.x second third fourth fifth sixth := by
  decide +kernel

theorem tightProfile (sharp : Bool) :
    jointSixth ⟨5,5⟩ ⟨false,false⟩ 0 38 0 0 177 tightDenom Tight177Hosts Tight177Entries sharp := by
  have paid : paidFork ⟨5,5⟩ ⟨false,false⟩ tightDenom Tight177Hosts Tight177Entries := by
    decide +kernel
  refine ⟨⟨⟨⟨⟨⟨paid.all sharp,(firstTest_iff paid.1.2.1.1).mpr ⟨_,tightUnit.1.1.1.1.1⟩⟩,
    ?_⟩,?_⟩,?_⟩,?_⟩,_,_,_,_,_,_,tightUnit⟩ <;> decide +kernel

/-- All six reserved copies have score strictly above 26. No other
    preliminary row is higher, and some unreserved mass attains 26. -/
theorem tightRemaining :
    (roots.all fun x => decide (26 < x.score)) = true ∧
    ws Tight177Hosts (bandWeight 1) = 6*tightDenom ∧
    6*tightDenom < ws Tight177Hosts (bandWeight 0) := by
  decide +kernel

theorem tightFees : prefixTests tightDenom Tight177Hosts Tight177Entries roots 26 = true := by
  decide +kernel

theorem noMissed : (jointSeven Tight177Hosts (tags Tight177Entries)).slack2 = 0 := by
  decide +kernel

#print axioms fractionalSlack
#print axioms tightUnit
#print axioms tightProfile
#print axioms tightRemaining
#print axioms tightFees
#print axioms noMissed
end Erdos151.Cap21.Limit.ImmediateFee
