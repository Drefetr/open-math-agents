import Col162offbare
import Col162offmark
import Col162offwidth
import Col162offactive
import Col162offbill
import Col162offunused
import Col162offraw
import Col162offtargets
import Col162offfloor
import Col162offmiss
import Col162onbare
import Col162onmark
import Col162onwidth
import Col162onactive
import Col162oninactive
import Col162onhit
import Col162onexcess
import Col162ontax
import Col162ontwice
import Col162onfee
import Col162onloss
import Col162onheight
import Col162oncross
import Col162onearly
import Col162rawCP0
import Col162rawTP0
import Col162rawCP1
import Col162rawTP1
import Col162rawCP2
import Col162rawTP2
import Axes162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Word
def dataC (r : ℤ) : Column true (rawC r) :=
  if h : r = 0 then rawCP0.cast (by intro i; rw [h]) else
  if h : r = 1 then rawCP1.cast (by intro i; rw [h]) else
  if h : r = 2 then rawCP2.cast (by intro i; rw [h]) else
  ⟨0,0,false,by simp⟩
def dataT (r : ℤ) : Column true (rawT r) :=
  if h : r = 0 then rawTP0.cast (by intro i; rw [h]) else
  if h : r = 1 then rawTP1.cast (by intro i; rw [h]) else
  if h : r = 2 then rawTP2.cast (by intro i; rw [h]) else
  ⟨0,0,false,by simp⟩
def inputs : Inputs where
  offbare := offbare
  offmark := offmark
  offwidth := offwidth
  offactive := offactive
  offbill := offbill
  offunused := offunused
  offraw := offraw
  offtargets := offtargets
  offfloor := offfloor
  offmiss := offmiss
  onbare := onbare
  onmark := onmark
  onwidth := onwidth
  onactive := onactive
  oninactive := oninactive
  onhit := onhit
  onexcess := onexcess
  ontax := ontax
  ontwice := ontwice
  onfee := onfee
  onloss := onloss
  onheight := onheight
  oncross := oncross
  onearly := onearly
  c := capacityC onexcess dataC
  t := capacityT onexcess dataT
theorem originalBills : ((List.range 21).flatMap fun d =>
    (List.range (d+1)).map (bill20 d)) = [880,838,838,796,796,796,754,754,754,754,712,712,712,712,712,670,670,670,670,670,670,628,628,628,628,628,628,628,587,586,586,586,586,586,586,586,546,545,544,544,544,544,544,544,544,505,504,503,502,502,502,502,502,502,502,464,463,462,461,460,460,460,460,460,460,460,428,422,421,420,419,418,418,418,418,418,418,418,400,392,384,379,378,377,376,376,376,376,376,376,376,372,364,356,348,340,336,335,334,334,334,334,334,334,334,344,336,328,320,312,304,296,293,292,292,292,292,292,292,292,316,308,300,292,284,276,268,260,252,250,250,250,250,250,250,250,288,280,272,264,256,248,240,232,224,216,208,208,208,208,208,208,208,221,216,211,206,201,196,191,186,181,176,171,166,166,166,166,166,166,166,144,142,140,138,136,134,132,130,128,127,126,125,124,124,124,124,124,124,124,95,94,93,92,91,90,89,88,87,86,85,84,83,82,82,82,82,82,82,82,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40] := by decide +kernel
#print axioms originalBills

end Erdos151.Cap20.Replay
