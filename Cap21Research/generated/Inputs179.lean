import Col179offbare
import Col179offmark
import Col179offwidth
import Col179offactive
import Col179offbill
import Col179offunused
import Col179offraw
import Col179offtargets
import Col179offfloor
import Col179offmiss
import Col179onbare
import Col179onmark
import Col179onwidth
import Col179onactive
import Col179oninactive
import Col179onhit
import Col179onexcess
import Col179ontax
import Col179ontwice
import Col179onfee
import Col179onloss
import Col179onheight
import Col179oncross
import Col179onearly
import Col179rawCP0
import Col179rawTP0
import Col179rawCP1
import Col179rawTP1
import Col179rawCP2
import Col179rawTP2
import Axes179

namespace Erdos151.Cap21.Replay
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
theorem originalBills : ((List.range 22).flatMap fun d =>
    (List.range (d+1)).map (bill21 d)) = [966,922,922,878,878,878,834,834,834,834,790,790,790,790,790,746,746,746,746,746,746,702,702,702,702,702,702,702,659,658,658,658,658,658,658,658,616,615,614,614,614,614,614,614,614,573,572,571,570,570,570,570,570,570,570,530,529,528,527,526,526,526,526,526,526,526,487,486,485,484,483,482,482,482,482,482,482,482,456,448,442,441,440,439,438,438,438,438,438,438,438,426,418,410,402,397,396,395,394,394,394,394,394,394,394,396,388,380,372,364,356,352,351,350,350,350,350,350,350,350,366,358,350,342,334,326,318,310,307,306,306,306,306,306,306,306,336,328,320,312,304,296,288,280,272,264,262,262,262,262,262,262,262,306,298,290,282,274,266,258,250,242,234,226,218,218,218,218,218,218,218,234,229,224,219,214,209,204,199,194,189,184,179,174,174,174,174,174,174,174,152,150,148,146,144,142,140,138,136,134,133,132,131,130,130,130,130,130,130,130,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,86,86,86,86,86,86,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42] := by decide +kernel
#print axioms originalBills

end Erdos151.Cap21.Replay
