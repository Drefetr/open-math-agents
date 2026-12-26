import PriceInputoffbare
import PriceInputoffmark
import PriceInputoffwidth
import PriceInputoffactive
import PriceInputoffbill
import PriceInputoffunused
import PriceInputoffraw
import PriceInputofftargets
import PriceInputofffloor
import PriceInputoffmiss
import PriceInputonbare
import PriceInputonmark
import PriceInputonwidth
import PriceInputonactive
import PriceInputoninactive
import PriceInputonhit
import PriceInputonexcess
import PriceInputontax
import PriceInputontwice
import PriceInputonfee
import PriceInputonloss
import PriceInputonheight
import PriceInputonearly
import PriceInputlateCN17
import PriceInputlateTN17
import PriceInputlateCN15
import PriceInputlateTN15
import PriceInputlateCN13
import PriceInputlateTN13
import PriceInputlateCN11
import PriceInputlateTN11
import PriceInputlateCN9
import PriceInputlateTN9
import PriceInputlateCN7
import PriceInputlateTN7
import PriceInputlateCN5
import PriceInputlateTN5
import PriceInputlateCN3
import PriceInputlateTN3
import PriceInputlateCN1
import PriceInputlateTN1
import PriceInputlateCP1
import PriceInputlateTP1
import PriceInputlateCP3
import PriceInputlateTP3
import PriceInputlateCP5
import PriceInputlateTP5
import PriceInputlateCP7
import PriceInputlateTP7
import PriceInputlateCP9
import PriceInputlateTP9
import PriceInputlateCP11
import PriceInputlateTP11
import PriceAxes

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Word
def dataC (r : ℤ) : Column true (lateC r) :=
  if h : r = -17 then lateCN17.cast (by intro i; rw [h]) else
  if h : r = -15 then lateCN15.cast (by intro i; rw [h]) else
  if h : r = -13 then lateCN13.cast (by intro i; rw [h]) else
  if h : r = -11 then lateCN11.cast (by intro i; rw [h]) else
  if h : r = -9 then lateCN9.cast (by intro i; rw [h]) else
  if h : r = -7 then lateCN7.cast (by intro i; rw [h]) else
  if h : r = -5 then lateCN5.cast (by intro i; rw [h]) else
  if h : r = -3 then lateCN3.cast (by intro i; rw [h]) else
  if h : r = -1 then lateCN1.cast (by intro i; rw [h]) else
  if h : r = 1 then lateCP1.cast (by intro i; rw [h]) else
  if h : r = 3 then lateCP3.cast (by intro i; rw [h]) else
  if h : r = 5 then lateCP5.cast (by intro i; rw [h]) else
  if h : r = 7 then lateCP7.cast (by intro i; rw [h]) else
  if h : r = 9 then lateCP9.cast (by intro i; rw [h]) else
  if h : r = 11 then lateCP11.cast (by intro i; rw [h]) else
  ⟨0,0,false,by simp⟩
def dataT (r : ℤ) : Column true (lateT r) :=
  if h : r = -17 then lateTN17.cast (by intro i; rw [h]) else
  if h : r = -15 then lateTN15.cast (by intro i; rw [h]) else
  if h : r = -13 then lateTN13.cast (by intro i; rw [h]) else
  if h : r = -11 then lateTN11.cast (by intro i; rw [h]) else
  if h : r = -9 then lateTN9.cast (by intro i; rw [h]) else
  if h : r = -7 then lateTN7.cast (by intro i; rw [h]) else
  if h : r = -5 then lateTN5.cast (by intro i; rw [h]) else
  if h : r = -3 then lateTN3.cast (by intro i; rw [h]) else
  if h : r = -1 then lateTN1.cast (by intro i; rw [h]) else
  if h : r = 1 then lateTP1.cast (by intro i; rw [h]) else
  if h : r = 3 then lateTP3.cast (by intro i; rw [h]) else
  if h : r = 5 then lateTP5.cast (by intro i; rw [h]) else
  if h : r = 7 then lateTP7.cast (by intro i; rw [h]) else
  if h : r = 9 then lateTP9.cast (by intro i; rw [h]) else
  if h : r = 11 then lateTP11.cast (by intro i; rw [h]) else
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
  onearly := onearly
  c := dataC
  t := dataT
theorem originalBills : ((List.range 20).flatMap fun d =>
    (List.range (d+1)).map (bill19 d)) = [798,758,758,718,718,718,678,678,678,678,638,638,638,638,638,598,598,598,598,598,598,558,558,558,558,558,558,558,519,518,518,518,518,518,518,518,480,479,478,478,478,478,478,478,478,441,440,439,438,438,438,438,438,438,438,402,401,400,399,398,398,398,398,398,398,398,363,362,361,360,359,358,358,358,358,358,358,358,336,329,322,321,320,319,318,318,318,318,318,318,318,309,302,295,288,281,280,279,278,278,278,278,278,278,278,282,275,268,261,254,247,240,239,238,238,238,238,238,238,238,255,248,241,234,227,220,213,206,199,198,198,198,198,198,198,198,208,203,198,193,188,183,178,173,168,163,158,158,158,158,158,158,158,136,134,132,130,128,126,124,122,121,120,119,118,118,118,118,118,118,118,90,89,88,87,86,85,84,83,82,81,80,79,78,78,78,78,78,78,78,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38] := by decide +kernel
#print axioms originalBills

end Erdos151.PriceCheck.Replay
