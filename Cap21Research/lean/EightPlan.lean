import EightDual

/-! Column certificates for the positive H, positive high-deletion branch
    at (4,10). Inactive hosts retain their own terminal width interval. -/
namespace Erdos151.Cap21.Limit.EightScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Bounds)

abbrev P := atOrder 177
def branch : Layers.Branch := ⟨4,10⟩
def flags : Fork.Support := ⟨true,true⟩

structure Plan where
  b : Erdos151.Cap19.Bid
  crossing : ℕ
  live : ℕ
  links : ℤ
  energy : ℕ
  stage : ℕ
  layer : ℕ
  diff : ℕ
  outside : ℕ
  high : ℕ
  rate : ℤ
  l : Bounds
  ceiling : ℤ
  credit : ℕ
  summit : ℕ

namespace Plan

def prices (p : Plan) (sharp : Bool) : Fork.Prices :=
  let base : Excess.Prices := ⟨⟨⟨⟨⟨⟨p.live,0,p.links⟩,0,0⟩,0⟩,0⟩,0,sharp⟩,p.energy⟩
  let stage : Stage.Prices := ⟨⟨⟨⟨⟨base,[]⟩,0,[]⟩,[]⟩,[]⟩,[⟨true,p.stage⟩]⟩
  let layer : Layers.Prices := ⟨stage,[⟨true,.crossing,p.layer⟩]⟩
  ⟨⟨layer,[⟨.difference,p.diff⟩]⟩,[⟨.outside true true,p.outside⟩,⟨.deletion,p.high⟩]⟩

def rule (p : Plan) (h a : ℕ) : HostRule :=
  Eight.adjust (Fringe.adjust ((p.prices false).rule branch flags P (-20)) h p.rate) a p.rate

def seed (p : Plan) : Offer := ⟨p.b,p.crossing,0,fun _ => 0⟩

def target (p : Plan) : ℤ := P.target p.b 94 35 (-20) + (p.rule 0 0).bonus P

def off (p : Plan) (x : CutRow) : Bool :=
  decide (P.host p.b 94 x + 2*P.line p.b 35 false (min p.summit (x.width.toNat / 2)) ≤ p.l.idle)

def idleLine (p : Plan) : Bool :=
  (interval 0 42).all fun t => (interval 0 (t/2)).all fun i =>
    decide (P.line p.b 35 false i ≤ P.line p.b 35 false (min p.summit (t/2)))

def gone (p : Plan) (x : CutRow) : Bool :=
  (labels x).all fun ⟨e,B⟩ =>
    decide ((-20 ≤ P.height e B → pick P p.seed (-20) x true e B +
       (p.rule 0 0).deletion true e + (if 13 ≤ P.height e B then (p.credit:ℤ) else 0) ≤ p.l.pre) ∧
      (P.height e B ≤ -20 → pick P p.seed (-20) x false e B +
        (p.rule 0 0).deletion false e ≤ p.l.last))

def cap (p : Plan) (x : CutRow) := P.stay p.b (-20) x

def active (p : Plan) (x : CutRow) : Bool :=
  decide (initial x - 26 ≤ p.ceiling)

def offTest (p : Plan) (m : ℕ) := (rows P false m).all p.off

def goneTest (p : Plan) (m : ℕ) :=
  (rows P true m).all fun x => !p.active x || p.gone x

end Plan

def p0 : Plan := ⟨⟨1605904267,18821402,-473243426,4450096,967204136,30754115,19243340,23008356,0,0,0,[⟨-19,136947299,0,0,0⟩,⟨-18,86570899,0,0,0⟩,⟨-17,203354086,0,0,0⟩,⟨-16,113903300,0,0,0⟩,⟨-15,117609391,0,0,0⟩,⟨-14,149415038,0,0,0⟩,⟨-13,135837822,0,0,0⟩,⟨-12,72828253,0,0,0⟩,⟨-11,157384510,0,0,0⟩,⟨-10,46311506,0,0,0⟩,⟨-9,147811418,0,0,0⟩,⟨-8,38198169,0,0,0⟩,⟨-7,149416526,0,0,0⟩,⟨-6,28332196,0,0,0⟩,⟨-5,155913706,0,0,0⟩,⟨-4,27422620,0,0,0⟩,⟨-3,179003800,0,0,0⟩,⟨-2,0,3150928,0,0⟩,⟨-1,107274999,54170043,0,0⟩,⟨1,0,142251890,0,0⟩,⟨2,0,0,0,125490747⟩,⟨3,0,0,0,111324055⟩,⟨4,0,0,0,100581397⟩]⟩,1201062965,3035276622,268538989,614839716,37089121,0,285645115,194360747,10000000000,-730714564,⟨11841441543,7053019547,14419732799,-929356740,0,0⟩,12,0,16⟩
def p1 : Plan := ⟨⟨1587759071,61997970,-516069877,4283106,991494614,31205121,33019971,8939786,0,0,279158069,[⟨-19,136937125,0,0,0⟩,⟨-18,95475139,0,0,0⟩,⟨-17,193375771,0,0,0⟩,⟨-16,129745729,0,0,0⟩,⟨-15,129524609,0,0,0⟩,⟨-14,122183367,0,0,0⟩,⟨-13,143769927,0,0,0⟩,⟨-12,69308907,0,0,0⟩,⟨-11,162135708,0,0,0⟩,⟨-10,50979298,0,0,0⟩,⟨-9,154519633,0,0,0⟩,⟨-8,27176884,0,0,0⟩,⟨-7,162363575,0,0,0⟩,⟨-6,16529214,0,0,0⟩,⟨-5,169079184,0,0,0⟩,⟨-4,19221235,0,0,0⟩,⟨-3,188300419,0,0,0⟩,⟨-1,83560539,76098340,0,0⟩,⟨1,0,124423563,0,21211619⟩,⟨2,0,0,0,127988107⟩,⟨3,0,0,0,114151772⟩,⟨4,0,0,0,103092218⟩]⟩,1229787547,3982434968,319047014,506444372,28670549,130852958,337941734,0,10000000000,1411659016,⟨13447141305,7041864013,15025993445,-792633238,0,0⟩,12,0,17⟩
def p2 : Plan := ⟨⟨4725625675,204071256,-1365388831,12651263,2769678972,91959800,92588315,29647989,0,0,0,[⟨-19,639350245,0,0,0⟩,⟨-18,268466352,0,0,0⟩,⟨-17,344475176,0,0,0⟩,⟨-16,534576270,0,0,0⟩,⟨-15,338136093,0,0,0⟩,⟨-14,326656246,0,0,0⟩,⟨-13,399259182,0,0,0⟩,⟨-12,179190094,0,0,0⟩,⟨-11,456717756,0,0,0⟩,⟨-10,111199288,0,0,0⟩,⟨-9,428963175,0,0,0⟩,⟨-8,85575622,0,0,0⟩,⟨-7,439460972,0,0,0⟩,⟨-6,62261711,0,0,0⟩,⟨-5,459041043,0,0,0⟩,⟨-4,59218060,0,0,0⟩,⟨-3,518259103,0,0,0⟩,⟨-1,318337014,144305673,0,0⟩,⟨1,0,416377894,0,0⟩,⟨2,0,0,0,365543240⟩,⟨3,0,0,0,326459892⟩,⟨4,0,0,0,295193213⟩]⟩,3466321534,10000000000,783430753,1498723706,107440979,0,787725650,568548795,0,-2077017400,⟨34130820471,21180112301,42475059460,-2627321266,0,0⟩,13,35943867801,17⟩
def p3 : Plan := ⟨⟨3469793780,207833576,-1117472351,8875452,2102647533,70149477,70366070,19682919,0,0,0,[⟨-19,471101717,0,0,0⟩,⟨-18,196976038,0,0,0⟩,⟨-17,284470860,0,0,0⟩,⟨-16,370314612,0,0,0⟩,⟨-15,248370720,0,0,0⟩,⟨-14,238679455,0,0,0⟩,⟨-13,301864959,0,0,0⟩,⟨-12,129659724,0,0,0⟩,⟨-11,336139055,0,0,0⟩,⟨-10,99252749,0,0,0⟩,⟨-9,324406109,0,0,0⟩,⟨-8,37132231,0,0,0⟩,⟨-7,352873121,0,0,0⟩,⟨-6,18627552,0,0,0⟩,⟨-5,363654552,0,0,0⟩,⟨-4,28089079,0,0,0⟩,⟨-3,391743631,0,0,0⟩,⟨-1,165324525,164441375,0,0⟩,⟨1,0,317899215,0,0⟩,⟨2,0,0,0,279591739⟩,⟨3,0,0,0,249671416⟩,⟨4,0,0,0,225735157⟩]⟩,2638320549,10000000000,709201553,863921895,62081797,292518979,649043277,0,0,3286278825,⟨28658984303,15493317612,32597513311,-1529596560,0,0⟩,13,26477887975,16⟩

theorem idleLines : p0.idleLine ∧ p1.idleLine ∧ p2.idleLine ∧ p3.idleLine := by
  decide +kernel

#print axioms idleLines
end Erdos151.Cap21.Limit.EightScreen
