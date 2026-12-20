import order67_lean.master.SparseMore35

/-! Use two separate prices when counting all single users and only
those assigned to high anchors. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open PurePrices

def allLimit (t k z : Nat) : Int :=
  if z = 3 ∧ k = 7 then 22 else (t:Int)+k+2*z+2*(12-(t:Int))

def allGood (b : Book) (c : Nat → Nat) : Prop :=
  (List.range 13).all (fun t => (List.range (t+1)).all fun k =>
    (List.range 4).all fun z => decide (k+z+(if z = 3 then 1 else 0) ≤ 13 →
      (z = 3 → 1+k ≤ 8) →
      (b.fee t : Int)*(2*((t:Int)+k+2*z)) + (c t:Int)*(2*allLimit t k z) ≤
        b.cap t + (z:Int)*rate b (cutoff k z))) = true

instance (b : Book) (c : Nat → Nat) : Decidable (allGood b c) := by unfold allGood; infer_instance

def extraBook (b : Book) (c : Nat → Nat) : Book := {b with fee := fun t => b.fee t + c t}

def allE (b : Book) (c : Nat → Nat) (d t d' t' : Nat) : Int :=
  addE b d t d' t' + if d = 12 then (c t:Int)*(2*((d':Int)-t')) else 0

def allArc (b : Book) (c : Nat → Nat) (s t : Cell) : Int :=
  cost s t + allE b c s.base.b s.base.t t.base.b t.base.t

def allChecks (b : Book) (c : Nat → Nat) (P : Prices) (cells : List Cell)
    (q : Nat) (g margin : Int) : Bool :=
  decide (0 < 32*P.a + 35*P.h + P.m*(256+22) + ((P.w:Int)+g)*1378 + (q:Int)*22 + margin) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne (extraBook b c) P q g 22 1378) &&
  cells.all (fun s => cells.all (fun t => decide (allArc b c s t + allArc b c t s ≤ 0)))

def pairBook (b : Book) (j : Nat) : Book := {b with z1 := b.z1+j}

def PairPrice : Prop :=
  ∃ b j P cells q g, SparseGood 1 b ∧ priceChecks (pairBook b j) P cells q g 1378 (70*(j:Int)) = true

def TriplePrice : Prop :=
  ∃ b c j P cells q g, allGood b c ∧ allChecks (raise b j) c P cells q g (105*(j:Int)) = true

end Erdos151.Order67.Master.Spend35.Sloped.Busy
