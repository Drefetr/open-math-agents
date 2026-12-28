import SortedPlan
import MaxStay

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 5000000
namespace Terms
open MaxScreen.Caps (get)
def payout (s : Terms) (p : Plan) (q g : ℕ) (v j e : ℤ) :=
  (s.rule p).reward p.seed ⟨q,0,0,q,true⟩ g ⟨0,v,j,e⟩

def check (s : Terms) (c : Caps) (q r b g : ℕ) :=
  let ok := fun v j e => decide (get c.lines (r+2*b+g) + s.payout c.p q g v j e ≤ c.value q r b)
  ok 0 0 0 && (decide (3 < b ∨ g < 7) ||
    (interval 0 1).all fun j => (interval 0 2).all fun e =>
      !decide (8+e ≤ g+j ∧ g+j ≤ q ∧ 3*e+2*b ≤ 6) || ok 1 j e)

def tagTest (s : Terms) (c : Caps) (q : ℕ) :=
  (interval 0 (21-q)).all fun r =>
    (interval 0 (21-q-r)).all fun b => (interval 0 q).all fun g =>
      s.check c q r b g

end Terms

structure PricedRows (s : Terms) (c : Caps) : Prop where
  lines : c.side
  idle : c.p.idleLine
  vectors : c.p.offVec Erdos151.Cap21.Replay.inputs
  tag : ∀ q ∈ interval 8 21, s.tagTest c q
  stay : ∀ m ∈ interval 8 21, c.stayTest m

variable {s : Terms} {c : Caps} {x : CutRow} {d : ℤ} {u : Label}

theorem PricedRows.inactive (cert : PricedRows s c) (v : P.valid x) (off : x.live = false)
    (i : ℕ) (width : 2*(i:ℤ) ≤ x.width) :
    P.host c.p.b 94 x + 2*P.line c.p.b 35 false i ≤ c.p.l.idle := by
  have md : x.m+x.b ≤ 21 := v.2.1
  have hi : x.width.toNat ≤ 42 := by unfold CutRow.width CutRow.d; omega
  have line := List.all_eq_true.mp (List.all_eq_true.mp cert.idle x.width.toNat
    (in_interval (by omega) hi)) i (in_interval (by omega) (by omega))
  have test := c.p.off_ok cert.vectors v off
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (of_decide_eq_true line)
    (by decide : (0:ℤ) ≤ 2)) _) (of_decide_eq_true test)

set_option maxHeartbeats 4000000 in
theorem transport (s : Terms) (p : Plan) (x : CutRow) (d : ℤ) (u : Label) (g : ℕ)
    (e : marked x d u.loss = g) :
    (s.rule p).reward p.seed x d u =
      s.payout p x.q g u.onSet u.link u.extra - ((p.crossing:ℤ)-p.bare)*u.loss := by
  have zero : marked ⟨x.q,0,0,x.q,true⟩ g 0 = (g:ℤ) := by simp [marked,CutRow.r]
  simp only [Terms.payout,Terms.rule,Terms.reduced,Terms.raw,Terms.full,Bare.rule,Bare.adjust,Eight.adjust,Fringe.adjust,Terms.prices,Fork.Prices.rule,
    Fork.Prices.combine,Shared.Prices.combine,Layers.Prices.combine,Stage.Prices.combine,
    Nine.Prices.combine,Five.Prices.combine,Initial.Prices.combine,
    if_pos (show (-20:ℤ)+2*P.width ≤ 6 by decide),Sharp.Prices.added,TenCut.row,TenCut.last,
    Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero,
    Rule.reward,gap,Excess.Prices.rule,Excess.Prices.strong,Incidence.Prices.strong,
    Link.Prices.strong,Client.Prices.strong,Sharp.Prices.strong,TenCut.extend,Rates.rule,
    Nine.bonuses,Five.bonuses,Initial.bonuses,Components.extraGain,Stage.bonuses,Layers.bonuses,
    Shared.bonuses,Fork.bonuses,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Stage.gain,Layers.gain,Shared.gain,Fork.gain,Nine.selectedBoundary,Nine.selectedLoss,
    Nine.selectedExcess,Nine.selectedSize,Fork.fringe,Fork.pick,Layers.pickRows,Stage.chosen,
    Components.light,Components.units,Components.boundary,Components.lost,Initial.gain,Five.gain,
    Nine.gain,Nine.chosen,Nine.boundary,Nine.inside,Nine.lost,Nine.excess,Shared.middle,
    Sharp.tenLink,e,zero,Bool.false_eq_true,if_false,if_true]
  ring!

theorem PricedRows.survivor (cert : PricedRows s c) (v : P.valid x) (on : x.live = true)
    (cap : c.p.active x) (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21)
    (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.stay c.p.b (-20) x + (P.line c.p.b 35 true i + P.line c.p.b 35 true j +
      (s.rule c.p).reward c.p.seed x ((i:ℤ)+j) u) ≤ c.p.l.stay := by
  have md : x.m+x.b ≤ 21 := v.2.1
  have qm := v.2.2.2.1
  have lo := v.2.2.2.2 on
  obtain ⟨nn,up,pos,top,live⟩ := ok
  have link : 0 ≤ u.link := by rcases live with a|a <;> omega
  let g := (marked x ((i:ℤ)+j) u.loss).toNat
  let b := ((x.b:ℤ)-u.loss).toNat
  have eg : marked x ((i:ℤ)+j) u.loss = (g:ℤ) := (Int.toNat_of_nonneg pos).symm
  have eb : (b:ℤ) = (x.b:ℤ)-u.loss := Int.toNat_of_nonneg (by omega)
  have er : x.r = x.m - x.q := rfl
  have sum : i+j = x.r+2*b+g := by unfold marked at eg; omega
  have lines := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp cert.lines i (in_interval (by omega) hi)) j (in_interval (by omega) hj))
  rw [sum] at lines
  have states := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (cert.tag x.q (in_interval lo (by omega))) x.r (in_interval (by omega) (by omega)))
      b (in_interval (by omega) (by omega))) g (in_interval (by omega) (by omega))
  obtain ⟨off,more⟩ := Bool.and_eq_true_iff.mp states
  have cost : Caps.get c.lines (x.r+2*b+g) + s.payout c.p x.q g u.onSet u.link u.extra ≤
      c.value x.q x.r b := by
    rcases live with ⟨a,d,e⟩|⟨a,d,e,u0,u1,u2⟩
    · rw [a,d,e]
      exact of_decide_eq_true off
    have test := (Bool.or_eq_true_iff.mp more).resolve_left fun h => by
      have := of_decide_eq_true h
      omega
    have one := List.all_eq_true.mp (List.all_eq_true.mp test u.link.toNat
      (in_interval (by omega) (by omega))) u.extra.toNat (in_interval (by omega) (by omega))
    have row := (Bool.or_eq_true_iff.mp one).resolve_left fun h => by
      simp only [Bool.not_eq_true',decide_eq_false_iff_not] at h
      omega
    rw [a,← Int.toNat_of_nonneg d,← Int.toNat_of_nonneg u0]
    exact of_decide_eq_true row
  have mem := (in_rows v on).2
  have tests := List.all_eq_true.mp (cert.stay x.m (in_interval (by omega) (by omega))) x mem
  simp only [cap,Bool.not_true,Bool.false_or] at tests
  have bound := of_decide_eq_true (List.all_eq_true.mp tests b (in_interval (by omega) (by omega)))
  rw [transport s _ _ _ _ _ eg]
  unfold Plan.cap at bound
  rw [eb,show (x.b:ℤ)-(x.b-u.loss) = u.loss by ring] at bound
  omega

theorem PricedRows.pair (cert : PricedRows s c) (d1zero : c.p.l.d1 = 0)
    (x : CutRow) (on : x.live = true) (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21)
    (width : (i:ℤ)+j ≤ x.width) (u : Label) (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.line (s.offer c.p).b 35 true i + P.line (s.offer c.p).b 35 true j +
      (s.rule c.p).reward (s.offer c.p) x ((i:ℤ)+j) u ≤ 2*c.p.l.d1 + (s.offer c.p).cost x := by
  classical
  rw [d1zero,mul_zero,zero_add]
  change P.line c.p.b 35 true i + P.line c.p.b 35 true j +
    (s.rule c.p).reward c.p.seed x ((i:ℤ)+j) u ≤
      if P.valid x ∧ c.p.active x then c.p.l.stay - c.p.cap x
      else HostScalar.cost P (s.direction c.p) 35 (-20) x
  split
  · rename_i h
    have le := cert.survivor h.1 on h.2 i j hi hj ok
    unfold Plan.cap
    omega
  · exact HostScalar.cost_bound (p:=P) (m:=(-20)) (k:=35) (s.direction c.p) x hi hj width ok

#print axioms PricedRows.inactive
#print axioms transport
#print axioms PricedRows.pair
end Erdos151.Cap21.Limit.Sorted
