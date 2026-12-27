import MaxCaps
import MaxColumns

namespace Erdos151.Cap21.Limit.MaxScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

structure Certified (c : Caps) : Prop where
  lines : c.side
  idle : c.p.idleLine
  vectors : c.p.vectors
  tag : ∀ q ∈ interval 8 21, c.tagTest q
  stay : ∀ m ∈ interval 8 21, c.stayTest m

variable {c : Caps} {x : CutRow} {d : ℤ} {u : Label}

theorem Certified.inactive (cert : Certified c) (v : P.valid x) (off : x.live = false)
    (i : ℕ) (width : 2*(i:ℤ) ≤ x.width) :
    P.host c.p.b 94 x + 2*P.line c.p.b 35 false i ≤ c.p.l.idle := by
  have md : x.m+x.b ≤ 21 := v.2.1
  have hi : x.width.toNat ≤ 42 := by unfold CutRow.width CutRow.d; omega
  have line := List.all_eq_true.mp (List.all_eq_true.mp cert.idle x.width.toNat
    (in_interval (by omega) hi)) i (in_interval (by omega) (by omega))
  have test := c.p.off_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert.vectors).1).1 v off
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (of_decide_eq_true line)
    (by decide : (0:ℤ) ≤ 2)) _) (of_decide_eq_true test)

set_option maxHeartbeats 4000000 in
theorem transport (p : Plan) (x : CutRow) (d : ℤ) (u : Label) (g : ℕ)
    (e : marked x d u.loss = g) :
    (p.rule 0 0).reward p.seed x d u =
      Caps.raw p x.q g u.onSet u.link u.extra - ((p.crossing:ℤ)-p.bare)*u.loss := by
  have zero : marked ⟨x.q,0,0,x.q,true⟩ g 0 = (g:ℤ) := by simp [marked,CutRow.r]
  simp only [Caps.raw,Plan.rule,Plan.full,Bare.rule,Bare.adjust,Eight.adjust,Fringe.adjust,Plan.prices,Fork.Prices.rule,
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

theorem Certified.survivor (cert : Certified c) (v : P.valid x) (on : x.live = true)
    (cap : c.p.active x) (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21)
    (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.stay c.p.b (-20) x + (P.line c.p.b 35 true i + P.line c.p.b 35 true j +
      (c.p.rule 0 0).reward c.p.seed x ((i:ℤ)+j) u) ≤ c.p.l.stay := by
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
  have cost : Caps.get c.lines (x.r+2*b+g) + Caps.raw c.p x.q g u.onSet u.link u.extra ≤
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
  rw [transport _ _ _ _ _ eg]
  unfold Plan.cap at bound
  rw [eb,show (x.b:ℤ)-(x.b-u.loss) = u.loss by ring] at bound
  omega

#print axioms Certified.inactive
#print axioms transport
#print axioms Certified.survivor
end Erdos151.Cap21.Limit.MaxScreen
