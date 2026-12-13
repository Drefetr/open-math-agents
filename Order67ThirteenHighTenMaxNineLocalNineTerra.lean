import Order67ThirteenHighTenNoFiveStrongRowTerra
import Order67ThirteenHighTenJointWeights

/-! A local nine-row at a grade-nine high has at most eighteen grade bonus. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows effective)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem max_nine_local_nine_bonus_le_eighteen {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x : Fin 67} (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hHigh : ∀ y∈H,6≤bareDegree G y)
    (hMax : ∀ y∈H,bareDegree G y≤9) (hxH : x∈H)
    (hx9 : bareDegree G x=9) (hd : 2≤bareContacts G H x)
    (hLocal : OrdinaryLocal G (bareRow G x)) :
    (∑ y∈H.filter (Bare G x), (bareDegree G y-5))≤18 := by
  let J := bareRow G x
  let P := H.filter (Bare G x)
  let d := bareContacts G H x
  let U := fun y => ordinaryContacts G (lows H) y
  let B := ∑ y∈P,(bareDegree G y-5)
  have hPc : P.card=d := rfl
  have hJc : J.card=9 := (TwelveHighUpper.bare_row_card x).trans hx9
  have hPJ : J∩H=P := by ext z; simp [J,P,bareRow,and_comm]
  have hLowCard : (J \ H).card=9-d := by
    have h := card_sdiff_add_card_inter J H
    rw [hPJ,hPc,hJc] at h
    omega
  have hAll (z : Fin 67) (hz : z∈J) : Bare G x z := (mem_filter.mp hz).2
  have hBare : bareContacts G J x=9 := by
    change (J.filter (Bare G x)).card=9
    rw [filter_eq_self.mpr hAll,hJc]
  have hOrd : ordinaryContacts G J x=9 := by
    change (J.filter (G.Adj x)).card=9
    rw [filter_eq_self.mpr (fun z hz => (hAll z hz).1),hJc]
  have hLow : ordinaryContacts G (J \ H) x=9-d := by
    change ((J \ H).filter (G.Adj x)).card=9-d
    rw [filter_eq_self.mpr (fun z hz => (hAll z (mem_sdiff.mp hz).1).1),hLowCard]
  have hxOut : x∈H \ J := mem_sdiff.mpr ⟨hxH,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have floor : 52≤effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hi hLocal hJc
  have w := rooted_weighted_scores ctx hH (fun z hz => (by decide : 5≤6).trans (hHigh z hz))
    hi hLocal hxOut (f:=7) (rb:=9) (ro:=9) (q:=9-d)
    (by rw [hJc]; omega) hBare.ge hOrd.ge hLow.ge 0 (fun y => G.degree y) U
    (fun _ _ => by simp) (fun _ _ => by dsimp [U]; omega)
  have root : bareContacts G (J∩H) x=d := by
    rw [hPJ]
    change (P.filter (Bare G x)).card=d
    rw [filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2),hPc]
  rw [root,Nat.max_eq_right hd,hJc,hPJ,hPc] at w
  have hLowSum : 14*d≤(∑ y∈P,U y)+36 := by omega
  have hNo (y : Fin 67) (hy : y∈H) (hg : bareDegree G y=10) : bareContacts G H y≠5 := by
    have := hMax y hy
    omega
  have point (y : Fin 67) (hy : y∈P) : U y+2*(bareDegree G y-5)≤14 := by
    have hyH := (mem_filter.mp hy).1
    have hp : 1≤bareContacts G H y := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩⟩
    have bound := (no_five_ten_strong_high_row ctx hH ha cut hHigh hNo hyH hp).1
    have h6 := hHigh y hyH
    dsimp [U]
    omega
  have hs := sum_le_sum point
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,hPc] at hs
  change (∑ y∈P,U y)+2*B≤d*14 at hs
  change B≤18
  omega

#print axioms max_nine_local_nine_bonus_le_eighteen
end Erdos151.Order67.RankTenJoint
