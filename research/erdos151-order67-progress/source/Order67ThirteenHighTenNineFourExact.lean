import Order67ThirteenHighTenNoGradeTen
import Order67ThirteenHighTenNoFiveNineFourTerra

/-! The four-contact grade-nine row has exactly five low contacts, all bare. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

/-- A bare edge and an edge from one endpoint cannot meet at the other endpoint. -/
theorem bare_high_low_disjoint {G : SimpleGraph (Fin 67)} {x p l : Fin 67}
    (hp : Bare G x p) (lx : G.Adj x l) : ¬G.Adj p l := by
  intro pl
  exact hp.2 ⟨l,lx.symm,pl.symm⟩

theorem rank_ten_original_nine_four_exact {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x∈H, bareDegree G x=9 → bareContacts G H x=4 →
      ordinaryContacts G (lows H) x=5 ∧
      spokes G H x=5 ∧
      (bareRow G x∩H).card=4 ∧
      (bareRow G x\H).card=5 ∧
      (∀ p, Bare G x p → ∀ l, G.Adj x l → ¬G.Adj p l) := by
  intro H x xh gx dx
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have hNoAll := rank_ten_original_no_five hG hc hn ha
  change ∀ v, bareDegree G v=10 → bareContacts G H v=5 → False at hNoAll
  have hNo : ∀ v∈H, bareDegree G v=10 → bareContacts G H v≠5 := by
    intro v _ gv h5
    exact hNoAll v gv h5
  have hupper : ordinaryContacts G (lows H) x≤5 :=
    RankTenJoint.nine_four_many_low_forces_five_ten c hH ha cut hNo xh gx dx
  have hspokes : spokes G H x=5 := by
    have hcut := (bare_row_cut (G:=G) (H:=H) x).1
    rw [(bare_row_cut (G:=G) (H:=H) x).2,dx,gx] at hcut
    omega
  have hlower : spokes G H x≤ordinaryContacts G (lows H) x := by
    apply card_le_card
    intro l hl
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.1⟩
  have hrow : (bareRow G x).card=9 := (TwelveHighUpper.bare_row_card x).trans gx
  have hinter : (bareRow G x∩H).card=4 := by
    rw [(bare_row_cut (G:=G) (H:=H) x).2,dx]
  have hdiff : (bareRow G x\H).card=5 := by
    have hpart := card_sdiff_add_card_inter (bareRow G x) H
    rw [hrow,hinter] at hpart
    omega
  exact ⟨by omega,hspokes,hinter,hdiff,fun p hp l lx => bare_high_low_disjoint hp lx⟩

#print axioms bare_high_low_disjoint
#print axioms rank_ten_original_nine_four_exact
end Erdos151.Order67.TenSlack
