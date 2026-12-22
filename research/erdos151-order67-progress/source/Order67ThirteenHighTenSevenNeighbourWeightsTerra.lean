import Order67ThirteenHighTenNineNeighbourWeightOne

/-! Both weighted inequalities on the actual ten-vertex neighbourhood of an seven-contact pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (effective lows)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem seven_high_neighbourhood_weights {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hx10 : bareDegree G x=10) (hx7 : bareContacts G H x=7)
    (w : ℕ) (a b : Fin 67 → ℕ)
    (hA : ∀ i ∈ H.filter (Bare G x), w*(bareDegree G i-5)+G.degree i ≤ a i+purity G i)
    (hB : ∀ i ∈ H.filter (Bare G x), w*(bareDegree G i-5)+ordinaryContacts G (lows H) i ≤ b i+purity G i) :
    let P := H.filter (Bare G x)
    let E := bareHighExcess G H (bareRow G x)
    5 ≤ E ∧ w*(16+E)+58+E ≤ ∑ z ∈ P,a z ∧ w*(16+E)+46 ≤ ∑ z ∈ P,b z := by
  intro P E
  let J := bareRow G x
  have hPc : P.card=7 := hx7
  have hJc : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have hPJ : P = J ∩ H := by ext z; simp [P,J,bareRow,and_comm]
  have hp := card_sdiff_add_card_inter J H
  rw [← hPJ] at hp
  have hL : (J \ H).card=3 := by omega
  have hxH : x ∈ H := by by_contra hh; have := ctx.lowGrade x hh; omega
  have hxO : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hh => (mem_filter.mp hh).2.1.ne rfl⟩
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hLoc := ordinary_local_of_maximum_independent hi (hJc.trans ha.symm)
  have hf := effective_floor_at_local_ten ctx.fourFree ctx.no14 hi hLoc hJc
  have hAll (z : Fin 67) (hz : z ∈ J) : Bare G x z := (mem_filter.mp hz).2
  have hb : bareContacts G J x=10 := by
    change (J.filter (Bare G x)).card=10
    rw [filter_eq_self.mpr hAll,hJc]
  have hOrd : ordinaryContacts G J x=10 := by
    change (J.filter (G.Adj x)).card=10
    rw [filter_eq_self.mpr (fun z hz => (hAll z hz).1),hJc]
  have hLow : ordinaryContacts G (J \ H) x=3 := by
    change ((J \ H).filter (G.Adj x)).card=3
    rw [filter_eq_self.mpr (fun z hz => (hAll z (mem_sdiff.mp hz).1).1),hL]
  have hRoot : bareContacts G P x=7 := by
    change (P.filter (Bare G x)).card=7
    rw [filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2),hPc]
  have hW := rooted_weighted_scores ctx hH (fun z hz => (by decide : 5 ≤ 6).trans (hHigh z hz))
    hi hLoc hxO (show 5*J.card+13 ≤ effective G J by rw [hJc]; exact hf)
    hb.ge hOrd.ge hLow.ge w a b (fun i hi => hA i (by rw [show H.filter (Bare G x) = J ∩ H from hPJ]; exact hi))
      (fun i hi => hB i (by rw [show H.filter (Bare G x) = J ∩ H from hPJ]; exact hi))
  rw [← hPJ,hRoot,hPc,hJc] at hW
  have hEx := single_le_sum (s := H \ J) (f := fun z => bareContacts G (J ∩ H) z-2)
    (fun _ _ => Nat.zero_le _) hxO
  have hRootEq : bareContacts G (J ∩ H) x=7 := by rw [← hPJ,hRoot]
  rw [hRootEq] at hEx
  change 7-2 ≤ E at hEx
  change w*(13+E+(10-max 2 7))+13*7+134+E+(10-max 2 7) ≤ (∑ z ∈ P,a z)+17*10 ∧
    w*(13+E+(10-max 2 7))+15*7+108+3 ≤ (∑ z ∈ P,b z)+17*10 at hW
  have he : 13+E+(10-max 2 7)=16+E := by omega
  rw [he] at hW
  exact ⟨hEx,by omega,by omega⟩

#print axioms seven_high_neighbourhood_weights
end Erdos151.Order67.RankTenJoint
