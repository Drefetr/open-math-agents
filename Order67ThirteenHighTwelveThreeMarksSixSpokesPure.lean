import Order67ThirteenHighTwelveThreeMarksSixSpokesEndpoint
import Order67ThirteenHighTwelveNonbareLowProbe

/-! A nonbare low leaves too few high places in either possible grade-nine terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem three_marks_six_spokes_nine_low_pure {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12) (h : Conclusion G H)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) (hSix : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hx : x ∈ H) (h9 : bareDegree G x = 9) (h6 : spokes G H x = 6) :
    ∀ l ∉ H, G.Adj x l → Bare G x l := by
  intro l hl hxl
  by_contra hnb
  obtain ⟨e,hout,hs,hf,_,hw,hr,_⟩ :=
    RankTwelveMask.nonbare_low_probe ctx ha.le hx (by omega) hl hxl hnb
  let S := e.J ∩ H
  let d := bareContacts G S x
  have hg := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have hHigh : bareContacts G H x = 3 := by omega
  have hMono : d ≤ bareContacts G H x := card_le_card (filter_subset_filter (Bare G x) (inter_subset_right : S ⊆ H))
  have hd : d ≤ 3 := hMono.trans_eq hHigh
  change e.width ≤ d + 2*e.steps at hw
  change bareDegree G x-e.steps-d ≤ e.retainedLow x at hr
  have hTot := bareContacts_partition (G := G) (I := e.J) (H := H) x
  change e.retainedLow x + d = e.totalContacts x at hTot
  obtain ⟨hRaw,_,hI⟩ := unmarked_six_spoke_budget ctx hH h hCap hSix e hx hout
  have hm' : e.marks.card = 3 := hm
  rw [hm',if_neg (show spokes G H x ≠ 8 by omega)] at hI
  have hK : e.markCount ≤ 3 := (card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)).trans_eq hm'
  have hF := e.raw_root_floor ctx hx hout
  have hc := six_spoke_nine_orders (retained := e.retainedLow x) (loss := e.lowExcess) hf hK
    (by omega) (by omega) (by omega) hRaw (by omega)
  rcases hc with hh|hh <;> omega

#print axioms three_marks_six_spokes_nine_low_pure
end Erdos151.Order67.AfterIsolation
