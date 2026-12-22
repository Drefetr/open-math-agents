import Order67ThirteenHighTwelveRegularSupportCount
import Order67ThirteenHighTwelveTwoMarksSaturatedPrivate

/-! A grade-nine root in a closed ten-vertex two-regular high set forces a saturated eight-high terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem two_marks_ten_regular_nine_endpoint {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hH : H.card = 13)
    (hUH : U ⊆ H) (hu : U.card = 10)
    (hm : (H.filter (fun z => spokes G H z = 8)).card ≤ 2)
    (hReg : ∀ x ∈ U, bareContacts G U x = 2)
    (hHigh : ∀ x ∈ U, bareContacts G H x = 2 ∧ bareDegree G x ≤ 9)
    (hRest : ∀ y ∈ H \ U, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ U) (hx9 : bareDegree G x = 9) :
    ∃ e : Endpoint G H (bareRow G x),
      let S := e.J ∩ H
      let V := S ∩ U
      V.card = 5 ∧ S.card = 8 ∧ e.deficit = 0 ∧ e.lowExcess = 0 ∧
      (∀ j ∈ V, bareDegree G j = 9) ∧ bareRow G x ∩ H ⊆ S ∧
      (∀ j ∈ U \ V, bareContacts G V j = 2) ∧ 4 ≤ (highBarePrivateFiber G H x).card := by
  have hStart : (bareRow G x).card = 9 := (TwelveHighUpper.bare_row_card x).trans hx9
  obtain ⟨e,hout,hsize,hCases,hOld,hGrow,hr,hPay⟩ :=
    RankTwelveMask.actual_root_row ctx ha.le (hUH hx) (show 7 ≤ (bareRow G x).card by omega)
      (TwelveHighUpper.bare_row_independent (G := G) x) (fun _ hz => (mem_filter.mp hz).2.1) Subset.rfl rfl
  let S := e.J ∩ H
  let V := S ∩ U
  let K := S \ U
  let R := retained G H e.J x
  let d := bareContacts G S
  let O := (H \ e.J).erase x
  let r := bareDegree G x - e.steps - d x
  change r ≤ R.card at hr
  change e.floor + (d x+r-2) + (∑ j ∈ O, (d j-2)) +
    (∑ j ∈ O, (bareContacts G R j-(2-d j))) + e.lowExcess ≤ e.raw at hPay
  have hx2 := (hHigh x hx).1
  have hd : d x ≤ 2 := (card_le_card (filter_subset_filter (Bare G x) (inter_subset_right : S ⊆ H))).trans_eq hx2
  change S.card ≤ d x + 2*e.steps at hGrow
  have hReal : d x + r ≥ 9-e.steps := by dsimp [r]; omega
  have hSplit : K.card+V.card = S.card := card_sdiff_add_card_inter S U
  have hLow : (e.J \ H).card + S.card = e.J.card := card_sdiff_add_card_inter e.J H
  have hKsub : K ⊆ H \ U := fun _ hz => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hK := card_le_card hKsub
  rw [card_sdiff_of_subset hUH,hH] at hK
  have hVInd : G.IsIndepSet V := fun _ hy _ hz => e.independent (mem_inter.mp (mem_inter.mp hy).1).1
    (mem_inter.mp (mem_inter.mp hz).1).1
  have hHalf := (regular_support_count (U := U) (S := V) inter_subset_right hVInd hReg).1
  have hGradeV := sum_le_sum (s := V) (fun j hj => (hHigh j (mem_inter.mp hj).2).2)
  have hGradeK := sum_le_sum (s := K) (fun j hj => hRest j (hKsub hj))
  rw [sum_const,smul_eq_mul] at hGradeV hGradeK
  have hAdd := sum_sdiff (f := bareDegree G) (inter_subset_left : V ⊆ S)
  have hSK : S \ V = K := by ext j; simp [V,K]
  rw [hSK] at hAdd
  change (∑ j ∈ K, bareDegree G j) + (∑ j ∈ V, bareDegree G j) = ∑ j ∈ S, bareDegree G j at hAdd
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ y ∈ S, bareDegree G y at hRaw
  have hSat : e.J.card = 12 ∧ e.floor = 84 ∧ S.card = 8 ∧ V.card = 5 ∧ d x = 2 := by
    rcases hCases with h1|h1|h1|h1 <;> omega
  obtain ⟨hn,hf,hs,hv,hdx⟩ := hSat
  have hk : e.markCount ≤ 2 := (card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)).trans hm
  have hRet : e.retainedLow x = 4 := by
    have hBound : R.card ≤ (e.J \ H).card := card_le_card (filter_subset _ _)
    have hR4 : r = 4 := by dsimp [r]; omega
    change R.card = 4
    omega
  obtain ⟨hDef,hEx,hFour⟩ := two_marks_eight_high_support_forces_four_private ctx hH e hn hs hk (hUH hx) hRet
  have hAll (j : Fin 67) (hj : j ∈ V) : bareDegree G j = 9 := by
    obtain ⟨hjS,hjU⟩ := mem_inter.mp hj
    have hdj := single_le_sum (s := S) (f := fun k => 7-spokes G H k) (fun _ _ => Nat.zero_le _) hjS
    change 7-spokes G H j ≤ e.deficit at hdj
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) j
    obtain ⟨h2,h9⟩ := hHigh j hjU
    omega
  have hCut := ManyHigh.bare_row_cut (G := G) (H := H) x
  have hOldCard : (bareRow G x ∩ H).card = 2 := hCut.2.trans hx2
  have hGrowth := e.high_growth
  change S.card + ((bareRow G x ∩ H) \ e.J).card ≤ (bareRow G x ∩ H).card + 2*e.steps at hGrowth
  have hIn : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hFull := (regular_support_count (U := U) (S := V) inter_subset_right hVInd hReg).2 (by omega)
  exact ⟨e,hv,hs,hDef,hEx,hAll,fun j hj => mem_inter.mpr ⟨hIn hj,(mem_inter.mp hj).2⟩,hFull,hFour⟩

#print axioms two_marks_ten_regular_nine_endpoint
end Erdos151.Order67.AfterIsolation
