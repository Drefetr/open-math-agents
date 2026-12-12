import Order67ThirteenHighTwelveRegularSupportCount

/-! A grade-nine unmarked root saturates a six-high row when at most two marks lie outside the regular set. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem few_regular_nine_endpoint {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hH : H.card = 13)
    (hUH : U ⊆ H) (hUlo : 11 ≤ U.card) (hUhi : U.card ≤ 12)
    (hReg : ∀ x ∈ U, bareContacts G U x = 2)
    (hHigh : ∀ x ∈ U, bareContacts G H x = 2 ∧ bareDegree G x ≤ 9)
    (hRest : ∀ y ∈ H \ U, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ U) (hx9 : bareDegree G x = 9) :
    ∃ e : Endpoint G H (bareRow G x),
      let S := e.J ∩ H
      let R := retained G H e.J x
      U.card = 12 ∧ e.J.card = 11 ∧ S.card = 6 ∧ S ⊆ U ∧
      (∀ j ∈ S, bareDegree G j = 9) ∧ bareRow G x ∩ H ⊆ S ∧
      (∀ j ∈ U \ S, bareContacts G S j = 2) ∧ 5 ≤ R.card ∧
      (∀ j ∈ U \ S, j ≠ x → bareContacts G R j = 0) := by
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
  have hSat : U.card = 12 ∧ e.J.card = 11 ∧ e.floor = 74 ∧ S.card = 6 ∧
      K.card = 0 ∧ e.raw = 79 ∧ d x = 2 := by
    rcases hCases with hh|hh|hh|hh <;> omega
  obtain ⟨hu,hn,hf,hs,hk,hraw,hdx⟩ := hSat
  have hSU : S ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
  have hVG : V = S := inter_eq_left.mpr hSU
  have hSN (j : Fin 67) (hj : j ∈ S) : bareDegree G j ≤ 9 := (hHigh j (hSU hj)).2
  have hGE : ∑ j ∈ S, bareDegree G j = ∑ _j ∈ S, (9 : ℕ) := by
    rw [sum_const,smul_eq_mul]
    rw [hVG] at hGradeV
    omega
  have hAll := (sum_eq_sum_iff_of_le hSN).mp hGE
  have hCut := ManyHigh.bare_row_cut (G := G) (H := H) x
  have hOldCard : (bareRow G x ∩ H).card = 2 := hCut.2.trans hx2
  have hGrowth := e.high_growth
  change S.card + ((bareRow G x ∩ H) \ e.J).card ≤ (bareRow G x ∩ H).card + 2*e.steps at hGrowth
  have hIn : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hI : G.IsIndepSet S := hVG ▸ hVInd
  have hFull := (regular_support_count hSU hI hReg).2 (by omega)
  have hR5 : r = 5 := by dsimp [r]; omega
  have hFive : 5 ≤ R.card := hR5 ▸ hr
  refine ⟨e,hu,hn,hs,hSU,hAll,fun j hj => mem_inter.mpr ⟨hIn hj,(mem_inter.mp hj).2⟩,
    hFull,hFive,?_⟩
  intro j hj hne
  have hjH := hUH (mem_sdiff.mp hj).1
  have hjO : j ∈ O := mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hjH,fun hh =>
    (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨hh,hjH⟩)⟩⟩
  have hTerm := single_le_sum (f := fun j => bareContacts G R j-(2-d j)) (fun _ _ => Nat.zero_le _) hjO
  have hj2 : d j = 2 := hFull j hj
  change bareContacts G R j = 0
  omega

#print axioms few_regular_nine_endpoint
end Erdos151.Order67.AfterIsolation
