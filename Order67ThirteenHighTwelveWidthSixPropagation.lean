import Order67ThirteenHighTwelveBipartiteWidth

/-! A grade-nine two-contact root propagates degree two in any twelve-high set of independent width at most six. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem width_six_two_contacts_propagate {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hH : H.card = 13)
    (hUH : U ⊆ H) (hu : U.card = 12)
    (hMin : ∀ j ∈ U, 2 ≤ bareContacts G U j)
    (hHalfWidth : ∀ T ⊆ U, G.IsIndepSet T → T.card ≤ 6)
    (hCap : ∀ j ∈ U, bareDegree G j ≤ 9)
    (hRest : ∀ y ∈ H \ U, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ U) (hx9 : bareDegree G x = 9) (hx2 : bareContacts G H x = 2) :
    ∃ S : Finset (Fin 67), S ⊆ U ∧ bareRow G x ∩ H ⊆ S ∧
      ∀ j ∈ S, bareContacts G U j = 2 := by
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
  have hHalf := hHalfWidth V inter_subset_right hVInd
  have hGradeV := sum_le_sum (s := V) (fun j hj => hCap j (mem_inter.mp hj).2)
  have hGradeK := sum_le_sum (s := K) (fun j hj => hRest j (hKsub hj))
  rw [sum_const,smul_eq_mul] at hGradeV hGradeK
  have hAdd := sum_sdiff (f := bareDegree G) (inter_subset_left : V ⊆ S)
  have hSK : S \ V = K := by ext j; simp [V,K]
  rw [hSK] at hAdd
  change (∑ j ∈ K, bareDegree G j) + (∑ j ∈ V, bareDegree G j) = ∑ j ∈ S, bareDegree G j at hAdd
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ y ∈ S, bareDegree G y at hRaw
  have hSat : e.J.card = 11 ∧ e.floor = 74 ∧ S.card = 6 ∧ K.card = 0 ∧ e.raw = 79 ∧ d x = 2 := by
    rcases hCases with hh|hh|hh|hh <;> omega
  obtain ⟨hn,hf,hs,hk,hraw,hdx⟩ := hSat
  have hSU : S ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
  have hCapO (j : Fin 67) (hj : j ∈ U \ S) : bareContacts G S j ≤ 2 := by
    by_cases hjx : j = x
    · subst j; exact hdx.le
    have hjH := hUH (mem_sdiff.mp hj).1
    have hjO : j ∈ O := mem_erase.mpr ⟨hjx,mem_sdiff.mpr ⟨hjH,fun hjJ =>
      (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨hjJ,hjH⟩)⟩⟩
    have hb := single_le_sum (f := fun j => d j-2) (fun _ _ => Nat.zero_le _) hjO
    change d j ≤ 2
    omega
  have hZero : (∑ j ∈ S,bareContacts G S j) = 0 := sum_eq_zero (fun j hj =>
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun k hh =>
      e.independent (mem_inter.mp hj).1 (mem_inter.mp (mem_filter.mp hh).1).1
        (mem_filter.mp hh).2.1.ne (mem_filter.mp hh).2.1)))
  have hSum := sum_sdiff (f := bareContacts G S) hSU
  rw [hZero,add_zero,sum_bareContacts_comm (G := G) U S] at hSum
  have hTop := sum_le_sum hCapO
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset hSU,hu,hs,hSum] at hTop
  have hBottom (j : Fin 67) (hj : j ∈ S) : 2 ≤ bareContacts G U j := hMin j (hSU hj)
  have hLo := sum_le_sum hBottom
  have hEq := (sum_eq_sum_iff_of_le hBottom).mp (by
    rw [sum_const,smul_eq_mul,hs] at hLo ⊢
    omega)
  have hOldCard := (ManyHigh.bare_row_cut (G := G) (H := H) x).2.trans hx2
  have hGrowth := e.high_growth
  change S.card + ((bareRow G x ∩ H) \ e.J).card ≤ (bareRow G x ∩ H).card + 2*e.steps at hGrowth
  have hIn : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  exact ⟨S,hSU,fun j hj => mem_inter.mpr ⟨hIn hj,(mem_inter.mp hj).2⟩,fun j hj => (hEq j hj).symm⟩

#print axioms width_six_two_contacts_propagate
end Erdos151.Order67.AfterIsolation
