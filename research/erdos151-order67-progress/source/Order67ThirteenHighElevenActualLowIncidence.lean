import Order67ThirteenHighTwelveLocalEndpoint
import Order67ThirteenHighElevenBatchFiveLowIncidence

/-! The high mask of an actual low and the residual contact budget at an ordinary-local
terminal grown from a grade-nine root. All instances of bare adjacency are ambient. -/
namespace Erdos151.Order67.RankElevenLowIncidence
open Finset SimpleGraph
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}

noncomputable def highMask (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (l : Fin 67) :=
  H.filter (Bare G l)

theorem actual_low_mask (ctx : ManyHigh.Context G H) {l : Fin 67} (hl : l ∉ H) :
    (highMask G H l).card ≤ 5 ∧ G.IsIndepSet (highMask G H l) ∧
    ∀ J : Finset (Fin 67), G.IsIndepSet J → l ∈ J → Disjoint (highMask G H l) (J ∩ H) := by
  have hsub : highMask G H l ⊆ univ.filter (Bare G l) := filter_subset_filter _ (subset_univ H)
  refine ⟨(card_le_card hsub).trans (ctx.lowGrade l hl),bareNeighbors_independent G H l,?_⟩
  intro J hJ hlJ
  exact disjoint_left.mpr fun x hx hxJ =>
    hJ hlJ (mem_inter.mp hxJ).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1

noncomputable def retained (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) (i : Fin 67) :=
  (J \ H).filter (Bare G i)

theorem retained_mask_contains_root {i l : Fin 67} (hi : i ∈ H) (hl : l ∈ retained G H J i) :
    i ∈ highMask G H l := by
  have hb := (mem_filter.mp hl).2
  exact mem_filter.mpr ⟨hi,⟨hb.1.symm,fun ⟨w,hwl,hwi⟩ => hb.2 ⟨w,hwi,hwl⟩⟩⟩

theorem actual_retained_contact_budget {i : Fin 67} (hJ : G.IsIndepSet J) (hi : i ∉ J)
    {floor r : ℕ} (hf : floor ≤ effective G J) (hr : r ≤ (retained G H J i).card) :
    let S := J ∩ H
    let U := (H \ J).erase i
    let R := retained G H J i
    floor + (bareContacts G S i + r - 2) + (∑ j ∈ U, (bareContacts G S j - 2)) +
      (∑ j ∈ U, (bareContacts G R j - (2 - bareContacts G S j))) ≤ ∑ v ∈ J, bareDegree G v := by
  intro S U R
  have hR : R ⊆ J \ H := filter_subset _ _
  have hs (j : Fin 67) : bareContacts G S j + bareContacts G R j ≤ bareContacts G J j := by
    have hLow : bareContacts G R j ≤ bareContacts G (J \ H) j :=
      card_le_card (filter_subset_filter _ hR)
    have hSpl := bareContacts_partition (G := G) (I := J) (H := H) j
    change _ + bareContacts G S j = _ at hSpl
    omega
  have hI := bareContacts_partition (G := G) (I := J) (H := H) i
  change (retained G H J i).card + bareContacts G S i = _ at hI
  have hU : insert i U ⊆ univ \ J := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨mem_univ _,hi⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_erase.mp hx).2).2⟩
  have hOutside := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hU (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show i ∉ U from notMem_erase _ _)] at hOutside
  have hPay := sum_le_sum (s := U) (fun j _ =>
    show (bareContacts G S j - 2) + (bareContacts G R j - (2 - bareContacts G S j)) ≤
      bareContacts G J j - 2 from by have := hs j; omega)
  rw [sum_add_distrib] at hPay
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change _ = effective G J + _ at hRaw
  omega

theorem actual_grade_nine_probe (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11)
    {i : Fin 67} (h9 : bareDegree G i = 9) :
    ∃ e : Endpoint G H (bareRow G i),
      let S := e.J ∩ H
      let U := (H \ e.J).erase i
      let R := retained G H e.J i
      let t := bareContacts G S
      let r := 18 - e.J.card - t i
      (e.J.card = 9 ∨ e.J.card = 10 ∨ e.J.card = 11) ∧ e.floor + 47 = 11*e.J.card ∧ i ∉ e.J ∧
      bareContacts G H i ≤ t i + e.steps ∧ S.card ≤ t i + 2*e.steps ∧ r ≤ R.card ∧
      e.floor + (t i + r - 2) + (∑ j ∈ U, (t j - 2)) +
        (∑ j ∈ U, (bareContacts G R j - (2-t j))) ≤ e.raw := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) i)
  refine ⟨e,?_⟩
  intro S U R t r
  obtain ⟨hSize,_,_,hRet⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hOrders : e.J.card = 9 ∨ e.J.card = 10 ∨ e.J.card = 11 := by omega
  have ht := bareContacts_partition (G := G) (I := e.J) (H := H) i
  change R.card + t i = bareContacts G e.J i at ht
  change bareDegree G i ≤ bareContacts G e.J i + e.steps at hRet
  have hr : r ≤ R.card := by dsimp [r]; omega
  have hOut : i ∉ e.J := by
    intro hi
    have hz : bareContacts G e.J i = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun z hz => e.independent hi (mem_filter.mp hz).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1)
    omega
  let A := bareRow G i ∩ H
  have hA : A = H.filter (Bare G i) := by ext z; simp [A,bareRow,and_comm]
  have hKeep : A ∩ e.J = S.filter (Bare G i) := by
    ext z; simp [hA,S,and_assoc,and_left_comm,and_comm]
  have hCut := card_sdiff_add_card_inter A e.J
  have hLos := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  have hLoss := (card_le_card (sdiff_subset_sdiff_left e.J (show A ⊆ bareRow G i from inter_subset_left))).trans hLos
  rw [hKeep] at hCut
  change (A \ e.J).card + t i = A.card at hCut
  have hAC : A.card = bareContacts G H i := congrArg Finset.card hA
  have hGrowth := e.high_growth
  change S.card + (A \ e.J).card ≤ A.card + 2*e.steps at hGrowth
  refine ⟨hOrders,?_,hOut,by omega,by omega,hr,actual_retained_contact_budget e.independent hOut (e.floor_le ctx) hr⟩
  rcases hOrders with h | h | h <;> simp [LocalEndpoint.Endpoint.floor,h]

#print axioms actual_low_mask
#print axioms retained_mask_contains_root
#print axioms actual_retained_contact_budget
#print axioms actual_grade_nine_probe
end Erdos151.Order67.RankElevenLowIncidence
