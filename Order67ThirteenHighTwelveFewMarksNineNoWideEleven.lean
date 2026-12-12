import Order67ThirteenHighTwelveGradeNinePopulation
import Order67ThirteenHighTwelvePositiveHighWidth

/-! An independent eleven of highs on the few-mark grade-nine face would overpay the marked-row excess budget. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem few_marks_grade_nine_independent_high_width_le_ten {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hPos : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card)
    (hFew : (H.filter (fun z => spokes G H z = 8)).card ≤ 2)
    (hI : G.IsIndepSet I) : (I ∩ H).card ≤ 10 := by
  by_contra! hW
  obtain ⟨P,hP,h11⟩ := exists_subset_card_eq (show 11 ≤ (I ∩ H).card by omega)
  let Q := H \ P
  have hPH : P ⊆ H := hP.trans inter_subset_right
  have hPI : P ⊆ I := hP.trans inter_subset_left
  have hQ : Q.card = 2 := by dsimp [Q]; rw [card_sdiff_of_subset hPH,hH,h11]
  obtain ⟨u,hu⟩ := card_pos.mp hPos
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  let A := (e.J ∩ H).filter (fun z => bareDegree G z = 9)
  have hAnch : e.J.card = 11 ∧ e.width = 6 ∧ 4 ≤ A.card := by
    rcases marked_row_grade_nine_anchors ctx hH ha hHigh h hCap huH hu8 e with h1 | ⟨_,hm,_,_⟩
    · exact h1
    · change 3 ≤ (H.filter (fun z => spokes G H z = 8)).card at hm
      omega
  obtain ⟨hn,hw,hA⟩ := hAnch
  have hAH (z : Fin 67) (hz : z ∈ A) : z ∈ H := (mem_inter.mp (mem_filter.mp hz).1).2
  have hAJ (z : Fin 67) (hz : z ∈ A) : z ∈ e.J := (mem_inter.mp (mem_filter.mp hz).1).1
  have hBoth (z : Fin 67) (hz : z ∈ A) (hzP : z ∈ P) : H.filter (Bare G z) = Q := by
    have hSub : H.filter (Bare G z) ⊆ Q := by
      intro y hy
      obtain ⟨hyH,hyB⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hyH,fun hyP => hI (hPI hzP) (hPI hyP) hyB.1.ne hyB.1⟩
    apply eq_of_subset_of_card_le hSub
    rw [hQ]
    exact large_high_needs_two_high_contacts ctx h (hAH z hz) (mem_filter.mp hz).2.ge
  obtain ⟨t,ht,htP⟩ : ∃ t ∈ A, t ∈ P := by
    by_contra! hNone
    have hSub : A ⊆ Q := fun t ht => mem_sdiff.mpr ⟨hAH t ht,hNone t ht⟩
    have hLe := card_le_card hSub
    omega
  have htB (v : Fin 67) (hv : v ∈ Q) : Bare G t v :=
    (mem_filter.mp ((hBoth t ht htP).symm ▸ hv)).2
  have hQOut (v : Fin 67) (hv : v ∈ Q) : v ∉ e.J := fun hvJ =>
    e.independent (hAJ t ht) hvJ (htB v hv).1.ne (htB v hv).1
  have huQ : u ∉ Q := fun huQ => (h.1 u huH hu8).1 t (hAH t ht) (htB u huQ).1.symm
  have hAP (z : Fin 67) (hz : z ∈ A) : z ∈ P := by
    by_contra hzP
    exact hQOut z (mem_sdiff.mpr ⟨hAH z hz,hzP⟩) (hAJ z hz)
  have hC (v : Fin 67) (hv : v ∈ Q) : 4 ≤ bareContacts G e.J v := by
    apply hA.trans
    apply card_le_card
    intro z hz
    have hzv : v ∈ H.filter (Bare G z) := (hBoth z hz (hAP z hz)).symm ▸ hv
    exact mem_filter.mpr ⟨hAJ z hz,RankTwelveCrossing.flipBare (mem_filter.mp hzv).2⟩
  have hT := (marked_row_small_count_width ctx hH ha hHigh h huH hu8 e hFew).2.1
  have hCu : e.retainedLow u ≤ bareContacts G e.J u := card_le_card (filter_subset_filter _ sdiff_subset)
  have huJ : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (show 0 < e.retainedLow u by omega)
  have hSub : insert u Q ⊆ univ \ e.J := by
    intro v hv
    rcases mem_insert.mp hv with hv | hv
    · subst v; exact mem_sdiff.mpr ⟨mem_univ _,huJ⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,hQOut v hv⟩
  have hCost := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G e.J v - 2) hSub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert huQ] at hCost
  have hExtras := sum_le_sum (s := Q) (f := fun _ => 2) (g := fun v => bareContacts G e.J v-2)
    (fun v hv => by have := hC v hv; omega)
  rw [sum_const,hQ] at hExtras
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hFloor := e.floor_le ctx
  have hF : e.floor = 74 := by simp [Endpoint.floor,hn]
  have hUpper := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + _ at hUpper
  have hHighSum := sum_le_sum (s := e.J ∩ H) (g := fun _ => 9) (fun z hz => hCap z (mem_inter.mp hz).2)
  rw [sum_const,smul_eq_mul] at hHighSum
  change (∑ z ∈ e.J ∩ H, bareDegree G z) ≤ e.width*9 at hHighSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  norm_num at hExtras
  omega

#print axioms few_marks_grade_nine_independent_high_width_le_ten
end Erdos151.Order67.AfterIsolation
