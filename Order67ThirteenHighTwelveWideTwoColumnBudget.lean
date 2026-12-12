import Order67ThirteenHighTwelvePositiveElevenOmittedPair
import Order67ThirteenHighTwelveMarkedRowWidths

/-! Count the same high contacts in the raw endpoint score and in the two omitted columns' excess. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem marked_row_cannot_avoid_two_high_columns {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hI : G.IsIndepSet P) (hQ : (H \ P).card = 2)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (e : Endpoint G H (bareRow G u)) (hm : e.marks.card ≤ 3)
    (huQ : u ∉ H \ P) (hOut : ∀ z ∈ H \ P, z ∉ e.J) : False := by
  let S := e.J ∩ H
  let Q := H \ P
  have hSel (z : Fin 67) (hz : z ∈ S) : z ∈ P := by
    by_contra hn
    exact hOut z (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,hn⟩) (mem_inter.mp hz).1
  have hTerm (z : Fin 67) (hz : z ∈ S) : bareDegree G z ≤ 7 + (if z ∈ e.marks then 1 else 0) + bareContacts G Q z := by
    have hEq : H.filter (Bare G z) = Q.filter (Bare G z) := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvH,hb⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvH,fun hvP => hI (hSel z hz) hvP hb.1.ne hb.1⟩,hb⟩
      · intro hv
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    have hd : bareContacts G H z = bareContacts G Q z := congrArg Finset.card hEq
    have hs := ctx.spokesCap z (mem_inter.mp hz).2
    have hb := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    split
    next => omega
    next hzM =>
      have hne : spokes G H z ≠ 8 := fun he => hzM (mem_filter.mpr ⟨(mem_inter.mp hz).2,he⟩)
      omega
  have hBudget := sum_le_sum hTerm
  rw [sum_add_distrib,sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    sum_bareContacts_comm (G := G) S Q] at hBudget
  have hSC : (S.filter (fun z => z ∈ e.marks)).card ≤ e.marks.card :=
    card_le_card (fun _ hz => (mem_filter.mp hz).2)
  have hRoot := marked_grade h u huH hu8
  obtain ⟨h9,_,_,huJ,_,_,_,_,_⟩ := e.bare_row_support_bounds ctx hH ha hHigh huH (by omega)
  have hSub : insert u Q ⊆ univ \ e.J := by
    intro z hz
    rcases mem_insert.mp hz with hz | hz
    · subst z; exact mem_sdiff.mpr ⟨mem_univ _,huJ⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,hOut z hz⟩
  have hCost := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G e.J v-2) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert huQ] at hCost
  change (bareContacts G e.J u-2) + (∑ v ∈ Q, (bareContacts G e.J v-2)) ≤ _ at hCost
  have hColumns := sum_le_sum (s := Q) (f := bareContacts G S)
    (g := fun v => (bareContacts G e.J v-2)+2) (fun v _ => by
      have hs : bareContacts G S v ≤ bareContacts G e.J v := card_le_card (filter_subset_filter _ inter_subset_left)
      omega)
  change Q.card = 2 at hQ
  rw [sum_add_distrib,sum_const,hQ] at hColumns
  norm_num at hColumns
  have hRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + _ at hRaw
  have hFloor := e.floor_le ctx
  have hUpper := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S, bareDegree G z at hUpper
  change (∑ z ∈ S, bareDegree G z) ≤ e.width*7 + _ + _ at hBudget
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  obtain ⟨hSize,hWidth,_,hTotal⟩ := e.bare_row_bounds
  change bareDegree G u ≤ bareContacts G e.J u + e.steps at hTotal
  rcases e.floor_cases h9 ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

theorem positive_wide_pair_in_every_marked_terminal {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H) (hI : G.IsIndepSet P)
    (hQ : (H \ P).card = 2)
    (hRow : ∀ x ∈ P, 9 ≤ bareDegree G x → bareDegree G x = 9 ∧ spokes G H x = 7 ∧ H.filter (Bare G x) = H \ P)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (e : Endpoint G H (bareRow G u)) (hm : e.marks.card ≤ 3) : H \ P ⊆ e.J ∩ H := by
  let A := (e.J ∩ H).filter (fun z => 9 ≤ bareDegree G z)
  have hLarge : 2 ≤ A.card := marked_row_two_large_highs ctx hH ha hHigh h huH hu8 e
  have hSub : A ⊆ H \ P := by
    intro z hz
    obtain ⟨hzS,hg⟩ := mem_filter.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
    refine mem_sdiff.mpr ⟨hzH,?_⟩
    intro hzP
    have he := (hRow z hzP hg).2.2
    have hB (v : Fin 67) (hv : v ∈ H \ P) : Bare G z v := (mem_filter.mp (he.symm ▸ hv)).2
    exact marked_row_cannot_avoid_two_high_columns ctx hH ha hHigh h hI hQ huH hu8 e hm
      (fun huv => (h.1 u huH hu8).1 z hzH (hB u huv).1.symm)
      (fun v hv hvJ => e.independent hzJ hvJ (hB v hv).1.ne (hB v hv).1)
  rw [← eq_of_subset_of_card_le hSub (by rw [hQ]; exact hLarge)]
  exact filter_subset _ _

#print axioms marked_row_cannot_avoid_two_high_columns
#print axioms positive_wide_pair_in_every_marked_terminal
end Erdos151.Order67.AfterIsolation
