import Order67ThirteenHighTenNinePivotWidth
import Order67ThirteenHighTenRootedCutFamilyLuna

/-! An outside two-contact column cannot reach grade nine across an independent four-high complement. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem nine_neighbours_two_contact_column_grade {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9)
    (hI : G.IsIndepSet ((H \ H.filter (Bare G x) : Finset (Fin 67)) : Set (Fin 67)))
    (hq : q ∈ H \ insert x (H.filter (Bare G x))) (hq2 : bareContacts G H q = 2) :
    bareDegree G q ≤ 8 := by
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  let A := bareRow G q ∩ H
  have hqH := (mem_sdiff.mp hq).1
  have hqP : q ∉ P := fun h => (mem_sdiff.mp hq).2 (mem_insert_of_mem h)
  obtain ⟨hxH,hPc,_,_,_,_,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P.card = 9 at hPc
  have hQc : Q.card = 3 := by
    have hxP : x ∉ P := fun h => (mem_filter.mp h).2.1.ne rfl
    change (H \ insert x P).card = 3
    rw [card_sdiff_of_subset (insert_subset hxH (filter_subset _ _)),card_insert_of_notMem hxP,hH,hPc]
  have hAc : A.card = 2 := (ManyHigh.bare_row_cut (G := G) (H := H) q).2.trans hq2
  have hAP : A ⊆ P := by
    intro j hj
    by_contra hz
    have he := (mem_filter.mp (mem_inter.mp hj).1).2.1
    exact hI (mem_sdiff.mpr ⟨hqH,hqP⟩) (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,hz⟩) he.ne he
  have hs7 := seven_spokes ctx hH ha q hqH
  have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) q
  by_contra! hLarge
  have hb : bareDegree G q = 9 := by omega
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) q)
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (show 7 ≤ (bareRow G q).card by rw [TwelveHighUpper.bare_row_card,hb]; decide)
    (fun _ hy => (mem_filter.mp hy).2.1) e
  let S := e.J ∩ H
  have hend := e.independent.card_le_indepNum.trans_eq ha
  obtain ⟨hSize,_,_,hRet⟩ := e.bare_row_bounds
  have hKeep := e.retains_contacts A inter_subset_left
  have hPos : 0 < (A ∩ e.J).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hPos
  have hxy := (mem_filter.mp (hAP (mem_inter.mp hj).1)).2.1
  have hxOff : x ∉ e.J := fun hx => e.independent hx (mem_inter.mp hj).2 hxy.ne hxy
  have hSub : S \ P ⊆ Q.erase q := by
    intro z hz
    obtain ⟨hzS,hzP⟩ := mem_sdiff.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
    refine mem_erase.mpr ⟨fun he => hout (he ▸ hzJ),mem_sdiff.mpr ⟨hzH,?_⟩⟩
    intro hi
    exact (mem_insert.mp hi).elim (fun he => hxOff (he ▸ hzJ)) hzP
  have hNum := card_le_card hSub
  rw [card_erase_of_mem (show q ∈ Q from hq),hQc] at hNum
  have hEach (z : Fin 67) (hz : z ∈ S) : bareDegree G z ≤ 9+(if z ∉ P then 1 else 0) := by
    by_cases hzP : z ∈ P
    · simpa [hzP] using (hRows z hzP).2.2.2.2
    · simpa [hzP] using (bare_degree_le_independence_number G z).trans_eq ha
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  have hp : S.filter (fun z => z ∉ P) = S \ P := by ext z; simp
  rw [hp] at hSum
  have hW := e.high_growth
  change e.width + (A \ e.J).card ≤ A.card + 2 * e.steps at hW
  have hF := e.raw_root_floor ctx hqH hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S, bareDegree G z at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  change (∑ z ∈ S, bareDegree G z) ≤ e.width*9+(S \ P).card at hSum
  rcases hf with h|h|h|h <;> omega

#print axioms nine_neighbours_two_contact_column_grade
end Erdos151.Order67.RankTenJoint
