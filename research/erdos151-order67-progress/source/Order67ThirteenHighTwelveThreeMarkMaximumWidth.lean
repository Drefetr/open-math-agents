import Order67ThirteenHighTwelvePositiveMaximumWidth
import Order67ThirteenHighTwelveElevenTwoImpossible
import Order67ThirteenHighTwelveElevenThreeImpossible

/-! With three marks the grade-ten ceiling strengthens the weighted inequality at every independent endpoint. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem three_marks_high_grade_cap {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3) :
    ∀ x ∈ H, bareDegree G x ≤ 10 := by
  intro x hx
  by_contra! hBig
  have hTop := (h.2 x hx).1
  have hb : bareDegree G x = 11 := by omega
  have hx8 : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hx h8; omega
  have hN := high_neighbours_and_marks (H := H) h hH hx hx8
  have hs := (grade_eleven_spokes_and_purity ctx hH ha h hx hb).1
  rw [hm] at hN hs
  obtain ⟨hcut,heq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  have hc : spokes G H x = 2 ∨ spokes G H x = 3 := by omega
  rcases hc with h2 | h3
  · exact three_marks_no_eleven_two ctx hH ha hP h hm hx hb h2
  · exact three_marks_no_eleven_three ctx hH ha h hm hx hb h3

theorem grade_ten_probe_bound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hTop : ∀ x ∈ H, bareDegree G x ≤ 10) (J : Finset (Fin 67)) :
    2*(∑ x ∈ J, bareDegree G x) + 2*((J ∩ H).filter (fun x => spokes G H x = 8)).card ≤
      10*J.card + 8*(J ∩ H).card + (∑ x ∈ J ∩ H, (7-spokes G H x)) := by
  have hp (x : Fin 67) (hx : x ∈ J ∩ H) :
      2*bareDegree G x + (if spokes G H x = 8 then 2 else 0) ≤ 18+(7-spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hT := hTop x hxH
    have hC := (h.2 x hxH).2
    have hM := marked_grade h x hxH
    split <;> omega
  have ht := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul,
      sum_add_distrib, sum_const, smul_eq_mul] at ht
  have hPart := card_sdiff_add_card_inter J H
  have hRaw := ctx.raw_partition_bound J
  omega

theorem three_mark_maximum_width_at_least_seven {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hI : G.IsIndepSet I) (hn : I.card = 12) :
    7 ≤ (I ∩ H).card := by
  let e : Endpoint G H I := ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans ha.symm),.refl I⟩
  have hIso (x : Fin 67) (hx : x ∈ H) (hc : spokes G H x = 8) : bareContacts G H x = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 x hx hc).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  have hCost := e.isolated_budget_all ctx hH hIso
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,e,hn]
  have hm3 : e.marks.card = 3 := hm
  have hf := e.floor_le ctx
  rw [hFloor] at hf hCost
  have hSum := bareDegree_sum_eq_effective_add_excess hI
  change e.raw = ElevenHighThirteen.effective G I + _ at hSum
  have hRaw : 84 ≤ e.raw := by
    change 84 ≤ ElevenHighThirteen.effective G I at hf
    omega
  have hw := grade_ten_probe_bound ctx h (three_marks_high_grade_cap ctx hH ha hP h hm) I
  have hFilt : (I ∩ H).filter (fun x => spokes G H x = 8) = I ∩ e.marks := by
    ext z
    simp [Endpoint.marks,and_assoc]
  rw [hFilt,hn] at hw
  change 2*e.raw + 2*e.markCount ≤ 10*12 + 8*(I ∩ H).card + e.deficit at hw
  change 84 + 2*e.marks.card + e.deficit + e.lowExcess ≤ 5*I.card + 26 + 3*e.markCount at hCost
  have hK : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  omega

#print axioms three_marks_high_grade_cap
#print axioms grade_ten_probe_bound
#print axioms three_mark_maximum_width_at_least_seven
end Erdos151.Order67.AfterIsolation
