import Order67ThirteenHighTenNineFourExact
import Order67ThirteenHighTenJointBounds

/-! A grade-nine vertex has at most two non-bare neighbours, all mutually adjacent. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

/-- The non-bare neighbourhood of a grade-nine vertex is a clique with at most two
vertices.  Two non-adjacent non-bare neighbours together with the bare row would
give an independent eleven-set. -/
theorem grade_nine_nonbare_clique (hG : G.CliqueFree 4) (hα : G.indepNum = 10)
    (hx9 : bareDegree G x = 9) :
    G.IsClique (nonbareOrdinary G x : Set (Fin 67)) ∧
      (nonbareOrdinary G x).card ≤ 2 := by
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x)
      (hTi : G.IsIndepSet T) : T.card ≤ 1 := by
    have := RankTenJoint.independent_extras_grade_budget (G := G) (x := x) hα hTi hT
    omega
  have hCard : (nonbareOrdinary G x).card ≤ 2 :=
    RankTenJoint.nonbare_ramsey_bound hG
      (Subset.rfl : nonbareOrdinary G x ⊆ nonbareOrdinary G x)
      (by decide : 1 ≤ 4) hSmall
  refine ⟨?_,hCard⟩
  intro a ha b hb hne
  by_contra hab
  have hI : G.IsIndepSet ({a,b} : Finset (Fin 67)) := by
    intro p hp q hq hpq hAdj
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq rfl
    · exact hab hAdj
    · exact hab hAdj.symm
    · exact hpq rfl
  have hT : ({a,b} : Finset (Fin 67)) ⊆ nonbareOrdinary G x := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · exact mem_singleton.mp hz ▸ hb
  have := hSmall _ hT hI
  rw [card_pair hne] at this
  omega

/-- A grade-nine vertex has degree at most eleven. -/
theorem grade_nine_degree_le_eleven (hG : G.CliqueFree 4) (hα : G.indepNum = 10)
    (hx9 : bareDegree G x = 9) : G.degree x ≤ 11 := by
  have h := nonbare_ord_card (G := G) x
  have := (grade_nine_nonbare_clique hG hα hx9).2
  omega

/-- At the four-contact grade-nine profile every low neighbour is bare, so there is
no non-bare low neighbour. -/
theorem four_contact_no_nonbare_low (hx9 : bareDegree G x = 9)
    (hd : bareContacts G H x = 4) (hord : ordinaryContacts G (lows H) x = 5) :
    nonbareOrdinary G x ∩ lows H = ∅ := by
  have hsp : spokes G H x = 5 := by
    have h := (bare_row_cut (G := G) (H := H) x).1
    rw [(bare_row_cut (G := G) (H := H) x).2] at h
    omega
  have hcardB : ((lows H).filter (Bare G x)).card = 5 := hsp
  have hcardA : ((lows H).filter (G.Adj x)).card = 5 := hord
  have hsub : (lows H).filter (Bare G x) ⊆ (lows H).filter (G.Adj x) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have heq : (lows H).filter (Bare G x) = (lows H).filter (G.Adj x) :=
    eq_of_subset_of_card_le hsub (by omega)
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hzN,hzL⟩ := mem_inter.mp hz
  have hzAdj : G.Adj x z := (G.mem_neighborFinset x z).mp (mem_filter.mp hzN).1
  have hzNon : ¬Bare G x z := (mem_filter.mp hzN).2
  have hzA : z ∈ (lows H).filter (G.Adj x) := mem_filter.mpr ⟨hzL,hzAdj⟩
  rw [← heq] at hzA
  exact hzNon (mem_filter.mp hzA).2

/-- In the original rank-ten counterexample a four-contact grade-nine vertex has
only high non-bare neighbours; they form a clique of size at most two and the
vertex has degree at most eleven. -/
theorem rank_ten_original_nine_four_nonbare {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x∈H, bareDegree G x=9 → bareContacts G H x=4 →
      nonbareOrdinary G x ⊆ H ∧
      G.IsClique (nonbareOrdinary G x : Set (Fin 67)) ∧
      (nonbareOrdinary G x).card ≤ 2 ∧ G.degree x ≤ 11 := by
  intro H x xh gx dx
  obtain ⟨hord,_,_,_,_⟩ := rank_ten_original_nine_four_exact hG hc hn ha x xh gx dx
  have hempty := four_contact_no_nonbare_low gx dx hord
  have hsubH : nonbareOrdinary G x ⊆ H := by
    intro z hz
    have hzL : z ∉ lows H := by
      intro hzl
      have hmem : z ∈ nonbareOrdinary G x ∩ lows H := mem_inter.mpr ⟨hz,hzl⟩
      rw [hempty] at hmem
      simp at hmem
    simpa [lows] using hzL
  have hcl := grade_nine_nonbare_clique hG ha gx
  have hdeg := grade_nine_degree_le_eleven hG ha gx
  exact ⟨hsubH,hcl.1,hcl.2,hdeg⟩

#print axioms grade_nine_nonbare_clique
#print axioms grade_nine_degree_le_eleven
#print axioms four_contact_no_nonbare_low
#print axioms rank_ten_original_nine_four_nonbare
end Erdos151.Order67.TenSlack
