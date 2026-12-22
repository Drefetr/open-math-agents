import Order67ThirteenHighThirteenPCount
import Order67ThirteenHighThirteenPEight

/-! Two disjoint internal bare edges are incompatible with six P hubs. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
/-- A terminal at a fifth P hub must select four P vertices, but the
remaining five contain two disjoint edges and hence admit at most three. -/
theorem six_P_no_two_disjoint_bare_edges
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    {u a b c d : Fin 67} (hu : u ∈ eightTenHighs G H)
    (ha : a ∈ eightTenHighs G H) (hb : b ∈ eightTenHighs G H)
    (hc : c ∈ eightTenHighs G H) (hd : d ∈ eightTenHighs G H)
    (hab : Bare G a b) (hcd : Bare G c d)
    (hDis : Disjoint ({a,b} : Finset (Fin 67)) {c,d})
    (huOutside : u ∉ ({a,b,c,d} : Finset (Fin 67))) : False := by
  classical
  obtain ⟨J, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  let P := eightTenHighs G H
  let A := J ∩ P
  have hA4 : 4 ≤ A.card := eight_ten_terminal_selects_four_P hG hNo14 hH hLow hSpokes hAlpha hQ T
  have huJ : u ∉ J := omitted_of_positive_low_contacts T.independent (by rw [T.retain]; omega)
  have hAB : a ∉ J ∨ b ∉ J := by
    by_contra h
    push Not at h
    exact T.independent h.1 h.2 hab.1.ne hab.1
  have hCD : c ∉ J ∨ d ∉ J := by
    by_contra h
    push Not at h
    exact T.independent h.1 h.2 hcd.1.ne hcd.1
  obtain ⟨p, hpPair, hpNot⟩ : ∃ p ∈ ({a,b} : Finset (Fin 67)), p ∉ J := by
    rcases hAB with haJ | hbJ
    · exact ⟨a, by simp, haJ⟩
    · exact ⟨b, by simp, hbJ⟩
  obtain ⟨q, hqPair, hqNot⟩ : ∃ q ∈ ({c,d} : Finset (Fin 67)), q ∉ J := by
    rcases hCD with hcJ | hdJ
    · exact ⟨c, by simp, hcJ⟩
    · exact ⟨d, by simp, hdJ⟩
  have hpP : p ∈ P := by
    rcases mem_insert.mp hpPair with rfl | hp
    · exact ha
    · simpa only [mem_singleton.mp hp] using hb
  have hqP : q ∈ P := by
    rcases mem_insert.mp hqPair with rfl | hq
    · exact hc
    · simpa only [mem_singleton.mp hq] using hd
  have hpq : p ≠ q := by
    intro h
    subst q
    exact (Finset.disjoint_left.mp hDis) hpPair hqPair
  have hup : u ≠ p := by
    intro h
    subst p
    exact huOutside (by simp only [mem_insert, mem_singleton] at hpPair ⊢; tauto)
  have huq : u ≠ q := by
    intro h
    subst q
    exact huOutside (by simp only [mem_insert, mem_singleton] at hqPair ⊢; tauto)
  have hpErase : p ∈ P.erase u := mem_erase.mpr ⟨hup.symm, hpP⟩
  have hqErase : q ∈ (P.erase u).erase p :=
    mem_erase.mpr ⟨hpq.symm, mem_erase.mpr ⟨huq.symm, hqP⟩⟩
  have hSub : A ⊆ ((P.erase u).erase p).erase q := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxP := (mem_inter.mp hx).2
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hxP⟩⟩⟩
    · intro h; subst x; exact hqNot hxJ
    · intro h; subst x; exact hpNot hxJ
    · intro h; subst x; exact huJ hxJ
  have hCard := card_le_card hSub
  rw [card_erase_of_mem hqErase, card_erase_of_mem hpErase, card_erase_of_mem hu, hP6] at hCard
  omega

open Classical in
/-- The fifth hub is forced by cardinality, so no witness is required. -/
theorem six_P_matching_number_at_most_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    {a b c d : Fin 67}
    (ha : a ∈ eightTenHighs G H) (hb : b ∈ eightTenHighs G H)
    (hc : c ∈ eightTenHighs G H) (hd : d ∈ eightTenHighs G H)
    (hab : Bare G a b) (hcd : Bare G c d)
    (hDis : Disjoint ({a,b} : Finset (Fin 67)) {c,d}) : False := by
  let P := eightTenHighs G H
  let E : Finset (Fin 67) := {a,b,c,d}
  have hE4 : E.card ≤ 4 := by
    dsimp [E]
    have h1 := card_insert_le a ({b,c,d} : Finset (Fin 67))
    have h2 := card_insert_le b ({c,d} : Finset (Fin 67))
    have h3 := card_insert_le c ({d} : Finset (Fin 67))
    simp only [card_singleton] at h3
    omega
  have hDiff : (P \ E).Nonempty := by
    by_contra hEmpty
    have hSub : P ⊆ E := by
      intro x hx
      by_contra hxE
      exact hEmpty ⟨x, mem_sdiff.mpr ⟨hx, hxE⟩⟩
    have := card_le_card hSub
    change P.card = 6 at hP6
    omega
  obtain ⟨u, hu⟩ := hDiff
  exact six_P_no_two_disjoint_bare_edges hG hNo14 hH hLow hSpokes hAlpha hQ hP6
    (mem_sdiff.mp hu).1 ha hb hc hd hab hcd hDis (mem_sdiff.mp hu).2

open Classical in
/-- After choosing an internal bare edge, every other internal bare edge
meets one of its endpoints. -/
theorem six_P_every_edge_meets_fixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    {a b x y : Fin 67}
    (ha : a ∈ eightTenHighs G H) (hb : b ∈ eightTenHighs G H)
    (hx : x ∈ eightTenHighs G H) (hy : y ∈ eightTenHighs G H)
    (hab : Bare G a b) (hxy : Bare G x y) :
    x = a ∨ x = b ∨ y = a ∨ y = b := by
  by_contra h
  push Not at h
  have hDis : Disjoint ({a,b} : Finset (Fin 67)) {x,y} := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with hEq | hEq <;> simp_all
  exact six_P_matching_number_at_most_one hG hNo14 hH hLow hSpokes hAlpha hQ hP6
    ha hb hx hy hab hxy hDis

private theorem sixP_reverse_bare {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩

open Classical in
/-- Two internal edges sharing a vertex exhaust all internal edges:
all are one of the two edges of this three-vertex path. -/
theorem six_P_two_edges_force_three_vertex_path
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    {a b c : Fin 67}
    (ha : a ∈ eightTenHighs G H) (hb : b ∈ eightTenHighs G H)
    (hc : c ∈ eightTenHighs G H) (hbc : b ≠ c)
    (hab : Bare G a b) (hac : Bare G a c) :
    ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, Bare G x y →
      (x = a ∧ (y = b ∨ y = c)) ∨ (y = a ∧ (x = b ∨ x = c)) := by
  classical
  let N := H.filter (Bare G a)
  have hbH := (mem_filter.mp hb).1
  have hcH := (mem_filter.mp hc).1
  have hPair : ({b,c} : Finset (Fin 67)) ⊆ N := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨hbH, hab⟩
    · have : v = c := mem_singleton.mp hv
      subst v
      exact mem_filter.mpr ⟨hcH, hac⟩
  have hN2 : N.card = 2 := P_high_contacts_eq_two ha
  have hN : N = ({b,c} : Finset (Fin 67)) :=
    (eq_of_subset_of_card_le hPair (by rw [hN2, card_pair hbc])).symm
  intro x hx y hy hxy
  have h1 := six_P_every_edge_meets_fixed_edge hG hNo14 hH hLow hSpokes hAlpha hQ hP6
    ha hb hx hy hab hxy
  have h2 := six_P_every_edge_meets_fixed_edge hG hNo14 hH hLow hSpokes hAlpha hQ hP6
    ha hc hx hy hac hxy
  have hA : x = a ∨ y = a := by
    by_contra h
    push Not at h
    have h1' : x = b ∨ y = b := by tauto
    have h2' : x = c ∨ y = c := by tauto
    have hbcNot : ¬ Bare G b c := fun hEdge => hEdge.2 ⟨a, hab.1, hac.1⟩
    have hcbNot : ¬ Bare G c b := fun hEdge => hbcNot (sixP_reverse_bare hEdge)
    have hne : x ≠ y := hxy.1.ne
    rcases h1' with hxb | hyb <;> rcases h2' with hxc | hyc <;>
      subst_vars <;> simp_all
  rcases hA with rfl | rfl
  · have hyN : y ∈ N := mem_filter.mpr ⟨(mem_filter.mp hy).1, hxy⟩
    rw [hN] at hyN
    exact Or.inl ⟨rfl, by simpa using hyN⟩
  · have hxN : x ∈ N := mem_filter.mpr ⟨(mem_filter.mp hx).1, sixP_reverse_bare hxy⟩
    rw [hN] at hxN
    exact Or.inr ⟨rfl, by simpa using hxN⟩

open Classical in
/-- Exhaustive classification of internal bare edges on six P vertices:
empty, one edge, or a three-vertex path with all remaining vertices isolated. -/
theorem six_P_internal_bare_edge_classification
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6) :
    (∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, ¬ Bare G x y) ∨
    (∃ a ∈ eightTenHighs G H, ∃ b ∈ eightTenHighs G H, Bare G a b ∧
      ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, Bare G x y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
    (∃ a ∈ eightTenHighs G H, ∃ b ∈ eightTenHighs G H,
      ∃ c ∈ eightTenHighs G H, b ≠ c ∧ Bare G a b ∧ Bare G a c ∧
      ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, Bare G x y →
        (x = a ∧ (y = b ∨ y = c)) ∨ (y = a ∧ (x = b ∨ x = c))) := by
  classical
  by_cases hEmpty : ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, ¬ Bare G x y
  · exact Or.inl hEmpty
  push Not at hEmpty
  obtain ⟨a, ha, b, hb, hab⟩ := hEmpty
  by_cases hOnly : ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H, Bare G x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, hOnly⟩)
  push Not at hOnly
  obtain ⟨x, hx, y, hy, hxy, hOther⟩ := hOnly
  have hMeet := six_P_every_edge_meets_fixed_edge hG hNo14 hH hLow hSpokes hAlpha hQ hP6
    ha hb hx hy hab hxy
  refine Or.inr (Or.inr ?_)
  rcases hMeet with hxa | hxb | hya | hyb
  · subst x
    have hby : b ≠ y := by intro h; subst y; exact (hOther.1 rfl) rfl
    exact ⟨a, ha, b, hb, y, hy, hby, hab, hxy,
      six_P_two_edges_force_three_vertex_path hG hNo14 hH hLow hSpokes hAlpha hQ hP6 ha hb hy hby hab hxy⟩
  · subst x
    have hay : a ≠ y := by intro h; subst y; exact (hOther.2 rfl) rfl
    exact ⟨b, hb, a, ha, y, hy, hay, sixP_reverse_bare hab, hxy,
      six_P_two_edges_force_three_vertex_path hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hb ha hy hay (sixP_reverse_bare hab) hxy⟩
  · subst y
    have hbx : b ≠ x := by intro h; subst x; exact (hOther.2 rfl) rfl
    exact ⟨a, ha, b, hb, x, hx, hbx, hab, sixP_reverse_bare hxy,
      six_P_two_edges_force_three_vertex_path hG hNo14 hH hLow hSpokes hAlpha hQ hP6 ha hb hx hbx hab (sixP_reverse_bare hxy)⟩
  · subst y
    have hax : a ≠ x := by intro h; subst x; exact (hOther.1 rfl) rfl
    exact ⟨b, hb, a, ha, x, hx, hax, sixP_reverse_bare hab, sixP_reverse_bare hxy,
      six_P_two_edges_force_three_vertex_path hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hb ha hx hax (sixP_reverse_bare hab) (sixP_reverse_bare hxy)⟩

#print axioms six_P_internal_bare_edge_classification
#print axioms six_P_two_edges_force_three_vertex_path
#print axioms six_P_every_edge_meets_fixed_edge
#print axioms six_P_matching_number_at_most_one
#print axioms six_P_no_two_disjoint_bare_edges
end Erdos151.Order67.ThirteenHighThirteen