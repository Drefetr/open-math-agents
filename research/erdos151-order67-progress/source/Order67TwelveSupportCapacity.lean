import Order67SupportGraph
import Lean.Elab.Tactic.Omega

/-! Counting private outsiders for twelve-anchor supports. -/

namespace Erdos151.Order67
open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- An uncovered outsider must meet a pair of private outsiders at one anchor. -/
theorem uncovered_adj_private_pair {I : Finset (Fin n)} {a p q u : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12) (hpq : p ≠ q)
    (hp : bareSupport G I p = {a}) (hq : bareSupport G I q = {a})
    (huout : u ∉ I) (hu : bareSupport G I u = ∅) :
    G.Adj p u ∨ G.Adj q u := by
  by_contra! hAdj
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have haq : a ∈ bareSupport G I q := by simp [hq]
  have ha := (mem_bareSupport.mp hap).1
  have hpout : p ∉ I := by
    intro hin
    have hh := (mem_bareSupport.mp hap).2.1
    exact hI hin ha hh.ne hh
  have hqout : q ∉ I := by
    intro hin
    have hh := (mem_bareSupport.mp haq).2.1
    exact hI hin ha hh.ne hh
  have hpu : p ≠ u := by intro h; simp [h, hu] at hp
  have hqu : q ≠ u := by intro h; simp [h, hu] at hq
  have hpqadj : ¬ G.Adj p q := by
    intro hadj
    exact (mem_bareSupport.mp hap).2.2 ⟨q, hadj.symm, (mem_bareSupport.mp haq).2.1⟩
  have hIndependent : G.IsIndepSet ({p, q, u} : Finset (Fin n)) := by
    intro x hx y hy hne hadj
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | exact hpqadj hadj
      | exact hpqadj hadj.symm
      | exact hAdj.1 hadj
      | exact hAdj.1 hadj.symm
      | exact hAdj.2 hadj
      | exact hAdj.2 hadj.symm
  have hDisjoint : Disjoint I ({p, q, u} : Finset (Fin n)) := by
    simp [Finset.disjoint_insert_right, hpout, hqout, huout]
  have h := card_replacements_add_card_le (D := {a}) (P := {p,q,u})
    hNo14 hI (singleton_subset_iff.mpr ha) hDisjoint hIndependent (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hp, hq, hu])
  simp [hpq, hpu, hqu, hcard] at h

open Classical in
/-- Count private outsiders at the neighbors of `a`, one opposite witness per
support triangle, and uncovered outsiders. The uncovered set has empty bare
support and lies outside the independent set. -/
theorem twelve_private_pair_capacity {I U : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S -> S.card <= 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12)
    (P : I -> Finset (Fin n))
    (hP : ∀ b x, x ∈ P b -> bareSupport G I x = {b.val})
    (a : I) {p q : Fin n} (hpq : p ≠ q)
    (hp : bareSupport G I p = {a.val}) (hq : bareSupport G I q = {a.val})
    (hU : ∀ x ∈ U, bareSupport G I x = ∅)
    (hUout : ∀ x ∈ U, x ∉ I) :
    (∑ b ∈ (doubleContactSupport G I).neighborFinset a, (P b).card) +
      (((doubleContactSupport G I).cliqueFinset 3).filter fun T => a ∈ T).card +
      U.card + 2 <= G.degree p + G.degree q := by
  let F := doubleContactSupport G I
  let T := (F.cliqueFinset 3).filter (fun S => a ∈ S)
  have hTriangle (S : T) :
      ∃ z, bareSupport G I z = (S.val.erase a).image Subtype.val ∧
        (G.Adj p z ∨ G.Adj q z) := by
    have hS := mem_filter.mp S.property
    have hCl := mem_cliqueFinset_iff.mp hS.1
    have hTwo : (S.val.erase a).card = 2 := by
      rw [card_erase_of_mem hS.2, hCl.card_eq]
    obtain ⟨b, c, hbc, hPair⟩ := card_eq_two.mp hTwo
    have hb : b ∈ S.val.erase a := by simp [hPair]
    have hc : c ∈ S.val.erase a := by simp [hPair]
    have hab := (mem_erase.mp hb).1.symm
    have hac := (mem_erase.mp hc).1.symm
    have hAb := hCl.isClique hS.2 (mem_of_mem_erase hb) hab
    have hAc := hCl.isClique hS.2 (mem_of_mem_erase hc) hac
    have hBc := hCl.isClique (mem_of_mem_erase hb) (mem_of_mem_erase hc) hbc
    obtain ⟨_, x, hx⟩ := hAb
    obtain ⟨_, y, hy⟩ := hAc
    obtain ⟨_, z, hz⟩ := hBc
    have hhab : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hhac : a.val ≠ c.val := fun h => hac (Subtype.ext h)
    have hhbc : b.val ≠ c.val := fun h => hbc (Subtype.ext h)
    refine ⟨z, ?_, adj_one_of_two_privates_opposite_bareDouble hNo14 hI hcard
      hhab hhac hhbc hpq hp hq hx hy hz⟩
    simpa [hPair] using hz
  choose d hd using hTriangle
  have hdInj : Function.Injective d := by
    intro x y hxy
    apply Subtype.ext
    have hins := (hd x).1.symm.trans ((congrArg (bareSupport G I) hxy).trans (hd y).1)
    have hers := Finset.image_injective Subtype.val_injective hins
    simpa [insert_erase (mem_filter.mp x.property).2,
      insert_erase (mem_filter.mp y.property).2] using congrArg (insert a) hers
  let R := (F.neighborFinset a).biUnion P
  let D := T.attach.image d
  have hDsize : D.card = T.card := by rw [card_image_of_injective _ hdInj, card_attach]
  have hDtwo {S : T} : (bareSupport G I (d S)).card = 2 := by
    have hS := mem_filter.mp S.property
    have hCl := mem_cliqueFinset_iff.mp hS.1
    rw [(hd S).1, card_image_of_injective _ Subtype.val_injective,
      card_erase_of_mem hS.2, hCl.card_eq]
  have hRsize : R.card = ∑ b ∈ F.neighborFinset a, (P b).card := by
    apply card_biUnion
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro x hxb hxc
    have he := (hP b x hxb).symm.trans (hP c x hxc)
    exact hbc (Subtype.ext (by simpa using he))
  have hRD : Disjoint R D := by
    apply Finset.disjoint_left.mpr
    intro x hx hD
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    obtain ⟨S, _, h⟩ := mem_image.mp hD
    have hh := hDtwo (S := S)
    rw [h, hP b x hxb] at hh
    simp at hh
  have hRU : Disjoint R U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    have hh := (hP b x hxb).symm.trans (hU x hu)
    simp at hh
  have hDU : Disjoint D U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨S, _, h⟩ := mem_image.mp hx
    have hh := hDtwo (S := S)
    rw [h, hU x hu] at hh
    simp at hh
  have hpa : G.Adj p a.val := (mem_bareSupport.mp (show a.val ∈ bareSupport G I p by simp [hp])).2.1
  have hqa : G.Adj q a.val := (mem_bareSupport.mp (show a.val ∈ bareSupport G I q by simp [hq])).2.1
  let N := (G.neighborFinset p).erase a.val ∪ (G.neighborFinset q).erase a.val
  have hIncl : R ∪ D ∪ U ⊆ N := by
    intro x hx
    have hAdj : G.Adj p x ∨ G.Adj q x := by
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
          obtain ⟨hne, y, hy⟩ := (mem_neighborFinset F a b).mp hb
          exact adj_one_of_two_privates_of_bareDouble hNo14 hI hcard
            (fun h => hne (Subtype.ext h)) hpq hp hq (hP b x hxb) hy
        · obtain ⟨S, _, rfl⟩ := mem_image.mp hx
          exact (hd S).2
      · exact uncovered_adj_private_pair hNo14 hI hcard hpq hp hq (hUout x hx) (hU x hx)
    have hxne : x ≠ a.val := by
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
          intro he
          have hh := mem_bareSupport.mp (show b.val ∈ bareSupport G I x by simp [hP b x hxb])
          exact hI (he ▸ a.property) b.property hh.2.1.ne hh.2.1
        · obtain ⟨S, _, he⟩ := mem_image.mp hx
          have hh := hDtwo (S := S)
          have hmem : ∃ v, v ∈ bareSupport G I (d S) := by
            exact card_pos.mp (by rw [hh]; omega)
          obtain ⟨v, hv⟩ := hmem
          have hv' := mem_bareSupport.mp hv
          intro hx
          have heq : d S = a.val := he.trans hx
          exact hI (heq ▸ a.property) hv'.1 hv'.2.1.ne hv'.2.1
      · intro he
        exact hUout x hx (he.symm ▸ a.property)
    rcases hAdj with hp' | hq'
    · exact mem_union_left _ (mem_erase.mpr ⟨hxne, (mem_neighborFinset G p x).mpr hp'⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hxne, (mem_neighborFinset G q x).mpr hq'⟩)
  have hRDU : (R ∪ D ∪ U).card = R.card + D.card + U.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hRU, hDU⟩), card_union_of_disjoint hRD]
  have hN : N.card + 2 <= G.degree p + G.degree q := by
    have hh := card_union_le (G.neighborFinset p |>.erase a.val) (G.neighborFinset q |>.erase a.val)
    rw [card_erase_of_mem ((mem_neighborFinset G p a.val).mpr hpa),
      card_erase_of_mem ((mem_neighborFinset G q a.val).mpr hqa),
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hh
    change N.card <= _ at hh
    have hp' : 0 < G.degree p := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨a.val, (mem_neighborFinset G p a.val).mpr hpa⟩
    have hq' : 0 < G.degree q := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨a.val, (mem_neighborFinset G q a.val).mpr hqa⟩
    omega
  have hbound := card_le_card hIncl
  rw [hRDU, hRsize, hDsize] at hbound
  change (∑ b ∈ F.neighborFinset a, (P b).card) + T.card + U.card + 2 <= _
  omega

end Erdos151.Order67
