import Mathlib.Data.List.Nodup
import Order67TenResidueBareDegree

/-! Two six-vertex bare-edge patterns suffice for the tight twelve-vertex residue check. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem bare_reverse {G : SimpleGraph (Fin 12)} {u v : Fin 12}
    (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

private theorem no_three_bare_neighbors {G : SimpleGraph (Fin 12)} {v a b c : Fin 12}
    (hDegree : bareDegree G v ≤ 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Bare G v a) (hb : Bare G v b) (hc : Bare G v c) : False := by
  classical
  have hSub : ({a, b, c} : Finset (Fin 12)) ⊆ univ.filter (Bare G v) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all
  have hCard : ({a, b, c} : Finset (Fin 12)).card = 3 := by simp [hab, hac, hbc]
  have hLower := card_le_card hSub
  change _ ≤ bareDegree G v at hLower
  omega

noncomputable def bareIncidentVertices (G : SimpleGraph (Fin 12)) : Finset (Fin 12) := by
  classical
  exact univ.filter fun x => ∃ y, Bare G x y

private theorem two_disjoint_bare_edges {G : SimpleGraph (Fin 12)}
    (hDegree : ∀ x, bareDegree G x ≤ 2) (hCount : 6 ≤ (bareIncidentVertices G).card) :
    ∃ a b c d, Bare G a b ∧ Bare G c d ∧ Disjoint ({a, b} : Finset (Fin 12)) {c, d} := by
  classical
  by_contra hNone
  let U := bareIncidentVertices G
  change 6 ≤ U.card at hCount
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b, hab⟩ := (mem_filter.mp ha).2
  let D : Finset (Fin 12) := {a, b}
  have hD : D.card = 2 := by simp [D, hab.1.ne]
  have hTwo : 1 < (U \ D).card := by
    have hPart := card_sdiff_add_card_inter U D
    have hInt := card_le_card (inter_subset_right : U ∩ D ⊆ D)
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hTwo
  obtain ⟨p, hup⟩ := (mem_filter.mp (mem_sdiff.mp hu).1).2
  obtain ⟨q, hvq⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have hAttached {x y : Fin 12} (hx : x ∉ D) (hxy : Bare G x y) : y ∈ D := by
    by_contra hy
    exact hNone ⟨a, b, x, y, hab, hxy, by simp [D] at hx hy ⊢; aesop⟩
  have hp := hAttached (mem_sdiff.mp hu).2 hup
  have hq := hAttached (mem_sdiff.mp hv).2 hvq
  by_cases he : p = q
  · subst q
    have hStep {w : Fin 12} (hw : w ∈ D) (hpw : Bare G p w) : False :=
      no_three_bare_neighbors (hDegree p) huv
        (fun h => (mem_sdiff.mp hu).2 (h.symm ▸ hw))
        (fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hw))
        (bare_reverse hup) (bare_reverse hvq) hpw
    simp only [D, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hStep (by simp [D]) hab
    · exact hStep (by simp [D]) (bare_reverse hab)
  · have huNeQ : u ≠ q := fun h => (mem_sdiff.mp hu).2 (h.symm ▸ hq)
    have hpNeV : p ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hp)
    have hDis : Disjoint ({u, p} : Finset (Fin 12)) {v, q} := by
      simp [Finset.disjoint_insert_right, huv.symm, huNeQ.symm, hpNeV.symm, Ne.symm he]
    exact hNone ⟨u, p, v, q, hup, hvq, hDis⟩

private def six_labels {a b c d u v : Fin 12}
    (hab : a ≠ b) (hcd : c ≠ d) (huv : u ≠ v)
    (hDis : Disjoint ({a, b} : Finset (Fin 12)) {c, d})
    (hu : u ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d})
    (hv : v ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d}) : Fin 6 ↪ Fin 12 := by
  have ha : a ≠ c ∧ a ≠ d := by
    simpa using Finset.disjoint_left.mp hDis (show a ∈ ({a, b} : Finset (Fin 12)) by simp)
  have hb : b ≠ c ∧ b ≠ d := by
    simpa using Finset.disjoint_left.mp hDis (show b ∈ ({a, b} : Finset (Fin 12)) by simp)
  have hU : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
    simpa only [mem_union, mem_insert, mem_singleton, not_or, and_assoc] using hu
  have hV : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by
    simpa only [mem_union, mem_insert, mem_singleton, not_or, and_assoc] using hv
  have hList : [a, b, c, d, u, v].Nodup := by
    simp [hab, hcd, huv, ha.1, ha.2, hb.1, hb.2,
      hU.1.symm, hU.2.1.symm, hU.2.2.1.symm, hU.2.2.2.symm,
      hV.1.symm, hV.2.1.symm, hV.2.2.1.symm, hV.2.2.2.symm]
  exact ⟨[a, b, c, d, u, v].get, hList.injective_get⟩

/-- Six distinct labels that supply three disjoint bare edges. -/
def ResidueHasBareMatching (G : SimpleGraph (Fin 12)) : Prop :=
  ∃ f : Fin 6 ↪ Fin 12, Bare G (f 0) (f 1) ∧ Bare G (f 2) (f 3) ∧ Bare G (f 4) (f 5)

/-- Six distinct labels that supply two disjoint bare paths of length two. -/
def ResidueHasTwoBarePaths (G : SimpleGraph (Fin 12)) : Prop :=
  ∃ f : Fin 6 ↪ Fin 12, Bare G (f 0) (f 1) ∧ Bare G (f 0) (f 4) ∧
    Bare G (f 2) (f 3) ∧ Bare G (f 2) (f 5)

private theorem extra_neighbors_not_same_pair {G : SimpleGraph (Fin 12)}
    (hDegree : ∀ x, bareDegree G x ≤ 2) (hNoMatching : ¬ ResidueHasBareMatching G)
    {a b c d u v p q : Fin 12} (hab : Bare G a b) (hcd : Bare G c d)
    (hDis : Disjoint ({a, b} : Finset (Fin 12)) {c, d})
    (hu : u ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d})
    (hv : v ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d}) (huv : u ≠ v)
    (hup : Bare G u p) (hvq : Bare G v q) (hp : p ∈ ({a, b} : Finset (Fin 12)))
    (hq : q ∈ ({a, b} : Finset (Fin 12))) : False := by
  classical
  by_cases he : p = q
  · subst q
    have hStep {w : Fin 12} (hw : w ∈ ({a, b} : Finset (Fin 12))) (hpw : Bare G p w) : False :=
      no_three_bare_neighbors (hDegree p) huv
        (fun h => hu (mem_union_left _ (h.symm ▸ hw)))
        (fun h => hv (mem_union_left _ (h.symm ▸ hw)))
        (bare_reverse hup) (bare_reverse hvq) hpw
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hStep (by simp) hab
    · exact hStep (by simp) (bare_reverse hab)
  · have huCD : u ∉ ({c, d} : Finset (Fin 12)) := fun h => hu (mem_union_right _ h)
    have hvCD : v ∉ ({c, d} : Finset (Fin 12)) := fun h => hv (mem_union_right _ h)
    have hpCD := Finset.disjoint_left.mp hDis hp
    have hqCD := Finset.disjoint_left.mp hDis hq
    have hDis' : Disjoint ({u, p} : Finset (Fin 12)) {c, d} := by
      apply Finset.disjoint_left.mpr
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact huCD
      · exact hpCD
    have hvP : v ≠ p := fun eq => hv (mem_union_left _ (eq.symm ▸ hp))
    have hqU : q ≠ u := fun eq => hu (mem_union_left _ (eq ▸ hq))
    have hVOut : v ∉ ({u, p} : Finset (Fin 12)) ∪ {c, d} := by
      intro h
      exact (mem_union.mp h).elim (by simp [huv.symm, hvP]) hvCD
    have hQOut : q ∉ ({u, p} : Finset (Fin 12)) ∪ {c, d} := by
      intro h
      exact (mem_union.mp h).elim (by simp [hqU, Ne.symm he]) hqCD
    exact hNoMatching ⟨six_labels hup.1.ne hcd.1.ne hvq.1.ne hDis' hVOut hQOut, hup, hcd, hvq⟩

private theorem two_bare_paths_of_attachments {G : SimpleGraph (Fin 12)}
    {a b c d u v p q : Fin 12} (hab : Bare G a b) (hcd : Bare G c d)
    (hDis : Disjoint ({a, b} : Finset (Fin 12)) {c, d})
    (hu : u ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d})
    (hv : v ∉ ({a, b} : Finset (Fin 12)) ∪ {c, d}) (huv : u ≠ v)
    (hup : Bare G u p) (hvq : Bare G v q) (hp : p ∈ ({a, b} : Finset (Fin 12)))
    (hq : q ∈ ({c, d} : Finset (Fin 12))) : ResidueHasTwoBarePaths G := by
  classical
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> subst p <;> subst q
  · exact ⟨six_labels hab.1.ne hcd.1.ne huv hDis hu hv, hab, bare_reverse hup, hcd, bare_reverse hvq⟩
  · exact ⟨six_labels hab.1.ne hcd.1.ne.symm huv
      (by rwa [pair_comm d c]) (by rwa [pair_comm d c]) (by rwa [pair_comm d c]),
      hab, bare_reverse hup, bare_reverse hcd, bare_reverse hvq⟩
  · exact ⟨six_labels hab.1.ne.symm hcd.1.ne huv
      (by rwa [pair_comm b a]) (by rwa [pair_comm b a]) (by rwa [pair_comm b a]),
      bare_reverse hab, bare_reverse hup, hcd, bare_reverse hvq⟩
  · exact ⟨six_labels hab.1.ne.symm hcd.1.ne.symm huv
      (by rwa [pair_comm b a, pair_comm d c]) (by rwa [pair_comm b a, pair_comm d c])
      (by rwa [pair_comm b a, pair_comm d c]),
      bare_reverse hab, bare_reverse hup, bare_reverse hcd, bare_reverse hvq⟩

/-- If six vertices of the tight residue have a bare contact, six labels
carry either three disjoint bare pairs or two disjoint bare two-edge paths. -/
theorem twelve_residue_six_bare_labels {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ T : Finset (Fin 12), G.IsIndepSet T → T.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) (hCount : 6 ≤ (bareIncidentVertices G).card) :
    ResidueHasBareMatching G ∨ ResidueHasTwoBarePaths G := by
  classical
  by_cases hMatching : ResidueHasBareMatching G
  · exact Or.inl hMatching
  have hDegree := twelve_residue_bare_degree_le_two hClique hIndep hEdges
  obtain ⟨a, b, c, d, hab, hcd, hDis⟩ := two_disjoint_bare_edges hDegree hCount
  let B : Finset (Fin 12) := {a, b}
  let C : Finset (Fin 12) := {c, d}
  let U := bareIncidentVertices G
  let S := B ∪ C
  have hS : S.card = 4 := by
    rw [card_union_of_disjoint hDis]
    simp [hab.1.ne, hcd.1.ne]
  have hExtra : 1 < (U \ S).card := by
    have hPart := card_sdiff_add_card_inter U S
    have hInt := card_le_card (inter_subset_right : U ∩ S ⊆ S)
    change 6 ≤ U.card at hCount
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hExtra
  obtain ⟨p, hup⟩ := (mem_filter.mp (mem_sdiff.mp hu).1).2
  obtain ⟨q, hvq⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have hAttached {x y : Fin 12} (hx : x ∉ S) (hxy : Bare G x y) : y ∈ S := by
    by_contra hy
    exact hMatching ⟨six_labels hab.1.ne hcd.1.ne hxy.1.ne hDis hx hy, hab, hcd, hxy⟩
  have huOut := (mem_sdiff.mp hu).2
  have hvOut := (mem_sdiff.mp hv).2
  rcases mem_union.mp (hAttached huOut hup) with hp | hp <;>
    rcases mem_union.mp (hAttached hvOut hvq) with hq | hq
  · exact (extra_neighbors_not_same_pair hDegree hMatching hab hcd hDis huOut hvOut huv hup hvq hp hq).elim
  · exact Or.inr (two_bare_paths_of_attachments hab hcd hDis huOut hvOut huv hup hvq hp hq)
  · exact Or.inr (two_bare_paths_of_attachments hab hcd hDis hvOut huOut huv.symm hvq hup hq hp)
  · have hNoU : u ∉ C ∪ B := by rwa [union_comm]
    have hNoV : v ∉ C ∪ B := by rwa [union_comm]
    exact (extra_neighbors_not_same_pair hDegree hMatching hcd hab hDis.symm hNoU hNoV huv hup hvq hp hq).elim

end Erdos151.Order67
