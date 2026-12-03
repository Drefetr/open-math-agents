import Order67Reduction

/-!
# Trimming a bipartite part of a vertex link

Deleting one side of the spokes turns the other side into ambient bare edges.
This is the single-link instance of the simultaneous partial coloring argument
in the K₄-free Erdős 151 research notes accompanying upstream PR 171823.
-/

namespace Erdos151.Order67

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private def cutsSpoke (u : Fin n) (red : Finset (Fin n)) (a b : Fin n) : Prop :=
  (a = u ∧ b ∈ red) ∨ (b = u ∧ a ∈ red)

private def trimSpokes (G : SimpleGraph (Fin n)) (u : Fin n) (red : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ ¬ cutsSpoke u red a b
  symm.symm _ _ h := ⟨h.1.symm, fun hcut => h.2 (hcut.elim Or.inr Or.inl)⟩
  loopless.irrefl _ h := G.irrefl h.1

/-- A bipartite part of the non-isolated link permits a strict decrease in triangle count
with every safe set in the trimmed graph still safe in the host. -/
theorem trim_bipartite_link {root : Fin n} {red blue : Finset (Fin n)}
    (hNonempty : red.Nonempty) (hDisjoint : Disjoint red blue)
    (hRed : ∀ x ∈ red, G.Adj root x ∧ ∃ y, G.Adj root y ∧ G.Adj x y)
    (hBlue : ∀ y ∈ blue, G.Adj root y)
    (hRedBlue : ∀ x ∈ red, ∀ y, G.Adj root y → G.Adj x y → y ∈ blue)
    (hBlueRed : ∀ y ∈ blue, ∀ x, G.Adj root x → G.Adj y x → x ∈ red) :
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ (∀ S, Safe J S → Safe G S) ∧
      (J.cliqueFinset 3).card < (G.cliqueFinset 3).card := by
  classical
  let J := trimSpokes G root red
  have hSub : J ≤ G := fun _ _ h => h.1
  have hTrim (x) (hx : x ∈ red) : ¬ J.Adj root x := fun h => h.2 (Or.inl ⟨rfl, hx⟩)
  have hBare (y) (hy : y ∈ blue) : Bare J root y := by
    refine ⟨⟨hBlue y hy, ?_⟩, ?_⟩
    · rintro (⟨_, hred⟩ | ⟨eq, _⟩)
      · exact (Finset.disjoint_left.mp hDisjoint hred hy)
      · exact (hBlue y hy).ne eq.symm
    · rintro ⟨x, hx, hxy⟩
      exact hTrim x (hBlueRed y hy x (hSub hx).symm (hSub hxy).symm) hx.symm
  have hLift (S) (hS : Safe J S) : Safe G S := by
    have noCutTriangle {a b c} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
        (hac : G.Adj a c) (hbc : G.Adj b c) (hcut : cutsSpoke root red a b) : False := by
      rcases hcut with ⟨rfl, hred⟩ | ⟨rfl, hred⟩
      · exact hS.2 _ ha _ hc (hBare _ (hRedBlue b hred c hac hbc))
      · exact hS.2 _ hb _ hc (hBare _ (hRedBlue a hred c hbc hac))
    constructor
    · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
      refine hS.1 a ha b hb c hc ⟨⟨hab, noCutTriangle ha hb hc hac hbc⟩,
        ⟨hac, noCutTriangle ha hc hb hab hbc.symm⟩, ⟨hbc, noCutTriangle hb hc ha hab.symm hac.symm⟩⟩
    · intro a ha b hb hAB
      apply hS.2 a ha b hb
      refine ⟨⟨hAB.1, ?_⟩, ?_⟩
      · rintro (⟨rfl, hbRed⟩ | ⟨rfl, haRed⟩)
        · obtain ⟨w, haw, hbw⟩ := (hRed b hbRed).2
          exact hAB.2 ⟨w, haw.symm, hbw.symm⟩
        · obtain ⟨w, hbw, haw⟩ := (hRed a haRed).2
          exact hAB.2 ⟨w, haw.symm, hbw.symm⟩
      · rintro ⟨w, hwa, hwb⟩
        exact hAB.2 ⟨w, hSub hwa, hSub hwb⟩
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨hra, b, hrb, hab⟩ := hRed a ha
  have hOld : {root, a, b} ∈ G.cliqueFinset 3 := mem_cliqueFinset_iff.mpr
    (is3Clique_triple_iff.mpr ⟨hra, hrb, hab⟩)
  have hNew : {root, a, b} ∉ J.cliqueFinset 3 := fun h =>
    hTrim a ha (is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp h)).1
  have hSubset : J.cliqueFinset 3 ⊆ G.cliqueFinset 3 := by
    intro T hT
    exact mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hT).mono hSub)
  refine ⟨J, hSub, hLift, card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hSubset, ?_⟩)⟩
  exact fun hEq => hNew (hEq.symm ▸ hOld)

private def fourLink (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  if i == j then false else
  if i == 0 || j == 0 then
    if i == 1 || j == 1 then a else if i == 2 || j == 2 then b else c
  else if i == 1 || j == 1 then
    if i == 2 || j == 2 then d else e
  else f

set_option maxHeartbeats 2000000 in
private theorem fourLink_color (a b c d e f : Bool) :
    (∀ x y z, ¬ (fourLink a b c d e f x y = true ∧
      fourLink a b c d e f x z = true ∧ fourLink a b c d e f y z = true)) →
    ∃ c' : Fin 4 → Bool, ∀ x y, fourLink a b c d e f x y = true → c' x ≠ c' y := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem color_of_cliqueFree_four_vertices (F : SimpleGraph (Fin 4)) (hF : F.CliqueFree 3) :
    ∃ color : Fin 4 → Bool, ∀ x y, F.Adj x y → color x ≠ color y := by
  classical
  let a := decide (F.Adj 0 1)
  let b := decide (F.Adj 0 2)
  let c := decide (F.Adj 0 3)
  let d := decide (F.Adj 1 2)
  let e := decide (F.Adj 1 3)
  let f := decide (F.Adj 2 3)
  have heq (i j : Fin 4) : fourLink a b c d e f i j = true ↔ F.Adj i j := by
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, fourLink, F.adj_comm] <;>
      exact F.adj_comm _ _
  obtain ⟨color, hColor⟩ := fourLink_color a b c d e f (by
    intro x y z h
    exact hF _ (is3Clique_triple_iff.mpr ⟨(heq x y).mp h.1, (heq x z).mp h.2.1, (heq y z).mp h.2.2⟩))
  exact ⟨color, fun x y h => hColor x y ((heq x y).mpr h)⟩

/-- In a triangle-minimal counterexample, a vertex with at most four nonbare
neighbors has only bare incident edges. -/
theorem bare_of_triangle_minimal_small_link {k : ℕ} {root : Fin n} (hG : G.CliqueFree 4)
    (hMinimal : ∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
      (¬ ∃ S, k ≤ S.card ∧ Safe J S) → (G.cliqueFinset 3).card ≤ (J.cliqueFinset 3).card)
    (hNoSafe : ¬ ∃ S, k ≤ S.card ∧ Safe G S)
    (hDegree : G.degree root ≤ bareDegree G root + 4) :
    ∀ x, G.Adj root x → Bare G root x := by
  classical
  intro x hxr
  by_contra hxb
  let R := univ.filter fun v => G.Adj root v ∧ ¬ Bare G root v
  let B := univ.filter (Bare G root)
  have hR {v : Fin n} : v ∈ R ↔ G.Adj root v ∧ ¬ Bare G root v := by simp [R]
  have hxR : x ∈ R := hR.mpr ⟨hxr, hxb⟩
  have hUnion : R ∪ B = G.neighborFinset root := by
    ext v
    rw [mem_union, hR, G.mem_neighborFinset]
    simp only [B, mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    by_cases hb : Bare G root v
    · exact Or.inr hb
    · exact Or.inl ⟨h, hb⟩
  have hDisjoint : Disjoint R B := disjoint_left.mpr fun v hv hb =>
    (hR.mp hv).2 ((mem_filter.mp hb).2)
  have hCount := card_union_of_disjoint hDisjoint
  rw [hUnion, G.card_neighborFinset_eq_degree] at hCount
  change G.degree root ≤ B.card + 4 at hDegree
  have hSmall : R.card ≤ 4 := by omega
  let R' : Set (Fin n) := ↑R
  let _ : Nonempty R' := ⟨⟨x, hxR⟩⟩
  have hNeighborhood : G.CliqueFreeOn (G.neighborSet root) 3 := by
    simpa using (SimpleGraph.CliqueFreeOn.of_succ G (n := 3)
      (hG.cliqueFreeOn (s := Set.univ)) (Set.mem_univ root))
  have hLink : (G.induce R').CliqueFree 3 := (cliqueFree_induce_iff G R' 3).mpr (by
    intro S hS hClique
    apply hNeighborhood (t := S) ?_ hClique
    exact fun a ha => (hR.mp (hS ha)).1)
  have heCard : Fintype.card R' ≤ Fintype.card (Fin 4) := by simpa [R'] using hSmall
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le heCard
  obtain ⟨color, hColor⟩ := color_of_cliqueFree_four_vertices ((G.induce R').map e)
    (cliqueFree_map_iff.mpr hLink)
  let paint (v : Fin n) : Bool := if hv : v ∈ R then color (e ⟨v, hv⟩) else false
  have hSeparated {a b} (ha : a ∈ R) (hb : b ∈ R) (hab : G.Adj a b) : paint a ≠ paint b := by
    simp only [paint, dif_pos ha, dif_pos hb]
    exact hColor _ _ (map_adj_apply.mpr hab)
  have hSupported {a} (ha : a ∈ R) : G.Adj root a ∧ ∃ b, G.Adj root b ∧ G.Adj a b := by
    obtain ⟨hra, hn⟩ := hR.mp ha
    exact ⟨hra, not_not.mp (fun h => hn ⟨hra, fun ⟨b, hbr, hba⟩ => h ⟨b, hbr.symm, hba.symm⟩⟩)⟩
  have hNeighbor {a b} (ha : a ∈ R) (hrb : G.Adj root b) (hab : G.Adj a b) : b ∈ R :=
    hR.mpr ⟨hrb, fun h => h.2 ⟨a, (hR.mp ha).1.symm, hab⟩⟩
  let red := R.filter fun a => paint a = false
  let blue := R.filter fun b => paint b = true
  have hRed {a} : a ∈ red ↔ a ∈ R ∧ paint a = false := mem_filter
  have hBlue {b} : b ∈ blue ↔ b ∈ R ∧ paint b = true := mem_filter
  have hRedSome : red.Nonempty := by
    by_cases hPaint : paint x = false
    · exact ⟨x, hRed.mpr ⟨hxR, hPaint⟩⟩
    obtain ⟨_, y, hry, hxy⟩ := hSupported hxR
    have hy := hNeighbor hxR hry hxy
    have hXY := hSeparated hxR hy hxy
    exact ⟨y, hRed.mpr ⟨hy, by cases hx : paint x <;> cases hyy : paint y <;> simp_all⟩⟩
  obtain ⟨J, hSub, hLift, hLess⟩ := trim_bipartite_link hRedSome
    (disjoint_left.mpr fun a ha hb => Bool.false_ne_true ((hRed.mp ha).2.symm.trans (hBlue.mp hb).2))
    (fun a ha => hSupported (hRed.mp ha).1)
    (fun b hb => (hR.mp (hBlue.mp hb).1).1)
    (by
      intro a ha b hrb hab
      have hb := hNeighbor (hRed.mp ha).1 hrb hab
      have hColor := hSeparated (hRed.mp ha).1 hb hab
      exact hBlue.mpr ⟨hb, by simpa [(hRed.mp ha).2] using hColor⟩)
    (by
      intro b hb a hra hba
      have ha := hNeighbor (hBlue.mp hb).1 hra hba
      have hColor := hSeparated (hBlue.mp hb).1 ha hba
      exact hRed.mpr ⟨ha, by simpa [(hBlue.mp hb).2] using hColor⟩)
  exact (not_lt_of_ge (hMinimal J (hG.anti hSub) (by
    rintro ⟨S, hSize, hSafe⟩
    exact hNoSafe ⟨S, hSize, hLift S hSafe⟩))) hLess

/-- At any fixed order with no guaranteed safe set of size `k`, one can choose
a counterexample in which bare degree at least `k - 5` implies purity. -/
theorem exists_counterexample_with_pure_highs {k : ℕ}
    (hExists : ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ ¬ ∃ S, k ≤ S.card ∧ Safe G S) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ (¬ ∃ S, k ≤ S.card ∧ Safe G S) ∧
      ∀ u, k ≤ bareDegree G u + 5 → ∀ v, G.Adj u v → Bare G u v := by
  classical
  let P (t : ℕ) : Prop := ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
    (¬ ∃ S, k ≤ S.card ∧ Safe G S) ∧ (G.cliqueFinset 3).card = t
  have hP : ∃ t, P t := by
    obtain ⟨G, hG, hNoSafe⟩ := hExists
    exact ⟨_, G, hG, hNoSafe, rfl⟩
  obtain ⟨G, hG, hNoSafe, hCount⟩ := Nat.find_spec hP
  refine ⟨G, hG, hNoSafe, fun u hBare => bare_of_triangle_minimal_small_link hG ?_ hNoSafe ?_⟩
  · intro J hJ hNoSafeJ
    rw [hCount]
    exact Nat.find_min' hP ⟨J, hJ, hNoSafeJ, rfl⟩
  · have hMax : G.degree u < k := by
      by_contra! hLarge
      exact hNoSafe ⟨G.neighborFinset u, by simpa using hLarge,
        Erdos151.Pack_Clique151Pivot_good_neighborhood G hG u⟩
    omega

/-- Core neighbors supported by ambient triangles are disjoint from the ambient bare neighbors. -/
theorem bareDegree_add_supported_degree_le (C : SimpleGraph (Fin n)) (u : Fin n)
    (hCore : ∀ v, C.Adj u v → G.Adj u v ∧ ¬ Bare G u v) :
    bareDegree G u + C.degree u ≤ G.degree u := by
  classical
  let B := univ.filter (Bare G u)
  let N := C.neighborFinset u
  have hDisj : Disjoint B N := by
    apply Finset.disjoint_left.mpr
    intro v hB hN
    exact (hCore v ((C.mem_neighborFinset u v).mp hN)).2 (mem_filter.mp hB).2
  have hSub : B ∪ N ⊆ G.neighborFinset u := by
    intro v hv
    apply (G.mem_neighborFinset u v).mpr
    rcases mem_union.mp hv with hB | hN
    · exact (mem_filter.mp hB).2.1
    · exact (hCore v ((C.mem_neighborFinset u v).mp hN)).1
  have hCount := card_le_card hSub
  rw [card_union_of_disjoint hDisj, G.card_neighborFinset_eq_degree] at hCount
  simpa [B, N, bareDegree, C.card_neighborFinset_eq_degree] using hCount

theorem core_vertex_is_low_of_degree_bound (C : SimpleGraph (Fin n)) (u : Fin n)
    (hCore : ∀ v, C.Adj u v → G.Adj u v ∧ ¬ Bare G u v)
    (hMin : 8 ≤ C.degree u) (hMax : G.degree u ≤ 13) : bareDegree G u ≤ 5 := by
  have hCount := bareDegree_add_supported_degree_le C u hCore
  omega

end Erdos151.Order67
