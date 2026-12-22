import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Residual density at orders twelve and thirteen

The graph and its complement are both `K₄`-free. The nine-vertex Ramsey bound is proved
using triangle-free neighborhoods and degree parity.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The complement formulation of the upper bound `R(3,4) ≤ 9`. -/
def RamseyThreeFourOnNine : Prop :=
  ∀ J : SimpleGraph (Fin 9), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree 4

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem clique_card_le {k : ℕ} {A : Set (Fin n)} {S : Finset (Fin n)}
    (hG : G.CliqueFreeOn A (k + 1)) (hS : G.IsClique (S : Set (Fin n)))
    (hsubset : (S : Set (Fin n)) ⊆ A) : S.card ≤ k := by
  by_contra! h
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  exact hG ((coe_subset.mpr hTS).trans hsubset) ⟨hS.subset hTS, hT⟩

/-- In a triangle-free nine-vertex graph with no independent four-set, each vertex
would have degree three. The degree sum of a cubic graph cannot be odd. -/
theorem ramseyThreeFourOnNine : RamseyThreeFourOnNine := by
  intro J hJ hJc
  classical
  have hmax (v : Fin 9) : J.degree v ≤ 3 := by
    rw [← J.card_neighborFinset_eq_degree]
    apply clique_card_le hJc.cliqueFreeOn ?_ (Set.subset_univ _)
    simpa using J.isIndepSet_neighborSet_of_triangleFree hJ v
  have hdegree (v : Fin 9) : J.degree v = 3 := by
    let S := Jᶜ.neighborFinset v
    have hWithin : Jᶜ.CliqueFreeOn (S : Set (Fin 9)) 3 := by
      intro T hTS hT
      exact hJc _ (hT.insert (a := v) (fun w hw => (Jᶜ.mem_neighborFinset _ _).mp (hTS hw)))
    have hSsmall : S.card ≤ 5 := by
      by_contra! hbig
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < S.card by omega)
      let A := J.neighborFinset w ∩ S
      let B := Jᶜ.neighborFinset w ∩ S
      have hA : A.card ≤ 2 := by
        apply clique_card_le hWithin ?_ (coe_subset.mpr inter_subset_right)
        rw [isClique_compl]
        intro x hx y hy hne
        exact (J.isIndepSet_neighborSet_of_triangleFree hJ w)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) hne
      have hB : B.card ≤ 2 := by
        apply clique_card_le hJ.cliqueFreeOn ?_ (Set.subset_univ _)
        intro x hx y hy hxy
        obtain ⟨hwx, hxS⟩ := mem_inter.mp hx
        obtain ⟨hwy, hyS⟩ := mem_inter.mp hy
        by_contra hnot
        have htri : Jᶜ.IsNClique 3 ({w, x, y} : Finset (Fin 9)) :=
          is3Clique_iff.mpr ⟨w, x, y, (Jᶜ.mem_neighborFinset _ _).mp hwx,
            (Jᶜ.mem_neighborFinset _ _).mp hwy, (J.compl_adj _ _).mpr ⟨hxy, hnot⟩, rfl⟩
        apply hWithin ?_ htri
        intro z hz
        change z ∈ ({w, x, y} : Finset (Fin 9)) at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcover : S ⊆ insert w (A ∪ B) := by
        intro x hx
        by_cases heq : x = w
        · subst x
          exact mem_insert_self _ _
        apply mem_insert_of_mem
        by_cases hadj : J.Adj w x
        · exact mem_union_left _ (mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr hadj, hx⟩)
        · exact mem_union_right _ (mem_inter.mpr
            ⟨(Jᶜ.mem_neighborFinset _ _).mpr ((J.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hx⟩)
      have hcard := card_mono hcover
      have hins := card_insert_le w (A ∪ B)
      have hun := card_union_le A B
      omega
    change (Jᶜ.neighborFinset v).card ≤ 5 at hSsmall
    rw [Jᶜ.card_neighborFinset_eq_degree, J.degree_compl, Fintype.card_fin] at hSsmall
    have := hmax v
    omega
  have hsum := J.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

omit [DecidableRel G.Adj] in
/-- A triangle-free induced vertex set of size nine forces an independent four-set. -/
theorem card_le_eight_of_triangle_free_on (hRamsey : RamseyThreeFourOnNine)
    (hGc : Gᶜ.CliqueFree 4) {W : Finset (Fin n)}
    (hW : G.CliqueFreeOn (W : Set (Fin n)) 3) : W.card ≤ 8 := by
  by_contra! hcard
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq
    (show 9 ≤ W.card by omega)
  let f₀ : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hScard)
  let f : Fin 9 ↪ Fin n := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hW ?_ hTG
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact hS (f₀.symm i).property
  have hcomp : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
  apply hRamsey (G.comap f) hJ
  rw [hcomp]
  exact hGc.comap (SimpleGraph.Embedding.comap f Gᶜ).isContained

private theorem degree_le_eight (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : G.degree v ≤ 8 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_eight_of_triangle_free_on hRamsey hGc
  intro T hT hclique
  exact hG _ (hclique.insert (a := v) (fun w hw => (G.mem_neighborFinset v w).mp (hT hw)))

private theorem order_le_degree_add_nine (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : n ≤ G.degree v + 9 := by
  have hd := degree_le_eight (G := Gᶜ) hRamsey hGc (by simpa only [compl_compl] using hG) v
  rw [G.degree_compl v, Fintype.card_fin] at hd
  omega

theorem residual_degree_at_least_order_sub_nine (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) : n - 9 ≤ G.degree v := by
  have h := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  omega

/-- A sparse residue must attain the Ramsey minimum degree. -/
theorem residual_sparse_attains_min_degree (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hSparse : 2 * G.edgeFinset.card < n * (n - 9 + 1)) :
    ∃ v, G.degree v = n - 9 := by
  by_contra! hMissing
  have h (v : Fin n) (hv : v ∈ (univ : Finset (Fin n))) : n - 9 + 1 ≤ G.degree v := by
    have hmin := residual_degree_at_least_order_sub_nine hG hGc v
    have hne := hMissing v
    omega
  have hsum := sum_le_sum h
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- The two bounds from the nine-vertex Ramsey theorem give the order
bound for a graph with neither a four-clique nor an independent four. -/
theorem residual_order_le_seventeen (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : n ≤ 17 := by
  by_contra! hLarge
  let v : Fin n := ⟨0, by omega⟩
  have hUpper := degree_le_eight ramseyThreeFourOnNine hG hGc v
  have hLower := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  omega

/-- The common neighbors of an adjacent pair in a `(4,4)` graph are independent. -/
private theorem degree_sum_le_neighbor_union_add_three (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 4) {u v : Fin n} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ (G.neighborFinset u ∪ G.neighborFinset v).card + 3 := by
  have hi : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3 := by
    apply clique_card_le hGc.cliqueFreeOn ?_ (Set.subset_univ _)
    intro x hx y hy hxy
    obtain ⟨hux, hvx⟩ := mem_inter.mp hx
    obtain ⟨huy, hvy⟩ := mem_inter.mp hy
    refine (G.compl_adj x y).mpr ⟨hxy, ?_⟩
    intro hxyAdj
    have htri : G.IsNClique 3 ({v, x, y} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨v, x, y, (G.mem_neighborFinset _ _).mp hvx,
        (G.mem_neighborFinset _ _).mp hvy, hxyAdj, rfl⟩
    apply hG _ (htri.insert (a := u) ?_)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact huv
    · exact (G.mem_neighborFinset _ _).mp hux
    · exact (G.mem_neighborFinset _ _).mp huy
  have h := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h
  omega

private theorem neighbor_union_ge_thirteen (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {u v : Fin n} (hu : G.degree u = 8) (hv : G.degree v = 8) (huv : G.Adj u v) :
    13 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
  have := degree_sum_le_neighbor_union_add_three hG hGc huv
  omega

private theorem two_mul_edges_ge_partition (L : Finset (Fin n)) (a b : ℕ)
    (ha : ∀ v ∈ L, a ≤ G.degree v) (hb : ∀ v ∈ Lᶜ, b ≤ G.degree v) :
    L.card * a + (n - L.card) * b ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl L (fun v => G.degree v)]
  apply add_le_add
  · simpa using sum_le_sum ha
  · simpa [card_compl, Fintype.card_fin] using sum_le_sum hb

private theorem degree_three_clique {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) :
    G.IsClique ((univ.filter fun v => G.degree v = 3 : Finset (Fin 12)) : Set (Fin 12)) := by
  intro u hu v hv hne
  by_contra hn
  have hcu : Gᶜ.degree u = 8 := by simp [G.degree_compl, (mem_filter.mp hu).2]
  have hcv : Gᶜ.degree v = 8 := by simp [G.degree_compl, (mem_filter.mp hv).2]
  have hcomp := neighbor_union_ge_thirteen (G := Gᶜ) hGc
    (by simpa only [compl_compl] using hG) hcu hcv ((G.compl_adj u v).mpr ⟨hne, hn⟩)
  have huniv := card_le_univ (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v)
  rw [Fintype.card_fin] at huniv
  omega

/-- Analytic edge floor for a graph of order twelve with no clique or independent four-set. -/
theorem residual_edges_ge_23 {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 23 ≤ G.edgeFinset.card := by
  let L := univ.filter (fun v => G.degree v = 3)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hlow {v} (hv : v ∈ L) : G.degree v = 3 := (mem_filter.mp hv).2
  have hL : G.IsClique (L : Set (Fin 12)) := degree_three_clique hG hGc
  have hLcard : L.card ≤ 3 := clique_card_le hG.cliqueFreeOn hL (Set.subset_univ _)
  have hsum := two_mul_edges_ge_partition (G := G) L 3 4
    (fun v hv => (hlow hv).ge) (fun v hv => by
      have hn : G.degree v ≠ 3 := by simpa [L] using hv
      have := hmin v
      omega)
  omega

private theorem cross_degree_sum (S T : Finset (Fin n)) :
    (∑ v ∈ S, (G.neighborFinset v ∩ T).card) = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  have hcard (v : Fin n) (U : Finset (Fin n)) :
      (G.neighborFinset v ∩ U).card = ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    have hset : G.neighborFinset v ∩ U = U.filter (G.Adj v) := by
      ext u
      simp [and_comm]
    rw [hset, card_eq_sum_ones, sum_filter]
  simp_rw [hcard]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp only [G.adj_comm y x]))

private theorem adj_of_common_of_complement_degree_sum (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 4) {u v x : Fin n}
    (hdegrees : n + 3 ≤ Gᶜ.degree u + Gᶜ.degree v) (hne : u ≠ v)
    (hxu : G.Adj x u) (hxv : G.Adj x v) : G.Adj u v := by
  by_contra hn
  have hcomp := degree_sum_le_neighbor_union_add_three (G := Gᶜ) hGc
    (by simpa only [compl_compl] using hG) ((G.compl_adj u v).mpr ⟨hne, hn⟩)
  have huAll : Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v = univ := by
    apply eq_univ_of_card
    have huniv := card_le_univ (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v)
    simp only [Fintype.card_fin] at huniv ⊢
    omega
  have hx : x ∈ Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v := by simp [huAll]
  rcases mem_union.mp hx with h | h
  · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hxu.symm
  · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hxv.symm

private theorem at_most_two_neighbors_in_class (hG : G.CliqueFree 4) {L : Finset (Fin n)}
    (hcommon : ∀ {u v x}, u ∈ L → v ∈ L → u ≠ v → G.Adj x u → G.Adj x v → G.Adj u v)
    (v : Fin n) : (G.neighborFinset v ∩ L).card ≤ 2 := by
  by_contra! h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq
    (show 3 ≤ (G.neighborFinset v ∩ L).card by omega)
  have htri : G.IsNClique 3 T := ⟨?_, hc⟩
  · apply hG _ (htri.insert (a := v) ?_)
    intro u hu
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (hT hu)).1
  · intro u hu w hw hne
    obtain ⟨hvu, hLu⟩ := mem_inter.mp (hT hu)
    obtain ⟨hvw, hLw⟩ := mem_inter.mp (hT hw)
    exact hcommon hLu hLw hne ((G.mem_neighborFinset _ _).mp hvu)
      ((G.mem_neighborFinset _ _).mp hvw)

/-- Analytic edge floor for a graph of order thirteen with no clique or independent four-set. -/
theorem residual_edges_ge_30 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 30 ≤ G.edgeFinset.card := by
  let L := univ.filter (fun v => G.degree v = 4)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hlow {v} (hv : v ∈ L) : G.degree v = 4 := (mem_filter.mp hv).2
  have hadj_of_common {u v x} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v)
      (hxu : G.Adj x u) (hxv : G.Adj x v) : G.Adj u v := by
    exact adj_of_common_of_complement_degree_sum hG hGc
      (by simp [G.degree_compl, hlow hu, hlow hv]) hne hxu hxv
  have hwithin := at_most_two_neighbors_in_class hG hadj_of_common
  have houtside (v : Fin 13) (hv : v ∈ L) : 2 ≤ (G.neighborFinset v ∩ Lᶜ).card := by
    have h := card_inter_add_card_sdiff (G.neighborFinset v) L
    have hs : G.neighborFinset v \ L = G.neighborFinset v ∩ Lᶜ := by
      ext w
      simp
    rw [hs, G.card_neighborFinset_eq_degree, hlow hv] at h
    have := hwithin v
    omega
  have hsumLo : L.card * 2 ≤ ∑ v ∈ L, (G.neighborFinset v ∩ Lᶜ).card := by
    simpa using sum_le_sum houtside
  have hsumHi : (∑ v ∈ Lᶜ, (G.neighborFinset v ∩ L).card) ≤ Lᶜ.card * 2 := by
    simpa using sum_le_sum (fun v (_ : v ∈ Lᶜ) => hwithin v)
  rw [cross_degree_sum L Lᶜ] at hsumLo
  rw [card_compl, Fintype.card_fin] at hsumHi
  have hsum := two_mul_edges_ge_partition (G := G) L 4 5
    (fun v hv => (hlow hv).ge) (fun v hv => by
      have hn : G.degree v ≠ 4 := by simpa [L] using hv
      have := hmin v
      omega)
  omega

/-- Analytic edge floor for a graph of order fourteen with no clique or independent four-set. -/
theorem residual_edges_ge_38 {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 38 ≤ G.edgeFinset.card := by
  let L := univ.filter (fun v => G.degree v = 5)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hlow {v} (hv : v ∈ L) : G.degree v = 5 := (mem_filter.mp hv).2
  have hcommon {u v} (hu : u ∈ L) (hv : v ∈ L) (hpair : Gᶜ.Adj u v) :
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
    have hcu : Gᶜ.degree u = 8 := by simp [G.degree_compl, hlow hu]
    have hcv : Gᶜ.degree v = 8 := by simp [G.degree_compl, hlow hv]
    have hcomp := neighbor_union_ge_thirteen (G := Gᶜ) hGc
      (by simpa only [compl_compl] using hG) hcu hcv hpair
    have hdisj : Disjoint (G.neighborFinset u ∩ G.neighborFinset v)
        (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hux, hvx⟩ := mem_inter.mp hx
      rcases mem_union.mp hy with hy | hy
      · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hy)).2
          ((G.mem_neighborFinset _ _).mp hux)
      · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hy)).2
          ((G.mem_neighborFinset _ _).mp hvx)
    have hcap := card_le_univ ((G.neighborFinset u ∩ G.neighborFinset v) ∪
      (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcap
    omega
  have hLt : Gᶜ.CliqueFreeOn (L : Set (Fin 14)) 3 := by
    intro S hSL hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hS
    let A := G.neighborFinset a
    let B := G.neighborFinset b
    let C := G.neighborFinset c
    have ha : a ∈ ({a, b, c} : Finset (Fin 14)) := by simp
    have hb : b ∈ ({a, b, c} : Finset (Fin 14)) := by simp
    have hc : c ∈ ({a, b, c} : Finset (Fin 14)) := by simp
    have hAB : (A ∩ B).card ≤ 1 := hcommon (hSL ha) (hSL hb) hab
    have hAC : (A ∩ C).card ≤ 1 := hcommon (hSL ha) (hSL hc) hac
    have hBC : (B ∩ C).card ≤ 1 := hcommon (hSL hb) (hSL hc) hbc
    have hABcard := card_union_add_card_inter A B
    have hABCcard := card_union_add_card_inter (A ∪ B) C
    have hsub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
      intro x hx
      simp only [mem_inter, mem_union] at hx ⊢
      rcases hx with ⟨hx | hx, hc⟩
      · exact Or.inl ⟨hx, hc⟩
      · exact Or.inr ⟨hx, hc⟩
    have hInt := (card_mono hsub).trans (card_union_le (A ∩ C) (B ∩ C))
    have hA : A.card = 5 := hlow (hSL ha)
    have hB : B.card = 5 := hlow (hSL hb)
    have hC : C.card = 5 := hlow (hSL hc)
    have hIS : G.IsNIndepSet 3 ({a, b, c} : Finset (Fin 14)) := by
      simpa only [isNClique_compl] using hS
    have hI := hIS.isIndepSet
    have hdisj : Disjoint (A ∪ B ∪ C) ({a, b, c} : Finset (Fin 14)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxS
      have hno {v} (hv : v ∈ ({a, b, c} : Finset (Fin 14))) (hxv : x ∈ G.neighborFinset v) :
          False := by
        have hadj := (G.mem_neighborFinset v x).mp hxv
        exact hI hv hxS hadj.ne hadj
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact hno ha hx
        · exact hno hb hx
      · exact hno hc hx
    have hcap := card_le_univ ((A ∪ B ∪ C) ∪ ({a, b, c} : Finset (Fin 14)))
    rw [card_union_of_disjoint hdisj, hS.card_eq, Fintype.card_fin] at hcap
    omega
  have hLcard := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
    (by simpa only [compl_compl] using hG) hLt
  have hsum := two_mul_edges_ge_partition (G := G) L 5 6
    (fun v hv => (hlow hv).ge) (fun v hv => by
      have hn : G.degree v ≠ 5 := by simpa [L] using hv
      have := hmin v
      omega)
  omega

private theorem nonneighbor_internal_degree {v x : Fin n} (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 4)
    (hx : x ∈ Gᶜ.neighborFinset v) :
    (Gᶜ.neighborFinset v).card ≤ (G.neighborFinset x ∩ Gᶜ.neighborFinset v).card + 4 := by
  let S := Gᶜ.neighborFinset v
  let A := G.neighborFinset x ∩ S
  let B := Gᶜ.neighborFinset x ∩ S
  have hB : B.card ≤ 3 := by
    apply clique_card_le hG.cliqueFreeOn ?_ (Set.subset_univ _)
    intro a ha b hb habNe
    obtain ⟨hxa, hav⟩ := mem_inter.mp ha
    obtain ⟨hxb, hbv⟩ := mem_inter.mp hb
    by_contra hnon
    have ht : Gᶜ.IsNClique 3 ({x, a, b} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨x, a, b, (Gᶜ.mem_neighborFinset _ _).mp hxa,
        (Gᶜ.mem_neighborFinset _ _).mp hxb, (G.compl_adj _ _).mpr ⟨habNe, hnon⟩, rfl⟩
    apply hGc _ (ht.insert (a := v) ?_)
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (Gᶜ.mem_neighborFinset _ _).mp hx
    · exact (Gᶜ.mem_neighborFinset _ _).mp hav
    · exact (Gᶜ.mem_neighborFinset _ _).mp hbv
  have hc : S ⊆ insert x (A ∪ B) := by
    intro y hy
    by_cases heq : y = x
    · subst y
      exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases hadj : G.Adj x y
    · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hy⟩)
    · exact mem_union_right _ (mem_inter.mpr
        ⟨(Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hy⟩)
  have h := (card_mono hc).trans (card_insert_le x (A ∪ B))
  have hun := card_union_le A B
  change S.card ≤ A.card + 4
  omega

private theorem internal_degree_ge_four {v x : Fin n} (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 4) (hS : (Gᶜ.neighborFinset v).card = 8)
    (hx : x ∈ Gᶜ.neighborFinset v) :
    4 ≤ (G.neighborFinset x ∩ Gᶜ.neighborFinset v).card := by
  have h := nonneighbor_internal_degree hG hGc hx
  omega

private theorem sum_member_one (S : Finset (Fin n)) :
    (∑ v : Fin n, if v ∈ S then (1 : ℕ) else 0) = S.card := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]

/-- Strengthened analytic edge floor at order twelve. A degree-three pair would have the
same two other neighbors at an edge budget of 23, leaving too few edges into their common
nonneighbor set to prevent an independent four-set. -/
theorem residual_edges_ge_24 {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 24 ≤ G.edgeFinset.card := by
  by_contra! hbudget
  let L := (univ : Finset (Fin 12)).filter (fun v => G.degree v = 3)
  let H := (univ : Finset (Fin 12)).filter (fun v => 5 ≤ G.degree v)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hL : G.IsClique (L : Set (Fin 12)) := degree_three_clique hG hGc
  have hLcard : L.card ≤ 3 := clique_card_le hG.cliqueFreeOn hL (Set.subset_univ _)
  have hpoint (v : Fin 12) :
      3 + (if v ∈ Lᶜ then 1 else 0) + (if v ∈ H then 1 else 0) ≤ G.degree v := by
    have hLo : v ∈ Lᶜ ↔ G.degree v ≠ 3 := by simp [L]
    have hHi : v ∈ H ↔ 5 ≤ G.degree v := by simp [H]
    have hvmin := hmin v
    by_cases hLmem : v ∈ Lᶜ <;> by_cases hHmem : v ∈ H <;>
      simp only [hLmem, hHmem, if_true, if_false] <;>
      simp only [hLo, hHi] at hLmem hHmem <;> omega
  have hsum : 36 + (12 - L.card) + H.card ≤ 2 * G.edgeFinset.card := by
    calc
      _ = ∑ v : Fin 12, (3 + (if v ∈ Lᶜ then 1 else 0) + (if v ∈ H then 1 else 0)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_member_one, sum_member_one, card_compl,
          Fintype.card_fin]
        simp
      _ ≤ _ := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        exact sum_le_sum (fun v _ => hpoint v)
  have hHcard : H.card ≤ 1 := by omega
  obtain ⟨u, hu, v, hv, huvNe⟩ := one_lt_card.mp (show 1 < L.card by omega)
  have huv := hL hu hv huvNe
  have huDeg : G.degree u = 3 := (mem_filter.mp hu).2
  have hvDeg : G.degree v = 3 := (mem_filter.mp hv).2
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have haCard : A.card = 2 := by
    simp [A, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv), huDeg]
  have hbCard : B.card = 2 := by
    simp [B, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm), hvDeg]
  have hfive {r s x : Fin 12} (hrs : G.Adj r s) (hd : G.degree s = 3)
      (hx : x ∈ (G.neighborFinset r).erase s) (hn : x ∉ (G.neighborFinset s).erase r) :
      5 ≤ G.degree x := by
    have hne := (mem_erase.mp hx).1
    have hrx := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hx)
    have hsx : ¬ G.Adj s x := fun h => hn (mem_erase.mpr ⟨hrx.ne.symm,
      (G.mem_neighborFinset _ _).mpr h⟩)
    have hxS : x ∈ Gᶜ.neighborFinset s := (Gᶜ.mem_neighborFinset _ _).mpr
      ((G.compl_adj _ _).mpr ⟨hne.symm, hsx⟩)
    have hS : (Gᶜ.neighborFinset s).card = 8 := by simp [G.degree_compl, hd]
    have hint := internal_degree_ge_four hG hGc hS hxS
    have hrout : r ∉ G.neighborFinset x ∩ Gᶜ.neighborFinset s := by
      intro hr
      exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp (mem_inter.mp hr).2)).2 hrs.symm
    have hsub : insert r (G.neighborFinset x ∩ Gᶜ.neighborFinset s) ⊆ G.neighborFinset x := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (G.mem_neighborFinset _ _).mpr hrx.symm
      · exact (mem_inter.mp hw).1
    have h := card_mono hsub
    rw [card_insert_of_notMem hrout, G.card_neighborFinset_eq_degree] at h
    omega
  have hEqual : A = B := by
    by_contra hn
    have hAB : ¬ A ⊆ B := fun hs => hn (eq_of_subset_of_card_le hs (by omega))
    have hBA : ¬ B ⊆ A := fun hs => hn (eq_of_subset_of_card_le hs (by omega)).symm
    obtain ⟨x, hx, hxB⟩ := Finset.not_subset.mp hAB
    obtain ⟨y, hy, hyA⟩ := Finset.not_subset.mp hBA
    have hxy : x ≠ y := fun heq => hyA (heq ▸ hx)
    have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _, hfive huv hvDeg hx hxB⟩
    have hyH : y ∈ H := mem_filter.mpr ⟨mem_univ _, hfive huv.symm huDeg hy hyA⟩
    exact (not_lt_of_ge hHcard) (one_lt_card.mpr ⟨x, hxH, y, hyH, hxy⟩)
  obtain ⟨a, b, hab, hAset⟩ := card_eq_two.mp haCard
  have haA : a ∈ A := by simp [hAset]
  have hbA : b ∈ A := by simp [hAset]
  have haB : a ∈ B := hEqual ▸ haA
  have hbB : b ∈ B := hEqual ▸ hbA
  have hua := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase haA)
  have hub := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hbA)
  have hva := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase haB)
  have hvb := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hbB)
  have habNon : ¬ G.Adj a b := by
    intro habAdj
    have ht : G.IsNClique 3 ({v, a, b} : Finset (Fin 12)) :=
      is3Clique_iff.mpr ⟨v, a, b, hva, hvb, habAdj, rfl⟩
    apply hG _ (ht.insert (a := u) ?_)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  let S := Gᶜ.neighborFinset u
  have hSsize : S.card = 8 := by simp [S, G.degree_compl, huDeg]
  have outside {w} (ha : G.Adj u w) : w ∈ Sᶜ := by
    apply mem_compl.mpr
    intro hS
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hS)).2 ha
  have huOut : u ∈ Sᶜ := by simp [S]
  have hvOut : v ∈ Sᶜ := outside huv
  have haOut : a ∈ Sᶜ := outside hua
  have hbOut : b ∈ Sᶜ := outside hub
  have hT : Sᶜ = ({u, v, a, b} : Finset (Fin 12)) := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · simp [card_compl, hSsize, huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab]
  let dS (w : Fin 12) := (G.neighborFinset w ∩ S).card
  let dT (w : Fin 12) := (G.neighborFinset w ∩ Sᶜ).card
  have hpart (w) : dS w + dT w = G.degree w := by
    have h := card_inter_add_card_sdiff (G.neighborFinset w) S
    have heq : G.neighborFinset w \ S = G.neighborFinset w ∩ Sᶜ := by ext; simp
    simpa only [dS, dT, heq, G.card_neighborFinset_eq_degree] using h
  have hScount : 32 ≤ ∑ w ∈ S, dS w := by
    have hcount : (∑ _ ∈ S, (4 : ℕ)) ≤ ∑ w ∈ S, dS w :=
      sum_le_sum (fun w hw => internal_degree_ge_four hG hGc hSsize hw)
    rw [sum_const, hSsize] at hcount
    simpa using hcount
  have hvNeighbors : G.neighborFinset v = ({u, a, b} : Finset (Fin 12)) := by
    calc
      _ = insert u B := (insert_erase ((G.mem_neighborFinset _ _).mpr huv.symm)).symm
      _ = _ := by rw [← hEqual, hAset]
  have hTu : dT u = 3 := by
    unfold dT
    rw [inter_eq_left.mpr (fun w hw => outside ((G.mem_neighborFinset _ _).mp hw)),
      G.card_neighborFinset_eq_degree, huDeg]
  have hTv : dT v = 3 := by
    have hs : G.neighborFinset v ⊆ Sᶜ := by
      rw [hvNeighbors]
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    unfold dT
    rw [inter_eq_left.mpr hs, G.card_neighborFinset_eq_degree, hvDeg]
  have hTwo {w : Fin 12} (huw : G.Adj u w) (hvw : G.Adj v w) : 2 ≤ dT w := by
    have hsub : ({u, v} : Finset (Fin 12)) ⊆ G.neighborFinset w ∩ Sᶜ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw.symm, huOut⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvw.symm, hvOut⟩
    simpa [dT, huv.ne] using card_mono hsub
  have hTa := hTwo hua hva
  have hTb := hTwo hub hvb
  have hTcount : 10 ≤ ∑ w ∈ Sᶜ, dT w := by
    rw [hT]
    simp [huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab, hTu, hTv]
    omega
  have hCrossEq : (∑ w ∈ S, dT w) = ∑ w ∈ Sᶜ, dS w := cross_degree_sum S Sᶜ
  have hCross : (∑ w ∈ Sᶜ, dS w) ≤ 2 := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [← sum_add_sum_compl S (fun w => G.degree w)] at h
    simp_rw [← hpart, sum_add_distrib] at h
    rw [hCrossEq] at h
    omega
  have hpair : dS a + dS b ≤ 2 := by
    rw [hT] at hCross
    simp [huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab] at hCross
    omega
  let W := S \ (G.neighborFinset a ∪ G.neighborFinset b)
  have hWsize : 6 ≤ W.card := by
    have hs : S ∩ (G.neighborFinset a ∪ G.neighborFinset b) =
        (G.neighborFinset a ∩ S) ∪ (G.neighborFinset b ∩ S) := by
      ext w
      simp only [mem_inter, mem_union]
      tauto
    have hc := card_sdiff_add_card_inter S (G.neighborFinset a ∪ G.neighborFinset b)
    rw [hs, hSsize] at hc
    have h := card_union_le (G.neighborFinset a ∩ S) (G.neighborFinset b ∩ S)
    change (G.neighborFinset a ∩ S).card + (G.neighborFinset b ∩ S).card ≤ 2 at hpair
    change _ ≤ (S \ (G.neighborFinset a ∪ G.neighborFinset b)).card
    omega
  have hW : G.IsClique (W : Set (Fin 12)) := by
    intro x hx y hy hxy
    by_contra hn
    have hc {w} (hw : w ∈ W) : Gᶜ.Adj a w ∧ Gᶜ.Adj b w := by
      obtain ⟨hwS, hmiss⟩ := mem_sdiff.mp hw
      refine ⟨(G.compl_adj _ _).mpr ⟨?_, ?_⟩, (G.compl_adj _ _).mpr ⟨?_, ?_⟩⟩
      · exact fun he => (mem_compl.mp haOut) (he ▸ hwS)
      · exact fun hadj => hmiss (mem_union_left _ ((G.mem_neighborFinset _ _).mpr hadj))
      · exact fun he => (mem_compl.mp hbOut) (he ▸ hwS)
      · exact fun hadj => hmiss (mem_union_right _ ((G.mem_neighborFinset _ _).mpr hadj))
    have ht : Gᶜ.IsNClique 3 ({a, b, x} : Finset (Fin 12)) :=
      is3Clique_iff.mpr ⟨a, b, x, (G.compl_adj a b).mpr ⟨hab, habNon⟩, (hc hx).1, (hc hx).2, rfl⟩
    apply hGc _ (ht.insert (a := y) ?_)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hc hy).1.symm
    · exact (hc hy).2.symm
    · exact (G.compl_adj _ _).mpr ⟨hxy.symm, fun hadj => hn hadj.symm⟩
  have hWcap : W.card ≤ 3 := clique_card_le hG.cliqueFreeOn hW (Set.subset_univ _)
  omega

/-- A degree-one vertex has eight nonneighbors with internal degree at
least four. If the minimum degree is two, seven nonneighbors still have
internal degree at least three, which suffices for the ten-vertex floor. -/
theorem residual_edges_ge_14_of_order_ten {G : SimpleGraph (Fin 10)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 14 ≤ G.edgeFinset.card := by
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  by_cases hOne : ∃ v, G.degree v = 1
  · obtain ⟨v, hd⟩ := hOne
    let S := Gᶜ.neighborFinset v
    have hS : S.card = 8 := by simp [S, G.degree_compl, hd]
    have hsum := two_mul_edges_ge_partition (G := G) S 4 1
      (fun w hw => by
        have hint : (G.neighborFinset w ∩ S).card ≤ (G.neighborFinset w).card := card_mono inter_subset_left
        exact (internal_degree_ge_four hG hGc hS hw).trans (by simpa using hint))
      (fun w _ => by have := hmin w; omega)
    omega
  · have hMinTwo (w : Fin 10) : 2 ≤ G.degree w := by
      have h := hmin w
      have hn : G.degree w ≠ 1 := fun he => hOne ⟨w, he⟩
      omega
    by_cases hTwo : ∃ v, G.degree v = 2
    · obtain ⟨v, hd⟩ := hTwo
      let S := Gᶜ.neighborFinset v
      have hS : S.card = 7 := by simp [S, G.degree_compl, hd]
      have hsum := two_mul_edges_ge_partition (G := G) S 3 2
        (fun w hw => by
          have hInternal := nonneighbor_internal_degree hG hGc hw
          change S.card ≤ (G.neighborFinset w ∩ S).card + 4 at hInternal
          have hCard : (G.neighborFinset w ∩ S).card ≤ G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact card_mono inter_subset_left
          omega)
        (fun w _ => hMinTwo w)
      omega
    · have hsum := two_mul_edges_ge_partition (G := G) (univ : Finset (Fin 10)) 3 0
        (fun w _ => by
          have h := hMinTwo w
          have hn : G.degree w ≠ 2 := fun he => hTwo ⟨w, he⟩
          omega)
        (fun _ _ => Nat.zero_le _)
      simp at hsum
      omega

/-- The same degree and common-neighbor counts give an edge floor at order eleven. -/
theorem residual_edges_ge_19 {G : SimpleGraph (Fin 11)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 19 ≤ G.edgeFinset.card := by
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  by_cases htwo : ∃ v, G.degree v = 2
  · obtain ⟨v, hd⟩ := htwo
    let S := Gᶜ.neighborFinset v
    have hS : S.card = 8 := by simp [S, G.degree_compl, hd]
    have hsum := two_mul_edges_ge_partition (G := G) S 4 2
      (fun w hw => by
        have hint : (G.neighborFinset w ∩ S).card ≤ (G.neighborFinset w).card :=
          card_mono inter_subset_left
        exact (internal_degree_ge_four hG hGc hS hw).trans (by simpa using hint))
      (fun w _ => by have := hmin w; omega)
    omega
  · let L := univ.filter (fun v => G.degree v = 3)
    have hmin3 (v) : 3 ≤ G.degree v := by
      have hv := hmin v
      have hn : G.degree v ≠ 2 := fun he => htwo ⟨v, he⟩
      omega
    have hlow {v} (hv : v ∈ L) : G.degree v = 3 := (mem_filter.mp hv).2
    have hcommon {u v x} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v)
        (hxu : G.Adj x u) (hxv : G.Adj x v) : G.Adj u v :=
      adj_of_common_of_complement_degree_sum hG hGc
        (by simp [G.degree_compl, hlow hu, hlow hv]) hne hxu hxv
    have hwithin := at_most_two_neighbors_in_class hG hcommon
    have houtside (v : Fin 11) (hv : v ∈ L) : 1 ≤ (G.neighborFinset v ∩ Lᶜ).card := by
      have h := card_inter_add_card_sdiff (G.neighborFinset v) L
      have heq : G.neighborFinset v \ L = G.neighborFinset v ∩ Lᶜ := by ext; simp
      rw [heq, G.card_neighborFinset_eq_degree, hlow hv] at h
      have := hwithin v
      omega
    have hsumLo : L.card ≤ ∑ v ∈ L, (G.neighborFinset v ∩ Lᶜ).card := by
      simpa using sum_le_sum houtside
    have hsumHi : (∑ v ∈ Lᶜ, (G.neighborFinset v ∩ L).card) ≤ Lᶜ.card * 2 := by
      simpa using sum_le_sum (fun v (_ : v ∈ Lᶜ) => hwithin v)
    rw [cross_degree_sum L Lᶜ] at hsumLo
    rw [card_compl, Fintype.card_fin] at hsumHi
    have hsum := two_mul_edges_ge_partition (G := G) L 3 4
      (fun v hv => (hlow hv).ge) (fun v hv => by
        have hn : G.degree v ≠ 3 := by simpa [L] using hv
        have := hmin3 v
        omega)
    omega

end Erdos151.Order67
