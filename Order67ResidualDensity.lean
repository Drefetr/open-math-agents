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

private theorem degree_le_eight (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : G.degree v ≤ 8 := by
  by_contra! hv
  rw [← G.card_neighborFinset_eq_degree] at hv
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq
    (show 9 ≤ (G.neighborFinset v).card by omega)
  let f₀ : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hScard)
  let f : Fin 9 ↪ Fin n := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hG _ (hTG.insert (a := v) ?_)
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact (G.mem_neighborFinset v (f i)).mp (hS (f₀.symm i).property)
  have hcomp : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
  apply hRamsey (G.comap f) hJ
  rw [hcomp]
  exact hGc.comap (SimpleGraph.Embedding.comap f Gᶜ).isContained

private theorem order_le_degree_add_nine (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : n ≤ G.degree v + 9 := by
  have hd := degree_le_eight (G := Gᶜ) hRamsey hGc (by simpa only [compl_compl] using hG) v
  rw [G.degree_compl v, Fintype.card_fin] at hd
  omega

/-- Adjacent degree-eight vertices in a `(4,4)` graph have at least thirteen distinct
neighbors between them, since common neighbors form an independent set. -/
private theorem neighbor_union_ge_thirteen (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {u v : Fin n} (hu : G.degree u = 8) (hv : G.degree v = 8) (huv : G.Adj u v) :
    13 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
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
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hu, hv] at h
  omega

private theorem two_mul_edges_ge_partition (L : Finset (Fin n)) (a b : ℕ)
    (ha : ∀ v ∈ L, a ≤ G.degree v) (hb : ∀ v ∈ Lᶜ, b ≤ G.degree v) :
    L.card * a + (n - L.card) * b ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl L (fun v => G.degree v)]
  apply add_le_add
  · simpa using sum_le_sum ha
  · simpa [card_compl, Fintype.card_fin] using sum_le_sum hb

/-- Analytic edge floor for a graph of order twelve with no clique or independent four-set. -/
theorem residual_edges_ge_23 {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 23 ≤ G.edgeFinset.card := by
  let L := univ.filter (fun v => G.degree v = 3)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hlow {v} (hv : v ∈ L) : G.degree v = 3 := (mem_filter.mp hv).2
  have hL : G.IsClique (L : Set (Fin 12)) := by
    intro u hu v hv hne
    by_contra hn
    have hcu : Gᶜ.degree u = 8 := by simp [G.degree_compl, hlow hu]
    have hcv : Gᶜ.degree v = 8 := by simp [G.degree_compl, hlow hv]
    have hcomp := neighbor_union_ge_thirteen (G := Gᶜ) hGc
      (by simpa only [compl_compl] using hG) hcu hcv ((G.compl_adj u v).mpr ⟨hne, hn⟩)
    have huniv := card_le_univ (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v)
    rw [Fintype.card_fin] at huniv
    omega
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

/-- Analytic edge floor for a graph of order thirteen with no clique or independent four-set. -/
theorem residual_edges_ge_30 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 30 ≤ G.edgeFinset.card := by
  let L := univ.filter (fun v => G.degree v = 4)
  have hmin (v) := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  have hlow {v} (hv : v ∈ L) : G.degree v = 4 := (mem_filter.mp hv).2
  have hadj_of_common {u v x} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v)
      (hxu : G.Adj x u) (hxv : G.Adj x v) : G.Adj u v := by
    by_contra hn
    have hcu : Gᶜ.degree u = 8 := by simp [G.degree_compl, hlow hu]
    have hcv : Gᶜ.degree v = 8 := by simp [G.degree_compl, hlow hv]
    have hcomp := neighbor_union_ge_thirteen (G := Gᶜ) hGc
      (by simpa only [compl_compl] using hG) hcu hcv ((G.compl_adj u v).mpr ⟨hne, hn⟩)
    have huAll : Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v = univ := by
      apply eq_univ_of_card
      have huniv := card_le_univ (Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v)
      simp only [Fintype.card_fin] at huniv ⊢
      omega
    have hx : x ∈ Gᶜ.neighborFinset u ∪ Gᶜ.neighborFinset v := by simp [huAll]
    rcases mem_union.mp hx with h | h
    · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hxu.symm
    · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hxv.symm
  have hwithin (v : Fin 13) : (G.neighborFinset v ∩ L).card ≤ 2 := by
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
      exact hadj_of_common hLu hLw hne ((G.mem_neighborFinset _ _).mp hvu)
        ((G.mem_neighborFinset _ _).mp hvw)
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

end Erdos151.Order67
