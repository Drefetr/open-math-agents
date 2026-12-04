import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! Physical ten-anchor packing from the four middle density bounds and the tight
twelve-vertex residue bound. The graph counting lemmas are adapted from the corresponding
modules at research commit 2f29de8bf80ba5b2a7b6725d17ae2d54b6bca278. -/

/-! Arithmetic for residue orders and private-group sizes. -/
section
namespace Erdos151.Order67

def tenAnchorResidualEdgeFloor : ℕ → ℕ
  | 0 | 1 | 2 | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | 10 => 13
  | 11 => 16
  | 12 => 23
  | 13 => 30
  | 14 => 35
  | 15 => 45
  | 16 => 56
  | 17 => 68
  | _ => 0

def tenAnchorPrivateCount (c1 c2 c3 c4 : ℕ) : ℕ := c1 + 2 * c2 + 3 * c3 + 4 * c4

end Erdos151.Order67

end

/-! Ambient bare edges and their degrees. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

noncomputable def bareDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (Bare G v)).card

end Erdos151.Order67

end

/-! Safe sets in a graph with no four-clique. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

end Erdos151.Order67

end

/-! Triangle-free neighbourhoods, degree parity, and lower bounds for residue edges. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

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

theorem residual_order_le_seventeen (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : n ≤ 17 := by
  by_contra! hLarge
  let v : Fin n := ⟨0, by omega⟩
  have hUpper := degree_le_eight ramseyThreeFourOnNine hG hGc v
  have hLower := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  omega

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

private theorem two_mul_edges_ge_partition (L : Finset (Fin n)) (a b : ℕ)
    (ha : ∀ v ∈ L, a ≤ G.degree v) (hb : ∀ v ∈ Lᶜ, b ≤ G.degree v) :
    L.card * a + (n - L.card) * b ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl L (fun v => G.degree v)]
  apply add_le_add
  · simpa using sum_le_sum ha
  · simpa [card_compl, Fintype.card_fin] using sum_le_sum hb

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

end

/-! Locality of ordinary independent sets and one-vertex extensions. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def OrdinaryPrivateAt (G : SimpleGraph V) (I : Finset V) (a x : V) : Prop :=
  x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y

def OrdinaryLocal (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
    ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ≠ y → G.Adj x y

theorem indep_insert_of_misses {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hMiss : ∀ a ∈ I, ¬ G.Adj x a) :
    G.IsIndepSet (↑(insert x I) : Set V) := by
  intro u hu v hv hne hAdj
  change u ∈ insert x I at hu
  change v ∈ insert x I at hv
  rcases mem_insert.mp hu with rfl | huI
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hne rfl
    · exact hMiss v hvI hAdj
  · rcases mem_insert.mp hv with rfl | hvI
    · exact hMiss u huI hAdj.symm
    · exact hI huI hvI hne hAdj

end Erdos151.Order67

end

/-! Private groups and safe-set extensions. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

theorem safe_insert {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B, ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) :
    Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · exact hbare a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

theorem safe_union_of_independent {A P : Finset (Fin n)}
    (hA : G.IsIndepSet (A : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

theorem near_saturated_pair_absurd {I P : Finset (Fin n)} {i x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hxout : x ∉ I ∪ P) (hyout : y ∉ I ∪ P) (hne : x ≠ y)
    (hxP : ∀ p ∈ P, ¬ G.Adj x p) (hyP : ∀ p ∈ P, ¬ G.Adj y p)
    (hxI : ∀ j ∈ I.erase i, ¬ Bare G x j) (hyI : ∀ j ∈ I.erase i, ¬ Bare G y j)
    (hxy : ¬ Bare G x y)
    (hguard : G.Adj x y → ∀ j ∈ I.erase i, ¬ (G.Adj x j ∧ G.Adj y j)) : False := by
  let B := I.erase i ∪ P
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have hbare {v : Fin n} (hvI : ∀ j ∈ I.erase i, ¬ Bare G v j)
      (hvP : ∀ p ∈ P, ¬ G.Adj v p) : ∀ z ∈ B, ¬ Bare G v z := by
    intro z hz hbz
    rcases mem_union.mp hz with hz | hz
    · exact hvI z hz hbz
    · exact hvP z hz hbz.1
  have hanchor {v z : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p)
      (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ I.erase i :=
    (mem_union.mp hz).resolve_right (fun hzP => hvP z hzP hadj)
  have htriangle {v : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p) :
      ∀ a ∈ B, ∀ b ∈ B, ¬ (G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) := by
    rintro a ha b hb ⟨hva, hvb, hab⟩
    exact hA (hanchor hvP ha hva) (hanchor hvP hb hvb) hab.ne hab
  have hsafe : Safe G (insert x (insert y B)) := by
    apply safe_insert (safe_insert hB (hbare hyI hyP) (htriangle hyP))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hbare hxI hxP z hz
    · rintro a ha b hb ⟨hxa, hxb, hab⟩
      rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
      · exact G.irrefl hab
      · exact hguard hxa b (hanchor hxP hbB hxb) ⟨hxb, hab⟩
      · exact hguard hxb a (hanchor hxP haB hxa) ⟨hxa, hab.symm⟩
      · exact htriangle hxP a haB b hbB ⟨hxa, hxb, hab⟩
  have hsub : B ⊆ I ∪ P := union_subset_union_left (erase_subset i I)
  have hxB : x ∉ B := fun hx => hxout (hsub hx)
  have hyB : y ∉ B := fun hy => hyout (hsub hy)
  have hxnew : x ∉ insert y B := by simp [hne, hxB]
  have hlen := hNo14 _ hsafe
  have hBsize : B.card = I.card - 1 + P.card := by
    dsimp [B]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hxnew, card_insert_of_notMem hyB, hBsize] at hlen
  omega

theorem safe_of_independent {S : Finset (Fin n)}
    (hS : G.IsIndepSet (S : Set (Fin n))) : Safe G S := by
  constructor
  · rintro a ha b hb _ _ ⟨hab, _, _⟩
    exact hS ha hb hab.ne hab
  · intro a ha b hb hab
    exact hS ha hb hab.1.ne hab.1

theorem bare_private_card_le {I P : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hi : i ∈ I)
    (hIP : Disjoint I P)
    (hprivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p) :
    P.card ≤ 14 - I.card := by
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hP : G.IsIndepSet (P : Set (Fin n)) := by
    intro p hp q hq _ hpq
    exact (hprivate p hp).1.2 ⟨q, (hprivate q hq).1.1.symm, hpq.symm⟩
  have hsafe : Safe G (I.erase i ∪ P) :=
    safe_union_of_independent hA hP (fun j hj p hp => (hprivate p hp).2 j hj)
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi] at hbound
  omega

theorem safe_union_of_no_cross_triangle {A B : Finset (Fin n)}
    (hA : Safe G A) (hB : Safe G B)
    (hbare : ∀ a ∈ A, ∀ b ∈ B, ¬ Bare G a b)
    (hAAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ¬ (G.Adj a a' ∧ G.Adj a b ∧ G.Adj a' b))
    (hBBA : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ¬ (G.Adj b b' ∧ G.Adj b a ∧ G.Adj b' a)) :
    Safe G (A ∪ B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB <;>
      rcases mem_union.mp hc with hcA | hcB
    · exact hA.1 a haA b hbA c hcA ⟨hab, hac, hbc⟩
    · exact hAAB a haA b hbA c hcB ⟨hab, hac, hbc⟩
    · exact hAAB a haA c hcA b hbB ⟨hac, hab, hbc.symm⟩
    · exact hBBA b hbB c hcB a haA ⟨hbc, hab.symm, hac.symm⟩
    · exact hAAB b hbA c hcA a haB ⟨hbc, hab.symm, hac.symm⟩
    · exact hBBA a haB c hcB b hbA ⟨hac, hab, hbc.symm⟩
    · exact hBBA a haB b hbB c hcA ⟨hab, hac, hbc⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
    · exact hA.2 a haA b hbA hab
    · exact hbare a haA b hbB hab
    · exact hbare b hbA a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

private theorem safe_of_triangle_free_with_common_neighbor {R : Finset (Fin n)} {u : Fin n}
    (htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3) (hlink : ∀ r ∈ R, G.Adj u r) :
    Safe G R := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine htriangle ?_ hclique
    intro d hd
    change d ∈ ({a, b, c} : Finset (Fin n)) at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    exact hab.2 ⟨u, hlink a ha, hlink b hb⟩

theorem safe_link_union_private {I P U J : Finset (Fin n)} {i : Fin n}
    (hG : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n)))
    (hP : G.IsIndepSet (P : Set (Fin n))) (hJ : G.IsIndepSet (J : Set (Fin n)))
    (hspoke : ∀ p ∈ P, Bare G i p)
    (hprivate : ∀ a ∈ I.erase i, ∀ p ∈ P, ¬ Bare G a p)
    (hlink : ∀ r ∈ U ∪ J, G.Adj i r)
    (hcompat : ∀ a ∈ I.erase i, ∀ r ∈ U ∪ J, ¬ Bare G a r)
    (hunique : ∀ x ∈ U, ∀ a ∈ I.erase i, ¬ G.Adj x a) :
    Safe G ((I.erase i ∪ P) ∪ (U ∪ J)) := by
  let A := I.erase i
  let B := A ∪ P
  let T := U ∪ J
  have hA : G.IsIndepSet (A : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have htriangle : G.CliqueFreeOn (T : Set (Fin n)) 3 := by
    intro S hS hclique
    exact hG _ (hclique.insert (a := i) (fun r hr => hlink r (hS hr)))
  have hmiss {p r : Fin n} (hp : p ∈ P) (hr : r ∈ T) : ¬ G.Adj p r :=
    fun hadj => (hspoke p hp).2 ⟨r, (hlink r hr).symm, hadj.symm⟩
  have hanchor {a r : Fin n} (ha : a ∈ B) (hr : r ∈ T) (har : G.Adj a r) : a ∈ A :=
    (mem_union.mp ha).resolve_right (fun hp => hmiss hp hr har)
  apply safe_union_of_no_cross_triangle hB
    (safe_of_triangle_free_with_common_neighbor htriangle hlink)
  · intro a ha r hr har
    exact hcompat a (hanchor ha hr har.1) r hr har
  · rintro a ha b hb r hr ⟨hab, har, hbr⟩
    exact hA (hanchor ha hr har) (hanchor hb hr hbr) hab.ne hab
  · rintro r hr s hs a ha ⟨hrs, hra, hsa⟩
    rcases mem_union.mp hr with hrU | hrJ
    · exact hunique r hrU a (hanchor ha hr hra.symm) hra
    rcases mem_union.mp hs with hsU | hsJ
    · exact hunique s hsU a (hanchor ha hs hsa.symm) hsa
    · exact hJ hrJ hsJ hrs.ne hrs

end Erdos151.Order67

end

/-! Capped bare contacts, residue vertices and private-group counts. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

theorem even_card_of_unique_symmetric_partner
    {V : Type*} [Fintype V] (r : V → V → Prop)
    (hs : Std.Symm r) (hi : Std.Irrefl r) (hu : ∀ x, ∃! y, r x y) :
    Even (Fintype.card V) := by
  classical
  let J : SimpleGraph V := ⟨r, hs, hi⟩
  have hd (x : V) : J.degree x = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr (hu x)
  refine ⟨J.edgeFinset.card, ?_⟩
  simpa [hd, two_mul] using J.sum_degrees_eq_twice_card_edges

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

theorem effective_sum_add_bare_private_count (I : Finset (Fin n)) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ((univ \ I).filter fun y => bareContacts G I y = 1).card =
      2 * ((univ \ I).filter fun y => bareContacts G I y ≠ 0).card := by
  classical
  let O := univ \ I
  have hOne : ((O.filter fun y => bareContacts G I y = 1).card) =
      ∑ y ∈ O, if bareContacts G I y = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hTwo : 2 * ((O.filter fun y => bareContacts G I y ≠ 0).card) =
      ∑ y ∈ O, if bareContacts G I y ≠ 0 then 2 else 0 := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  change (∑ y ∈ O, min (bareContacts G I y) 2) + _ = _
  rw [hOne, hTwo, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hZero : bareContacts G I y = 0
  · simp [hZero]
  · by_cases hOne : bareContacts G I y = 1
    · simp [hOne]
    · rw [if_neg hOne, if_pos hZero]
      omega

end Erdos151.Order67

end

/-! The bare support of an outside vertex. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def bareSupport (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact I.filter (Bare G x)

@[simp] theorem mem_bareSupport {I : Finset (Fin n)} {a x : Fin n} :
    a ∈ bareSupport G I x ↔ a ∈ I ∧ Bare G x a := by
  classical
  simp [bareSupport]

theorem card_bareSupport (I : Finset (Fin n)) (x : Fin n) :
    (bareSupport G I x).card = bareContacts G I x := by
  classical
  rfl

end Erdos151.Order67

end

/-! Shared notation and counting identities for residues and private groups. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

namespace TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem bare_reverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

noncomputable def residue (I : Finset (Fin 67)) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = ∅

noncomputable def privateGroup (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = {a}

noncomputable def ordinaryNeighbors (I : Finset (Fin 67)) (x : Fin 67) : Finset (Fin 67) := by
  classical
  exact univ.filter fun a => a ∈ I ∧ G.Adj x a

noncomputable def ordinaryUnique (I R : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  R.filter fun x => ordinaryNeighbors (G := G) I x = {a}

theorem mem_privateGroup {I : Finset (Fin 67)} {a p : Fin 67} :
    p ∈ privateGroup (G := G) I a ↔ p ∉ I ∧ bareSupport G I p = {a} := by
  simp [privateGroup]

theorem mem_residue {I : Finset (Fin 67)} {x : Fin 67} :
    x ∈ residue (G := G) I ↔ x ∉ I ∧ bareSupport G I x = ∅ := by
  simp [residue]

theorem mem_ordinaryNeighbors {I : Finset (Fin 67)} {a x : Fin 67} :
    a ∈ ordinaryNeighbors (G := G) I x ↔ a ∈ I ∧ G.Adj x a := by
  simp [ordinaryNeighbors]

theorem privateGroup_disjoint {I : Finset (Fin 67)} {a b : Fin 67} (h : a ≠ b) :
    Disjoint (privateGroup (G := G) I a) (privateGroup (G := G) I b) := by
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  exact h (singleton_inj.mp ((mem_privateGroup.mp hpa).2.symm.trans (mem_privateGroup.mp hpb).2))

theorem privateGroup_disjoint_anchors (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint I (privateGroup (G := G) I a) :=
  Finset.disjoint_left.mpr fun _ hx hp => (mem_privateGroup.mp hp).1 hx

theorem residue_disjoint_privateGroup (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint (residue (G := G) I) (privateGroup (G := G) I a) := by
  apply Finset.disjoint_left.mpr
  intro p hr hp
  have h := (mem_residue.mp hr).2.symm.trans (mem_privateGroup.mp hp).2
  simp at h

theorem privateGroup_bare {I : Finset (Fin 67)} {a p : Fin 67}
    (hp : p ∈ privateGroup (G := G) I a) : Bare G a p := by
  have hm : a ∈ bareSupport G I p := by rw [(mem_privateGroup.mp hp).2]; simp
  exact bare_reverse (mem_bareSupport.mp hm).2

theorem privateGroup_independent (I : Finset (Fin 67)) (a : Fin 67) :
    G.IsIndepSet (privateGroup (G := G) I a) := by
  intro p hp q hq _ hAdj
  exact (privateGroup_bare hp).2 ⟨q, (privateGroup_bare hq).1.symm, hAdj.symm⟩

theorem privateGroup_pair_compatible {I : Finset (Fin 67)} {a : Fin 67} :
    ∀ j ∈ I.erase a, ∀ p ∈ privateGroup (G := G) I a, ¬ Bare G j p := by
  intro j hj p hp hb
  have hm := mem_bareSupport.mpr ⟨mem_of_mem_erase hj, bare_reverse hb⟩
  exact (mem_erase.mp hj).1 (by simpa only [(mem_privateGroup.mp hp).2, mem_singleton] using hm)

theorem residue_misses_anchors {I : Finset (Fin 67)} {x : Fin 67}
    (hx : x ∈ residue (G := G) I) (a : Fin 67) (ha : a ∈ I) : ¬ Bare G x a := by
  intro hb
  have hm := mem_bareSupport.mpr ⟨ha, hb⟩
  simp [(mem_residue.mp hx).2] at hm

theorem privateGroup_card_sum (I : Finset (Fin 67)) :
    (∑ a ∈ I, (privateGroup (G := G) I a).card) =
      ((univ \ I).filter fun p => bareContacts G I p = 1).card := by
  classical
  rw [← card_biUnion (fun _ _ _ _ h => privateGroup_disjoint h)]
  congr 1
  ext p
  simp only [mem_biUnion, mem_privateGroup, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨a, _, hout, hs⟩
    simpa [← card_bareSupport, hs] using hout
  · intro ⟨hout, hp⟩
    have hOne : (bareSupport G I p).card = 1 := (card_bareSupport I p).trans hp
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ bareSupport G I p := by rw [ha]; simp
    exact ⟨a, (mem_bareSupport.mp hm).1, hout, ha⟩

theorem ordinaryUnique_card_sum (I R : Finset (Fin 67)) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) =
      (R.filter fun p => (ordinaryNeighbors (G := G) I p).card = 1).card := by
  classical
  have hDis : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      Disjoint (ordinaryUnique (G := G) I R a) (ordinaryUnique (G := G) I R b) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact hab (singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  rw [← card_biUnion hDis]
  congr 1
  ext p
  simp only [mem_biUnion, ordinaryUnique, mem_filter]
  constructor
  · rintro ⟨a, _, hp, hs⟩
    exact ⟨hp, by rw [hs]; simp⟩
  · intro ⟨hp, hOne⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ ordinaryNeighbors (G := G) I p := by rw [ha]; simp
    exact ⟨a, (mem_ordinaryNeighbors.mp hm).1, hp, ha⟩

noncomputable def crossContacts (I R : Finset (Fin 67)) (a : Fin 67) : Nat := by
  classical
  exact ∑ x ∈ R, ((privateGroup (G := G) I a).filter (G.Adj x)).card

open Classical in
theorem residue_degree_budget_counting {I : Finset (Fin 67)}
    (hDegree : ∀ x, G.degree x ≤ 13) :
    let R := residue (G := G) I
    (∑ x ∈ R, (R.filter (G.Adj x)).card) + (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := I.biUnion P
  have hIR : Disjoint I R := Finset.disjoint_left.mpr fun _ hi hr => (mem_residue.mp hr).1 hi
  have hIQ : Disjoint I Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (privateGroup_disjoint_anchors (G := G) I a) hx ha
  have hRQ : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (residue_disjoint_privateGroup (G := G) I a) hx ha
  have hStep (x : Fin 67) (hx : x ∈ R) :
      (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) ≤ G.degree x := by
    have hI : I.filter (G.Adj x) = ordinaryNeighbors (G := G) I x := by
      ext y
      simp [mem_ordinaryNeighbors]
    have hQ : (Q.filter (G.Adj x)).card = ∑ a ∈ I, ((P a).filter (G.Adj x)).card := by
      rw [show Q = I.biUnion P by rfl, filter_biUnion]
      exact card_biUnion fun a _ b _ hab =>
        (privateGroup_disjoint (G := G) hab).mono (filter_subset _ _) (filter_subset _ _)
    let T := ((R ∪ I) ∪ Q).filter (G.Adj x)
    have hSub : T ⊆ G.neighborFinset x :=
      fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hCard : T.card = (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) := by
      have hBothQ : Disjoint (R ∪ I) Q := Finset.disjoint_union_left.mpr ⟨hRQ, hIQ⟩
      rw [show T = ((R ∪ I) ∪ Q).filter (G.Adj x) by rfl, filter_union,
        card_union_of_disjoint (hBothQ.mono (filter_subset _ _) (filter_subset _ _)),
        filter_union, card_union_of_disjoint (hIR.symm.mono (filter_subset _ _) (filter_subset _ _)),
        hI, hQ]
    rw [← hCard, ← G.card_neighborFinset_eq_degree]
    exact card_le_card hSub
  have hLow := sum_le_sum hStep
  simp only [sum_add_distrib] at hLow
  have hCross :
      (∑ x ∈ R, ∑ a ∈ I, ((P a).filter (G.Adj x)).card) =
        ∑ a ∈ I, crossContacts (G := G) I R a := sum_comm
  rw [hCross] at hLow
  exact hLow.trans (by simpa [Nat.mul_comm] using sum_le_sum (s := R) (fun x _ => hDegree x))

theorem ordinary_residue_contacts {I : Finset (Fin 67)} (hLocal : OrdinaryLocal G I) :
    let R := residue (G := G) I
    R.card ≤ ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card ∧
      2 * R.card ≤ (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
        ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card := by
  classical
  let R := residue (G := G) I
  let N := ordinaryNeighbors (G := G) I
  have hPos (x : Fin 67) (hx : x ∈ R) : 0 < (N x).card := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    exact card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
  constructor
  · have hLe (x : Fin 67) (hx : x ∈ R) : (1 : Nat) ≤ (N x).card := hPos x hx
    simpa using sum_le_sum (s := R) hLe
  · have hUnique : (R.filter fun x => (N x).card = 1).card =
        ∑ x ∈ R, if (N x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp
    rw [ordinaryUnique_card_sum]
    change 2 * R.card ≤ (∑ x ∈ R, (N x).card) + (R.filter fun x => (N x).card = 1).card
    rw [hUnique, ← sum_add_distrib]
    have hSum : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← hSum]
    apply sum_le_sum
    intro x hx
    have := hPos x hx
    split <;> omega

end TwelveAnchorFloor

end Erdos151.Order67

end

/-! Safe extensions inside an ordinary link of a ten-anchor residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

noncomputable def tenAnchorLink (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter (G.Adj a)

private theorem tenAnchorBareReverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

theorem tenAnchorUniqueLink {I : Finset (Fin 67)} {a : Fin 67} (_ha : a ∈ I) :
    ordinaryUnique (G := G) I (residue (G := G) I) a ⊆ tenAnchorLink (G := G) I a := by
  classical
  intro x hx
  obtain ⟨hxR, hxEq⟩ := mem_filter.mp hx
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hxEq]; simp
  exact mem_filter.mpr ⟨hxR, (mem_ordinaryNeighbors.mp haN).2.symm⟩

private theorem tenAnchorUniquePrivate {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

theorem ten_anchor_unique_le_two {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq
    (show 3 ≤ (ordinaryUnique (G := G) I (residue (G := G) I) a).card by omega)
  have hTriangle : G.IsNClique 3 T :=
    ⟨fun x hx y hy hne => hLocal.2 a ha x y (tenAnchorUniquePrivate (hT hx))
      (tenAnchorUniquePrivate (hT hy)) hne, hCard⟩
  exact hClique _ (hTriangle.insert (a := a) (fun x hx => (tenAnchorUniquePrivate (hT hx)).2.1.symm))

theorem ten_anchor_link_triangle_free {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) :
    G.CliqueFreeOn (tenAnchorLink (G := G) I a : Set (Fin 67)) 3 := by
  classical
  intro S hS hTriangle
  apply hClique _
  apply hTriangle.insert (a := a)
  intro x hx
  exact (mem_filter.mp (hS hx)).2

theorem local_anchor_link_independent_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + I.card ≤ 14 := by
  classical
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let A := tenAnchorLink (G := G) I a
  have hUsub : U ⊆ A := tenAnchorUniqueLink ha
  have hJlink : J ⊆ A := hJSub.trans sdiff_subset
  have hUR : U ⊆ R := filter_subset _ _
  have hJR : J ⊆ R := hJlink.trans (filter_subset _ _)
  have hSafe : Safe G ((I.erase a ∪ P) ∪ (U ∪ J)) := by
    apply safe_link_union_private hClique hI (privateGroup_independent I a) hJ
      (fun p hp => privateGroup_bare hp) (privateGroup_pair_compatible)
    · intro x hx
      have hxA : x ∈ A := (mem_union.mp hx).elim (hUsub ·) (hJlink ·)
      exact (mem_filter.mp hxA).2
    · intro b hb x hx hBare
      have hxR : x ∈ R := (mem_union.mp hx).elim (hUR ·) (hJR ·)
      exact residue_misses_anchors hxR b (mem_of_mem_erase hb) (tenAnchorBareReverse hBare)
    · intro x hx b hb hxb
      have hEq := (mem_filter.mp hx).2
      have hbN : b ∈ ordinaryNeighbors (G := G) I x :=
        mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hb, hxb⟩
      have hbEq : b = a := by simpa only [hEq, mem_singleton] using hbN
      exact (mem_erase.mp hb).1 hbEq
  have hIP : Disjoint (I.erase a) P := (privateGroup_disjoint_anchors I a).mono_left (erase_subset _ _)
  have hAll : Disjoint (I.erase a ∪ P) (U ∪ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxR : x ∈ R := (mem_union.mp hy).elim (hUR ·) (hJR ·)
    rcases mem_union.mp hx with hxI | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxI)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR hxP
  have hUJ : Disjoint U J := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxJ
    exact (mem_sdiff.mp (hJSub hxJ)).2 hxU
  have hBound := hNo14 _ hSafe
  rw [card_union_of_disjoint hAll, card_union_of_disjoint hIP,
    card_union_of_disjoint hUJ, card_erase_of_mem ha] at hBound
  have hPositive : 0 < I.card := card_pos.mpr ⟨a, ha⟩
  change J.card + P.card + U.card + I.card ≤ 14
  omega

theorem ten_anchor_link_independent_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 4 := by
  have h := local_anchor_link_independent_budget hClique hNo14 hI ha hJSub hJ
  omega

theorem triangleFree_independentThree_card_le_eight {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 67 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (G.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact ramseyThreeFourOnNine (G.comap f) hTriangle9 hNoFour

theorem ten_anchor_link_le_unique_add_eight {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 1 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 8 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hEight := triangleFree_independentThree_card_le_eight hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 8
  omega

theorem triangleFree_independentTwo_card_le_five {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2) : W.card ≤ 5 := by
  classical
  by_contra! hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  let N := W.filter (G.Adj v)
  let M := W.erase v \ N
  have hNSub : N ⊆ W.erase v := by
    intro x hx
    obtain ⟨hxW, hvx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hvx.ne.symm, hxW⟩
  have hNInd : G.IsIndepSet N := by
    intro x hx y hy hne hxy
    have hvx := (mem_filter.mp hx).2
    have hvy := (mem_filter.mp hy).2
    have ht : G.IsNClique 3 ({v, x, y} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨v, x, y, hvx, hvy, hxy, rfl⟩
    apply hTriangle ?_ ht
    intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hy).1
  have hN : N.card ≤ 2 := hSmall N (filter_subset _ _) hNInd
  have hMClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxyNe
    by_contra hxy
    have hxW := mem_of_mem_erase (mem_sdiff.mp hx).1
    have hyW := mem_of_mem_erase (mem_sdiff.mp hy).1
    have hvx : ¬ G.Adj v x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW, h⟩)
    have hvy : ¬ G.Adj v y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyW, h⟩)
    have hvxNe : v ≠ x := (mem_erase.mp (mem_sdiff.mp hx).1).1.symm
    have hvyNe : v ≠ y := (mem_erase.mp (mem_sdiff.mp hy).1).1.symm
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro a ha b hb _ hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact hxy hab
      · exact hxy hab.symm
      · exact G.irrefl hab
    have hTriple : G.IsIndepSet ({v, x, y} : Finset (Fin 67)) := by
      apply indep_insert_of_misses hPair
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvx
      · exact hvy
    have hSub : ({v, x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv
      · exact hxW
      · exact hyW
    have hb := hSmall _ hSub hTriple
    have hCard : ({v, x, y} : Finset (Fin 67)).card = 3 := by simp [hvxNe, hvyNe, hxyNe]
    omega
  have hM : M.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTM, hTCard⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hCliqueT : G.IsNClique 3 T := ⟨hMClique.subset (coe_subset.mpr hTM), hTCard⟩
    apply hTriangle ?_ hCliqueT
    exact (coe_subset.mpr hTM).trans (coe_subset.mpr ((sdiff_subset : M ⊆ W.erase v).trans (erase_subset _ _)))
  have hPart := card_sdiff_add_card_inter (W.erase v) N
  rw [inter_eq_right.mpr hNSub, card_erase_of_mem hv] at hPart
  change M.card + N.card = W.card - 1 at hPart
  omega

theorem ten_anchor_link_le_unique_add_five {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 2 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 5 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hFive := triangleFree_independentTwo_card_le_five hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 5
  omega

theorem ten_anchor_link_le_unique_add_two {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 3 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 2 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 1 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hWClique : G.IsClique (W : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hxy
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro b hb c hc _ hbc
      simp only [mem_coe, mem_insert, mem_singleton] at hb hc
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact G.irrefl hbc
      · exact hxy hbc
      · exact hxy hbc.symm
      · exact G.irrefl hbc
    have hSub : ({x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hb := hSmall _ hSub hPair
    have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
    omega
  have hTwo : W.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTW, hTCard⟩ := exists_subset_card_eq (show 3 ≤ W.card by omega)
    exact hTriangle (coe_subset.mpr hTW) ⟨hWClique.subset (coe_subset.mpr hTW), hTCard⟩
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 2
  omega

theorem ten_anchor_link_le_unique {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 4 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hEmpty : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSingleton : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro y hy z hz hne _
      simp only [mem_coe, mem_singleton] at hy hz
      exact hne (hy.trans hz.symm)
    have hSub : ({x} : Finset (Fin 67)) ⊆ W := singleton_subset_iff.mpr hx
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hSub hSingleton
    simp only [card_singleton] at hb
    omega
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  rw [hEmpty, card_empty] at hPart
  change A.card ≤ U.card
  omega

def RamseyThreeFiveOnFourteen : Prop :=
  ∀ J : SimpleGraph (Fin 14), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree 5

theorem triangleFree_independentFour_card_le_thirteen {n : Nat} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hRamsey : RamseyThreeFiveOnFourteen) (hTriangle : G.CliqueFreeOn (W : Set (Fin n)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 4) : W.card ≤ 13 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 14 ≤ W.card by omega)
  let e : S ≃ Fin 14 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 14 ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle14 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFive : (G.comap f)ᶜ.CliqueFree 5 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact hRamsey (G.comap f) hTriangle14 hNoFive

theorem ten_anchor_link_le_unique_add_thirteen {I : Finset (Fin 67)} {a : Fin 67}
    (hRamsey : RamseyThreeFiveOnFourteen)
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 13 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 4 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hThirteen := triangleFree_independentFour_card_le_thirteen hRamsey hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 13
  omega

def tenAnchorConditionedLinkCap (p q : Nat) : Nat :=
  if p + q = 0 then 13 else if p + q = 1 then q + 8 else
    if p + q = 2 then q + 5 else if p + q = 3 then q + 2 else q

theorem ten_anchor_conditioned_link_cap {I : Finset (Fin 67)} {a : Fin 67}
    (hRamsey : RamseyThreeFiveOnFourteen)
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (_hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap
      (privateGroup (G := G) I a).card
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card := by
  let p := (privateGroup (G := G) I a).card
  let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
  change (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap p q
  by_cases h0 : p + q = 0
  · have h := ten_anchor_link_le_unique_add_thirteen hRamsey hClique hNo14 hI hSize ha
    simp only [tenAnchorConditionedLinkCap, h0, if_true]
    change (tenAnchorLink (G := G) I a).card ≤ q + 13 at h
    omega
  · by_cases h1 : p + q = 1
    · have h := ten_anchor_link_le_unique_add_eight hClique hNo14 hI hSize ha (by change 1 ≤ p + q; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q + 8 at h
      unfold tenAnchorConditionedLinkCap
      split_ifs; omega
    · by_cases h2 : p + q = 2
      · have h := ten_anchor_link_le_unique_add_five hClique hNo14 hI hSize ha (by change 2 ≤ p + q; omega)
        change (tenAnchorLink (G := G) I a).card ≤ q + 5 at h
        unfold tenAnchorConditionedLinkCap
        split_ifs; omega
      · by_cases h3 : p + q = 3
        · have h := ten_anchor_link_le_unique_add_two hClique hNo14 hI hSize ha (by change 3 ≤ p + q; omega)
          change (tenAnchorLink (G := G) I a).card ≤ q + 2 at h
          unfold tenAnchorConditionedLinkCap
          split_ifs; omega
        · have h := ten_anchor_link_le_unique hClique hNo14 hI hSize ha (by change 4 ≤ p + q; omega)
          change (tenAnchorLink (G := G) I a).card ≤ q at h
          unfold tenAnchorConditionedLinkCap
          split_ifs; omega

end Erdos151.Order67

end

/-! The numerical profiles at effective budget 62 for ten anchors. -/
section
namespace Erdos151.Order67

def tenAnchorConditionedLinks (p : Fin 5) : List Nat :=
  match p.val with
  | 0 => [13, 9, 7]
  | 1 => [8, 6, 4]
  | 2 => [5, 3, 2]
  | 3 => [2, 1]
  | _ => [0]

def tenAnchorConditionedCost (z : Nat) (p : Fin 5) (q : Nat) : Nat :=
  match p.val with
  | 0 => 0
  | 1 => if q = 0 then 0 else z - 12
  | 2 => z - (if q = 0 then 8 else if q = 1 then 6 else 5)
  | 3 => z - (if q = 0 then 3 else 2)
  | _ => max z (2 * z - 8)

def tenAnchorConditionedScore (joint : Bool) (z : Nat) (p : Fin 5) : Nat :=
  ((tenAnchorConditionedLinks p).zipIdx.map fun (cap, q) =>
    2 * z + q + (if joint then cap + q else 0) - tenAnchorConditionedCost z p q).foldl max 0

def tenAnchorWeightedScore (joint : Bool) (z c0 c1 c2 c3 c4 : Nat) : Nat :=
  tenAnchorConditionedScore joint z 0 * c0 + tenAnchorConditionedScore joint z 1 * c1 +
    tenAnchorConditionedScore joint z 2 * c2 + tenAnchorConditionedScore joint z 3 * c3 +
    tenAnchorConditionedScore joint z 4 * c4

def tenAnchorCatalogueFloor : Nat → Nat
  | 10 => 14
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 41
  | 15 => 50
  | z => tenAnchorResidualEdgeFloor z

def tenAnchorProfileFloor : Nat → Nat
  | 14 => 39
  | 15 => 47
  | z => tenAnchorCatalogueFloor z

def TenAnchorTightProfile (z e c0 c1 c2 c3 c4 : Nat) : Prop :=
  (z = 9 ∧ e = 9 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 8) ∨
  (z = 10 ∧ (e = 14 ∨ e = 15) ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 4 ∧ c3 = 0 ∧ c4 = 6) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 3 ∧ c3 = 4 ∧ c4 = 3) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 6 ∧ c4 = 2) ∨
  (z = 12 ∧ e = 26 ∧ c0 = 0 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 9 ∧ c4 = 0) ∨
  (z = 12 ∧ e = 26 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 8 ∧ c4 = 0)

set_option maxHeartbeats 1200000 in
theorem ten_anchor_effective_at_most_sixty_two_profiles {z e c0 c1 c2 c3 c4 : Nat}
    (hz : z ≤ 17) (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hpack : 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 ≤ 62)
    (hedges : tenAnchorProfileFloor z ≤ e)
    (hcontacts : 2 * z ≤ 13 * c0 + 8 * c1 + 5 * c2 + 2 * c3)
    (hcost : 2 * e + 9 * z ≤ tenAnchorWeightedScore false z c0 c1 c2 c3 c4)
    (hjoint : 2 * e + 11 * z ≤ tenAnchorWeightedScore true z c0 c1 c2 c3 c4) :
    2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 = 62 ∧
      TenAnchorTightProfile z e c0 c1 c2 c3 c4 := by
  have hlinear : 2 * (57 - z) ≤ 62 + tenAnchorPrivateCount c1 c2 c3 c4 := by omega
  clear hpack
  interval_cases z <;>
    norm_num [tenAnchorWeightedScore, tenAnchorConditionedScore, tenAnchorConditionedLinks,
      tenAnchorConditionedCost, List.zipIdx, tenAnchorProfileFloor, tenAnchorCatalogueFloor,
      tenAnchorResidualEdgeFloor, tenAnchorPrivateCount, TenAnchorTightProfile, Nat.max_def] at * <;>
    try omega
  all_goals
    have h4 : c4 ≤ 10 := by omega
    interval_cases c4 <;> omega

end Erdos151.Order67

end

/-! Derive the numerical profile screen from per-anchor bounds. -/
section
namespace Erdos151.Order67

open Finset

def tenAnchorGroupCount {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (size : Fin 5) : Nat :=
  (I.filter (fun a => p a = size)).card

private theorem sum_group_weights {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (weight : Fin 5 → Nat) :
    (∑ a ∈ I, weight (p a)) =
      weight 0 * tenAnchorGroupCount I p 0 + weight 1 * tenAnchorGroupCount I p 1 +
      weight 2 * tenAnchorGroupCount I p 2 + weight 3 * tenAnchorGroupCount I p 3 +
      weight 4 * tenAnchorGroupCount I p 4 := by
  rw [← Finset.sum_fiberwise' I p weight]
  simp [tenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

private theorem mem_le_foldl_max {x : Nat} {values : List Nat} (hx : x ∈ values) (seed : Nat) :
    x ≤ values.foldl max seed := by
  have seed_le (ys : List Nat) (n : Nat) : n ≤ ys.foldl max n := by
    induction ys generalizing n with
    | nil => exact le_rfl
    | cons y ys ih => exact (le_max_left n y).trans (ih _)
  induction values generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right seed x).trans (seed_le ys _)
    · exact ih hx _

private theorem joint_score_bound (joint : Bool) (z : Nat) (p : Fin 5) (q : Nat)
    (hq : q < (tenAnchorConditionedLinks p).length) :
    2 * z + q + (if joint then (tenAnchorConditionedLinks p)[q]?.getD 0 + q else 0) ≤
      tenAnchorConditionedScore joint z p + tenAnchorConditionedCost z p q := by
  let caps := tenAnchorConditionedLinks p
  let cap := caps[q]'hq
  have hCap : caps[q]? = some cap := List.getElem?_eq_getElem hq
  have hMem : (cap, q) ∈ caps.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hCap
  let value := fun (cq : Nat × Nat) => 2 * z + cq.2 + (if joint then cq.1 + cq.2 else 0) -
    tenAnchorConditionedCost z p cq.2
  have hMax : value (cap, q) ≤ (caps.zipIdx.map value).foldl max 0 :=
    mem_le_foldl_max (List.mem_map.mpr ⟨_, hMem, rfl⟩) 0
  change 2 * z + q + (if joint then caps[q]?.getD 0 + q else 0) ≤
    (caps.zipIdx.map value).foldl max 0 + tenAnchorConditionedCost z p q
  simp only [hCap, Option.getD_some]
  exact Nat.sub_le_iff_le_add.mp hMax

private def contactWeight (p : Fin 5) : Nat := (tenAnchorConditionedLinks p).headD 0

private theorem tenAnchor_link_with_unique (p : Fin 5) (q : Nat)
    (hq : q < (tenAnchorConditionedLinks p).length) :
    q + (tenAnchorConditionedLinks p)[q]?.getD 0 ≤ contactWeight p := by
  have hLen : ∀ i : Fin 5, (tenAnchorConditionedLinks i).length ≤ 3 := by decide +kernel
  have h3 := hq.trans_le (hLen p)
  interval_cases q <;> fin_cases p <;> norm_num [tenAnchorConditionedLinks] at hq
  all_goals decide +kernel

theorem ten_anchor_profiles_at_most_of_group_budgets {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (q : ι → Nat)
    {z e ordinary cross : Nat} (hz : z ≤ 17) (hI : I.card = 10)
    (hPrivate : (∑ a ∈ I, (p a).val) ≤ 57 - z)
    (hPack : 2 * (57 - z) - (∑ a ∈ I, (p a).val) ≤ 62)
    (hEdges : tenAnchorProfileFloor z ≤ e)
    (hUnique : ∀ a ∈ I, q a < (tenAnchorConditionedLinks (p a)).length)
    (hOrdinary : 2 * z ≤ ordinary + ∑ a ∈ I, q a)
    (hLink : ordinary ≤ ∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0)
    (hCross : (∑ a ∈ I, tenAnchorConditionedCost z (p a) (q a)) ≤ cross)
    (hBudget : 2 * e + ordinary + cross ≤ 13 * z) :
    let c := tenAnchorGroupCount I p
    2 * (57 - z) - (∑ a ∈ I, (p a).val) = 62 ∧ TenAnchorTightProfile z e (c 0) (c 1) (c 2) (c 3) (c 4) := by
  let c := tenAnchorGroupCount I p
  have hCount : c 0 + c 1 + c 2 + c 3 + c 4 = 10 := by
    simpa [c, hI] using (sum_group_weights I p (fun _ => 1)).symm
  have hSizes : (∑ a ∈ I, (p a).val) = tenAnchorPrivateCount (c 1) (c 2) (c 3) (c 4) := by
    simpa [c, tenAnchorPrivateCount] using sum_group_weights I p (fun i => i.val)
  have hContacts : 2 * z ≤ 13 * c 0 + 8 * c 1 + 5 * c 2 + 2 * c 3 := by
    have hCap := sum_le_sum (s := I) (fun a ha => tenAnchor_link_with_unique (p a) (q a) (hUnique a ha))
    rw [sum_add_distrib, sum_group_weights I p contactWeight] at hCap
    change (∑ a ∈ I, q a) + (∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0) ≤
      13 * c 0 + 8 * c 1 + 5 * c 2 + 2 * c 3 + 0 * c 4 at hCap
    omega
  have hScores (joint : Bool) : 20 * z + (∑ a ∈ I, q a) +
      (if joint then (∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0) + (∑ a ∈ I, q a) else 0) ≤
      tenAnchorWeightedScore joint z (c 0) (c 1) (c 2) (c 3) (c 4) + cross := by
    have hEach := sum_le_sum (s := I) (fun a ha => joint_score_bound joint z (p a) (q a) (hUnique a ha))
    cases joint <;> simp only [Bool.false_eq_true, if_false, if_true, sum_add_distrib, sum_const,
      smul_eq_mul, hI] at hEach ⊢ <;>
      rw [sum_group_weights I p (tenAnchorConditionedScore _ z)] at hEach <;>
      simp only [tenAnchorWeightedScore, c] <;> omega
  have hSimple := hScores false
  have hJoint := hScores true
  simp only [Bool.false_eq_true, if_false, if_true, add_zero, c] at hSimple hJoint
  rw [hSizes]
  refine ten_anchor_effective_at_most_sixty_two_profiles hz hCount (hSizes ▸ hPrivate) (hSizes ▸ hPack)
    hEdges hContacts ?_ ?_ <;> dsimp only [c] <;> omega

end Erdos151.Order67

end

/-! The actual residue and private groups supply the ten-anchor budget. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem induced_degree_eq_card_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (x : R) :
    (G.induce (R : Set V)).degree x = (R.filter (G.Adj x.val)).card := by
  classical
  let B := G.induce (R : Set V)
  have hMap : (B.neighborFinset x).map (Function.Embedding.subtype (fun y => y ∈ R)) = R.filter (G.Adj x.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨a.property, (B.mem_neighborFinset _ _).mp ha⟩
    · intro hy
      obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y, hyR⟩, (B.mem_neighborFinset _ _).mpr hxy, rfl⟩
  change B.degree x = _
  rw [← B.card_neighborFinset_eq_degree, ← hMap, card_map]

open Classical in
theorem residue_internal_degree_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) :
    (∑ x ∈ R, (R.filter (G.Adj x)).card) = 2 * (G.induce (R : Set V)).edgeFinset.card := by
  classical
  let B := G.induce (R : Set V)
  calc
    _ = ∑ x : R, (R.filter (G.Adj x.val)).card := (Finset.sum_coe_sort R _).symm
    _ = ∑ x : R, B.degree x := sum_congr rfl fun x _ => (induced_degree_eq_card_filter G R x).symm
    _ = _ := B.sum_degrees_eq_twice_card_edges

open Classical in
theorem sum_induced_cross_contacts_comm {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I R : Finset V) :
    (∑ x ∈ R, (I.filter (G.Adj x)).card) = ∑ a ∈ I, (R.filter (G.Adj a)).card := by
  classical
  have hCount (S : Finset V) (x : V) : (S.filter (G.Adj x)).card =
      ∑ a ∈ S, if G.Adj x a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hCount]
  rw [sum_comm]
  simp only [G.adj_comm]

open Classical in
theorem ten_anchor_sum_ordinary_links {G : SimpleGraph (Fin 67)} (I R : Finset (Fin 67)) :
    (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) = ∑ a ∈ I, (R.filter (G.Adj a)).card := by
  classical
  have hOrd (x : Fin 67) : ordinaryNeighbors (G := G) I x = I.filter (G.Adj x) := by
    ext a
    simp [mem_ordinaryNeighbors]
  simpa only [hOrd] using (sum_induced_cross_contacts_comm (G := G) I R)

open Classical in
theorem residue_induced_edge_partition {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R T : Finset V} (hT : T ⊆ R) :
    let S := R \ T
    (G.induce (R : Set V)).edgeFinset.card =
      (G.induce (T : Set V)).edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card +
      ∑ x ∈ S, (T.filter (G.Adj x)).card := by
  classical
  let S := R \ T
  have hJoin : T ∪ S = R := union_sdiff_of_subset hT
  have hDis : Disjoint T S := Finset.disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp hs).2 ht
  have hRow (x : V) : (R.filter (G.Adj x)).card = (T.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    rw [← hJoin, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hSplit (f : V → Nat) : (∑ x ∈ R, f x) = (∑ x ∈ T, f x) + ∑ x ∈ S, f x := by
    rw [← hJoin, sum_union hDis]
  have hCount := residue_internal_degree_sum G R
  rw [hSplit] at hCount
  simp_rw [hRow] at hCount
  rw [sum_add_distrib, sum_add_distrib, residue_internal_degree_sum G T, residue_internal_degree_sum G S,
    sum_induced_cross_contacts_comm S T] at hCount
  change (G.induce (R : Set V)).edgeFinset.card =
    (G.induce (T : Set V)).edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card +
    ∑ x ∈ S, (T.filter (G.Adj x)).card
  omega

noncomputable def tenAnchorPrivateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) : Fin 5 :=
  ⟨min (privateGroup (G := G) I a).card 4, (min_le_right _ _).trans_lt (by decide)⟩

theorem ten_anchor_private_size_eq {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    {a : Fin 67} (ha : a ∈ I) : (tenAnchorPrivateSize G I a).val = (privateGroup (G := G) I a).card := by
  have h := bare_private_card_le hNo14 hI ha (privateGroup_disjoint_anchors I a)
    (fun p hp => ⟨privateGroup_bare hp, fun j hj => privateGroup_pair_compatible j hj p hp⟩)
  rw [hSize] at h
  exact min_eq_left h

theorem local_anchor_residue_independent_budget {G : SimpleGraph (Fin 67)} {I J : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : I.card + J.card ≤ 13 := by
  have hSafe := safe_union_of_independent hI hInd (G := G) (fun a ha x hx h =>
    residue_misses_anchors (hJ hx) a ha ⟨h.1.symm, fun ⟨z, hzx, hza⟩ => h.2 ⟨z, hza, hzx⟩⟩)
  have hDis : Disjoint I J := disjoint_left.mpr fun _ hx hy => (mem_residue.mp (hJ hy)).1 hx
  have h := hNo14 _ hSafe
  rwa [card_union_of_disjoint hDis] at h

theorem ten_anchor_residue_independent_bound {G : SimpleGraph (Fin 67)} {I J : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : J.card ≤ 3 := by
  have h := local_anchor_residue_independent_budget hNo14 hI hJ hInd
  omega

theorem ten_anchor_residue_order_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) : (residue (G := G) I).card ≤ 17 := by
  classical
  let R := residue (G := G) I
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin R.card ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hCl : (G.comap f).CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hCo : (G.comap f)ᶜ.CliqueFree 4 := by
    intro J hJ
    have hJInd : (G.comap f).IsIndepSet J := by simpa only [isClique_compl] using hJ.1
    have hInd : G.IsIndepSet (J.map f) := by
      intro a ha b hb hne hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact hJInd hx hy (fun h => hne (congrArg f h)) hab
    have hJR : J.map f ⊆ R := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact (e y).property
    have hBound := ten_anchor_residue_independent_bound hNo14 hI hSize hJR hInd
    rw [card_map, hJ.2] at hBound
    omega
  exact residual_order_le_seventeen hCl hCo

open Classical in
theorem ten_anchor_actual_profiles_at_most_of_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hEdges : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hLinks : ∀ a ∈ I,
      let caps := tenAnchorConditionedLinks (tenAnchorPrivateSize G I a)
      let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
      q < caps.length ∧ ((residue (G := G) I).filter (G.Adj a)).card ≤ caps[q]?.getD 0)
    (hCross : ∀ a ∈ I,
      let R := residue (G := G) I
      let q := (ordinaryUnique (G := G) I R a).card
      tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorTightProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) := by
  classical
  let R := residue (G := G) I
  let p := tenAnchorPrivateSize G I
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let cross := ∑ a ∈ I, crossContacts (G := G) I R a
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hSizes : (∑ a ∈ I, (p a).val) = ((univ \ I).filter (fun x => bareContacts G I x = 1)).card :=
    (sum_congr rfl fun _ ha => ten_anchor_private_size_eq hNo14 hI hSize ha).trans (privateGroup_card_sum I)
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 57 := by simp [card_sdiff, hSize]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCovered
  change R.card + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 57 at hCovered
  have hCoverEq : ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 57 - R.card := by omega
  have hSizesBound : (∑ a ∈ I, (p a).val) ≤ 57 - R.card := by
    rw [hSizes]
    have hSub : ((univ \ I).filter fun x => bareContacts G I x = 1) ⊆
        ((univ \ I).filter fun x => bareContacts G I x ≠ 0) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by rw [(mem_filter.mp hx).2]; decide⟩
    exact (card_le_card hSub).trans_eq hCoverEq
  have hPacking := effective_sum_add_bare_private_count (G := G) I
  rw [← hSizes, hCoverEq] at hPacking
  have hEffective : 2 * (57 - R.card) - (∑ a ∈ I, (p a).val) =
      ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by omega
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + cross ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum] at hBudget
  have hCap : ordinary ≤ ∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0 := by
    rw [show ordinary = _ from ten_anchor_sum_ordinary_links I R]
    exact sum_le_sum fun a ha => (hLinks a ha).2
  obtain ⟨hExact, hProfile⟩ := ten_anchor_profiles_at_most_of_group_budgets I p q (z := R.card)
    (ten_anchor_residue_order_bound hG hNo14 hI hSize) hSize hSizesBound (hEffective.trans_le hPack) hEdges
    (fun a ha => (hLinks a ha).1) (ordinary_residue_contacts hLocal).2 hCap (sum_le_sum hCross) hBudget
  exact ⟨hEffective.symm.trans hExact, hProfile⟩

end Erdos151.Order67

end

/-! Untouched residues bound the edge cost of a ten-anchor private group. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

noncomputable def tenAnchorUntouched (G : SimpleGraph (Fin 67)) (I P : Finset (Fin 67)) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter fun x => ∀ p ∈ P, ¬ G.Adj x p

theorem mem_tenAnchorUntouched {I P : Finset (Fin 67)} {x : Fin 67} :
    x ∈ tenAnchorUntouched G I P ↔ x ∈ residue (G := G) I ∧ ∀ p ∈ P, ¬ G.Adj x p := by
  classical
  exact mem_filter

theorem local_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card + I.card ≤ 14 := by
  classical
  let A := I.erase a
  have hA : G.IsIndepSet A := hI.mono (Finset.coe_subset.mpr (erase_subset _ _))
  have hBase : Safe G (A ∪ P) := safe_union_of_independent hA
    ((privateGroup_independent I a).mono (Finset.coe_subset.mpr hP))
    (fun j hj p hp => privateGroup_pair_compatible j hj p (hP hp))
  have hAnchor (j x : Fin 67) (hj : j ∈ A ∪ P) (hx : x ∈ S) (h : G.Adj j x) : j ∈ A :=
    (mem_union.mp hj).resolve_right (fun hp => (mem_tenAnchorUntouched.mp (hS hx)).2 j hp h.symm)
  have hCombined : Safe G ((A ∪ P) ∪ S) := by
    refine safe_union_of_no_cross_triangle hBase hSafe ?_ ?_ ?_
    · intro j hj x hx hb
      exact residue_misses_anchors (mem_tenAnchorUntouched.mp (hS hx)).1 j
        (mem_of_mem_erase (hAnchor j x hj hx hb.1)) ⟨hb.1.symm, fun ⟨v, hvx, hvj⟩ => hb.2 ⟨v, hvj, hvx⟩⟩
    · rintro i hi j hj x hx ⟨hij, hix, hjx⟩
      exact hA (hAnchor i x hi hx hix) (hAnchor j x hj hx hjx) hij.ne hij
    · rintro x hx y hy j hj ⟨hxy, hxj, hyj⟩
      exact hPair x hx y hy j (hAnchor j x hj hx hxj.symm) ⟨hxy, hxj, hyj⟩
  have hAP : Disjoint A P := (privateGroup_disjoint_anchors I a).mono (erase_subset _ _) hP
  have hDisjoint : Disjoint (A ∪ P) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    have hxR := (mem_tenAnchorUntouched.mp (hS hxS)).1
    rcases mem_union.mp hx with hxA | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxA)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR (hP hxP)
  have hCap := hNo14 _ hCombined
  rw [card_union_of_disjoint hDisjoint, card_union_of_disjoint hAP, show A.card = I.card - 1 by
    simp [A, card_erase_of_mem ha]] at hCap
  have hPositive : 0 < I.card := card_pos.mpr ⟨a, ha⟩
  omega

theorem local_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card + I.card ≤ 14 :=
  local_anchor_untouched_safe_budget hNo14 hI ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

theorem ten_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card ≤ 4 := by
  have h := local_anchor_untouched_safe_budget hNo14 hI ha hP hS hSafe hPair
  omega

theorem ten_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card ≤ 4 :=
  ten_anchor_untouched_safe_budget hNo14 hI hSize ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

open Classical in
theorem bareNeighbors_independent (G : SimpleGraph (Fin 67)) (T : Finset (Fin 67)) (x : Fin 67) :
    G.IsIndepSet (T.filter (Bare G x) : Finset (Fin 67)) := by
  classical
  intro y hy z hz _ hyz
  exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩

theorem ordinary_unique_misses_retained {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (i : Fin 67) (hi : i ∈ I.erase a) :
    ¬ G.Adj x i := by
  intro h
  have hiN := mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hi, h⟩
  have hiEq : i = a := by simpa only [(mem_filter.mp hx).2, mem_singleton] using hiN
  exact (mem_erase.mp hi).1 hiEq

theorem ten_anchor_unique_is_untouched {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  refine mem_tenAnchorUntouched.mpr ⟨(mem_filter.mp hx).1, ?_⟩
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  intro p hp hxP
  exact (privateGroup_bare hp).2 ⟨x, (mem_ordinaryNeighbors.mp haN).2, hxP⟩

open Classical in
theorem local_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card + I.card ≤ 14 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card + I.card ≤ 13 := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hxB : x ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCards := card_sdiff_add_card_eq_card (insert_subset hxT (filter_subset (Bare G x) T))
  rw [card_insert_of_notMem hxB] at hCards
  refine ⟨by simpa [W, Nat.add_assoc] using hCards.symm, local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl
    (filter_subset _ _) (bareNeighbors_independent G T x), ?_⟩
  intro J hJ hIndep
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 (mem_insert_self _ _)
  have hJT : J ⊆ T := hJ.trans sdiff_subset
  have hSafe : Safe G (insert x J) := safe_insert (safe_of_independent hIndep)
    (fun y hy h => (mem_sdiff.mp (hJ hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hJT hy, h⟩)))
    (fun y hy z hz h => hIndep hy hz h.2.2.ne h.2.2)
  have hCap := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl
    (insert_subset hxT hJT) hSafe (by
      intro y hy z hz i hi
      rintro ⟨hyz, hyi, hzi⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact ordinary_unique_misses_retained hx i hi hyi
      rcases mem_insert.mp hz with rfl | hz
      · exact ordinary_unique_misses_retained hx i hi hzi
      exact hIndep hy hz hyz.ne hyz)
  rw [card_insert_of_notMem hxJ] at hCap
  change P.card + (J.card + 1) + I.card ≤ 14 at hCap
  change P.card + J.card + I.card ≤ 13
  omega

open Classical in
theorem ten_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card ≤ 4 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card ≤ 3 := by
  obtain ⟨hCard, hBare, hRemain⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  exact ⟨hCard, by omega, fun J hJ hInd => by have h := hRemain J hJ hInd; omega⟩

theorem ten_anchor_untouched_add_cross {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    R.card ≤ T.card + crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  have hSub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hCard := card_sdiff_add_card_eq_card hSub
  have hCount : (R \ T).card ≤ ∑ x ∈ R \ T, (P.filter (G.Adj x)).card := by
    have hPoint (x : Fin 67) (hx : x ∈ R \ T) : 1 ≤ (P.filter (G.Adj x)).card := by
      obtain ⟨hxR, hxT⟩ := mem_sdiff.mp hx
      have hTouch : ¬ ∀ p ∈ P, ¬ G.Adj x p := fun h => hxT (mem_tenAnchorUntouched.mpr ⟨hxR, h⟩)
      push Not at hTouch
      obtain ⟨p, hp, hxp⟩ := hTouch
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
    simpa using sum_le_sum hPoint
  have hCross := hCount.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
  change (R \ T).card ≤ crossContacts (G := G) I R a at hCross
  change R.card ≤ T.card + crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_three_untouched_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3) :
    G.IsClique (tenAnchorUntouched G I (privateGroup (G := G) I a) : Set (Fin 67)) := by
  classical
  intro x hx y hy hne
  by_contra hMissing
  let S : Finset (Fin 67) := {x, y}
  have hS : S ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hInd : G.IsIndepSet S := by
    intro v hv w hw hn hwv
    simp only [mem_coe, S, mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hn rfl
    · exact hMissing hwv
    · exact hMissing hwv.symm
    · exact hn rfl
  have hc := ten_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  have hCard : S.card = 2 := by simp [S, hne]
  rw [hThree, hCard] at hc
  omega

theorem ten_anchor_size_three_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    let U := ordinaryUnique (G := G) I R a
    R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let U := ordinaryUnique (G := G) I R a
  have hSpend : R.card ≤ T.card + crossContacts (G := G) I R a := ten_anchor_untouched_add_cross a
  by_cases hNoUnique : U.card = 0
  · have hT : T.card ≤ 3 := by
      by_contra! hBig
      obtain ⟨J, hJ, hCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
      exact hG J ⟨(ten_anchor_size_three_untouched_clique hNo14 hI hSize ha hThree).subset hJ, hCard⟩
    change R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a
    rw [if_pos hNoUnique]
    omega
  · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hNoUnique)
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
    change T.card = W.card + B.card + 1 at hT
    change P.card + B.card ≤ 4 at hB
    have hPC : P.card = 3 := hThree
    have hEmpty : W.card = 0 := by
      by_contra! hPos
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
      have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
        intro u hu v hv hne
        simp only [mem_coe, mem_singleton] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have hc := hW {y} (singleton_subset_iff.mpr hy) hInd
      rw [card_singleton] at hc
      change P.card + 1 ≤ 3 at hc
      omega
    change R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a
    rw [if_neg hNoUnique]
    omega

end Erdos151.Order67

end

/-! Baseline and single-unique cross costs for size-two ten-anchor groups. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem card_le_eight_of_independent_two {T : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hT : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) : T.card ≤ 8 := by
  classical
  by_contra! hBig
  obtain ⟨W, hW, hNine⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  let e : Fin 9 ≃ W := (Fintype.equivFinOfCardEq (by simpa using hNine)).symm
  let f : Fin 9 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hCl : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hTri : Bᶜ.CliqueFree 3 := by
    intro S hs
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hs.1
    have hLift : G.IsIndepSet (S.map f) := by
      intro x hx y hy hne hadj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hInd hi hj (fun h => hne (congrArg f h)) hadj
    have hSub : S.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hW (e i).property
    have hc := hT _ hSub hLift
    rw [card_map, hs.2] at hc
    omega
  exact ramseyThreeFourOnNine Bᶜ hTri (by simpa only [compl_compl] using hCl)

theorem card_le_three_of_independent_one {T : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hT : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 1) : T.card ≤ 3 := by
  classical
  have hClique : G.IsClique (T : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMissing
    let S : Finset (Fin 67) := {x, y}
    have hInd : G.IsIndepSet S := by
      intro u hu v hv hUV hadj
      simp only [mem_coe, S, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hUV rfl
      · exact hMissing hadj
      · exact hMissing hadj.symm
      · exact hUV rfl
    have hCard : S.card = 2 := by simp [S, hne]
    have hCap := hT S (insert_subset hx (singleton_subset_iff.mpr hy)) hInd
    omega
  by_contra! hBig
  obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  exact hG S ⟨hClique.subset hS, hFour⟩

theorem ten_anchor_size_two_untouched_independent_bound {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hTwo : (privateGroup (G := G) I a).card = 2) :
    ∀ S ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a), G.IsIndepSet S → S.card ≤ 2 := by
  intro S hS hInd
  have h := ten_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  rw [hTwo] at h
  omega

theorem ten_anchor_size_two_baseline_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    let R := residue (G := G) I
    R.card - 8 ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 8 := card_le_eight_of_independent_two hG
    (ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 8 ≤ crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_two_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    R.card - 6 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 4 at hB
  have hPC : P.card = 2 := hTwo
  have hWC : W.card ≤ 3 := card_le_three_of_independent_one hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 6 ≤ crossContacts (G := G) I R a
  omega

end Erdos151.Order67

end

/-! The additional cross-edge unit for a size-two group hosting two uniques. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem unique_anchor_contact {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) : G.Adj x a := by
  have h : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  exact (mem_ordinaryNeighbors.mp h).2

theorem two_uniques_adjacent {I : Finset (Fin 67)} {a x y : Fin 67}
    (hLocal : OrdinaryLocal G I) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) : G.Adj x y := by
  have hPrivate (z : Fin 67) (hz : z ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
      OrdinaryPrivateAt G I a z :=
    ⟨(mem_residue.mp (mem_filter.mp hz).1).1, unique_anchor_contact hz,
      fun j hj hn => ordinary_unique_misses_retained hz j (mem_erase.mpr ⟨hn, hj⟩)⟩
  exact hLocal.2 a ha x y (hPrivate x hx) (hPrivate y hy) hne

open Classical in
private theorem bare_class_le_one {T : Finset (Fin 67)} {u v : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hvT : v ∈ T) (huv : G.Adj u v)
    (hNonbare : ¬ Bare G u v) :
    let A := T.filter (Bare G u)
    A.card ≤ 1 := by
  classical
  let A := T.filter (Bare G u)
  have hvA : v ∉ A := fun hv => hNonbare (mem_filter.mp hv).2
  have hMiss (w : Fin 67) (hw : w ∈ A) : ¬ G.Adj v w := fun h =>
    (mem_filter.mp hw).2.2 ⟨v, huv.symm, h⟩
  have hA : G.IsIndepSet A := by
    intro y hy z hz _ hyz
    exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩
  have hSafe := indep_insert_of_misses hA hMiss
  have hCap := hInd (insert v A) (insert_subset hvT (filter_subset _ _)) hSafe
  rw [card_insert_of_notMem hvA] at hCap
  change A.card ≤ 1
  omega

open Classical in
theorem common_set_independent {T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hxy : G.Adj x y) :
    G.IsIndepSet (T.filter (fun z => G.Adj x z ∧ G.Adj y z) : Finset (Fin 67)) := by
  classical
  intro u hu v hv _ huv
  obtain ⟨hxu, hyu⟩ := (mem_filter.mp hu).2
  obtain ⟨hxv, hyv⟩ := (mem_filter.mp hv).2
  have hTri : G.IsNClique 3 ({x, y, u} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, u, hxy, hxu, hyu, rfl⟩
  apply hG _ (hTri.insert (a := v) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxv.symm
  · exact hyv.symm
  · exact huv.symm

open Classical in
private theorem no_bare_class_when_two_common {T : Finset (Fin 67)} {x y : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hxy : G.Adj x y)
    (hC : let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
      C.card = 2 ∧ G.IsIndepSet C) :
    let A := T.filter (Bare G x)
    A.card = 0 := by
  classical
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  let A := T.filter (Bare G x)
  obtain ⟨hc, hIndependent⟩ := hC
  by_contra! hNonempty
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
  have hvC : v ∉ C := fun h => (mem_filter.mp hv).2.2 ⟨y, hxy.symm, (mem_filter.mp h).2.2⟩
  have hMiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj v z := fun hvz =>
    (mem_filter.mp hv).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hvz.symm⟩
  have hBound := hInd (insert v C) (insert_subset (mem_filter.mp hv).1 (filter_subset _ _))
    (indep_insert_of_misses hIndependent hMiss)
  rw [card_insert_of_notMem hvC, hc] at hBound
  omega

private theorem safe_three_of_unique_pair {x y z : Fin 67}
    (hxy : ¬ Bare G x y) (hxz : ¬ Bare G x z) (hyz : ¬ Bare G y z)
    (hCommon : ¬ (G.Adj x z ∧ G.Adj y z)) : Safe G {x, y, z} := by
  classical
  have hOne : G.IsIndepSet ({z} : Finset (Fin 67)) := by
    intro u hu v hv hne
    simp only [mem_coe, mem_singleton] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  have hPair : Safe G ({y, z} : Finset (Fin 67)) := safe_insert (safe_of_independent hOne)
    (by intro w hw; simp only [mem_singleton] at hw; exact hw.symm ▸ hyz)
    (by rintro u hu v hv ⟨_, _, huv⟩; simp only [mem_singleton] at hu hv; exact huv.ne (hu.trans hv.symm))
  apply safe_insert hPair
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · rintro u hu v hv ⟨hxu, hxv, huv⟩
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.irrefl huv
    · exact hCommon ⟨hxv, huv⟩
    · exact hCommon ⟨hxu, huv.symm⟩
    · exact G.irrefl huv

theorem local_anchor_two_uniques_cross_cost_of_near_saturation {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (ha : a ∈ I)
    (hSize : (privateGroup (G := G) I a).card + I.card = 12)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let R := residue (G := G) I
    R.card - 5 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hyT : y ∈ T := ten_anchor_unique_is_untouched hy
  have hxy := two_uniques_adjacent hLocal ha hx hy hne
  have hNonbare : ¬ Bare G x y := fun h => h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hReverse : ¬ Bare G y x := fun h => h.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩
  have hInd (S : Finset (Fin 67)) (hS : S ⊆ T) (hIndep : G.IsIndepSet S) : S.card ≤ 2 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hS hIndep
    change P.card + S.card + I.card ≤ 14 at h
    change P.card + I.card = 12 at hSize
    omega
  have hA : A.card ≤ 1 := bare_class_le_one hInd hyT hxy hNonbare
  have hB : B.card ≤ 1 := bare_class_le_one hInd hxT hxy.symm hReverse
  have hCInd : G.IsIndepSet C := common_set_independent hG hxy
  have hC : C.card ≤ 2 := hInd C (filter_subset _ _) hCInd
  have hExtra : (A ∪ B ∪ C).card ≤ 3 := by
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    by_cases hFull : C.card = 2
    · have hAZ : A.card = 0 := no_bare_class_when_two_common hInd hxy ⟨hFull, hCInd⟩
      have hBZ : B.card = 0 := no_bare_class_when_two_common hInd hxy.symm (by
        have hSwap : T.filter (fun z => G.Adj y z ∧ G.Adj x z) = C := by ext z; simp [C, and_comm]
        rw [hSwap]
        exact ⟨hFull, hCInd⟩)
      omega
    · omega
  have hCover : T ⊆ ({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C) := by
    intro z hz
    by_contra hMiss
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hMiss
    obtain ⟨⟨hzx, hzy⟩, ⟨hNA, hNB⟩, hNC⟩ := hMiss
    have hxz : ¬ Bare G x z := fun h => hNA (mem_filter.mpr ⟨hz, h⟩)
    have hyz : ¬ Bare G y z := fun h => hNB (mem_filter.mpr ⟨hz, h⟩)
    have hCommon : ¬ (G.Adj x z ∧ G.Adj y z) := fun h => hNC (mem_filter.mpr ⟨hz, h⟩)
    let W : Finset (Fin 67) := {x, y, z}
    have hWT : W ⊆ T := insert_subset hxT (insert_subset hyT (singleton_subset_iff.mpr hz))
    have hW := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl hWT
      (safe_three_of_unique_pair hNonbare hxz hyz hCommon) (by
        intro u hu v hv i hi
        rintro ⟨huv, hui, hvi⟩
        simp only [W, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hui
        · exact ordinary_unique_misses_retained hy i hi hui
        rcases hv with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hvi
        · exact ordinary_unique_misses_retained hy i hi hvi
        · exact G.irrefl huv)
    have hCard : W.card = 3 := by simp [W, hne, Ne.symm hzx, Ne.symm hzy]
    rw [hCard] at hW
    change P.card + I.card = 12 at hSize
    omega
  have hUpper := (card_le_card hCover).trans (card_union_le _ _)
  have hPair : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
  rw [hPair] at hUpper
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card - 5 ≤ crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_two_two_uniques_cross_cost {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I)
    (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let R := residue (G := G) I
    R.card - 5 ≤ crossContacts (G := G) I R a :=
  local_anchor_two_uniques_cross_cost_of_near_saturation hG hNo14 hI hLocal ha
    (by omega) hx hy hne

end Erdos151.Order67

end

/-! The maximum bare degree in the twelve-vertex 26-edge residue for the ten-anchor floor. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem independent_pair_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (h : ¬ G.Adj x y) : G.IsIndepSet ({x, y} : Finset V) := by
  intro a ha b hb _ hab
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl hab
  · exact h hab
  · exact h hab.symm
  · exact G.irrefl hab

theorem twelve_residue_bare_degree_le_two {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ T : Finset (Fin 12), G.IsIndepSet T → T.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) (x : Fin 12) : bareDegree G x ≤ 2 := by
  classical
  by_contra! hLarge
  let A := univ.filter (Bare G x)
  let S := univ \ insert x A
  let N := G.neighborFinset
  have hBare (v : Fin 12) (hv : v ∈ A) : Bare G x v := (mem_filter.mp hv).2
  have hxA : x ∉ A := fun hx => G.irrefl (hBare x hx).1
  have hAI : G.IsIndepSet A := by
    intro u hu v hv _ huv
    exact (hBare u hu).2 ⟨v, (hBare v hv).1.symm, huv.symm⟩
  have hACard : A.card = 3 := by
    have hUpper := hIndep A hAI
    change 2 < A.card at hLarge
    omega
  have hN : N x = A := by
    ext v
    rw [G.mem_neighborFinset]
    refine ⟨fun h => ?_, fun h => (hBare v h).1⟩
    by_contra hv
    have hMiss (u : Fin 12) (hu : u ∈ A) : ¬ G.Adj v u :=
      fun hvu => (hBare u hu).2 ⟨v, h.symm, hvu⟩
    have hI := indep_insert_of_misses hAI hMiss
    have hCard := hIndep (insert v A) hI
    rw [card_insert_of_notMem hv, hACard] at hCard
    omega
  have hXDegree : G.degree x = 3 := by
    rw [← G.card_neighborFinset_eq_degree]
    change (N x).card = 3
    rw [hN, hACard]
  have hSCard : S.card = 8 := by
    rw [show S = univ \ insert x A by rfl, card_sdiff, inter_univ, card_insert_of_notMem hxA, hACard]
    decide
  have hXMiss (z : Fin 12) (hz : z ∈ S) : ¬ G.Adj x z := by
    intro h
    have hMem : z ∈ N x := (G.mem_neighborFinset x z).mpr h
    exact (mem_sdiff.mp hz).2 (mem_insert_of_mem (hN ▸ hMem))
  have hXNot : x ∉ S := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hDIS : Disjoint S A := Finset.disjoint_left.mpr fun _ hz ha =>
    (mem_sdiff.mp hz).2 (mem_insert_of_mem ha)
  have hMeet (z : Fin 12) (hz : z ∈ S) : 1 ≤ (N z ∩ A).card := by
    by_contra! h
    have hNo (a : Fin 12) (ha : a ∈ A) : ¬ G.Adj z a := by
      intro hadj
      have hp : 0 < (N z ∩ A).card := card_pos.mpr
        ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr hadj, ha⟩⟩
      omega
    have hzA := Finset.disjoint_left.mp hDIS hz
    have hCard := hIndep (insert z A) (indep_insert_of_misses hAI hNo)
    rw [card_insert_of_notMem hzA, hACard] at hCard
    omega
  have hWithin (z : Fin 12) (hz : z ∈ S) : 4 ≤ (N z ∩ S).card := by
    let T := (S.erase z).filter fun v => ¬ G.Adj z v
    have hT : G.IsClique (T : Set (Fin 12)) := by
      intro u hu v hv hne
      by_contra huv
      obtain ⟨huErase, hzu⟩ := mem_filter.mp hu
      obtain ⟨hvErase, hzv⟩ := mem_filter.mp hv
      have hPair : G.IsIndepSet ({u, v} : Finset (Fin 12)) := independent_pair_of_not_adj huv
      have hTriple := indep_insert_of_misses (x := z) hPair (by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hzu
        · exact hzv)
      have hTripleS : insert z ({u, v} : Finset (Fin 12)) ⊆ S := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hz
        · exact mem_of_mem_erase huErase
        · exact mem_of_mem_erase hvErase
      have hSafe := indep_insert_of_misses (x := x) hTriple (fun a ha =>
        hXMiss a (hTripleS ha))
      have hCount := hIndep _ hSafe
      rw [card_insert_of_notMem (fun hx => hXNot (hTripleS hx))] at hCount
      simp [hne, (mem_erase.mp huErase).1.symm, (mem_erase.mp hvErase).1.symm] at hCount
    have hTCard : T.card ≤ 3 := by
      by_contra! hTooLarge
      obtain ⟨F, hFT, hFCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
      exact hClique F ⟨hT.subset hFT, hFCard⟩
    have hHits : (S.erase z).filter (G.Adj z) = N z ∩ S := by
      ext v
      simp only [mem_filter, mem_erase, mem_inter, N, G.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne.symm, h.2⟩, h.1⟩⟩
    have hCount := card_filter_add_card_filter_not (s := S.erase z) (G.Adj z)
    rw [hHits, card_erase_of_mem hz, hSCard] at hCount
    change (N z ∩ S).card + T.card = 7 at hCount
    omega
  have hCross : 8 ≤ ∑ z ∈ S, (N z ∩ A).card := by
    simpa [hSCard] using sum_le_sum (s := S) hMeet
  have hSDegree (z : Fin 12) (hz : z ∈ S) : 4 + (N z ∩ A).card ≤ G.degree z := by
    have hDis := hDIS.mono (inter_subset_right : N z ∩ S ⊆ S) (inter_subset_right : N z ∩ A ⊆ A)
    have hSub : (N z ∩ S) ∪ (N z ∩ A) ⊆ N z := union_subset inter_subset_left inter_subset_left
    have hBudget := card_le_card hSub
    rw [card_union_of_disjoint hDis] at hBudget
    have hCount : (N z).card = G.degree z := G.card_neighborFinset_eq_degree z
    have := hWithin z hz
    omega
  have hADegree (v : Fin 12) (hv : v ∈ A) : 1 + (N v ∩ S).card ≤ G.degree v := by
    have hSub : insert x (N v ∩ S) ⊆ N v :=
      insert_subset_iff.mpr ⟨(G.mem_neighborFinset v x).mpr (hBare v hv).1.symm, inter_subset_left⟩
    have hBudget := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => hXNot (mem_inter.mp hx).2)] at hBudget
    have hCount : (N v).card = G.degree v := G.card_neighborFinset_eq_degree v
    omega
  have hCrossEq : (∑ z ∈ S, (N z ∩ A).card) = ∑ v ∈ A, (N v ∩ S).card := by
    have hFilter (v : Fin 12) (T : Finset (Fin 12)) : N v ∩ T = T.filter (G.Adj v) := by
      ext w
      simp [N, and_comm]
    have hCount (v : Fin 12) (T : Finset (Fin 12)) :
        (N v ∩ T).card = ∑ w ∈ T, if G.Adj v w then (1 : Nat) else 0 := by
      rw [hFilter, card_eq_sum_ones, sum_filter]
    simp_rw [hCount]
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun z _ => by simp only [G.adj_comm z a]))
  have hSLower := sum_le_sum hSDegree
  have hALower := sum_le_sum hADegree
  rw [sum_add_distrib, sum_const, smul_eq_mul, hSCard] at hSLower
  rw [sum_add_distrib, sum_const, smul_eq_mul, hACard, ← hCrossEq] at hALower
  have hSplit := sum_sdiff (f := fun v => G.degree v) (subset_univ (insert x A))
  change (∑ v ∈ S, G.degree v) + (∑ v ∈ insert x A, G.degree v) = ∑ v, G.degree v at hSplit
  rw [sum_insert hxA, hXDegree, G.sum_degrees_eq_twice_card_edges, hEdges] at hSplit
  omega

end Erdos151.Order67

end

/-! Vertices incident to internally bare edges in a twelve-vertex residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

noncomputable def bareIncidentVertices (G : SimpleGraph (Fin 12)) : Finset (Fin 12) := by
  classical
  exact univ.filter fun x => ∃ y, Bare G x y

end Erdos151.Order67

end

/-! Relabeling a twelve-vertex residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

theorem bare_comap {m n : Nat} {G : SimpleGraph (Fin n)} {f : Fin m → Fin n} {v w : Fin m}
    (h : Bare G (f v) (f w)) : Bare (G.comap f) v w :=
  ⟨h.1, fun ⟨z, hzv, hzw⟩ => h.2 ⟨f z, hzv, hzw⟩⟩

end Erdos151.Order67

end

/-! Transfer the bare-degree bound to the actual twelve-vertex residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_twelve_ambient_bare_degree_le_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    {x : Fin 67} (hx : x ∈ residue (G := G) I) :
    ((residue (G := G) I).filter (Bare G x)).card ≤ 2 := by
  classical
  let R := residue (G := G) I
  let e : Fin 12 ≃ R := (Fintype.equivFinOfCardEq (by simpa [R] using hR)).symm
  let f : Fin 12 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hIso : B ≃g G.induce (R : Set (Fin 67)) := by
    change (G.induce (R : Set (Fin 67))).comap e ≃g G.induce (R : Set (Fin 67))
    exact Iso.comap e (G.induce (R : Set (Fin 67)))
  have hEdges' : B.edgeFinset.card = 26 := hIso.card_edgeFinset_eq.trans hEdges
  have hClique : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hInd (V : Finset (Fin 12)) (hV : B.IsIndepSet V) : V.card ≤ 3 := by
    have hMap : G.IsIndepSet (V.map f) := by
      intro v hv w hw hne hvw
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
      exact hV hi hj (fun h => hne (congrArg f h)) hvw
    have hSub : V.map f ⊆ R := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_map.mp hv
      exact (e i).property
    simpa only [card_map] using ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  let i := e.symm ⟨x, hx⟩
  have hIndex (v : Fin 67) (hv : v ∈ R) : f (e.symm ⟨v, hv⟩) = v := by
    change (e (e.symm ⟨v, hv⟩)).val = v
    simp
  have hi : f i = x := hIndex x hx
  let V := univ.filter fun j : Fin 12 => Bare G x (f j)
  have hV : V.map f = R.filter (Bare G x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(e j).property, (mem_filter.mp hj).2⟩
    · intro hy
      obtain ⟨hyR, hyBare⟩ := mem_filter.mp hy
      let j := e.symm ⟨y, hyR⟩
      have hj : f j = y := hIndex y hyR
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj.symm ▸ hyBare⟩, hj⟩
  have hSub : V ⊆ univ.filter (Bare B i) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, bare_comap (hi.symm ▸ (mem_filter.mp hj).2)⟩
  have hBound := twelve_residue_bare_degree_le_two hClique hInd hEdges' i
  change (univ.filter (Bare B i)).card ≤ 2 at hBound
  change (R.filter (Bare G x)).card ≤ 2
  rw [← hV, card_map]
  exact (card_le_card hSub).trans hBound

end Erdos151.Order67

end

/-! The unique vertices and their bare neighbors in the size-one tight residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_size_one_tight_untouched_size {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    (T.filter (Bare G x)).card = 2 ∧ T.card = 11 ∧ crossContacts (G := G) I R a = 1 := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 12 at hR
  change crossContacts (G := G) I R a ≤ 1 at hCost
  obtain ⟨hCard, _, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hCard
  have hTsub : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hBsub : B ⊆ R.filter (Bare G x) := filter_subset_filter _ hTsub
  have hB := (card_le_card hBsub).trans
    (ten_anchor_twelve_ambient_bare_degree_le_two hG hNo14 hI hSize hR hEdges (mem_filter.mp hx).1)
  have hPC : P.card = 1 := hOne
  have hWC : W.card ≤ 8 := card_le_eight_of_independent_two hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  change B.card = 2 ∧ T.card = 11 ∧ crossContacts (G := G) I R a = 1
  omega

open Classical in
private theorem common_neighbors_le_one_of_two_bare {I T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (hTR : T ⊆ residue (G := G) I)
    (hxy : G.Adj x y) (hTwo : (T.filter (Bare G x)).card = 2) :
    (T.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 1 := by
  classical
  let A := T.filter (Bare G x)
  let C := T.filter fun z => G.Adj x z ∧ G.Adj y z
  have hA : G.IsIndepSet A := bareNeighbors_independent G T x
  have hC : G.IsIndepSet C := common_set_independent hG hxy
  change C.card ≤ 1
  by_contra! hBig
  obtain ⟨V, hV, hVCard⟩ := exists_subset_card_eq (show 2 ≤ C.card by omega)
  have hMiss (u v : Fin 67) (hu : u ∈ A) (hv : v ∈ C) : ¬ G.Adj u v := fun h =>
    (mem_filter.mp hu).2.2 ⟨v, (mem_filter.mp hv).2.1.symm, h.symm⟩
  have hInd : G.IsIndepSet (A ∪ V : Finset (Fin 67)) := by
    intro u hu v hv hne huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact hA hu hv hne huv
    · exact hMiss u v hu (hV hv) huv
    · exact hMiss v u hv (hV hu) huv.symm
    · exact hC (hV hu) (hV hv) hne huv
  have hDis : Disjoint A V := Finset.disjoint_left.mpr (fun u hu hv =>
    (mem_filter.mp hu).2.2 ⟨y, hxy.symm, (mem_filter.mp (hV hv)).2.2⟩)
  have hSub : A ∪ V ⊆ residue (G := G) I := (union_subset
    (filter_subset _ _) (hV.trans (filter_subset _ _))).trans hTR
  have hc := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hInd
  change A.card = 2 at hTwo
  rw [card_union_of_disjoint hDis, hTwo, hVCard] at hc
  omega

open Classical in
theorem ten_anchor_size_one_two_uniques_tight_cost_absurd {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) : False := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let X : Finset (Fin 67) := {x, y}
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter fun z => G.Adj x z ∧ G.Adj y z
  let E := X ∪ (A ∪ B ∪ C)
  let W := T \ E
  obtain ⟨hA, hT, _⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCost hx
  obtain ⟨hB, _, _⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCost hy
  change A.card = 2 at hA
  change B.card = 2 at hB
  change T.card = 11 at hT
  have hxy : G.Adj x y := two_uniques_adjacent hLocal ha hx hy hne
  have hC : C.card ≤ 1 := common_neighbors_le_one_of_two_bare hG hNo14 hI hSize
    (fun _ hz => (mem_tenAnchorUntouched.mp hz).1) hxy hA
  have hX : X.card = 2 := by simp [X, hne]
  have hE : E.card ≤ 7 := by
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    have he := card_union_le X (A ∪ B ∪ C)
    change E.card ≤ 7
    change E.card ≤ X.card + (A ∪ B ∪ C).card at he
    omega
  have hWide : 4 ≤ W.card := by
    have hPartition := card_inter_add_card_sdiff T E
    have hInter : (T ∩ E).card ≤ E.card := card_le_card inter_subset_right
    change (T ∩ E).card + W.card = T.card at hPartition
    omega
  obtain ⟨u, hu, v, hv, huv, hMissing⟩ : ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hNoPair
    obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq hWide
    apply hG S ⟨?_, hFour⟩
    intro u hu v hv huv
    by_contra hMissing
    exact hNoPair ⟨u, hS hu, v, hS hv, huv, hMissing⟩
  let Y : Finset (Fin 67) := {u, v}
  have hY : Y.card = 2 := by simp [Y, huv]
  have hYW : Y ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
  have hXT : X ⊆ T := insert_subset (ten_anchor_unique_is_untouched hx)
    (singleton_subset_iff.mpr (ten_anchor_unique_is_untouched hy))
  have hYT : Y ⊆ T := hYW.trans sdiff_subset
  have hDis : Disjoint X Y := Finset.disjoint_left.mpr fun z hzX hzY =>
    (mem_sdiff.mp (hYW hzY)).2 (mem_union_left _ hzX)
  have hOutside (w : Fin 67) (hw : w ∈ Y) : w ∉ A ∧ w ∉ B ∧ w ∉ C := by
    have h := (mem_sdiff.mp (hYW hw)).2
    change w ∉ X ∪ (A ∪ B ∪ C) at h
    simp only [mem_union, not_or] at h
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  have hCommon (w : Fin 67) (hw : w ∈ Y) : ¬ (G.Adj x w ∧ G.Adj y w) := fun h =>
    (hOutside w hw).2.2 (mem_filter.mpr ⟨hYT hw, h⟩)
  have hIndY : G.IsIndepSet Y := by
    intro a ha b hb hne hab
    simp only [mem_coe, Y, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · exact hMissing hab
    · exact hMissing hab.symm
    · exact hne rfl
  have hSingleton (w : Fin 67) : G.IsIndepSet ({w} : Finset (Fin 67)) := by
    intro a ha b hb hne
    simp only [mem_coe, mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  have hNonbare : ¬ Bare G x y := fun h => h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hXSafe : Safe G X := by
    change Safe G (({x} : Finset (Fin 67)) ∪ {y})
    exact safe_union_of_independent (hSingleton x) (hSingleton y) (by
      intro u hu v hv
      simp only [mem_singleton] at hu hv
      subst u
      subst v
      exact hNonbare)
  have hSafe : Safe G (X ∪ Y) := by
    refine safe_union_of_no_cross_triangle hXSafe (safe_of_independent hIndY) ?_ ?_ ?_
    · intro z hz w hw hb
      simp only [X, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (hOutside w hw).1 (mem_filter.mpr ⟨hYT hw, hb⟩)
      · exact (hOutside w hw).2.1 (mem_filter.mpr ⟨hYT hw, hb⟩)
    · rintro z hz w hw t ht ⟨hzw, hzt, hwt⟩
      simp only [X, mem_insert, mem_singleton] at hz hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
      · exact G.irrefl hzw
      · exact hCommon t ht ⟨hzt, hwt⟩
      · exact hCommon t ht ⟨hwt, hzt⟩
      · exact G.irrefl hzw
    · rintro z hz w hw t ht ⟨hzw, _, _⟩
      exact hIndY hz hw hzw.ne hzw
  have hMiss (z : Fin 67) (hz : z ∈ X) (j : Fin 67) (hj : j ∈ I.erase a) : ¬ G.Adj z j := by
    simp only [X, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ordinary_unique_misses_retained hx j hj
    · exact ordinary_unique_misses_retained hy j hj
  have hCap := ten_anchor_untouched_safe_budget hNo14 hI hSize ha (P := P) Subset.rfl
    (union_subset hXT hYT) hSafe (by
      rintro z hz w hw j hj ⟨hzw, hzj, hwj⟩
      rcases mem_union.mp hz with hz | hz <;> rcases mem_union.mp hw with hw | hw
      · exact hMiss z hz j hj hzj
      · exact hMiss z hz j hj hzj
      · exact hMiss w hw j hj hwj
      · exact hIndY hz hw hzw.ne hzw)
  have hPC : P.card = 1 := hOne
  rw [card_union_of_disjoint hDis, hPC, hX, hY] at hCap
  omega

end Erdos151.Order67

end

/-! Exclude the tight twelve-vertex profile with one size-one private group. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_tight_size_one_profile_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hOther : ∀ j ∈ I.erase a, (privateGroup (G := G) I j).card = 3) : False := by
  classical
  let R := residue (G := G) I
  let q := fun j => (ordinaryUnique (G := G) I R j).card
  let cost := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let J := I.erase a
  change R.card = 12 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 26 at hEdges
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ j ∈ I, cost j) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ j ∈ I, q j at hOrdinary
  rw [hR] at hOrdinary
  have hEach (j : Fin 67) (hj : j ∈ J) : 9 + q j ≤ cost j := by
    have hjI := mem_of_mem_erase hj
    have hThree := hOther j hj
    have hQ := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize hjI (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + (privateGroup (G := G) I j).card + q j ≤ 4 at hQ
    rw [card_empty, zero_add, hThree] at hQ
    have hC := ten_anchor_size_three_cross_cost hG hNo14 hI hSize hjI hThree
    change R.card - (if q j = 0 then 3 else 2) ≤ cost j at hC
    rw [hR] at hC
    split at hC <;> omega
  have hJ : J.card = 9 := by simp [J, card_erase_of_mem ha, hSize]
  have hC := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hJ] at hC
  have hSplitQ : (∑ j ∈ J, q j) + q a = ∑ j ∈ I, q j := sum_erase_add _ _ ha
  have hSplitC : (∑ j ∈ J, cost j) + cost a = ∑ j ∈ I, cost j := sum_erase_add _ _ ha
  have hNeeded : cost a + 1 ≤ q a := by omega
  have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hCOne : cost a ≤ 1 := by omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
  obtain ⟨_, _, hCostEq⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCOne hx
  change cost a = 1 at hCostEq
  obtain ⟨u, hu, v, hv, hneq⟩ := one_lt_card.mp (show 1 < q a by omega)
  exact ten_anchor_size_one_two_uniques_tight_cost_absurd hG hNo14 hI hLocal hSize ha hR hEdges hOne hCOne hu hv hneq

end Erdos151.Order67

end

/-! The cross costs of size-one and saturated private groups at ten anchors. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem ten_anchor_size_one_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    R.card - 12 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 4 at hB
  have hPC : P.card = 1 := hOne
  have hWC : W.card ≤ 8 := card_le_eight_of_independent_two hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 12 ≤ crossContacts (G := G) I R a
  omega

open Classical in
theorem local_anchor_saturated_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (ha : a ∈ I) (hSaturated : (privateGroup (G := G) I a).card + I.card = 14) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) ∧
      R.card ≤ crossContacts (G := G) I R a ∧
      2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let neighbors := fun x => P.filter (G.Adj x)
  let fiber := fun p : Fin 67 => R.filter (fun x => neighbors x = {p})
  have hP : P.card + I.card = 14 := hSaturated
  have hPos (x : Fin 67) (hx : x ∈ R) : 1 ≤ (neighbors x).card := by
    by_contra! hNone
    have hEmpty : neighbors x = ∅ := card_eq_zero.mp (by omega)
    have hxT : x ∈ tenAnchorUntouched G I P := mem_tenAnchorUntouched.mpr ⟨hx, fun p hp hxp => by
      have h := mem_filter.mpr ⟨hp, hxp⟩
      change p ∈ neighbors x at h
      simp [hEmpty] at h⟩
    have hInd : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    have h := local_anchor_untouched_independent_budget hNo14 hI ha (P := P) Subset.rfl
      (singleton_subset_iff.mpr hxT) hInd
    rw [card_singleton] at h
    omega
  have hFiber (p : Fin 67) (hp : p ∈ P) : G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2 := by
    have hCl : G.IsClique (fiber p : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMissing
      have hT (u : Fin 67) (hu : u ∈ fiber p) : u ∈ tenAnchorUntouched G I (P.erase p) := by
        obtain ⟨huR, huEq⟩ := mem_filter.mp hu
        refine mem_tenAnchorUntouched.mpr ⟨huR, fun v hv huv => ?_⟩
        have hmem : v ∈ neighbors u := mem_filter.mpr ⟨mem_of_mem_erase hv, huv⟩
        exact (mem_erase.mp hv).1 (by simpa only [huEq, mem_singleton] using hmem)
      have hInd : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro u hu v hv hNe huv
        simp only [mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hNe rfl
        · exact hMissing huv
        · exact hMissing huv.symm
        · exact hNe rfl
      have h := local_anchor_untouched_independent_budget hNo14 hI ha (erase_subset _ _)
        (insert_subset (hT x hx) (singleton_subset_iff.mpr (hT y hy))) hInd
      have hPositive : 0 < P.card := card_pos.mpr ⟨p, hp⟩
      rw [card_erase_of_mem hp, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at h
      omega
    refine ⟨hCl, ?_⟩
    by_contra! hBig
    obtain ⟨K, hK, hc⟩ := exists_subset_card_eq (show 3 ≤ (fiber p).card by omega)
    have hTri : G.IsNClique 3 K := ⟨hCl.subset hK, hc⟩
    apply hG _ (hTri.insert (a := p) ?_)
    intro x hx
    have hm : p ∈ neighbors x := by rw [(mem_filter.mp (hK hx)).2]; simp
    exact (mem_filter.mp hm).2.symm
  let S := R.filter fun x => (neighbors x).card = 1
  have hCover : P.biUnion fiber = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hxp⟩ := mem_biUnion.mp hx
      obtain ⟨hxR, hxEq⟩ := mem_filter.mp hxp
      exact mem_filter.mpr ⟨hxR, by simp [hxEq]⟩
    · intro hx
      obtain ⟨hxR, hxOne⟩ := mem_filter.mp hx
      obtain ⟨p, hEq⟩ := card_eq_one.mp hxOne
      have hp : p ∈ neighbors x := by rw [hEq]; simp
      exact mem_biUnion.mpr ⟨p, (mem_filter.mp hp).1, mem_filter.mpr ⟨hxR, hEq⟩⟩
  have hDis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p _ q _ hn
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact hn (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hScard : S.card = ∑ p ∈ P, (fiber p).card :=
    (congrArg card hCover).symm.trans (card_biUnion hDis)
  have hSum₁ : R.card ≤ crossContacts (G := G) I R a := by simpa [crossContacts, R, neighbors, P] using sum_le_sum hPos
  have hSum₂ : 2 * R.card ≤ crossContacts (G := G) I R a + S.card := by
    have hSsum : S.card = ∑ x ∈ R, if (neighbors x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp [S]
    rw [hSsum]
    change 2 * R.card ≤ (∑ x ∈ R, (neighbors x).card) + _
    rw [← sum_add_distrib]
    have h2 : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← h2]
    exact sum_le_sum fun x hx => by have := hPos x hx; split <;> omega
  exact ⟨hFiber, hSum₁, hScard ▸ hSum₂⟩

open Classical in
theorem ten_anchor_size_four_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hFour : (privateGroup (G := G) I a).card = 4) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) ∧
      R.card ≤ crossContacts (G := G) I R a ∧
      2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card :=
  local_anchor_saturated_cross_ledger hG hNo14 hI ha (by omega)

theorem ten_anchor_size_four_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hFour : (privateGroup (G := G) I a).card = 4) :
    let R := residue (G := G) I
    max R.card (2 * R.card - 8) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  obtain ⟨hFiber, hSum₁, hSum₂⟩ := ten_anchor_size_four_cross_ledger hG hNo14 hI hSize ha hFour
  change R.card ≤ crossContacts (G := G) I R a at hSum₁
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSum₂
  have h := sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hBound : (∑ p ∈ P, (fiber p).card) ≤ 8 := by simpa [P, hFour] using h
  change max R.card (2 * R.card - 8) ≤ crossContacts (G := G) I R a
  exact max_le hSum₁ (by omega)

end Erdos151.Order67

end

/-! Discharge the ten-anchor Ramsey input from R(3,4) ≤ 9. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem triangleFree_independentThree_le_eight14 {J : SimpleGraph (Fin 14)}
    {W : Finset (Fin 14)} (hTriangle : J.CliqueFreeOn (W : Set (Fin 14)) 3)
    (hSmall : ∀ T ⊆ W, J.IsIndepSet T → T.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 14 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (J.comap f).CliqueFree 3 := by
    intro T hT
    have hTJ := hT.map.mono (map_comap_le f J)
    apply hTriangle ?_ hTJ
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (J.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (J.comap f).IsIndepSet T := by simpa only [isClique_compl] using hT.1
    have hIndMap : J.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact ramseyThreeFourOnNine (J.comap f) hTriangle9 hNoFour

theorem ramseyThreeFiveOnFourteen : RamseyThreeFiveOnFourteen := by
  intro J hTriangle hNoFive
  classical
  have hMaxDegree (v : Fin 14) : J.degree v ≤ 4 := by
    rw [← J.card_neighborFinset_eq_degree]
    by_contra! hBig
    obtain ⟨T, hTN, hTCard⟩ := exists_subset_card_eq (show 5 ≤ (J.neighborFinset v).card by omega)
    have hIndependent : J.IsIndepSet T := by
      intro x hx y hy hne
      exact (J.isIndepSet_neighborSet_of_triangleFree hTriangle v)
        ((J.mem_neighborFinset _ _).mp (hTN hx))
        ((J.mem_neighborFinset _ _).mp (hTN hy)) hne
    have hClique : Jᶜ.IsNClique 5 T := ⟨by simpa only [isClique_compl] using hIndependent, hTCard⟩
    exact hNoFive T hClique
  let v : Fin 14 := 0
  let W := Jᶜ.neighborFinset v
  have hNine : 9 ≤ W.card := by
    change 9 ≤ (Jᶜ.neighborFinset v).card
    rw [Jᶜ.card_neighborFinset_eq_degree, J.degree_compl, Fintype.card_fin]
    have h := hMaxDegree v
    omega
  have hWithin : J.CliqueFreeOn (W : Set (Fin 14)) 3 := by
    intro T _ hT
    exact hTriangle T hT
  have hSmall : ∀ T ⊆ W, J.IsIndepSet T → T.card ≤ 3 := by
    intro T hTW hIndependent
    by_contra! hBig
    obtain ⟨U, hUT, hUCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    have hIndU : J.IsIndepSet U := hIndependent.mono (coe_subset.mpr hUT)
    have hCliqueU : Jᶜ.IsNClique 4 U := ⟨by simpa only [isClique_compl] using hIndU, hUCard⟩
    apply hNoFive _
    apply hCliqueU.insert (a := v)
    intro x hx
    exact (Jᶜ.mem_neighborFinset v x).mp (hTW (hUT hx))
  have hEight := triangleFree_independentThree_le_eight14 hWithin hSmall
  omega

theorem ten_anchor_conditioned_link_cap_unconditional {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67} (hClique : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap
      (TwelveAnchorFloor.privateGroup (G := G) I a).card
      (TwelveAnchorFloor.ordinaryUnique (G := G) I (TwelveAnchorFloor.residue (G := G) I) a).card :=
  ten_anchor_conditioned_link_cap ramseyThreeFiveOnFourteen hClique hNo14 hI hLocal hSize ha

end Erdos151.Order67

end

/-! Feed the actual ten-anchor link bounds into the profile arithmetic. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem conditioned_cap_list (p : Fin 5) (q : Nat) (hq : q ≤ 2) (hpq : p.val + q ≤ 4) :
    q < (tenAnchorConditionedLinks p).length ∧
      tenAnchorConditionedLinkCap p.val q = (tenAnchorConditionedLinks p)[q]?.getD 0 := by
  have hCases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  fin_cases p <;> rcases hCases with rfl | rfl | rfl <;>
    simp [tenAnchorConditionedLinks, tenAnchorConditionedLinkCap] at *

open Classical in
theorem ten_anchor_actual_conditioned_links {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) :
    ∀ a ∈ I,
      let caps := tenAnchorConditionedLinks (tenAnchorPrivateSize G I a)
      let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
      q < caps.length ∧ ((residue (G := G) I).filter (G.Adj a)).card ≤ caps[q]?.getD 0 := by
  classical
  intro a ha
  let P := privateGroup (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let p := tenAnchorPrivateSize G I a
  let q := U.card
  have hp : p.val = P.card := ten_anchor_private_size_eq hNo14 hI hSize ha
  have hq : q ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hpq : p.val + q ≤ 4 := by
    have hb := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha
      (empty_subset _) (by simp)
    change (∅ : Finset (Fin 67)).card + P.card + U.card ≤ 4 at hb
    simp only [card_empty, zero_add] at hb
    omega
  obtain ⟨hLength, hTable⟩ := conditioned_cap_list p q hq hpq
  have hCap := ten_anchor_conditioned_link_cap_unconditional hG hNo14 hI hLocal hSize ha
  change ((residue (G := G) I).filter (G.Adj a)).card ≤ tenAnchorConditionedLinkCap P.card q at hCap
  rw [← hp, hTable] at hCap
  exact ⟨hLength, hCap⟩

end Erdos151.Order67

end

/-! Compute every conditioned cross cost from the physical private groups. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem ten_anchor_actual_conditioned_cross {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) :
    ∀ a ∈ I,
      let R := residue (G := G) I
      let q := (ordinaryUnique (G := G) I R a).card
      tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a := by
  classical
  intro a ha
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let q := U.card
  change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a
  have hSizeEq := ten_anchor_private_size_eq hNo14 hI hSize ha
  generalize tenAnchorPrivateSize G I a = p at hSizeEq ⊢
  fin_cases p
  · simp [tenAnchorConditionedCost]
  · by_cases hQzero : q = 0
    · simp [tenAnchorConditionedCost, hQzero]
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card from Nat.pos_of_ne_zero hQzero)
      have hp : (privateGroup (G := G) I a).card = 1 := hSizeEq.symm
      simpa [tenAnchorConditionedCost, hQzero] using ten_anchor_size_one_unique_cross_cost hG hNo14 hI hSize ha hp hx
  · have hp : (privateGroup (G := G) I a).card = 2 := hSizeEq.symm
    have hQ : q ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    interval_cases hQa : q
    · simpa [tenAnchorConditionedCost] using ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha hp
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card from by change 0 < q; omega)
      simpa [tenAnchorConditionedCost] using ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha hp hx
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < U.card from by change 1 < q; omega)
      simpa [tenAnchorConditionedCost] using ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha hp hx hy hxy
  · have hp : (privateGroup (G := G) I a).card = 3 := hSizeEq.symm
    simpa [tenAnchorConditionedCost, q, U] using ten_anchor_size_three_cross_cost hG hNo14 hI hSize ha hp
  · have hp : (privateGroup (G := G) I a).card = 4 := hSizeEq.symm
    simpa [tenAnchorConditionedCost] using ten_anchor_size_four_cross_cost hG hNo14 hI hSize ha hp

open Classical in
theorem ten_anchor_actual_profiles_at_most_of_residue_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hEdges : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorTightProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) :=
  ten_anchor_actual_profiles_at_most_of_bounds hG hNo14 hI hLocal hSize hPack hEdges
    (ten_anchor_actual_conditioned_links hG hNo14 hI hLocal hSize)
    (ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize)

end Erdos151.Order67

end

/-! An untouched eight-set cannot fit in the ten-vertex residual rows. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem eight_degree_of_independent_two {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hV : Fintype.card V = 8)
    (hCl : B.CliqueFree 4) (hInd : ∀ S : Finset V, B.IsIndepSet S → S.card ≤ 2) (v : V) :
    4 ≤ B.degree v := by
  have hTri : Bᶜ.CliqueFree 3 := by
    intro S hS
    have hi : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hc := hInd S hi
    rw [hS.2] at hc
    omega
  have hNeigh : B.IsClique (Bᶜ.neighborFinset v : Set V) := by
    simpa only [← isClique_compl, compl_compl, coe_neighborFinset] using
      Bᶜ.isIndepSet_neighborSet_of_triangleFree hTri v
  have hBound : (Bᶜ.neighborFinset v).card ≤ 3 := by
    by_contra! hBig
    obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq (show 4 ≤ (Bᶜ.neighborFinset v).card by omega)
    exact hCl S ⟨hNeigh.subset hS, hFour⟩
  rw [Bᶜ.card_neighborFinset_eq_degree, B.degree_compl, hV] at hBound
  omega

theorem eight_dense_of_independent_two {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hV : Fintype.card V = 8)
    (hCl : B.CliqueFree 4) (hInd : ∀ S : Finset V, B.IsIndepSet S → S.card ≤ 2) :
    16 ≤ B.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => eight_degree_of_independent_two B hV hCl hInd v)
  rw [sum_const, smul_eq_mul, card_univ, hV, B.sum_degrees_eq_twice_card_edges] at h
  omega

open Classical in
theorem ten_anchor_size_two_small_residue_cross_cost {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hR : (residue (G := G) I).card = 10)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 15) :
    3 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 7 := by
    by_contra! hBig
    obtain ⟨W, hW, hEight⟩ := exists_subset_card_eq (show 8 ≤ T.card by omega)
    have hWR : W ⊆ R := hW.trans fun _ hz => (mem_tenAnchorUntouched.mp hz).1
    let J := G.induce (W : Set (Fin 67))
    let f : J ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
    have hInd (S : Finset W) (hS : J.IsIndepSet S) : S.card ≤ 2 := by
      let V := S.map f.toEmbedding
      have hV : G.IsIndepSet V := by
        intro x hx y hy hne hxy
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        exact hS hi hj (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
      have hVT : V ⊆ T := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact hW i.property
      simpa [V] using ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo V hVT hV
    have hFloor := eight_dense_of_independent_two J (by simpa using hEight) (hG.comap f.isContained) hInd
    let incl : J ↪g G.induce (R : Set (Fin 67)) := G.induceHomOfLE (Finset.coe_subset.mpr hWR)
    have hLe : J.edgeFinset.card ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card := by
      simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using Fintype.card_le_of_embedding incl.mapEdgeSet
    change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 15 at hEdges
    omega
  have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at h
  change R.card = 10 at hR
  change 3 ≤ crossContacts (G := G) I R a
  omega

end Erdos151.Order67

end

/-! Exclude the two ten-vertex ten-anchor residual profiles. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_order_ten_profiles_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 10)
    (hEdgeLower : 14 ≤ (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hEdgeUpper : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 15)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 4)
    (hTwo : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 4) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cost := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 10 at hR
  change 14 ≤ edges at hEdgeLower
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cost a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR] at hBudget
  change 2 * edges + ordinary + (∑ a ∈ I, cost a) ≤ 130 at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  have hCost (a : Fin 67) (ha : a ∈ I) : (if p a = 2 then 3 else 12) + q a ≤ cost a := by
    rcases hGroups a ha with hp | hp
    · change p a = 2 at hp
      rw [hp, if_pos rfl]
      have hBound : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
      interval_cases hq : q a
      · simpa using ten_anchor_size_two_small_residue_cross_cost hG hNo14 hI hSize ha hp hR hEdgeUpper
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
        have h := ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha hp hx
        change R.card - 6 ≤ cost a at h
        simpa [hR] using h
      · obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < q a by omega)
        have h := ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha hp hx hy hne
        change R.card - 5 ≤ cost a at h
        simpa [hR] using h
    · change p a = 4 at hp
      have hq := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
        (by simp [SimpleGraph.isIndepSet_iff])
      change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hq
      have hZero : q a = 0 := by simp [hp] at hq; omega
      have h := ten_anchor_size_four_cross_cost hG hNo14 hI hSize ha hp
      change max R.card (2 * R.card - 8) ≤ cost a at h
      simpa [hp, hZero, hR] using h
  have hOther : (I.filter fun a => p a ≠ 2).card = 6 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 2)
    change (I.filter fun a => p a = 2).card = 4 at hTwo
    rw [hTwo, hSize] at h
    change 4 + (I.filter fun a => p a ≠ 2).card = 10 at h
    omega
  have hTotal := sum_le_sum hCost
  rw [sum_add_distrib, sum_ite, sum_const, sum_const, hTwo, hOther] at hTotal
  simp only [smul_eq_mul] at hTotal
  omega

end Erdos151.Order67

end

/-! Convert numerical profile counts back into physical private-group sizes. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem ten_anchor_group_count_eq_physical {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (j : Fin 5) :
    tenAnchorGroupCount I (tenAnchorPrivateSize G I) j =
      (I.filter fun a => (privateGroup (G := G) I a).card = j.val).card := by
  unfold tenAnchorGroupCount
  congr 1
  ext a
  simp only [mem_filter, Fin.ext_iff]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, (ten_anchor_private_size_eq hNo14 hI hSize ha).symm.trans h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, (ten_anchor_private_size_eq hNo14 hI hSize ha).trans h⟩

theorem ten_anchor_group_size_from_nonzero_counts {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (allowed : Finset (Fin 5)) (hNonzero : ∀ j ∉ allowed, tenAnchorGroupCount I (tenAnchorPrivateSize G I) j = 0)
    {a : Fin 67} (ha : a ∈ I) : tenAnchorPrivateSize G I a ∈ allowed := by
  by_contra hNot
  have hCount := hNonzero _ hNot
  have hPos : 0 < tenAnchorGroupCount I (tenAnchorPrivateSize G I) (tenAnchorPrivateSize G I a) :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  omega

theorem ten_anchor_sum_private_size_weights {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (weight : Nat → Nat) :
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      weight 0 * c 0 + weight 1 * c 1 + weight 2 * c 2 + weight 3 * c 3 + weight 4 * c 4 := by
  have hSum : (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      ∑ a ∈ I, weight (tenAnchorPrivateSize G I a).val := by
    apply sum_congr rfl
    intro a ha
    rw [ten_anchor_private_size_eq hNo14 hI hSize ha]
  rw [hSum, ← sum_fiberwise' I (tenAnchorPrivateSize G I) (fun j => weight j.val)]
  simp [tenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

end Erdos151.Order67

end

/-! Equality in the twelve-vertex row with two size-two and eight size-three groups. -/
section
namespace Erdos151.Order67

open Finset

theorem ten_anchor_tight_cross_equalities {ι : Type*} (I : Finset ι) (size : ι → Nat)
    (unique cross : ι → Nat) {ordinary : Nat}
    (hSize : I.card = 10) (hTwo : (I.filter (fun a => size a = 2)).card = 2)
    (hOrdinary : 24 ≤ ordinary + ∑ a ∈ I, unique a)
    (hBudget : ordinary + ∑ a ∈ I, cross a ≤ 104)
    (hCross : ∀ a ∈ I, (if size a = 2 then 4 else 9) + unique a +
      (if size a = 2 ∧ 0 < unique a then 1 else 0) ≤ cross a) :
    ordinary + (∑ a ∈ I, unique a) = 24 ∧
      ∀ a ∈ I, cross a = (if size a = 2 then 4 else 9) + unique a ∧
        (size a = 2 → unique a = 0) := by
  let base := fun a => if size a = 2 then (4 : Nat) else 9
  have hThree : (I.filter (fun a => size a ≠ 2)).card = 8 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => size a = 2)
    rw [hTwo, hSize] at h
    change 2 + (I.filter (fun a => size a ≠ 2)).card = 10 at h
    omega
  have hBase : (∑ a ∈ I, base a) = 80 := by
    dsimp [base]
    rw [sum_ite, sum_const, sum_const, hTwo, hThree]
    decide +kernel
  have hLow (a : ι) (ha : a ∈ I) : base a + unique a ≤ cross a :=
    (Nat.le_add_right _ _).trans (hCross a ha)
  have hSum := sum_le_sum hLow
  rw [sum_add_distrib, hBase] at hSum
  have hOrdEq : ordinary + (∑ a ∈ I, unique a) = 24 := by omega
  have hCrossEq : (∑ a ∈ I, (base a + unique a)) = (∑ a ∈ I, cross a) := by
    rw [sum_add_distrib, hBase]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hLow).mp hCrossEq
  refine ⟨hOrdEq, fun a ha => ⟨(hPoint a ha).symm, fun hs => ?_⟩⟩
  have h := hCross a ha
  rw [← hPoint a ha] at h
  by_contra! hUnique
  simp [base, hs, Nat.pos_of_ne_zero hUnique] at h

end Erdos151.Order67

end

/-! Size-three links at equality in the twelve-vertex ten-anchor residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem ten_anchor_size_three_untouched_pair {I : Finset (Fin 67)} {a x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3)
    (hx : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hy : y ∈ tenAnchorUntouched G I (privateGroup (G := G) I a)) (hne : x ≠ y) :
    Bare G x y ∨ ∃ i ∈ I.erase a, G.Adj x i ∧ G.Adj y i := by
  classical
  by_cases hBare : Bare G x y
  · exact Or.inl hBare
  right
  by_contra hCommon
  obtain ⟨hxR, hxP⟩ := mem_tenAnchorUntouched.mp hx
  obtain ⟨hyR, hyP⟩ := mem_tenAnchorUntouched.mp hy
  have hOut (v : Fin 67) (hv : v ∈ residue (G := G) I) :
      v ∉ I ∪ privateGroup (G := G) I a := by
    intro h
    exact (mem_union.mp h).elim (mem_residue.mp hv).1
      (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hv)
  exact near_saturated_pair_absurd hNo14 ha (by omega : (privateGroup (G := G) I a).card = 13 - I.card)
    (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a) privateGroup_pair_compatible
    (hOut x hxR) (hOut y hyR) hne hxP hyP
    (fun j hj => residue_misses_anchors hxR j (mem_of_mem_erase hj))
    (fun j hj => residue_misses_anchors hyR j (mem_of_mem_erase hj)) hBare
    (fun _ j hj h => hCommon ⟨j, hj, h⟩)

open Classical in
theorem ten_anchor_size_three_link_subset_untouched {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    R.filter (G.Adj a) ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  dsimp only
  intro x hx
  obtain ⟨hxR, hax⟩ := mem_filter.mp hx
  refine mem_tenAnchorUntouched.mpr ⟨hxR, fun p hp hxp => ?_⟩
  exact (privateGroup_bare hp).2 ⟨x, hax.symm, hxp⟩

open Classical in
theorem ten_anchor_size_three_tight_link_le_one {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3)
    (hR : (residue (G := G) I).card = 12)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 9)
    (hOrdinary : ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2) :
    ((residue (G := G) I).filter (G.Adj a)).card ≤ 1 := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let L := R.filter (G.Adj a)
  have hTCl : G.IsClique (T : Set (Fin 67)) := ten_anchor_size_three_untouched_clique hNo14 hI hSize ha hThree
  have hTge := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hTge
  have hCR : crossContacts (G := G) I R a = 9 := hCross
  have hRR : R.card = 12 := hR
  have hTL : 3 ≤ T.card := by omega
  change L.card ≤ 1
  by_contra! hBig
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hBig
  have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hx
  have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hy
  have hOutside : ¬ T ⊆ ({x, y} : Finset (Fin 67)) := by
    intro h
    have hc := card_le_card h
    rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hxy]] at hc
    omega
  obtain ⟨z, hzT, hzNot⟩ := not_subset.mp hOutside
  have hzx : z ≠ x := fun h => hzNot (by simp [h])
  have hzy : z ≠ y := fun h => hzNot (by simp [h])
  have hxy' := hTCl hxT hyT hxy
  have hxz' := hTCl hxT hzT hzx.symm
  have hyz' := hTCl hyT hzT hzy.symm
  obtain ⟨j, hj, hxj, hyj⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hyT hxy).resolve_left
    (fun h => h.2 ⟨z, hxz'.symm, hyz'.symm⟩)
  obtain ⟨k, hk, hxk, hzk⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hzT hzx.symm).resolve_left
    (fun h => h.2 ⟨y, hxy'.symm, hyz'⟩)
  have hPair : ({a, j} : Finset (Fin 67)) ⊆ ordinaryNeighbors (G := G) I x := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_ordinaryNeighbors.mpr ⟨ha, (mem_filter.mp hx).2.symm⟩
    · exact mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hj, hxj⟩
  have hxN := eq_of_subset_of_card_le hPair (by
    rw [show ({a, j} : Finset (Fin 67)).card = 2 by simp [(mem_erase.mp hj).1.symm]]
    exact hOrdinary x (mem_filter.mp hx).1)
  have hkN := mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hk, hxk⟩
  rw [← hxN, mem_insert, mem_singleton] at hkN
  have hkj : k = j := hkN.resolve_left (mem_erase.mp hk).1
  have hTriangle : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy', hxz', hyz', rfl⟩
  apply hG _ (hTriangle.insert (a := j) ?_)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hxj.symm
  · exact hyj.symm
  · exact hkj ▸ hzk.symm

theorem ten_anchor_size_three_tight_unique_has_bare_partner {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3)
    (hR : (residue (G := G) I).card = 12)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 10)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    ∃ y ∈ residue (G := G) I, Bare G x y := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hT := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hT
  change R.card = 12 at hR
  change crossContacts (G := G) I R a = 10 at hCross
  have hOutside : ¬ T ⊆ {x} := by
    intro h
    have hc := card_le_card h
    rw [card_singleton] at hc
    omega
  obtain ⟨y, hy, hNot⟩ := not_subset.mp hOutside
  have hxy : x ≠ y := fun h => hNot (by simp [h])
  refine ⟨y, (mem_tenAnchorUntouched.mp hy).1, ?_⟩
  exact (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hy hxy).resolve_right
    (fun ⟨i, hi, hxi, _⟩ => ordinary_unique_misses_retained hx i hi hxi)

theorem ten_anchor_exact_ordinary_contacts_le_two {I : Finset (Fin 67)}
    (hLocal : OrdinaryLocal G I)
    (hExact : let R := residue (G := G) I
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card) :
    ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2 := by
  classical
  let R := residue (G := G) I
  let degree := fun x => (ordinaryNeighbors (G := G) I x).card
  let count := fun x => degree x + if degree x = 1 then 1 else 0
  have hUnique : (R.filter fun x => degree x = 1).card = ∑ x ∈ R, if degree x = 1 then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  have hSum : (∑ x ∈ R, count x) = ∑ _x ∈ R, (2 : Nat) := by
    change (∑ x ∈ R, degree x) + (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card at hExact
    rw [ordinaryUnique_card_sum] at hExact
    change (∑ x ∈ R, degree x) + (R.filter fun x => degree x = 1).card = 2 * R.card at hExact
    rw [hUnique] at hExact
    simpa [count, sum_add_distrib, Nat.mul_comm] using hExact
  have hLow (x : Fin 67) (hx : x ∈ R) : 2 ≤ count x := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hPos : 0 < degree x := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    dsimp [count]
    split <;> omega
  intro x hx
  have hc := (sum_eq_sum_iff_of_le hLow).mp hSum.symm x hx
  change degree x ≤ 2
  exact (Nat.le_add_right _ _).trans_eq hc.symm

end Erdos151.Order67

end

/-! Apply the twelve-vertex residue refutations to an actual ambient residue. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

abbrev TenResidueBareBound : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ V : Finset (Fin 12), B.IsIndepSet V → V.card ≤ 3) →
    B.edgeFinset.card = 26 → (bareIncidentVertices B).card ≤ 5

open Classical in
theorem ten_anchor_twelve_residue_excluded_of_bare_bound
    {G : SimpleGraph (Fin 67)} {I U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hU : U ⊆ residue (G := G) I) (hMany : 6 ≤ U.card)
    (hBare : ∀ x ∈ U, ∃ y ∈ residue (G := G) I, Bare G x y)
    (hBound : TenResidueBareBound) : False := by
  classical
  let R := residue (G := G) I
  let e : Fin 12 ≃ R := (Fintype.equivFinOfCardEq (by simpa [R] using hR)).symm
  let f : Fin 12 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hIso : B ≃g G.induce (R : Set (Fin 67)) := by
    change (G.induce (R : Set (Fin 67))).comap e ≃g G.induce (R : Set (Fin 67))
    exact Iso.comap e (G.induce (R : Set (Fin 67)))
  have hEdges' : B.edgeFinset.card = 26 := hIso.card_edgeFinset_eq.trans hEdges
  have hClique : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hInd (V : Finset (Fin 12)) (hV : B.IsIndepSet V) : V.card ≤ 3 := by
    have hMap : G.IsIndepSet (V.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hV hi hj (fun h => hne (congrArg f h)) hxy
    have hSub : V.map f ⊆ R := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    simpa only [card_map] using ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  have hIndex (v : Fin 67) (hv : v ∈ R) : f (e.symm ⟨v, hv⟩) = v := by
    change (e (e.symm ⟨v, hv⟩)).val = v
    simp
  let S := univ.filter fun i : Fin 12 => f i ∈ U
  have hS : S.map f = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x, hU hx⟩
      have he : f i = x := hIndex x (hU hx)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hx⟩, he⟩
  have hSub : S ⊆ bareIncidentVertices B := by
    intro i hi
    obtain ⟨y, hy, hb⟩ := hBare (f i) (mem_filter.mp hi).2
    let j := e.symm ⟨y, hy⟩
    have he : f j = y := hIndex y hy
    exact mem_filter.mpr ⟨mem_univ _, j, bare_comap (he.symm ▸ hb)⟩
  have hCard : S.card = U.card := (card_map f).symm.trans (congrArg card hS)
  have hUpper := hBound B hClique hInd hEdges'
  have hLower := card_le_card hSub
  omega

end Erdos151.Order67

end

/-! Exclude the twelve-vertex ten-anchor row with two size-two and eight size-three groups. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_tight_case_excluded_of_bare_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 3)
    (hTwo : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 2)
    (hBound : TenResidueBareBound) : False := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := ordinaryUnique (G := G) I R
  let p := fun a => (P a).card
  let q := fun a => (Q a).card
  let C := crossContacts (G := G) I R
  let D := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change R.card = 12 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 26 at hEdges
  have hLower := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ D + ∑ a ∈ I, q a at hLower
  rw [hR] at hLower
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget : D + (∑ a ∈ I, C a) ≤ 104 := by
    have h := residue_degree_budget_counting (I := I) hDegree
    change (∑ x ∈ R, (R.filter (G.Adj x)).card) + D + (∑ a ∈ I, C a) ≤ 13 * R.card at h
    rw [residue_internal_degree_sum, hR, hEdges] at h
    omega
  have hQThree (a : Fin 67) (ha : a ∈ I) (hp : p a = 3) : q a ≤ 1 := by
    have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
    simp only [card_empty, zero_add] at h
    omega
  have hCost (a : Fin 67) (ha : a ∈ I) : (if p a = 2 then 4 else 9) + q a +
      (if p a = 2 ∧ 0 < q a then 1 else 0) ≤ C a := by
    rcases hGroups a ha with h2 | h3
    · change p a = 2 at h2
      rw [h2]
      have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
      interval_cases hQa : q a
      · have hc := ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha h2
        change R.card - 8 ≤ C a at hc
        simpa [hR] using hc
      · have hPos : 0 < (Q a).card := by change 0 < q a; omega
        obtain ⟨x, hx⟩ := card_pos.mp hPos
        have hc := ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha h2 hx
        change R.card - 6 ≤ C a at hc
        simpa [hR] using hc
      · have hMany : 1 < (Q a).card := by change 1 < q a; omega
        obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hMany
        have hc := ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha h2 hx hy hne
        change R.card - 5 ≤ C a at hc
        simpa [hR] using hc
    · change p a = 3 at h3
      have hQ := hQThree a ha h3
      have hc := ten_anchor_size_three_cross_cost hG hNo14 hI hSize ha h3
      change R.card - (if q a = 0 then 3 else 2) ≤ C a at hc
      rw [h3]
      interval_cases hQa : q a <;> simpa [hR, hQa] using hc
  obtain ⟨hOrdEq, hEach⟩ := ten_anchor_tight_cross_equalities I p q C hSize hTwo (by omega : 24 ≤ D + ∑ a ∈ I, q a)
    hBudget hCost
  have hEachOrd := ten_anchor_exact_ordinary_contacts_le_two hLocal (by
    change D + (∑ a ∈ I, q a) = 2 * R.card
    rw [hR]
    exact hOrdEq)
  have hLink (a : Fin 67) (ha : a ∈ I) : (R.filter (G.Adj a)).card ≤ if p a = 2 then 5 else 1 := by
    rcases hGroups a ha with h2 | h3
    · change p a = 2 at h2
      have hQzero := (hEach a ha).2 h2
      have h := ten_anchor_link_le_unique_add_five hG hNo14 hI hSize ha (by change 2 ≤ p a + q a; omega)
      change (R.filter (G.Adj a)).card ≤ q a + 5 at h
      simpa [h2, hQzero] using h
    · change p a = 3 at h3
      rw [h3]
      by_cases hQzero : q a = 0
      · have hC := (hEach a ha).1
        have hC9 : C a = 9 := by simpa [h3, hQzero] using hC
        exact ten_anchor_size_three_tight_link_le_one hG hNo14 hI hSize ha h3 hR hC9 hEachOrd
      · have hQ := hQThree a ha h3
        have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
        change (R.filter (G.Adj a)).card ≤ q a at h
        simpa using h.trans hQ
  have hOther : (I.filter (fun a => p a ≠ 2)).card = 8 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 2)
    change (I.filter (fun a => p a = 2)).card = 2 at hTwo
    rw [hTwo, hSize] at h
    change 2 + (I.filter (fun a => p a ≠ 2)).card = 10 at h
    omega
  have hD : D ≤ 18 := by
    have hSum := sum_le_sum hLink
    change (I.filter (fun a => p a = 2)).card = 2 at hTwo
    rw [sum_ite, sum_const, sum_const, hTwo, hOther] at hSum
    rw [show D = ∑ a ∈ I, (R.filter (G.Adj a)).card from ten_anchor_sum_ordinary_links I R]
    exact hSum
  let U := R.filter fun x => (ordinaryNeighbors (G := G) I x).card = 1
  have hU : U ⊆ R := filter_subset _ _
  have hUCard : U.card = ∑ a ∈ I, q a := (ordinaryUnique_card_sum I R).symm
  have hSix : 6 ≤ U.card := by omega
  have hBare (x : Fin 67) (hx : x ∈ U) : ∃ y ∈ R, Bare G x y := by
    obtain ⟨hxR, hOne⟩ := mem_filter.mp hx
    obtain ⟨a, hA⟩ := card_eq_one.mp hOne
    have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hA]; simp
    have ha := (mem_ordinaryNeighbors.mp haN).1
    have hxQ : x ∈ Q a := mem_filter.mpr ⟨hxR, hA⟩
    have hQpos : 0 < q a := card_pos.mpr ⟨x, hxQ⟩
    have hp3 : p a = 3 := (hGroups a ha).resolve_left (fun h => (Nat.ne_of_gt hQpos) ((hEach a ha).2 h))
    have hC10 : C a = 10 := by
      have hQ := hQThree a ha hp3
      have hC := (hEach a ha).1
      rw [hp3, if_neg (by decide : (3 : Nat) ≠ 2)] at hC
      omega
    exact ten_anchor_size_three_tight_unique_has_bare_partner hNo14 hI hSize ha hp3 hR hC10 hxQ
  exact ten_anchor_twelve_residue_excluded_of_bare_bound hG hNo14 hI hSize hR hEdges
    hU hSix hBare hBound

end Erdos151.Order67

end

/-! The remaining order-nine and order-eleven profiles at ten-anchor budget sixty-two. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def TenAnchorNineOrElevenProfile (z e c0 c1 c2 c3 c4 : Nat) : Prop :=
  (z = 9 ∧ e = 9 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 8) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 3 ∧ c3 = 4 ∧ c4 = 3) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 6 ∧ c4 = 2)

private theorem ten_anchor_only_size_pair {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (u v : Fin 5) (hZero : ∀ j ∉ ({u, v} : Finset (Fin 5)), tenAnchorGroupCount I (tenAnchorPrivateSize G I) j = 0)
    {a : Fin 67} (ha : a ∈ I) :
    (privateGroup (G := G) I a).card = u.val ∨ (privateGroup (G := G) I a).card = v.val := by
  have h := ten_anchor_group_size_from_nonzero_counts {u, v} hZero ha
  simp only [mem_insert, mem_singleton] at h
  rw [← ten_anchor_private_size_eq hNo14 hI hSize ha]
  exact h.imp (congrArg Fin.val) (congrArg Fin.val)

open Classical in
theorem ten_anchor_remaining_profiles_of_bare_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hBound : TenResidueBareBound) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorNineOrElevenProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) := by
  classical
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let p := fun a => (privateGroup (G := G) I a).card
  obtain ⟨hExact, hProfile⟩ := ten_anchor_actual_profiles_at_most_of_residue_density hG hNo14 hI hLocal hSize hPack hDensity
  refine ⟨hExact, ?_⟩
  change TenAnchorTightProfile R.card e (c 0) (c 1) (c 2) (c 3) (c 4) at hProfile
  unfold TenAnchorTightProfile at hProfile
  rcases hProfile with h9 | h10 | h11a | h11b | h12a | h12b
  · exact Or.inl h9
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h10
    have hOnly : ∀ j ∉ ({2, 4} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact h3
      · exact (hj (by decide)).elim
    have hGroups (a : Fin 67) (ha : a ∈ I) : p a = 2 ∨ p a = 4 :=
      ten_anchor_only_size_pair hNo14 hI hSize 2 4 hOnly ha
    have hTwo : (I.filter fun a => p a = 2).card = 4 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm.trans h2
    exact (ten_anchor_order_ten_profiles_excluded hG hNo14 hI hLocal hSize hOrder
      (show 14 ≤ e by omega) (show e ≤ 15 by omega) hGroups hTwo).elim
  · exact Or.inr (Or.inl h11a)
  · exact Or.inr (Or.inr h11b)
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h12a
    have hOnly : ∀ j ∉ ({1, 3} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact (hj (by decide)).elim
      · exact h2
      · exact (hj (by decide)).elim
      · exact h4
    have hOne : (I.filter fun a => p a = 1).card = 1 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (1 : Fin 5)).symm.trans h1
    obtain ⟨a, hA⟩ := card_eq_one.mp hOne
    have ha : a ∈ I.filter (fun a => p a = 1) := by rw [hA]; simp
    have hOther (j : Fin 67) (hj : j ∈ I.erase a) : p j = 3 := by
      have hGroup : p j = 1 ∨ p j = 3 := ten_anchor_only_size_pair hNo14 hI hSize 1 3 hOnly (mem_of_mem_erase hj)
      exact hGroup.resolve_left (fun he => (mem_erase.mp hj).1 (by
        have hJ : j ∈ I.filter (fun a => p a = 1) := mem_filter.mpr ⟨mem_of_mem_erase hj, he⟩
        simpa only [hA, mem_singleton] using hJ))
    exact (ten_anchor_tight_size_one_profile_excluded hG hNo14 hI hLocal hSize hOrder hEdges
      (mem_filter.mp ha).1 (mem_filter.mp ha).2 hOther).elim
  · obtain ⟨hOrder, hEdges, h0, h1, h2, h3, h4⟩ := h12b
    have hOnly : ∀ j ∉ ({2, 3} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
      · exact h4
    have hGroups (a : Fin 67) (ha : a ∈ I) : p a = 2 ∨ p a = 3 :=
      ten_anchor_only_size_pair hNo14 hI hSize 2 3 hOnly ha
    have hTwo : (I.filter fun a => p a = 2).card = 2 :=
      (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm.trans h2
    exact (ten_anchor_tight_case_excluded_of_bare_bound hG hNo14 hI hLocal hSize hOrder hEdges
      hGroups hTwo hBound).elim

end Erdos151.Order67

end

/-! At nine vertices and nine edges, the residue is three disjoint triangles. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_residue_turan {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) :
    Nonempty ((G.induce (residue (G := G) I : Set (Fin 67)))ᶜ ≃g turanGraph 9 3) := by
  classical
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hRC : Fintype.card (R : Set (Fin 67)) = 9 := by simpa [R] using hR
  have hFree : Bᶜ.CliqueFree 4 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hMap : G.IsIndepSet (S.map f.toEmbedding) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hInd hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : S.map f.toEmbedding ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.property
    have hc := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
    rw [card_map, hS.2] at hc
    omega
  have hDegree (x : (R : Set (Fin 67))) : Bᶜ.degree x + B.degree x = 8 := by
    have h := B.degree_compl x
    have hle := B.degree_lt_card_verts x
    change Bᶜ.degree x = Fintype.card (R : Set (Fin 67)) - 1 - B.degree x at h
    change B.degree x < Fintype.card (R : Set (Fin 67)) at hle
    rw [hRC] at h hle
    omega
  have hCount : Bᶜ.edgeFinset.card = 27 := by
    have hSum : (∑ x : (R : Set (Fin 67)), (Bᶜ.degree x + B.degree x)) = 72 := by
      simp only [hDegree, sum_const, card_univ, smul_eq_mul, hRC]
    rw [sum_add_distrib, Bᶜ.sum_degrees_eq_twice_card_edges, B.sum_degrees_eq_twice_card_edges] at hSum
    change B.edgeFinset.card = 9 at hEdges
    omega
  have hMax : Bᶜ.IsTuranMaximal 3 := by
    refine ⟨hFree, ?_⟩
    intro H _ hH
    have h := CliqueFree.card_edgeFinset_le (r := 3) hH
    change H.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 - (Fintype.card (R : Set (Fin 67)) % 3) ^ 2) *
      (3 - 1)) / (2 * 3) + (Fintype.card (R : Set (Fin 67)) % 3).choose 2 at h
    rw [hRC] at h
    simpa [hCount] using h
  have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 3)).mp hMax
  change Nonempty (Bᶜ ≃g turanGraph (Fintype.card (R : Set (Fin 67))) 3) at h
  rw [hRC] at h
  exact h

end Erdos151.Order67

end

/-! A saturated private group cannot place four disjoint pairs in three triangles. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_saturated_cross_cost {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hFour : (privateGroup (G := G) I a).card = 4) :
    11 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  let B := G.induce (R : Set (Fin 67))
  change R.card = 9 at hR
  have hP : P.card = 4 := hFour
  obtain ⟨iso⟩ := ten_anchor_nine_residue_turan hNo14 hI hSize hR hEdges
  change Bᶜ ≃g turanGraph 9 3 at iso
  obtain ⟨hFiber, _, hSpend⟩ := ten_anchor_size_four_cross_ledger hG hNo14 hI hSize ha hFour
  change (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) at hFiber
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSpend
  change 11 ≤ crossContacts (G := G) I R a
  by_contra! hSmall
  have hUpper : (∑ p ∈ P, (fiber p).card) ≤ 8 := by
    simpa [hP] using sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hSum : (∑ p ∈ P, (fiber p).card) = ∑ _p ∈ P, (2 : Nat) := by
    rw [sum_const, smul_eq_mul, hP]
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun p hp => (hFiber p hp).2)).mp hSum
  have hFiberR (p : Fin 67) : fiber p ⊆ R := filter_subset _ _
  have hColor (p : Fin 67) (hp : p ∈ P) (x y : Fin 67) (hx : x ∈ fiber p) (hy : y ∈ fiber p) :
      (iso ⟨x, hFiberR p hx⟩).val % 3 = (iso ⟨y, hFiberR p hy⟩).val % 3 := by
    by_cases hxy : x = y
    · subst y
      rfl
    by_contra hDiff
    have hT : (turanGraph 9 3).Adj (iso ⟨x, hFiberR p hx⟩) (iso ⟨y, hFiberR p hy⟩) :=
      turanGraph_adj.mpr hDiff
    have hNeg := (B.compl_adj _ _).mp (iso.map_rel_iff.mp hT)
    exact hNeg.2 ((hFiber p hp).1 hx hy hxy)
  have hDis (p q : Fin 67) (hne : p ≠ q) : Disjoint (fiber p) (fiber q) :=
    Finset.disjoint_left.mpr fun _ hp hq => hne (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hNonempty (p : P) : (fiber p.val).Nonempty := card_pos.mp (by rw [hEach p.val p.property]; decide)
  let pick (p : P) := (hNonempty p).choose
  have hPick (p : P) : pick p ∈ fiber p.val := (hNonempty p).choose_spec
  let color (p : P) : Fin 3 := Fin.ofNat 3 (iso ⟨pick p, hFiberR p.val (hPick p)⟩).val
  have hClass (i : Fin 3) : Fintype.card {v : Fin 9 // v.val % 3 = i.val} = 3 := by
    revert i
    decide +kernel
  have hInj : Function.Injective color := by
    intro p q hEq
    by_contra hne
    have hval : p.val ≠ q.val := fun h => hne (Subtype.ext h)
    let U := fiber p.val ∪ fiber q.val
    have hU : U.card = 4 := by
      change (fiber p.val ∪ fiber q.val).card = 4
      rw [card_union_of_disjoint (hDis p.val q.val hval), hEach p.val p.property, hEach q.val q.property]
    have hUR : U ⊆ R := union_subset (hFiberR _) (hFiberR _)
    have hSame (u : U) : (iso ⟨u.val, hUR u.property⟩).val % 3 = (color p).val := by
      rcases mem_union.mp u.property with hu | hu
      · exact hColor p.val p.property u.val (pick p) hu (hPick p)
      · rw [hEq]
        exact hColor q.val q.property u.val (pick q) hu (hPick q)
    let toClass (u : U) : {v : Fin 9 // v.val % 3 = (color p).val} := ⟨iso ⟨u.val, hUR u.property⟩, hSame u⟩
    have hInjective : Function.Injective toClass := by
      intro u v he
      apply Subtype.ext
      have hUV : (⟨u.val, hUR u.property⟩ : (R : Set (Fin 67))) = ⟨v.val, hUR v.property⟩ :=
        iso.injective (congrArg Subtype.val he)
      exact congrArg (fun z : (R : Set (Fin 67)) => z.val) hUV
    have hc := Fintype.card_le_of_injective _ hInjective
    rw [Fintype.card_coe, hU, hClass] at hc
    omega
  have hc := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_coe, hP, Fintype.card_fin] at hc
  omega

end Erdos151.Order67

end

/-! Exclude the nine-vertex ten-anchor profile. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_profile_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 8) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun n : Nat => if n = 4 then 11 else if n = 2 then 1 else 0
  let uniqueCap := fun n : Nat => if n = 4 then 0 else 2
  change R.card = 9 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 9 at hEdges
  change c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 8 at hCounts
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  have hC (a : Fin 67) (ha : a ∈ I) : base (p a) ≤ cross a := by
    by_cases h4 : p a = 4
    · simpa [base, h4] using ten_anchor_nine_saturated_cross_cost hG hNo14 hI hSize ha hR hEdges h4
    by_cases h2 : p a = 2
    · have hc := ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha h2
      change R.card - 8 ≤ cross a at hc
      simpa [base, h4, h2, hR] using hc
    · simp [base, h4, h2]
  have hQ (a : Fin 67) (ha : a ∈ I) : q a ≤ uniqueCap (p a) := by
    by_cases h4 : p a = 4
    · have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha
        (empty_subset _) (by simp [SimpleGraph.isIndepSet_iff])
      change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
      simp [h4] at h
      simpa [uniqueCap, h4] using h
    · simpa [uniqueCap, h4] using ten_anchor_unique_le_two hG hLocal ha
  obtain ⟨h0, h1, h2, h3, h4⟩ := hCounts
  have hBase : (∑ a ∈ I, base (p a)) = 89 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4 = 89
    simp [base, h0, h1, h2, h3, h4]
  have hUnique : (∑ a ∈ I, uniqueCap (p a)) = 4 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize uniqueCap]
    change uniqueCap 0 * c 0 + uniqueCap 1 * c 1 + uniqueCap 2 * c 2 + uniqueCap 3 * c 3 + uniqueCap 4 * c 4 = 4
    simp [uniqueCap, h0, h1, h2, h3, h4]
  have hCross := sum_le_sum hC
  have hU := sum_le_sum hQ
  rw [hBase] at hCross
  rw [hUnique] at hU
  omega

end Erdos151.Order67

end

/-! A size-two group must attain its baseline in either eleven-vertex profile. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_has_baseline_size_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2))) :
    ∃ a ∈ I, (privateGroup (G := G) I a).card = 2 ∧
      crossContacts (G := G) I (residue (G := G) I) a = 3 := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun k : Nat => if k = 2 then 3 else if k = 3 then 8 else 14
  let extra := fun k : Nat => if k = 2 then 1 else 0
  change R.card = 11 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 19 at hEdges
  change c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) at hCounts
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  by_contra hNone
  have hCost (a : Fin 67) (ha : a ∈ I) : base (p a) + extra (p a) + q a ≤ cross a := by
    have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add] at hOcc
    have hCross := ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize a ha
    change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) (q a) ≤ cross a at hCross
    have hpcode : (tenAnchorPrivateSize G I a).val = p a := ten_anchor_private_size_eq hNo14 hI hSize ha
    rw [hR] at hCross
    rcases hGroups a ha with hp | hp | hp
    · change p a = 2 at hp
      have hStrict : cross a ≠ 3 := fun h => hNone ⟨a, ha, hp, h⟩
      interval_cases hqa : q a <;>
        simp [tenAnchorConditionedCost, hpcode, hp] at hCross <;>
        simp [base, extra, hp] <;> omega
    · change p a = 3 at hp
      by_cases hZero : q a = 0 <;>
        simp [tenAnchorConditionedCost, hpcode, hp, hZero] at hCross <;>
        simp [base, extra, hp] <;> omega
    · change p a = 4 at hp
      have hZero : q a = 0 := by omega
      simp [tenAnchorConditionedCost, hpcode, hp] at hCross
      simp [base, extra, hp, hZero]
      omega
  have hBase : 82 ≤ ∑ a ∈ I, base (p a) := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change 82 ≤ base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4
    obtain ⟨h0, h1, hTwo | hTwo⟩ := hCounts <;> obtain ⟨h2, h3, h4⟩ := hTwo <;>
      simp [base, h0, h1, h2, h3, h4]
  have hExtra : 2 ≤ ∑ a ∈ I, extra (p a) := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize extra]
    change 2 ≤ extra 0 * c 0 + extra 1 * c 1 + extra 2 * c 2 + extra 3 * c 3 + extra 4 * c 4
    obtain ⟨_, _, hTwo | hTwo⟩ := hCounts <;> simp [extra, hTwo.1]
  have h := sum_le_sum hCost
  rw [sum_add_distrib, sum_add_distrib] at h
  omega

end Erdos151.Order67

end

/-! The eleven-vertex tight residue splits into an eight-set and a triangle. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
private theorem nonadjacent_pair_crosses_eight {R T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hInd : ∀ S ⊆ R, G.IsIndepSet S → S.card ≤ 3)
    (hT : T ⊆ R) (hEight : T.card = 8) (hx : x ∈ R \ T) (hy : y ∈ R \ T)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    5 ≤ (T.filter (G.Adj x)).card + (T.filter (G.Adj y)).card := by
  classical
  let A := T.filter (G.Adj x)
  let B := T.filter (G.Adj y)
  let M := T.filter fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z
  have hMCl : G.IsClique (M : Set (Fin 67)) := by
    intro u hu v hv huv
    by_contra hMissing
    let X : Finset (Fin 67) := {x, y}
    let Y : Finset (Fin 67) := {u, v}
    have hXT : Disjoint X T := by
      apply Finset.disjoint_left.mpr
      intro w hw ht
      simp only [X, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_sdiff.mp hx).2 ht
      · exact (mem_sdiff.mp hy).2 ht
    obtain ⟨huT, hxu, hyu⟩ := mem_filter.mp hu
    obtain ⟨hvT, hxv, hyv⟩ := mem_filter.mp hv
    have hXR : X ⊆ R := insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)
    have hYT : Y ⊆ T := insert_subset huT (singleton_subset_iff.mpr hvT)
    have hIC : G.IsIndepSet (X ∪ Y : Finset (Fin 67)) := by
      intro a ha b hb hne' hab
      simp only [mem_coe, mem_union, X, Y, mem_insert, mem_singleton] at ha hb
      rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with (rfl | rfl) | (rfl | rfl) <;>
        first | exact hne' rfl | exact hxy hab | exact hxy hab.symm | exact hMissing hab |
          exact hMissing hab.symm | exact hxu hab | exact hxu hab.symm | exact hyu hab |
          exact hyu hab.symm | exact hxv hab | exact hxv hab.symm | exact hyv hab | exact hyv hab.symm
    have hCard := hInd _ (union_subset hXR (hYT.trans hT)) hIC
    rw [card_union_of_disjoint (hXT.mono_right hYT), show X.card = 2 by simp [X, hne],
      show Y.card = 2 by simp [Y, huv]] at hCard
    omega
  have hM : M.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨Q, hQ, hFour⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
    exact hG Q ⟨hMCl.subset hQ, hFour⟩
  have hCover : T ⊆ (A ∪ B) ∪ M := by
    intro w hw
    by_cases hA : G.Adj x w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hA⟩))
    by_cases hB : G.Adj y w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hB⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hw, hA, hB⟩)
  have hc₁ := (card_le_card hCover).trans (card_union_le (A ∪ B) M)
  have hc₂ := card_union_le A B
  change 5 ≤ A.card + B.card
  omega

open Classical in
theorem ten_anchor_eleven_residue_partition {I T : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hT : T ⊆ residue (G := G) I) (hEight : T.card = 8)
    (hIndT : ∀ V ⊆ T, G.IsIndepSet V → V.card ≤ 2) :
    let S := residue (G := G) I \ T
    S.card = 3 ∧ G.IsClique (S : Set (Fin 67)) ∧
      (∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) ∧ (G.induce (T : Set (Fin 67))).edgeFinset.card = 16 := by
  classical
  let R := residue (G := G) I
  let S := R \ T
  let J := G.induce (T : Set (Fin 67))
  let f : J ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hInd (V : Finset T) (hV : J.IsIndepSet V) : V.card ≤ 2 := by
    let W := V.map f.toEmbedding
    have hW : G.IsIndepSet W := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hV hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : W ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    simpa [W] using hIndT W hSub hW
  have hLower := eight_dense_of_independent_two J (by simpa using hEight) (hG.comap f.isContained) hInd
  have hPartition := residue_induced_edge_partition (G := G) hT
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = J.edgeFinset.card +
    (G.induce (S : Set (Fin 67))).edgeFinset.card + ∑ x ∈ S, (T.filter (G.Adj x)).card at hPartition
  rw [hEdges] at hPartition
  have hS : S.card = 3 := by simp [S, R, card_sdiff_of_subset hT, hR, hEight]
  have hClique : G.IsClique (S : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMissing
    have hc := nonadjacent_pair_crosses_eight hG
      (fun _ hv hvInd => ten_anchor_residue_independent_bound hNo14 hI hSize hv hvInd) hT hEight hx hy hne hMissing
    have hPair : (∑ v ∈ ({x, y} : Finset (Fin 67)), (T.filter (G.Adj v)).card) ≤
        ∑ v ∈ S, (T.filter (G.Adj v)).card :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hx (singleton_subset_iff.mpr hy)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hne] at hPair
    omega
  have hTriangleEdges : (G.induce (S : Set (Fin 67))).edgeFinset.card = 3 := by
    have h := residue_internal_degree_sum G S
    have hDegree (x : Fin 67) (hx : x ∈ S) : (S.filter (G.Adj x)).card = 2 := by
      have hSet : S.filter (G.Adj x) = S.erase x := by
        ext y
        exact ⟨fun hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩,
          fun hy => mem_filter.mpr ⟨(mem_erase.mp hy).2, hClique hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩⟩
      rw [hSet, card_erase_of_mem hx, hS]
    rw [sum_congr rfl hDegree, sum_const, smul_eq_mul, hS] at h
    omega
  have hZero : (∑ x ∈ S, (T.filter (G.Adj x)).card) = 0 := by omega
  refine ⟨hS, hClique, ?_, by change J.edgeFinset.card = 16; omega⟩
  intro x hx y hy hxy
  have hPos : 0 < (T.filter (G.Adj x)).card := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  have hTotal := single_le_sum (fun v _ => Nat.zero_le ((T.filter (G.Adj v)).card)) hx
  change (T.filter (G.Adj x)).card ≤ (∑ v ∈ S, (T.filter (G.Adj v)).card) at hTotal
  omega

end Erdos151.Order67

end

/-! At the baseline of a size-two group, every edge of the tight eleven-vertex residue is nonbare. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_eleven_baseline_geometry {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hTwo : (privateGroup (G := G) I a).card = 2)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 3) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    let S := R \ T
    T.card = 8 ∧ S.card = 3 ∧ G.IsClique (S : Set (Fin 67)) ∧
      (∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) ∧ ∀ x ∈ R, ∀ y ∈ R, ¬ Bare G x y := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let S := R \ T
  let K := G.induce (T : Set (Fin 67))
  let f : K ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hTsub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hAlpha := ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo
  change ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 2 at hAlpha
  have hSmall := card_le_eight_of_independent_two hG hAlpha
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 11 at hR
  change crossContacts (G := G) I R a = 3 at hCross
  have hEight : T.card = 8 := by omega
  obtain ⟨hS, hCl, hNoCross, hTedges⟩ := ten_anchor_eleven_residue_partition
    hG hNo14 hI hSize hR hEdges hTsub hEight hAlpha
  have hInd (V : Finset T) (hV : K.IsIndepSet V) : V.card ≤ 2 := by
    let W := V.map f.toEmbedding
    have hW : G.IsIndepSet W := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hV hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : W ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    simpa [W] using hAlpha W hSub hW
  have hMin (x : Fin 67) (hx : x ∈ T) : 4 ≤ (T.filter (G.Adj x)).card := by
    rw [← induced_degree_eq_card_filter G T ⟨x, hx⟩]
    exact eight_degree_of_independent_two K (by simpa using hEight) (hG.comap f.isContained) hInd ⟨x, hx⟩
  have hDegrees (x : Fin 67) (hx : x ∈ T) : (T.filter (G.Adj x)).card = 4 := by
    have hLedger := residue_internal_degree_sum G T
    have hConst : (∑ _y ∈ T, (4 : Nat)) = 2 * (G.induce (T : Set (Fin 67))).edgeFinset.card := by
      rw [sum_const, smul_eq_mul, hEight, hTedges]
    exact ((sum_eq_sum_iff_of_le hMin).mp (hConst.trans hLedger.symm) x hx).symm
  refine ⟨hEight, hS, hCl, hNoCross, ?_⟩
  intro x hx y hy hb
  by_cases hxT : x ∈ T
  · by_cases hyT : y ∈ T
    · let N := (T.filter (G.Adj x)).erase y
      have hN : N.card = 3 := by
        change ((T.filter (G.Adj x)).erase y).card = 3
        rw [card_erase_of_mem (mem_filter.mpr ⟨hyT, hb.1⟩), hDegrees x hxT]
      have hNmiss (u : Fin 67) (hu : u ∈ N) : ¬ G.Adj y u := fun h =>
        hb.2 ⟨u, (mem_filter.mp (mem_of_mem_erase hu)).2.symm, h.symm⟩
      have hNClique : G.IsClique (N : Set (Fin 67)) := by
        intro u hu v hv hne
        by_contra hMissing
        let W : Finset (Fin 67) := {y, u, v}
        have hWT : W ⊆ T := insert_subset hyT (insert_subset (mem_filter.mp (mem_of_mem_erase hu)).1
          (singleton_subset_iff.mpr (mem_filter.mp (mem_of_mem_erase hv)).1))
        have hWInd : G.IsIndepSet W := by
          intro i hi j hj hne' hij
          simp only [mem_coe, W, mem_insert, mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact hne' rfl | exact hMissing hij | exact hMissing hij.symm |
              exact hNmiss _ hu hij | exact hNmiss _ hu hij.symm | exact hNmiss _ hv hij | exact hNmiss _ hv hij.symm
        have hCard : W.card = 3 := by simp [W, hne, (mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]
        have hc := hAlpha W hWT hWInd
        rw [hCard] at hc
        omega
      have hTri : G.IsNClique 3 N := ⟨hNClique, hN⟩
      exact hG _ (hTri.insert (a := x) (fun u hu => (mem_filter.mp (mem_of_mem_erase hu)).2))
    · exact hNoCross y (mem_sdiff.mpr ⟨hy, hyT⟩) x hxT hb.1.symm
  · have hxS : x ∈ S := mem_sdiff.mpr ⟨hx, hxT⟩
    by_cases hyT : y ∈ T
    · exact hNoCross x hxS y hyT hb.1
    · have hyS : y ∈ S := mem_sdiff.mpr ⟨hy, hyT⟩
      have hNot : ¬ S ⊆ ({x, y} : Finset (Fin 67)) := by
        intro h
        have hc := card_le_card h
        rw [hS, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hb.1.ne]] at hc
        omega
      obtain ⟨z, hzS, hz⟩ := not_subset.mp hNot
      have hzx : z ≠ x := fun he => hz (by simp [he])
      have hzy : z ≠ y := fun he => hz (by simp [he])
      exact hb.2 ⟨z, hCl hzS hxS hzx, hCl hzS hyS hzy⟩

end Erdos151.Order67

end

/-! Nonbare residues raise the cross cost of an ordinary unique contact. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_eleven_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11)
    (hNoBare : ∀ v ∈ residue (G := G) I, ∀ w ∈ residue (G := G) I, ¬ Bare G v w)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    ((privateGroup (G := G) I a).card = 2 → 7 ≤ crossContacts (G := G) I (residue (G := G) I) a) ∧
    ((privateGroup (G := G) I a).card = 3 → 10 ≤ crossContacts (G := G) I (residue (G := G) I) a) := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hB : B.card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr (fun y hy => hNoBare x (mem_filter.mp hx).1 y
      (mem_tenAnchorUntouched.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2)
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 11 at hR
  obtain ⟨hCard, _, hWS⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hCard
  constructor
  · intro hP
    change P.card = 2 at hP
    have hc : W.card ≤ 3 := card_le_three_of_independent_one hG (fun U hu hU => by
      have h := hWS U hu hU
      change P.card + U.card ≤ 3 at h
      omega)
    change 7 ≤ crossContacts (G := G) I R a
    omega
  · intro hP
    change P.card = 3 at hP
    have hc : W.card = 0 := by
      by_contra! hNonempty
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
      have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
        intro u hu v hv hne
        simp only [mem_coe, mem_singleton] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have h := hWS {y} (singleton_subset_iff.mpr hy) hInd
      change P.card + ({y} : Finset (Fin 67)).card ≤ 3 at h
      simp [hP] at h
    change 10 ≤ crossContacts (G := G) I R a
    omega

end Erdos151.Order67

end

/-! The tight eleven-vertex budget leaves at most one ordinarily unique vertex. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_tight_ledger {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)))
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I, ¬ Bare G x y) :
    let R := residue (G := G) I
    let q := fun a => (ordinaryUnique (G := G) I R a).card
    (∀ a ∈ I, (privateGroup (G := G) I a).card = 2 → q a = 0 ∧ crossContacts (G := G) I R a ≤ 4) ∧
      (∑ a ∈ I, q a) ≤ 1 ∧
      (tenAnchorGroupCount I (tenAnchorPrivateSize G I) 2 = 3 → (∑ a ∈ I, q a) = 0) := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun k : Nat => if k = 2 then 3 else if k = 3 then 8 else 14
  let extra := fun a => cross a - (base (p a) + q a)
  change R.card = 11 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 19 at hEdges
  change c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) at hCounts
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  have hBase : (∑ a ∈ I, base (p a)) = 80 + c 2 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4 = 80 + c 2
    obtain ⟨h0, h1, hTwo | hTwo⟩ := hCounts <;> obtain ⟨h2, h3, h4⟩ := hTwo <;>
      simp [base, h0, h1, h2, h3, h4]
  have hTwoMin : 2 ≤ c 2 := hCounts.2.2.elim (fun h => by omega) (fun h => by omega)
  have hQFour (a : Fin 67) (ha : a ∈ I) (hp : p a = 4) : q a = 0 := by
    have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
    simp only [card_empty, zero_add, hp] at h
    omega
  have hRow (a : Fin 67) (ha : a ∈ I) :
      base (p a) + q a + extra a = cross a ∧ (p a = 2 → 0 < q a → 2 ≤ extra a) ∧
      (p a = 3 → q a ≤ extra a) := by
    have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add] at hOcc
    have hCross := ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize a ha
    change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) (q a) ≤ cross a at hCross
    have hpcode : (tenAnchorPrivateSize G I a).val = p a := ten_anchor_private_size_eq hNo14 hI hSize ha
    rw [hR] at hCross
    by_cases hZero : q a = 0
    · rcases hGroups a ha with hp | hp | hp <;> change p a = _ at hp <;>
        simp [tenAnchorConditionedCost, hpcode, hp, hZero] at hCross <;>
        simp [base, extra, hp, hZero] <;> omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a from Nat.pos_of_ne_zero hZero)
      have hCheap := ten_anchor_eleven_unique_cross_cost hG hNo14 hI hSize ha hR hNoBare hx
      change (p a = 2 → 7 ≤ cross a) ∧ (p a = 3 → 10 ≤ cross a) at hCheap
      rcases hGroups a ha with hp | hp | hp <;> change p a = _ at hp
      · have h := hCheap.1 hp
        simp [base, extra, hp]
        omega
      · have h := hCheap.2 hp
        simp [base, extra, hp]
        omega
      · exact (hZero (hQFour a ha hp)).elim
  have hLedger : (∑ a ∈ I, cross a) = (80 + c 2) + (∑ a ∈ I, q a) + ∑ a ∈ I, extra a := by
    rw [← hBase, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (hRow a ha).1.symm
  have hExtra : c 2 + (∑ a ∈ I, extra a) ≤ 3 := by omega
  have hExtraOne (a : Fin 67) (ha : a ∈ I) : extra a ≤ 1 := by
    have h := single_le_sum (fun a _ => Nat.zero_le (extra a)) ha
    omega
  have hTwoZero (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : q a = 0 := by
    by_contra! hn
    have h := (hRow a ha).2.1 hp (Nat.pos_of_ne_zero hn)
    have hl := hExtraOne a ha
    omega
  have hQSum : (∑ a ∈ I, q a) ≤ ∑ a ∈ I, extra a := by
    apply sum_le_sum
    intro a ha
    rcases hGroups a ha with hp | hp | hp
    · rw [hTwoZero a ha hp]
      exact Nat.zero_le _
    · exact (hRow a ha).2.2 hp
    · rw [hQFour a ha hp]
      exact Nat.zero_le _
  change (∀ a ∈ I, p a = 2 → q a = 0 ∧ cross a ≤ 4) ∧
    (∑ a ∈ I, q a) ≤ 1 ∧ (c 2 = 3 → (∑ a ∈ I, q a) = 0)
  refine ⟨?_, by omega, fun _ => by omega⟩
  intro a ha hp
  change p a = 2 at hp
  have hq := hTwoZero a ha hp
  have hex := hExtraOne a ha
  have h := (hRow a ha).1
  simp [base, hp, hq] at h
  exact ⟨hq, by omega⟩

end Erdos151.Order67

end

/-! Counting and duplicate-pair constraints for links on the triangle component. -/
section
namespace Erdos151.Order67

open Finset

theorem link_incidence_sum {A V : Type*} [DecidableEq V] (anchors : Finset A) (vertices : Finset V)
    (link : A → Finset V) (hSub : ∀ a ∈ anchors, link a ⊆ vertices) :
    (∑ a ∈ anchors, (link a).card) = ∑ v ∈ vertices, (anchors.filter fun a => v ∈ link a).card := by
  classical
  have hLeft (a : A) (ha : a ∈ anchors) : (link a).card =
      ∑ v ∈ vertices, if v ∈ link a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    have hEq : (vertices.filter fun v => v ∈ link a) = link a := by
      ext v
      exact mem_filter.trans ⟨And.right, fun h => ⟨hSub a ha h, h⟩⟩
    simp [hEq]
  have hRight (v : V) : (anchors.filter fun a => v ∈ link a).card =
      ∑ a ∈ anchors, if v ∈ link a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  calc
    _ = ∑ a ∈ anchors, ∑ v ∈ vertices, if v ∈ link a then (1 : Nat) else 0 := sum_congr rfl hLeft
    _ = ∑ v ∈ vertices, ∑ a ∈ anchors, if v ∈ link a then (1 : Nat) else 0 := sum_comm
    _ = _ := sum_congr rfl fun v _ => (hRight v).symm

theorem duplicate_triangle_links_need_four {A V : Type*} [DecidableEq A] [DecidableEq V]
    (anchors : Finset A) (vertices : Finset V) (link : A → Finset V)
    (hThree : vertices.card = 3) (hSub : ∀ a ∈ anchors, link a ⊆ vertices)
    (hCover : ∀ v ∈ vertices, 2 ≤ (anchors.filter fun a => v ∈ link a).card)
    (hWidth : ∀ a ∈ anchors, (link a).card ≤ 2)
    (hTwice : ∀ a ∈ anchors, (link a).card = 2 → ∃ b ∈ anchors.erase a, link b = link a) :
    4 ≤ anchors.card := by
  classical
  by_contra! hSmall
  have hLow : 6 ≤ ∑ a ∈ anchors, (link a).card := by
    rw [link_incidence_sum anchors vertices link hSub]
    simpa [hThree] using sum_le_sum hCover
  have hHigh : (∑ a ∈ anchors, (link a).card) ≤ 2 * anchors.card := by
    simpa [Nat.mul_comm] using sum_le_sum hWidth
  have hCount : anchors.card = 3 := by omega
  have hSum : (∑ a ∈ anchors, (link a).card) = ∑ _a ∈ anchors, (2 : Nat) := by
    calc
      _ = 6 := by omega
      _ = _ := by simp [hCount]
  have hPair := (sum_eq_sum_iff_of_le hWidth).mp hSum
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < anchors.card by omega)
  obtain ⟨b, hb, hba⟩ := hTwice a ha (hPair a ha)
  have hSame (c : A) (hc : c ∈ anchors) : link c = link a := by
    by_contra hDiff
    obtain ⟨d, hd, hdc⟩ := hTwice c hc (hPair c hc)
    have hab : a ≠ b := (mem_erase.mp hb).1.symm
    have hca : c ≠ a := fun eq => hDiff (congrArg link eq)
    have hcb : c ≠ b := fun eq => hDiff ((congrArg link eq).trans hba)
    have hda : d ≠ a := fun eq => hDiff (hdc.symm.trans (congrArg link eq))
    have hdb : d ≠ b := fun eq => hDiff ((hdc.symm.trans (congrArg link eq)).trans hba)
    have hcd : c ≠ d := (mem_erase.mp hd).1.symm
    have hFour : ({a, b, c, d} : Finset A).card = 4 := by simp [hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd]
    have hInc : ({a, b, c, d} : Finset A) ⊆ anchors := insert_subset ha
      (insert_subset (mem_of_mem_erase hb) (insert_subset hc (singleton_subset_iff.mpr (mem_of_mem_erase hd))))
    have h := card_le_card hInc
    rw [hFour, hCount] at h
    omega
  have hMiss : ¬ vertices ⊆ link a := by
    intro h
    have hc := card_le_card h
    rw [hThree, hPair a ha] at hc
    omega
  obtain ⟨v, hv, hNot⟩ := not_subset.mp hMiss
  have hEmpty : (anchors.filter fun c => v ∈ link c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact hNot ((hSame c (mem_filter.mp hc).1) ▸ (mem_filter.mp hc).2)
  have h := hCover v hv
  rw [hEmpty, card_empty] at h
  omega

end Erdos151.Order67

end

/-! At order eleven, only size-three groups can contribute triangle links. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem indep_two_separated_parts_small {A B : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hDis : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hCross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hAlpha : ∀ U ⊆ A ∪ B, G.IsIndepSet U → U.card ≤ 2) : A.card + B.card ≤ 6 := by
  classical
  have side (P Q : Finset (Fin 67)) (hPQ : Disjoint P Q) (hQ : Q.Nonempty)
      (hSep : ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y)
      (hCap : ∀ U ⊆ P ∪ Q, G.IsIndepSet U → U.card ≤ 2) : P.card ≤ 3 := by
    obtain ⟨b, hb⟩ := hQ
    apply card_le_three_of_independent_one hG
    intro U hU hInd
    have hbU : b ∉ U := fun h => Finset.disjoint_left.mp hPQ (hU h) hb
    have h := hCap (insert b U) (insert_subset (mem_union_right _ hb) (hU.trans subset_union_left))
      (indep_insert_of_misses hInd (fun x hx h => hSep x (hU hx) b hb h.symm))
    rw [card_insert_of_notMem hbU] at h
    omega
  have hLeft := side A B hDis hB hCross hAlpha
  have hRight := side B A hDis.symm hA (fun x hx y hy h => hCross y hy x hx h.symm)
    (by simpa [union_comm] using hAlpha)
  omega

open Classical in
theorem ten_anchor_eleven_size_two_misses_triangle {I T : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11) (hT : T ⊆ residue (G := G) I) (hTCard : T.card = 8)
    (hNoCross : ∀ x ∈ residue (G := G) I \ T, ∀ y ∈ T, ¬ G.Adj x y)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 4) :
    tenAnchorLink (G := G) I a ⊆ T := by
  classical
  let R := residue (G := G) I
  let Z := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let A := Z ∩ T
  let S := R \ T
  let B := Z ∩ S
  have hZS : Z ⊆ R := fun _ h => (mem_tenAnchorUntouched.mp h).1
  have hPartition : A ∪ B = Z := by
    rw [show A = Z ∩ T from rfl, show B = Z ∩ S from rfl, ← inter_union_distrib_left, union_sdiff_of_subset hT]
    exact inter_eq_left.mpr hZS
  have hDis : Disjoint A B := Finset.disjoint_left.mpr fun x hx h =>
    (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp hx).2
  have hLarge : 7 ≤ Z.card := by
    have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
    change R.card ≤ Z.card + crossContacts (G := G) I R a at h
    change R.card = 11 at hR
    change crossContacts (G := G) I R a ≤ 4 at hCost
    omega
  have hSizes : A.card + B.card = Z.card := (card_union_of_disjoint hDis).symm.trans (congrArg card hPartition)
  have hS : S.card = 3 := by simp [S, R, card_sdiff_of_subset hT, hR, hTCard]
  have hB : B.card ≤ 3 := (card_le_card inter_subset_right).trans_eq hS
  have hA : A.Nonempty := card_pos.mp (show 0 < A.card by omega)
  have hBEmpty : B = ∅ := by
    by_contra hne
    have hSmall := indep_two_separated_parts_small hG hDis hA (nonempty_iff_ne_empty.mpr hne)
      (fun x hx y hy h => hNoCross y (mem_inter.mp hy).2 x (mem_inter.mp hx).2 h.symm)
      (fun U hU hInd => by
        have hUZ : U ⊆ Z := hPartition ▸ hU
        exact ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hP U hUZ hInd)
    omega
  have hZT : Z ⊆ T := by
    rw [← hPartition, hBEmpty, union_empty]
    exact inter_subset_right
  exact (ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a).trans hZT

noncomputable def triangleAnchors (G : SimpleGraph (Fin 67)) (I S : Finset (Fin 67)) : Finset (Fin 67) := by
  classical
  exact I.filter (fun a => (S.filter (G.Adj a)).Nonempty)

open Classical in
theorem ten_anchor_triangle_anchors_ge_four_without_uniques {I S : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hS : S ⊆ residue (G := G) I) (hThree : S.card = 3)
    (hNoBare : ∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y)
    (hGroup : ∀ a ∈ triangleAnchors G I S, (privateGroup (G := G) I a).card = 3)
    (hUnique : ∀ x ∈ S, (ordinaryNeighbors (G := G) I x).card ≠ 1) :
    4 ≤ (triangleAnchors G I S).card := by
  classical
  let A := triangleAnchors G I S
  let L := fun a => S.filter (G.Adj a)
  have hIin (a : Fin 67) (ha : a ∈ A) : a ∈ I := (mem_filter.mp ha).1
  have hWidth (a : Fin 67) (ha : a ∈ A) : (L a).card ≤ 2 := by
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    have hp := hGroup a ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize (hIin a ha)
      (empty_subset _) (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + (privateGroup (G := G) I a).card + q ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    have hSub : L a ⊆ tenAnchorLink (G := G) I a := fun _ h =>
      mem_filter.mpr ⟨hS (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    apply (card_le_card hSub).trans
    by_cases hZero : q = 0
    · have h := ten_anchor_link_le_unique_add_two hG hNo14 hI hSize (hIin a ha) (by
        change 3 ≤ (privateGroup (G := G) I a).card + q
        omega)
      change (tenAnchorLink (G := G) I a).card ≤ q + 2 at h
      omega
    · have h := ten_anchor_link_le_unique hG hNo14 hI hSize (hIin a ha) (by
        change 4 ≤ (privateGroup (G := G) I a).card + q
        omega)
      change (tenAnchorLink (G := G) I a).card ≤ q at h
      omega
  refine duplicate_triangle_links_need_four A S L hThree (fun _ _ => filter_subset _ _) ?_ hWidth ?_
  · intro x hx
    have hEq : (A.filter fun a => x ∈ L a) = ordinaryNeighbors (G := G) I x := by
      ext a
      constructor
      · intro h
        obtain ⟨ha, hh⟩ := mem_filter.mp h
        exact mem_ordinaryNeighbors.mpr ⟨hIin a ha, (mem_filter.mp hh).2.symm⟩
      · intro h
        obtain ⟨ha, hAdj⟩ := mem_ordinaryNeighbors.mp h
        have hl : x ∈ L a := mem_filter.mpr ⟨hx, hAdj.symm⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, x, hl⟩, hl⟩
    have hPos : 0 < (ordinaryNeighbors (G := G) I x).card := by
      obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp (hS hx)).1
      exact card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    have hN := hUnique x hx
    rw [hEq]
    omega
  · intro a ha hPair
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
    have hTouch x (hx : x ∈ L a) : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) :=
      ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨hS (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    obtain ⟨b, hb, hxb, hyb⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize (hIin a ha)
      (hGroup a ha) (hTouch x hx) (hTouch y hy) hne).resolve_left
      (hNoBare x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have hxbL : x ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hx).1, hxb.symm⟩
    have hybL : y ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hy).1, hyb.symm⟩
    have hbA : b ∈ A := mem_filter.mpr ⟨mem_of_mem_erase hb, x, hxbL⟩
    have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
    have hLa := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by omega : (L a).card ≤ ({x, y} : Finset (Fin 67)).card)
    have hLb := eq_of_subset_of_card_le (insert_subset hxbL (singleton_subset_iff.mpr hybL))
      (by have := hWidth b hbA; omega : (L b).card ≤ ({x, y} : Finset (Fin 67)).card)
    exact ⟨b, mem_erase.mpr ⟨(mem_erase.mp hb).1, hbA⟩, hLb.symm.trans hLa⟩

end Erdos151.Order67

end

/-! The exact eight-vertex incidence ledger in the second eleven-anchor profile. -/
section
namespace Erdos151.Order67

open Finset

private theorem partner_in_pair {V : Type*} [DecidableEq V] {S : Finset V} {x : V}
    (hS : S.card = 2) (hx : x ∈ S) : ∃! y, y ∈ S ∧ y ≠ x := by
  have h : (S.erase x).card = 1 := by rw [card_erase_of_mem hx, hS]
  obtain ⟨y, hy⟩ := card_eq_one.mp h
  have hMem : y ∈ S.erase x := by simp [hy]
  refine ⟨y, ⟨(mem_erase.mp hMem).2, (mem_erase.mp hMem).1⟩, ?_⟩
  intro z hz
  have hz' : z ∈ S.erase x := mem_erase.mpr ⟨hz.2, hz.1⟩
  simpa only [hy, mem_singleton] using hz'

theorem eleven_two_fives_exact_pair_ledger_impossible {V A : Type*} [DecidableEq V] [DecidableEq A]
    (T left right : Finset V) (pairs : Finset A) (link : A → Finset V)
    (hT : T.card = 8) (hl : left ⊆ T) (hr : right ⊆ T) (hLeft : left.card = 5) (hRight : right.card = 5)
    (hRows : ∀ a ∈ pairs, link a ⊆ T ∧ (link a).card = 2)
    (hContacts : ∀ x ∈ T,
      (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (pairs.filter fun a => x ∈ link a).card = 2)
    (hRepeat : ∀ a ∈ pairs, ∀ x ∈ link a, ∀ y ∈ link a, x ≠ y →
      (x ∈ left ∧ y ∈ left) ∨ (x ∈ right ∧ y ∈ right) ∨
        ∃ b ∈ pairs.erase a, x ∈ link b ∧ y ∈ link b) : False := by
  classical
  let E := left \ right
  let N := T \ (left ∪ right)
  let rowsAt := fun x => pairs.filter fun a => x ∈ link a
  let partner := fun x y => x ≠ y ∧ ∃ a ∈ pairs, x ∈ link a ∧ y ∈ link a
  have hSym : ∀ x y, partner x y → partner y x := by
    rintro x y ⟨hne, a, ha, hx, hy⟩
    exact ⟨hne.symm, a, ha, hy, hx⟩
  have hOne (x : V) (hx : x ∈ E) : (rowsAt x).card = 1 := by
    obtain ⟨hxL, hxR⟩ := mem_sdiff.mp hx
    have h := hContacts x (hl hxL)
    change (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (rowsAt x).card = 2 at h
    simp [hxL, hxR] at h
    omega
  have hTwo (x : V) (hx : x ∈ N) : (rowsAt x).card = 2 := by
    obtain ⟨hxT, hxU⟩ := mem_sdiff.mp hx
    have hxL : x ∉ left := fun h => hxU (mem_union_left _ h)
    have hxR : x ∉ right := fun h => hxU (mem_union_right _ h)
    have h := hContacts x hxT
    change (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (rowsAt x).card = 2 at h
    simpa [hxL, hxR] using h
  have hPairRows (x : V) {a b : A} (ha : a ∈ rowsAt x) (hb : b ∈ rowsAt x) (hne : a ≠ b) :
      2 ≤ (rowsAt x).card := by
    have h := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
    simpa [hne] using h
  have hEvenE : Even E.card := by
    suffices hEven : Even (Fintype.card E) by simpa using hEven
    apply even_card_of_unique_symmetric_partner (V := E)
      (fun x y => partner x.val y.val) ⟨fun x y h => hSym x.val y.val h⟩ ⟨fun _ h => h.1 rfl⟩
    intro x
    obtain ⟨a, haAt⟩ := card_pos.mp (by rw [hOne x.val x.property]; decide : 0 < (rowsAt x.val).card)
    obtain ⟨ha, hxA⟩ := mem_filter.mp haAt
    obtain ⟨y, hy, hOnly⟩ := partner_in_pair (hRows a ha).2 hxA
    have hyE : y ∈ E := by
      have hxR := (mem_sdiff.mp x.property).2
      rcases hRepeat a ha x.val hxA y hy.1 hy.2.symm with ⟨_, hyL⟩ | ⟨hxr, _⟩ | ⟨b, hb, hxb, _⟩
      · refine mem_sdiff.mpr ⟨hyL, fun hyR => ?_⟩
        have hc := hContacts y (hl hyL)
        have hPos : 0 < (rowsAt y).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hy.1⟩⟩
        change (if y ∈ left then 1 else 0) + (if y ∈ right then 1 else 0) + (rowsAt y).card = 2 at hc
        simp only [if_pos hyL, if_pos hyR] at hc
        omega
      · exact (hxR hxr).elim
      · have hc := hPairRows x.val haAt (mem_filter.mpr ⟨mem_of_mem_erase hb, hxb⟩) (mem_erase.mp hb).1.symm
        rw [hOne x.val x.property] at hc
        omega
    refine ⟨⟨y, hyE⟩, ⟨hy.2.symm, a, ha, hxA, hy.1⟩, ?_⟩
    rintro z ⟨hn, b, hb, hxb, hzb⟩
    have hbAt : b ∈ rowsAt x.val := mem_filter.mpr ⟨hb, hxb⟩
    have he : b = a := by
      by_contra hab
      have h := hPairRows x.val hbAt haAt hab
      rw [hOne x.val x.property] at h
      omega
    subst b
    exact Subtype.ext (hOnly z.val ⟨hzb, hn.symm⟩)
  have hEvenN : Even N.card := by
    suffices hEven : Even (Fintype.card N) by simpa using hEven
    apply even_card_of_unique_symmetric_partner (V := N)
      (fun x y => partner x.val y.val) ⟨fun x y h => hSym x.val y.val h⟩ ⟨fun _ h => h.1 rfl⟩
    intro x
    obtain ⟨a, haAt⟩ := card_pos.mp (by rw [hTwo x.val x.property]; decide : 0 < (rowsAt x.val).card)
    obtain ⟨ha, hxA⟩ := mem_filter.mp haAt
    obtain ⟨y, hy, hOnly⟩ := partner_in_pair (hRows a ha).2 hxA
    have hxNeither := (mem_sdiff.mp x.property).2
    have hSecond : ∃ b ∈ pairs.erase a, x.val ∈ link b ∧ y ∈ link b :=
      ((hRepeat a ha x.val hxA y hy.1 hy.2.symm).resolve_left
        (fun h => hxNeither (mem_union_left _ h.1))).resolve_left (fun h => hxNeither (mem_union_right _ h.1))
    obtain ⟨b, hb, hxb, hyb⟩ := hSecond
    have hbAt : b ∈ rowsAt x.val := mem_filter.mpr ⟨mem_of_mem_erase hb, hxb⟩
    have hne : a ≠ b := (mem_erase.mp hb).1.symm
    have hYTwo := hPairRows y (mem_filter.mpr ⟨ha, hy.1⟩)
      (mem_filter.mpr ⟨mem_of_mem_erase hb, hyb⟩) hne
    have hyT : y ∈ T := (hRows a ha).1 hy.1
    have hyN : y ∈ N := by
      refine mem_sdiff.mpr ⟨hyT, ?_⟩
      have hc := hContacts y hyT
      change (if y ∈ left then 1 else 0) + (if y ∈ right then 1 else 0) + (rowsAt y).card = 2 at hc
      rintro h
      rcases mem_union.mp h with hl | hr
      · simp [hl] at hc; omega
      · simp [hr] at hc; omega
    have hRowsX : ({a, b} : Finset A) = rowsAt x.val := eq_of_subset_of_card_le
      (insert_subset haAt (singleton_subset_iff.mpr hbAt)) (by simp [hTwo x.val x.property, hne])
    obtain ⟨_, _, hBOnly⟩ := partner_in_pair (hRows b (mem_of_mem_erase hb)).2 hxb
    refine ⟨⟨y, hyN⟩, ⟨hy.2.symm, a, ha, hxA, hy.1⟩, ?_⟩
    rintro z ⟨hn, c, hc, hxc, hzc⟩
    have hcz : c ∈ ({a, b} : Finset A) := hRowsX.symm ▸ mem_filter.mpr ⟨hc, hxc⟩
    simp only [mem_insert, mem_singleton] at hcz
    rcases hcz with rfl | rfl
    · exact Subtype.ext (hOnly z.val ⟨hzc, hn.symm⟩)
    · exact Subtype.ext ((hBOnly z.val ⟨hzc, hn.symm⟩).trans (hBOnly y ⟨hyb, hy.2⟩).symm)
  have hE := card_inter_add_card_sdiff left right
  have hUnion := card_union_add_card_inter left right
  have hN := card_sdiff_add_card_eq_card (union_subset hl hr)
  change (left ∩ right).card + E.card = left.card at hE
  change N.card + (left ∪ right).card = T.card at hN
  obtain ⟨e, he⟩ := hEvenE
  obtain ⟨n, hn⟩ := hEvenN
  omega

end Erdos151.Order67

end

/-! Exclude the eleven-vertex residual profiles at ten-anchor budget sixty-two. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_profiles_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2))) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let N := ordinaryNeighbors (G := G) I
  let U := R.filter fun x => (N x).card = 1
  obtain ⟨a₀, ha₀, hp₀, hC₀⟩ := ten_anchor_eleven_has_baseline_size_two hG hNo14 hI hLocal hSize hR hEdges hGroups hCounts
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a₀)
  let S := R \ T
  obtain ⟨hEight, hThree, _, hSep, hNoBare⟩ := ten_anchor_eleven_baseline_geometry hG hNo14 hI hSize ha₀ hR hEdges hp₀ hC₀
  obtain ⟨hTwoBudget, hAtMostOne, hNoneWhenThree⟩ := ten_anchor_eleven_tight_ledger
    hG hNo14 hI hLocal hSize hR hEdges hGroups hCounts hNoBare
  have hT : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hS : S ⊆ R := sdiff_subset
  have hSep' : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := hSep
  have hU : U.card = ∑ a ∈ I, q a := (ordinaryUnique_card_sum I R).symm
  have hUOne : U.card ≤ 1 := hU.trans_le hAtMostOne
  let twos := I.filter fun a => p a = 2
  let threes := I.filter fun a => p a = 3
  let triangles := triangleAnchors G I S
  let pairs := threes \ triangles
  let K := twos ∪ pairs
  let L := fun a => T.filter (G.Adj a)
  have hTwos : twos.card = c 2 := (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm
  have hThrees : threes.card = c 3 := (ten_anchor_group_count_eq_physical hNo14 hI hSize (3 : Fin 5)).symm
  have hLTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) :
      tenAnchorLink (G := G) I a ⊆ T ∧ (tenAnchorLink (G := G) I a).card ≤ 5 := by
    have h := hTwoBudget a ha hp
    have hq : q a = 0 := h.1
    have hc : crossContacts (G := G) I R a ≤ 4 := h.2
    refine ⟨ten_anchor_eleven_size_two_misses_triangle hG hNo14 hI hSize ha hR hT hEight hSep' hp hc, ?_⟩
    have hcap := ten_anchor_link_le_unique_add_five hG hNo14 hI hSize ha (by change 2 ≤ p a + q a; omega)
    change (tenAnchorLink (G := G) I a).card ≤ q a + 5 at hcap
    simpa [hq] using hcap
  have hLThree (a : Fin 67) (ha : a ∈ I) (hp : p a = 3) : (tenAnchorLink (G := G) I a).card ≤ 2 := by
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    by_cases hZero : q a = 0
    · have h := ten_anchor_link_le_unique_add_two hG hNo14 hI hSize ha (by change 3 ≤ p a + q a; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q a + 2 at h
      simpa [hZero] using h
    · have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q a at h
      omega
  have hLFour (a : Fin 67) (ha : a ∈ I) (hp : p a = 4) : tenAnchorLink (G := G) I a = ∅ := by
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
    change (tenAnchorLink (G := G) I a).card ≤ q a at h
    exact card_eq_zero.mp (by omega)
  have hTriangleGroups (a : Fin 67) (ha : a ∈ triangles) : p a = 3 := by
    obtain ⟨haI, x, hx⟩ := mem_filter.mp ha
    obtain ⟨hxS, hax⟩ := mem_filter.mp hx
    have hxL : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hS hxS, hax⟩
    rcases hGroups a haI with h2 | h3 | h4
    · exact ((mem_sdiff.mp hxS).2 ((hLTwo a haI h2).1 hxL)).elim
    · exact h3
    · exact (notMem_empty x (hLFour a haI h4 ▸ hxL)).elim
  have hTriangleSub : triangles ⊆ threes := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, hTriangleGroups a ha⟩
  have hPairsCard : pairs.card + triangles.card = c 3 :=
    (card_sdiff_add_card_eq_card hTriangleSub).trans hThrees
  have hKDis : Disjoint twos pairs := Finset.disjoint_left.mpr fun a ha hb => by
    have h2 : p a = 2 := (mem_filter.mp ha).2
    have h3 : p a = 3 := (mem_filter.mp (mem_sdiff.mp hb).1).2
    omega
  have hKactive (a : Fin 67) (ha : a ∈ I) (x : Fin 67) (hx : x ∈ T) (hax : G.Adj a x) : a ∈ K := by
    have hxL : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hT hx, hax⟩
    rcases hGroups a ha with h2 | h3 | h4
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h2⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha, h3⟩, ?_⟩)
      rintro hTri
      obtain ⟨_, y, hy⟩ := mem_filter.mp hTri
      obtain ⟨hyS, hay⟩ := mem_filter.mp hy
      have hyL : y ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hS hyS, hay⟩
      have hSub := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      have hCl := ten_anchor_size_three_untouched_clique hNo14 hI hSize ha h3
      have hne : y ≠ x := fun he => (mem_sdiff.mp hyS).2 (he.symm ▸ hx)
      exact hSep' y hyS x hx (hCl (hSub hyL) (hSub hxL) hne)
    · exact (notMem_empty x (hLFour a ha h4 ▸ hxL)).elim
  have hKN (x : Fin 67) (hx : x ∈ T) : (K.filter fun a => x ∈ L a) = N x := by
    ext a
    constructor
    · intro h
      obtain ⟨ha, hL⟩ := mem_filter.mp h
      have haI : a ∈ I := (mem_union.mp ha).elim
        (fun he => (mem_filter.mp he).1) (fun he => (mem_filter.mp (mem_sdiff.mp he).1).1)
      exact mem_ordinaryNeighbors.mpr ⟨haI, (mem_filter.mp hL).2.symm⟩
    · intro h
      obtain ⟨ha, hAdj⟩ := mem_ordinaryNeighbors.mp h
      exact mem_filter.mpr ⟨hKactive a ha x hx hAdj.symm, mem_filter.mpr ⟨hx, hAdj.symm⟩⟩
  have hIncT : (∑ a ∈ K, (L a).card) = ∑ x ∈ T, (N x).card := by
    rw [link_incidence_sum K T L (fun _ _ => filter_subset _ _)]
    exact sum_congr rfl fun x hx => congrArg card (hKN x hx)
  have hUpperT : (∑ x ∈ T, (N x).card) ≤ 5 * c 2 + 2 * pairs.card := by
    rw [← hIncT, show K = twos ∪ pairs from rfl, sum_union hKDis]
    have h₂ : (∑ a ∈ twos, (L a).card) ≤ 5 * c 2 := by
      have h := sum_le_sum (s := twos) (fun a ha =>
        let h := mem_filter.mp ha
        (card_le_card (filter_subset_filter (G.Adj a) hT)).trans (hLTwo a h.1 h.2).2)
      simpa [hTwos, Nat.mul_comm] using h
    have h₃ : (∑ a ∈ pairs, (L a).card) ≤ 2 * pairs.card := by
      have h := sum_le_sum (s := pairs) (fun a ha =>
        let h := mem_filter.mp (mem_sdiff.mp ha).1
        (card_le_card (filter_subset_filter (G.Adj a) hT)).trans (hLThree a h.1 h.2))
      simpa [Nat.mul_comm] using h
    omega
  have hLower (V : Finset (Fin 67)) (hV : V ⊆ R) :
      2 * V.card ≤ (∑ x ∈ V, (N x).card) + (V.filter fun x => (N x).card = 1).card := by
    have hUnique : (V.filter fun x => (N x).card = 1).card =
        ∑ x ∈ V, if (N x).card = 1 then (1 : Nat) else 0 := by rw [← sum_filter]; simp
    rw [hUnique, ← sum_add_distrib]
    have hConst : 2 * V.card = ∑ _x ∈ V, (2 : Nat) := by simp [Nat.mul_comm]
    rw [hConst]
    apply sum_le_sum
    intro x hx
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp (hV hx)).1
    have hp : 0 < (N x).card := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    split <;> omega
  have hLowerT := hLower T hT
  have hUT : (T.filter fun x => (N x).card = 1).card ≤ U.card := card_le_card (filter_subset_filter _ hT)
  change T.card = 8 at hEight
  change S.card = 3 at hThree
  change c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) at hCounts
  rcases hCounts.2.2 with hFirst | hSecond
  · have hU0 : U.card = 0 := hU.trans (hNoneWhenThree hFirst.1)
    have hNone (x : Fin 67) (hx : x ∈ S) : (N x).card ≠ 1 := by
      intro he
      have h : x ∈ U := mem_filter.mpr ⟨hS hx, he⟩
      exact notMem_empty x (card_eq_zero.mp hU0 ▸ h)
    have hA := ten_anchor_triangle_anchors_ge_four_without_uniques hG hNo14 hI hLocal hSize hS hThree
      (fun x hx y hy => hNoBare x (hS hx) y (hS hy)) hTriangleGroups hNone
    change 4 ≤ triangles.card at hA
    omega
  · have hSome : ∃ x ∈ S, (N x).card = 1 := by
      by_contra hNot
      have hA := ten_anchor_triangle_anchors_ge_four_without_uniques hG hNo14 hI hLocal hSize hS hThree
        (fun x hx y hy => hNoBare x (hS hx) y (hS hy)) hTriangleGroups (fun x hx he => hNot ⟨x, hx, he⟩)
      change 4 ≤ triangles.card at hA
      omega
    obtain ⟨x, hxS, hxU⟩ := hSome
    have hxIn : x ∈ U := mem_filter.mpr ⟨hS hxS, hxU⟩
    have hNoneT : (T.filter fun y => (N y).card = 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyIn : y ∈ U := mem_filter.mpr ⟨hT (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      have hne : x ≠ y := fun eq => (mem_sdiff.mp hxS).2 (eq.symm ▸ (mem_filter.mp hy).1)
      have hc := card_le_card (insert_subset hxIn (singleton_subset_iff.mpr hyIn))
      rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at hc
      omega
    rw [hNoneT, card_empty, add_zero] at hLowerT
    have hLS : (∑ y ∈ S, (N y).card) ≤ 2 * triangles.card := by
      rw [show (∑ y ∈ S, (N y).card) = ∑ a ∈ I, (S.filter (G.Adj a)).card from ten_anchor_sum_ordinary_links I S]
      have hEq : (∑ a ∈ I, (S.filter (G.Adj a)).card) = ∑ a ∈ triangles, (S.filter (G.Adj a)).card := by
        symm
        apply sum_subset (filter_subset _ _)
        intro a ha hNot
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => hNot (mem_filter.mpr ⟨ha, h⟩)))
      rw [hEq]
      have h := sum_le_sum (s := triangles) (fun a ha =>
        (card_le_card (filter_subset_filter (G.Adj a) hS)).trans (hLThree a (mem_filter.mp ha).1 (hTriangleGroups a ha)))
      simpa [Nat.mul_comm] using h
    have hLowerS := hLower S hS
    have hUS : (S.filter fun x => (N x).card = 1).card ≤ U.card := card_le_card (filter_subset_filter _ hS)
    have hPairsThree : pairs.card = 3 := by omega
    have hSumT : (∑ x ∈ T, (N x).card) = 16 := by omega
    have hTwoCount : twos.card = 2 := hTwos.trans hSecond.1
    have hNMin (u : Fin 67) (hu : u ∈ T) : 2 ≤ (N u).card := by
      obtain ⟨a, ha, hAdj⟩ := hLocal.1 u (mem_residue.mp (hT hu)).1
      have hPos : 0 < (N u).card := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
      have h1 : (N u).card ≠ 1 := fun h => notMem_empty u (hNoneT ▸ mem_filter.mpr ⟨hu, h⟩)
      omega
    have hNCount (u : Fin 67) (hu : u ∈ T) : (N u).card = 2 := by
      have hEq : (∑ _u ∈ T, (2 : Nat)) = ∑ u ∈ T, (N u).card := by
        rw [sum_const, smul_eq_mul, hEight, hSumT]
      exact ((sum_eq_sum_iff_of_le hNMin).mp hEq u hu).symm
    let cap := fun a => if a ∈ twos then (5 : Nat) else 2
    have hCaps (a : Fin 67) (ha : a ∈ K) : (L a).card ≤ cap a := by
      have hSub : L a ⊆ tenAnchorLink (G := G) I a := filter_subset_filter _ hT
      rcases mem_union.mp ha with ha | ha
      · obtain ⟨haI, hp⟩ := mem_filter.mp ha
        simpa [cap, ha] using (card_le_card hSub).trans (hLTwo a haI hp).2
      · obtain ⟨haI, hp⟩ := mem_filter.mp (mem_sdiff.mp ha).1
        have hn : a ∉ twos := fun h => Finset.disjoint_left.mp hKDis h ha
        simpa [cap, hn] using (card_le_card hSub).trans (hLThree a haI hp)
    have hCapSum : (∑ a ∈ K, cap a) = 16 := by
      rw [show K = twos ∪ pairs from rfl, sum_union hKDis]
      have h1 : (∑ a ∈ twos, cap a) = ∑ _a ∈ twos, (5 : Nat) :=
        sum_congr rfl fun a ha => if_pos ha
      have h2 : (∑ a ∈ pairs, cap a) = ∑ _a ∈ pairs, (2 : Nat) :=
        sum_congr rfl fun _ ha => if_neg (fun h => Finset.disjoint_left.mp hKDis h ha)
      rw [h1, h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hTwoCount, hPairsThree]
    have hLExact := (sum_eq_sum_iff_of_le hCaps).mp (hIncT.trans (hSumT.trans hCapSum.symm))
    obtain ⟨a, b, hab, hAB⟩ := card_eq_two.mp hTwoCount
    have ha2 : a ∈ twos := by rw [hAB]; simp
    have hb2 : b ∈ twos := by rw [hAB]; simp
    have hLA : (L a).card = 5 := by simpa [cap, ha2] using hLExact a (mem_union_left _ ha2)
    have hLB : (L b).card = 5 := by simpa [cap, hb2] using hLExact b (mem_union_left _ hb2)
    refine eleven_two_fives_exact_pair_ledger_impossible T (L a) (L b) pairs L hEight
      (filter_subset _ _) (filter_subset _ _) hLA hLB ?_ ?_ ?_
    · intro j hj
      have hn : j ∉ twos := fun h => Finset.disjoint_left.mp hKDis h hj
      exact ⟨filter_subset _ _, by simpa [cap, hn] using hLExact j (mem_union_right _ hj)⟩
    · intro u hu
      have hSplit : (K.filter fun j => u ∈ L j).card =
          (twos.filter fun j => u ∈ L j).card + (pairs.filter fun j => u ∈ L j).card := by
        rw [show K = twos ∪ pairs from rfl, filter_union,
          card_union_of_disjoint (hKDis.mono (filter_subset _ _) (filter_subset _ _))]
      have hIndicators : (twos.filter fun j => u ∈ L j).card =
          (if u ∈ L a then 1 else 0) + (if u ∈ L b then 1 else 0) := by
        rw [hAB]
        by_cases hA : u ∈ L a <;> by_cases hB : u ∈ L b <;> simp [filter_insert, filter_singleton, hA, hB, hab]
      rw [hIndicators, hKN u hu, hNCount u hu] at hSplit
      exact hSplit.symm
    · intro j hj u hu v hv huv
      obtain ⟨hjI, hp3⟩ := mem_filter.mp (mem_sdiff.mp hj).1
      obtain ⟨huT, hju⟩ := mem_filter.mp hu
      obtain ⟨hvT, hjv⟩ := mem_filter.mp hv
      have hSub := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) j
      have huZ := hSub (mem_filter.mpr ⟨hT huT, hju⟩)
      have hvZ := hSub (mem_filter.mpr ⟨hT hvT, hjv⟩)
      obtain ⟨k, hk, huk, hvk⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize hjI hp3 huZ hvZ huv).resolve_left
        (hNoBare u (hT huT) v (hT hvT))
      have hkK := hKactive k (mem_of_mem_erase hk) u huT huk.symm
      have huL : u ∈ L k := mem_filter.mpr ⟨huT, huk.symm⟩
      have hvL : v ∈ L k := mem_filter.mpr ⟨hvT, hvk.symm⟩
      rcases mem_union.mp hkK with hk2 | hkP
      · rw [hAB] at hk2
        simp only [mem_insert, mem_singleton] at hk2
        rcases hk2 with rfl | rfl
        · exact Or.inl ⟨huL, hvL⟩
        · exact Or.inr (Or.inl ⟨huL, hvL⟩)
      · exact Or.inr (Or.inr ⟨k, mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩, huL, hvL⟩)

end Erdos151.Order67

end

/-! Only residue orders twelve through fifteen need additional density proofs. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem double_edge_complement_total {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card = n * (n - 1) := by
  have hDegree (v : Fin n) : G.degree v + Gᶜ.degree v = n - 1 := by
    rw [G.degree_compl, Fintype.card_fin]
    have h := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at h
    omega
  have hSum : (∑ v : Fin n, (G.degree v + Gᶜ.degree v)) = n * (n - 1) := by simp [hDegree]
  rwa [sum_add_distrib, G.sum_degrees_eq_twice_card_edges, Gᶜ.sum_degrees_eq_twice_card_edges] at hSum

def TenAnchorMidDensity : Prop :=
  ∀ (n : Nat), 12 ≤ n → n ≤ 15 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 4 → tenAnchorProfileFloor n ≤ G.edgeFinset.card

theorem ten_anchor_density_from_mid_sizes {n : Nat} (hn : n ≤ 17) (hMid : TenAnchorMidDensity)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) :
    tenAnchorProfileFloor n ≤ G.edgeFinset.card := by
  have hEdges := double_edge_complement_total G
  have hCo := CliqueFree.card_edgeFinset_le (r := 3) hGc
  have hDeg := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun v _ => residual_degree_at_least_order_sub_nine hG hGc v)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hDeg
  interval_cases n <;>
    first
    | exact hMid _ (by decide) (by decide) G hG hGc
    | exact residual_edges_ge_14_of_order_ten hG hGc
    | exact residual_edges_ge_19 hG hGc
    | norm_num [tenAnchorProfileFloor, tenAnchorCatalogueFloor, tenAnchorResidualEdgeFloor, Nat.choose] at * <;>
        first
        | omega
        | intro hBot
          have hEmpty := (edgeFinset_eq_empty (G := G)).mpr hBot
          have hZero : G.edgeFinset.card = 0 := by rw [hEmpty, card_empty]
          omega

open Classical in
theorem ten_anchor_actual_density_from_mid_sizes {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (hMid : TenAnchorMidDensity) :
    tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card := by
  classical
  let R := residue (G := G) I
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let B := (G.induce (R : Set (Fin 67))).comap e
  let f : Fin R.card ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hB : B = G.comap f := rfl
  have hCl : B.CliqueFree 4 := hG.comap (hB.symm ▸ (SimpleGraph.Embedding.comap f G).isContained)
  have hCo : Bᶜ.CliqueFree 4 := by
    intro S hS
    have hSInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hInd : G.IsIndepSet (S.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hSInd hu hv (fun h => hne (congrArg f h)) hxy
    have hSub : S.map f ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact (e u).property
    have hSmall := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hInd
    rw [card_map, hS.2] at hSmall
    omega
  have h := ten_anchor_density_from_mid_sizes (ten_anchor_residue_order_bound hG hNo14 hI hSize) hMid B hCl hCo
  have hIso : B ≃g G.induce (R : Set (Fin 67)) := Iso.comap e _
  exact h.trans_eq hIso.card_edgeFinset_eq

end Erdos151.Order67

end

/-! Deduction of the ten-anchor packing bound from the two residue hypotheses. -/
section
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem effective_floor_at_local_ten_of_residue_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hDensity : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hBound : TenResidueBareBound) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  by_contra! hSmall
  obtain ⟨_, hProfile⟩ := ten_anchor_remaining_profiles_of_bare_bound
    hG hNo14 hI hLocal hSize (by omega) hDensity hBound
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  change TenAnchorNineOrElevenProfile R.card e (c 0) (c 1) (c 2) (c 3) (c 4) at hProfile
  have eleven (hR : R.card = 11) (hEdges : e = 19) (h0 : c 0 = 0) (h1 : c 1 = 0)
      (hCounts : (c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) : False := by
    have hOnly : ∀ j ∉ ({2, 3, 4} : Finset (Fin 5)), c j = 0 := by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
    have hGroups (a : Fin 67) (ha : a ∈ I) : (privateGroup (G := G) I a).card = 2 ∨
        (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4 := by
      have hPhys := ten_anchor_private_size_eq hNo14 hI hSize ha
      have hMem := ten_anchor_group_size_from_nonzero_counts {2, 3, 4} hOnly ha
      simp only [mem_insert, mem_singleton] at hMem
      rcases hMem with h2 | h3 | h4
      · exact Or.inl (hPhys.symm.trans (congrArg Fin.val h2))
      · exact Or.inr (Or.inl (hPhys.symm.trans (congrArg Fin.val h3)))
      · exact Or.inr (Or.inr (hPhys.symm.trans (congrArg Fin.val h4)))
    exact ten_anchor_eleven_profiles_excluded hG hNo14 hI hLocal hSize hR hEdges hGroups ⟨h0, h1, hCounts⟩
  rcases hProfile with h9 | h11a | h11b
  · exact ten_anchor_nine_profile_excluded hG hNo14 hI hLocal hSize h9.1 h9.2.1 h9.2.2
  · obtain ⟨hR, hE, h0, h1, h2, h3, h4⟩ := h11a
    exact eleven hR hE h0 h1 (Or.inl ⟨h2, h3, h4⟩)
  · obtain ⟨hR, hE, h0, h1, h2, h3, h4⟩ := h11b
    exact eleven hR hE h0 h1 (Or.inr ⟨h2, h3, h4⟩)

end Erdos151.Order67

end

open Finset SimpleGraph Erdos151.Order67

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro density endpoints G hK4 hNo14
  dsimp only
  intro I hI hLocal hSize
  have bound (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNo14 ⟨S, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hK4 S).mp hSafe⟩
  have hMid : TenAnchorMidDensity := by
    intro n hMin hMax B inst hClique hComplement
    have h := density n hMin hMax B hClique hComplement
    interval_cases n <;> exact h
  have hEndpoints : TenResidueBareBound := by
    intro B inst hClique hInd hEdges
    have h := endpoints B hClique hInd hEdges
    dsimp only at h
    refine (le_of_eq ?_).trans h
    apply congrArg Finset.card
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  refine (effective_floor_at_local_ten_of_residue_bounds hK4 bound hI hLocal hSize
    (ten_anchor_actual_density_from_mid_sizes hK4 bound hI hSize hMid) hEndpoints).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun K : Finset (Fin 67) => min K.card 2)
  exact Finset.filter_congr (fun _ _ => Iff.rfl)
