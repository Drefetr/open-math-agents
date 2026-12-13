import Order67Generalisation10RootLunaLedger
import Order67Reduction
import Order67PrivateGroups

/-! The physical retained-neighborhood deletion required by the scalar reduction. -/

namespace Erdos151.Order67.Generalisation10.RootLuna

open Finset SimpleGraph
open Erdos151.Order67
open scoped Classical
set_option maxHeartbeats 2000000

private theorem safe_insert_local {n : Nat} {G : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B,
      ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) : Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB <;>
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
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · apply hbare a haB
      exact ⟨hab.1.symm, fun ⟨w, hwv, hwa⟩ => hab.2 ⟨w, hwa, hwv⟩⟩
    · exact hB.2 a haB b hbB hab

/-- A root neighborhood is triangle-free in a `K4`-free graph. -/
theorem root_neighborhood_triangleFree {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (v : Fin n) :
    (G.induce (G.neighborFinset v : Set (Fin n))).CliqueFree 3 := by
  apply (cliqueFree_induce_iff G (G.neighborFinset v : Set (Fin n)) 3).mpr
  intro T hT hClique
  exact hG _ (hClique.insert (a := v) fun x hx =>
    (G.mem_neighborFinset v x).mp (hT hx))

/-- Delete all but a maximum active independent support in the root neighborhood, retaining
that support and the full set of root-nonneighbors. -/
theorem retained_root_deletion_adapter {n s : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (hCap : ∀ T : Finset (Fin n), Safe G T → T.card ≤ s + 1) (v : Fin n) :
    ∃ k : Nat, k ≤ G.degree v ∧
      ∃ J : SimpleGraph (Fin (n - 1 - G.degree v + k)),
        J.CliqueFree 4 ∧ (∀ T, Safe J T → T.card ≤ s) ∧
        (∑ y ∈ G.neighborFinset v, G.degree y) + J.edgeFinset.card ≤
          G.edgeFinset.card + s * k + ((G.degree v - k) * (k - 1)) / 2 := by
  classical
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let H := G.induce (N : Set (Fin n))
  obtain ⟨I, hI, hMax⟩ := exists_active_maximum H
  let eN : N ↪ Fin n := Function.Embedding.subtype (fun x => x ∈ N)
  let I' := I.map eN
  let R := I' ∪ S
  let k := I.card
  let d := G.degree v
  let r := n - 1 - d + k
  have hISub : I' ⊆ N := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.property
  have hIind : G.IsIndepSet (I' : Set (Fin n)) := by
    intro x hx y hy hne hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hI ha hb (fun h => hne (congrArg eN h)) hxy
  have hNcard : Fintype.card N = d := by
    dsimp [N, d]
    exact (Fintype.card_coe (G.neighborFinset v)).trans
      (G.card_neighborFinset_eq_degree v)
  have hSdis : Disjoint I' S := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxS
    have hxN := hISub hxI
    exact ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hxS)).2
      ((G.mem_neighborFinset v x).mp hxN)
  have hk : k ≤ d := by
    have h : I.card ≤ N.card := by simpa using (card_le_univ I)
    dsimp [k, d]
    exact h.trans (le_of_eq (by simpa using hNcard))
  have hSdeg : S.card + d = n - 1 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
    have hdlt := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at *
    omega
  have hRcard : R.card = r := by
    have hIcard : I'.card = k := by simp [I', k]
    calc
      R.card = I'.card + S.card := card_union_of_disjoint hSdis
      _ = r := by
        rw [hIcard]
        dsimp [r, d]
        omega
  let f : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
  let emb : Fin r ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  let J : SimpleGraph (Fin (n - 1 - G.degree v + k)) := G.comap emb
  letI : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
  have hJfour : J.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap emb G).isContained
  have hJedge : J.edgeFinset.card = (G.induce (R : Set (Fin n))).edgeFinset.card := by
    let iso : J ≃g G.induce (R : Set (Fin n)) := ⟨f, Iff.rfl⟩
    exact iso.card_edgeFinset_eq
  have hSafeJ : ∀ T : Finset (Fin r), Safe J T → T.card ≤ s := by
    intro T hT
    have hBsafe : Safe G (T.map emb) := safe_map_comap emb hT
    have hTsub : ∀ x ∈ T.map emb, x ∈ R := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (f i).property
    have hNoBare : ∀ x ∈ T.map emb, ¬ Bare G v x := by
      intro x hx
      exact root_no_bare_on_retained G v I hMax x (hTsub x hx)
    have hNoTri : ∀ x ∈ T.map emb, ∀ y ∈ T.map emb,
        ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) := by
      intro x hx y hy
      exact root_no_triangle_on_retained G v I hI x y (hTsub x hx) (hTsub y hy)
    have hvNot : v ∉ T.map emb := by
      intro hvT
      have hvR := hTsub v hvT
      rcases mem_union.mp hvR with hvI | hvS
      · have hvN : v ∈ N := hISub hvI
        exact (G.irrefl ((G.mem_neighborFinset v v).mp hvN))
      · exact Gᶜ.irrefl ((Gᶜ.mem_neighborFinset v v).mp hvS)
    have hInserted : Safe G (insert v (T.map emb)) :=
      safe_insert_local hBsafe hNoBare hNoTri
    have hCard := hCap _ hInserted
    rw [card_insert_of_notMem hvNot, card_map] at hCard
    omega
  let W := N \ I'
  let Wsub := univ \ I
  have hWmap : Wsub.map eN = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hiW, rfl⟩ := mem_map.mp hx
      refine mem_sdiff.mpr ⟨i.property, ?_⟩
      intro hiI'
      obtain ⟨j, hjI, hji⟩ := mem_map.mp hiI'
      have hji' : j = i := eN.injective hji
      exact (mem_sdiff.mp hiW).2 (hji' ▸ hjI)
    · intro hxW
      obtain ⟨hxN, hxNotI'⟩ := mem_sdiff.mp hxW
      let i : N := ⟨x, hxN⟩
      have hiNotI : i ∉ I := by
        intro hiI
        apply hxNotI'
        exact mem_map.mpr ⟨i, hiI, rfl⟩
      exact mem_map.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiNotI⟩, rfl⟩
  have hWiso : (H.induce (Wsub : Set N)) ≃g G.induce (W : Set (Fin n)) := by
    let F : {x // x ∈ Wsub} → {x // x ∈ W} :=
      fun x => ⟨eN x.1, by
        rw [← hWmap]
        exact mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
    have hFinj : Function.Injective F := by
      intro x y hxy
      apply Subtype.ext
      have hv : eN x.1 = eN y.1 :=
        congrArg (fun z : {z // z ∈ W} => z.1) hxy
      exact eN.injective hv
    have hFsurj : Function.Surjective F := by
      intro x
      have hxmap : x.1 ∈ Wsub.map eN := by rw [hWmap]; exact x.2
      obtain ⟨a, ha, hax⟩ := mem_map.mp hxmap
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      exact hax
    let eW := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
    exact ⟨eW, Iff.rfl⟩
  have hEdgeW : (G.induce (W : Set (Fin n))).edgeFinset.card ≤
      ((d - k) * (k - 1)) / 2 := by
    have hCore := active_complement_edges_bound H (root_neighborhood_triangleFree G hG v) hI hMax
    have hCore' := hCore
    change (H.induce (Wsub : Set N)).edgeFinset.card ≤ _ at hCore'
    rw [hWiso.card_edgeFinset_eq] at hCore'
    have hncard : Fintype.card (N : Set (Fin n)) = d := by
      change Fintype.card (G.neighborFinset v : Set (Fin n)) = G.degree v
      exact (Fintype.card_coe (G.neighborFinset v)).trans
        (G.card_neighborFinset_eq_degree v)
    change (G.induce (W : Set (Fin n))).edgeFinset.card ≤
      (Fintype.card (N : Set (Fin n)) - I.card) * (I.card - 1) / 2 at hCore'
    rw [hncard] at hCore'
    simpa [k, d, Wsub] using hCore'
  have hCost : (∑ i ∈ I, (G.degree i.1 - 1)) ≤ s * k := by
    have hEach (i : N) (hi : i ∈ I) : G.degree i.1 - 1 ≤ s := by
      have hSafe : Safe G (G.neighborFinset i.1) := by
        simpa [Safe, Bare] using
          Erdos151.Pack_Clique151Pivot_good_neighborhood G hG i.1
      have h := hCap (G.neighborFinset i.1) hSafe
      rw [G.card_neighborFinset_eq_degree] at h
      omega
    calc
      _ ≤ ∑ _i ∈ I, s := sum_le_sum (fun i hi => hEach i hi)
      _ = s * k := by simp [k, Nat.mul_comm]
  have hLedger := root_deletion_edge_identity G v I hI
  rw [← hJedge] at hLedger
  have hLedger' : (∑ y ∈ G.neighborFinset v, G.degree y) + J.edgeFinset.card =
      G.edgeFinset.card + (∑ i ∈ I, (G.degree i.1 - 1)) +
        (G.induce (W : Set (Fin n))).edgeFinset.card := by
    simpa [W, N, I'] using hLedger
  refine ⟨k, hk, J, hJfour, hSafeJ, ?_⟩
  have hsum : (∑ i ∈ I, (G.degree i.1 - 1)) +
      (G.induce (W : Set (Fin n))).edgeFinset.card ≤
        s * k + ((d - k) * (k - 1)) / 2 := Nat.add_le_add hCost hEdgeW
  calc
    _ = G.edgeFinset.card + (∑ i ∈ I, (G.degree i.1 - 1)) +
        (G.induce (W : Set (Fin n))).edgeFinset.card := hLedger'
    _ ≤ G.edgeFinset.card + s * k + ((G.degree v - k) * (k - 1)) / 2 := by
      dsimp [d] at hsum ⊢
      omega

#print axioms root_neighborhood_triangleFree
#print axioms retained_root_deletion_adapter

end Erdos151.Order67.Generalisation10.RootLuna
