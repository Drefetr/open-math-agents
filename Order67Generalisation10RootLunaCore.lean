import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Graph-level root deletion for Generalisation 10. -/

namespace Erdos151.Order67.Generalisation10.RootLuna

open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
/-- Degree in an induced graph is the number of ambient neighbors retained. -/
theorem induced_degree_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (R : Finset α) (x : R) :
    (G.induce (R : Set α)).degree x = (R.filter (G.Adj x.1)).card := by
  classical
  let B := G.induce (R : Set α)
  have hMap : (B.neighborFinset x).map (Function.Embedding.subtype (fun y => y ∈ R)) =
      R.filter (G.Adj x.1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨a.property, (B.mem_neighborFinset _ _).mp ha⟩
    · intro hy
      obtain ⟨hyR, hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_map.mpr ⟨⟨y, hyR⟩, (B.mem_neighborFinset _ _).mpr hxy, rfl⟩
  change B.degree x = _
  rw [← B.card_neighborFinset_eq_degree, ← hMap, Finset.card_map]

/-- The active vertices of a finite graph: those incident to at least one edge. -/
def active (H : SimpleGraph α) [DecidableRel H.Adj] : Finset α :=
  univ.filter fun x => 0 < H.degree x

/-- `I` is a maximum independent set among the active vertices of `H`. -/
def activeMaximal (H : SimpleGraph α) [DecidableRel H.Adj] (I : Finset α) : Prop :=
  (∀ x ∈ I, x ∈ active H) ∧
  (∀ J : Finset α, H.IsIndepSet (J : Set α) →
    (∀ x ∈ J, x ∈ active H) → J.card ≤ I.card)

/-- The active vertices have a maximum independent set, obtained from a maximum independent
set of the induced active subgraph. -/
theorem exists_active_maximum (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ I : Finset α, H.IsIndepSet (I : Set α) ∧ activeMaximal H I := by
  classical
  let A := active H
  let HA := H.induce (A : Set α)
  obtain ⟨I₀, hI₀⟩ := HA.maximumIndepSet_exists
  let e : {x // x ∈ A} ↪ α := ⟨Subtype.val, fun x y h => Subtype.ext h⟩
  let I := I₀.map e
  have hI : H.IsIndepSet (I : Set α) := by
    intro x hx y hy hne hxy
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    exact hI₀.isIndepSet hx₀ hy₀ (fun h => hne (congrArg e h)) hxy
  have hActive : ∀ x ∈ I, x ∈ A := by
    intro x hx
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_map.mp hx
    exact x₀.property
  have hMax : ∀ J : Finset α, H.IsIndepSet (J : Set α) →
      (∀ x ∈ J, x ∈ A) → J.card ≤ I.card := by
    intro J hJ hJactive
    let g : {x // x ∈ J} ↪ {x // x ∈ A} :=
      ⟨fun x => ⟨x.1, hJactive x.1 x.2⟩, by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : {x // x ∈ A} => z.1) h⟩
    let J₀ := J.attach.map g
    have hJ₀ind : HA.IsIndepSet (J₀ : Set {x // x ∈ A}) := by
      intro x hx y hy hne hxy
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
      have hneVal : x₀.1 ≠ y₀.1 := by
        intro hval
        apply hne
        exact Subtype.ext hval
      exact hJ x₀.property y₀.property hneVal hxy
    have hCard : J₀.card = J.card := by simp [J₀]
    have hMaxCard := hI₀.maximum J₀ hJ₀ind
    rw [hCard] at hMaxCard
    simpa [I] using hMaxCard
  refine ⟨I, hI, ?_⟩
  change (∀ x ∈ I, x ∈ active H) ∧
    (∀ J : Finset α, H.IsIndepSet (J : Set α) →
      (∀ x ∈ J, x ∈ active H) → J.card ≤ I.card)
  exact ⟨hActive, hMax⟩

/-- In a triangle-free graph, every active neighbourhood is an independent set of active
vertices. Thus an active-maximal independent set bounds every active degree. -/
theorem degree_le_of_activeMaximal (H : SimpleGraph α) [DecidableRel H.Adj]
    (hTriangleFree : H.CliqueFree 3) {I : Finset α}
    (hMax : activeMaximal H I) (x : α) : H.degree x ≤ I.card := by
  classical
  let N := H.neighborFinset x
  have hNind : H.IsIndepSet (N : Set α) := by
    rw [H.coe_neighborFinset]
    exact H.isIndepSet_neighborSet_of_triangleFree hTriangleFree x
  have hNactive : ∀ y ∈ N, y ∈ active H := by
    intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hyx : H.Adj y x := H.adj_symm ((H.mem_neighborFinset x y).mp hy)
    have hxN : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hyx
    rw [← H.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, hxN⟩
  have hMaxN : N.card ≤ I.card := hMax.2 N hNind hNactive
  simpa [N, H.card_neighborFinset_eq_degree] using hMaxN

/-- Maximality supplies the required neighbor in the chosen support for every active
vertex outside it. -/
theorem active_has_neighbor_in_maximum (H : SimpleGraph α) [DecidableRel H.Adj]
    {I : Finset α} (hI : H.IsIndepSet (I : Set α)) (hMax : activeMaximal H I)
    {x : α} (hx : x ∈ active H) (hxI : x ∉ I) : ∃ y ∈ I, H.Adj x y := by
  classical
  by_contra hnone
  have hInsertInd : H.IsIndepSet ((insert x I : Finset α) : Set α) := by
    intro a ha b hb hne hab
    rcases Finset.mem_insert.mp ha with rfl | haI
    · rcases Finset.mem_insert.mp hb with rfl | hbI
      · exact False.elim (hne rfl)
      · exact hnone ⟨b, hbI, hab⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbI
      · exact hnone ⟨a, haI, H.adj_symm hab⟩
      · exact hI haI hbI hne hab
  have hInsertActive : ∀ y ∈ insert x I, y ∈ active H := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact hx
    · exact hMax.1 y hyI
  have h := hMax.2 (insert x I) hInsertInd hInsertActive
  rw [Finset.card_insert_of_notMem hxI] at h
  omega

/-- Deleting a maximum independent set among the active vertices leaves at most
`(d-k)(k-1)/2` edges in a triangle-free graph. -/
theorem active_complement_edges_bound (H : SimpleGraph α) [DecidableRel H.Adj]
    (hTriangleFree : H.CliqueFree 3) {I : Finset α}
    (hI : H.IsIndepSet (I : Set α)) (hMax : activeMaximal H I) :
    (H.induce ((univ \ I : Finset α) : Set α)).edgeFinset.card ≤
      ((Fintype.card α - I.card) * (I.card - 1)) / 2 := by
  classical
  let W := univ \ I
  let HW := H.induce (W : Set α)
  have hWcard : W.card = Fintype.card α - I.card := by
    dsimp [W]
    rw [card_sdiff_of_subset (subset_univ I), card_univ]
  have hdeg (x : W) : HW.degree x ≤ I.card - 1 := by
    have hxnot : (x : α) ∉ I := (mem_sdiff.mp x.property).2
    by_cases hzero : H.degree x = 0
    · have hIndeg : HW.degree x = 0 := by
        rw [induced_degree_eq_card_filter H W x]
        have hNcard : (H.neighborFinset (x : α)).card = 0 := by
          rw [← H.card_neighborFinset_eq_degree] at hzero
          exact hzero
        have hN : H.neighborFinset (x : α) = ∅ := card_eq_zero.mp hNcard
        have hSub : W.filter (H.Adj (x : α)) ⊆ H.neighborFinset (x : α) := by
          intro z hz
          exact (H.mem_neighborFinset (x : α) z).mpr (mem_filter.mp hz).2
        have hle := card_le_card hSub
        rw [hN] at hle
        exact Nat.eq_zero_of_le_zero (by simpa using hle)
      rw [hIndeg]
      omega
    · have hxActive : (x : α) ∈ active H := by
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        omega
      have hFullDegree := degree_le_of_activeMaximal H hTriangleFree hMax x
      obtain ⟨y, hyI, hxy⟩ := active_has_neighbor_in_maximum H hI hMax hxActive hxnot
      have hyNotW : y ∉ W := by simp [W, hyI]
      let A := W.filter (H.Adj (x : α))
      have hSub : insert y A ⊆ H.neighborFinset (x : α) := by
        intro z hz
        rcases mem_insert.mp hz with hzy | hzA
        · subst z
          exact (H.mem_neighborFinset (x : α) y).mpr hxy
        · exact (H.mem_neighborFinset (x : α) z).mpr (mem_filter.mp hzA).2
      have hCardInsert := card_le_card hSub
      have hDis : y ∉ A := fun hyA => hyNotW (mem_filter.mp hyA).1
      have hAcard : A.card + 1 ≤ H.degree x := by
        rw [card_insert_of_notMem hDis, H.card_neighborFinset_eq_degree] at hCardInsert
        exact hCardInsert
      have hIndeg : HW.degree x = A.card := by
        rw [induced_degree_eq_card_filter H W x]
      rw [hIndeg]
      omega
  have hsum' : (∑ x : W, HW.degree x) ≤ W.card * (I.card - 1) := by
    calc
      _ ≤ ∑ _x : W, (I.card - 1) := sum_le_sum (fun x _ => hdeg x)
      _ = W.card * (I.card - 1) := by simp [Nat.mul_comm]
  have hhand : (∑ x : W, HW.degree x) = 2 * HW.edgeFinset.card := by
    exact HW.sum_degrees_eq_twice_card_edges
  rw [hhand] at hsum'
  have hbound : HW.edgeFinset.card ≤ W.card * (I.card - 1) / 2 := by omega
  rw [hWcard] at hbound
  exact hbound


#print axioms degree_le_of_activeMaximal
#print axioms exists_active_maximum
#print axioms active_has_neighbor_in_maximum
#print axioms active_complement_edges_bound

end Erdos151.Order67.Generalisation10.RootLuna
