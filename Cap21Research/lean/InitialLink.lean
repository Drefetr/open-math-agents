import ComponentBound

/-! A link in a witness supported on the current live set. The witness
    need not contain the distinguished edge. The initial statements
    follow by starting with every vertex present. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} {P : Finset (Fin n)}

private theorem unique_pair {A : Finset (Fin n)} {i j u v : Fin n} (few : A.card ≤ 2)
    (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) (hu : u ∈ A) (hv : v ∈ A) (uv : u ≠ v) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  have eq : ({i,j} : Finset _) = A := eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simpa [ne] using few)
  rw [← eq] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  grind

/-- The other end j of an edge in the current link must also be
    outside the neighbourhood of x. Count i only once per centre y. -/
def endpointIn (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (x y i : Fin n) : Prop :=
  (markedGraph G).Adj y i ∧ ¬ G.Adj x i ∧ i ≠ x ∧
    ∃ j ∈ L, ¬ G.Adj x j ∧ (markedGraph G).Adj i j ∧ (markedGraph G).Adj y j

/-- Splitting the link by adjacency to x leaves at least two distinct
    monochromatic edges. All of their endpoints are on the outside. -/
theorem three_live_endpoints (h4 : G.CliqueFree 4) (on : y ∈ liveSet G P) (xy : G.Adj x y) :
    3 ≤ ((liveSet G P).filter (endpointIn G (liveSet G P) x y)).card := by
  let B := (liveSet G P).filter (endpointIn G (liveSet G P) x y)
  obtain ⟨Q,w,sp,u,e⟩ := (mem_filter.mp on).2
  have sub (i) (hi : i ∈ Q.neighborFinset y) : i ∈ liveSet G P ∧ (markedGraph G).Adj y i := by
    have edge := (mem_neighborFinset _ _ _).mp hi
    exact ⟨mem_filter.mpr ⟨sp i ⟨y,edge.symm⟩,Q,w,sp,y,edge.symm⟩,w.1 edge⟩
  have hard := hard_link w.2 (show y ∈ sites Q from mem_sites.mpr ⟨u,e⟩)
  by_contra! small
  have few : B.card ≤ 2 := by unfold B; omega
  let paint (i) := decide (G.Adj x i)
  have mono (i j) (hi : i ∈ Q.neighborFinset y) (hj : j ∈ Q.neighborFinset y)
      (edge : Q.Adj i j) (eq : paint i = paint j) : i ∈ B ∧ j ∈ B := by
    have same : G.Adj x i ↔ G.Adj x j := decide_eq_decide.mp eq
    have ij := (w.1 edge).1
    have ni : ¬ G.Adj x i := fun a => graphCliqueFour_false h4 xy a (same.mp a)
      (sub i hi).2.1 ij (sub j hj).2.1.symm
    have nj := mt same.mpr ni
    obtain ⟨ia,yi⟩ := sub i hi
    obtain ⟨ja,yj⟩ := sub j hj
    exact ⟨mem_filter.mpr ⟨ia,yi,ni,fun r => nj (r ▸ ij),j,ja,nj,w.1 edge,yj⟩,
      mem_filter.mpr ⟨ja,yj,nj,fun r => ni (r ▸ ij.symm),i,ia,ni,w.1 edge.symm,yi⟩⟩
  apply hard
  refine ⟨paint,?_⟩
  intro i j a b hi hj edge eq ha hb other same
  obtain ⟨p,q⟩ := mono i j hi hj edge eq
  obtain ⟨r,s⟩ := mono a b ha hb other same
  exact unique_pair few p q (show Q.Adj i j from edge).ne r s (show Q.Adj a b from other).ne

/-- At least two live marked neighbours of i must remain outside the
    centres it supplies. A single remaining neighbour would force all
    centres to be adjacent to it, contradicting the link bound at i. -/
theorem live_endpoint_capacity {A : Finset (Fin n)} {i : Fin n}
    (h4 : G.CliqueFree 4) (on : i ∈ liveSet G P)
    (sub : A ⊆ liveSet G P) (adj : ∀ y ∈ A, G.Adj x y) :
    ((A.filter fun y => endpointIn G (liveSet G P) x y i).card:ℤ) ≤ 6 + extraAt G P i := by
  let H := (liveSet G P).filter ((markedGraph G).Adj i)
  let C := A.filter fun y => endpointIn G (liveSet G P) x y i
  have size : (H.card:ℤ) = 8 + extraAt G P i := by
    rw [extraAt,into_card]
    unfold H
    omega
  have nn : 0 ≤ extraAt G P i := live_weight_nonneg h4 on
  have inside : C ⊆ H := fun y hy =>
    mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2.1.symm⟩
  change (C.card:ℤ) ≤ 6 + extraAt G P i
  by_contra! many
  have few : (H \ C).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card inside
    omega
  have other (y) (hy : y ∈ C) : ∃ j ∈ H \ C, G.Adj i j ∧ G.Adj y j := by
    obtain ⟨j,ja,nj,ij,yj⟩ := (mem_filter.mp hy).2.2.2.2
    exact ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ja,ij⟩,
      fun h => nj (adj j (mem_filter.mp h).1)⟩,ij.1,yj.1⟩
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨j,hj,ij,_⟩ := other y hy
  have outside : (liveSet G P).filter (endpointIn G (liveSet G P) j i) ⊆ H \ C := by
    intro v hv
    obtain ⟨va,iv,off,_⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨va,iv⟩,?_⟩
    intro vc
    obtain ⟨a,ha,_,e⟩ := other v vc
    have eq := card_le_one.mp few _ ha _ hj
    exact off (eq ▸ e.symm)
  have := (three_live_endpoints h4 on ij.symm).trans (card_le_card outside)
  omega

def endpoint (G : SimpleGraph (Fin n)) := endpointIn G (activeSet G)

theorem three_endpoints (h4 : G.CliqueFree 4) (on : y ∈ activeSet G) (xy : G.Adj x y) :
    3 ≤ ((activeSet G).filter (endpoint G x y)).card := by
  unfold endpoint
  rw [← root_live] at on ⊢
  exact three_live_endpoints h4 on xy

theorem endpoint_capacity {A : Finset (Fin n)} {i : Fin n}
    (h4 : G.CliqueFree 4) (on : i ∈ activeSet G)
    (eight : into (markedGraph G) (activeSet G) i = 8)
    (sub : A ⊆ activeSet G) (adj : ∀ y ∈ A, G.Adj x y) :
    (A.filter fun y => endpoint G x y i).card ≤ 6 := by
  unfold endpoint
  rw [← root_live] at on eight sub ⊢
  have := live_endpoint_capacity h4 on sub adj
  rw [extraAt,eight] at this
  omega

#print axioms three_live_endpoints
#print axioms live_endpoint_capacity
#print axioms three_endpoints
#print axioms endpoint_capacity
end
end Erdos151.Adaptive.Component
