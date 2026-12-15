import Order67Generalisation12PhysicalBridgeLuna
import Order67Generalisation12OriginalLabels
import Order67Generalisation12ContactBounds

/-! A single maximum retention set, saturated link and actual deletion per root. -/

namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph LinkBounds G12
open scoped Classical
noncomputable section

variable {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n)

theorem marked_original_card :
    markedDegree (labelOriginal G) v = (markedNbrs G v).card := by
  unfold markedDegree markedNbrs
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
  rfl

theorem original_partition :
    G.degree v = bareDegree G v + (markedNbrs G v).card := by
  let N := G.neighborFinset v
  have b : N.filter (Bare G v) = univ.filter (Bare G v) := by
    ext x
    simp only [N, mem_filter, mem_neighborFinset, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.1
  have m : N.filter (fun x => ¬ Bare G v x) = markedNbrs G v := by
    ext x
    simp [N, markedNbrs]
  have h := card_filter_add_card_filter_not (s := N) (Bare G v)
  rw [b,m] at h
  rw [← G.card_neighborFinset_eq_degree]
  exact h.symm

theorem marked_original_ne_one : (markedNbrs G v).card ≠ 1 := by
  intro h
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have hmem : x ∈ markedNbrs G v := hx.symm ▸ mem_singleton_self _
  obtain ⟨vx,nb⟩ := (mem_filter.mp hmem).2
  obtain ⟨z,zv,zx⟩ := Classical.byContradiction fun hn => nb ⟨vx,hn⟩
  have hz : z ∈ markedNbrs G v := mem_filter.mpr
    ⟨mem_univ _,zv.symm,fun bad => bad.2 ⟨x,vx.symm,zx.symm⟩⟩
  rw [hx] at hz
  exact zx.ne (mem_singleton.mp hz)

abbrev LinkAt := SimpleGraph {x // x ∈ markedNbrs G v}

structure SharedRoot (s : Nat) where
  e : Fin (markedDegree (labelOriginal G) v) ↪ Fin n
  F : SimpleGraph (Fin (markedDegree (labelOriginal G) v))
  A : Finset (Fin (markedDegree (labelOriginal G) v))
  row : ∀ z, (markedGraph (labelOriginal G)).Adj v z ↔ ∃ i, e i = z
  sub : G.comap e ≤ F
  tri : F.CliqueFree 3
  sat : ∀ J, F ≤ J → J.CliqueFree 3 → J ≤ F
  ind : F.IsIndepSet A
  mx : ∀ B : Finset (Fin (markedDegree (labelOriginal G) v)), F.IsIndepSet B → B.card ≤ A.card
  I : Finset (Fin n)
  image_eq : I = A.map e
  selected : ∀ x ∈ I, (markedGraph (labelOriginal G)).Adj v x
  link : LinkAt G v
  iso : link ≃g F
  extendsG : ∀ a b, G.Adj a.val b.val → link.Adj a b
  w : Nat
  tail_eq : w = (F.induce ((univ \ A : Finset _) : Set _)).edgeFinset.card
  residual : (G.induce ((G.neighborFinset v \ I : Finset _) : Set _)).edgeFinset.card ≤ w
  low : Nat
  tail : Nat
  lookup : linkProfile (G.degree v - bareDegree G v) I.card = some (low,tail)
  lower : low ≤ link.edgeFinset.card
  joint : w + low ≤ link.edgeFinset.card + tail
  order_eq : (rootDeletionVertices G v I).card = n - 1 - G.degree v + I.card
  budget : highCount (induceLabelled (labelOriginal G) (rootDeletionVertices G v I)) +
    highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0) ≤ Erdos151.Order67.highCount G
  drop : ∀ T, Safe (induceLabelled (labelOriginal G) (rootDeletionVertices G v I)) T →
    T.card + 1 ≤ s

theorem shared_root_exists (s : Nat) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) :
    Nonempty (SharedRoot G v s) := by
  let L := labelOriginal G
  obtain ⟨e,row,ht⟩ := actual_marked_link L v h4
  obtain ⟨F,A,sub,tf,sat,ind,mx,old⟩ := choose_link (L.graph.comap e) ht
  let I := A.map e
  have marked (x) (hx : x ∈ I) : (markedGraph L).Adj v x := by
    obtain ⟨i,_,hi⟩ := mem_map.mp hx
    exact (row x).mpr ⟨i,hi⟩
  have near : I ⊆ L.graph.neighborFinset v :=
    fun x hx => (L.graph.mem_neighborFinset _ _).mpr (marked x hx).1
  have indep : L.graph.IsIndepSet I := by
    intro x hx y hy ne adj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact old hi hj (fun he => ne (congrArg e he)) adj
  let f : Fin (markedDegree L v) → {x // x ∈ markedNbrs G v} :=
    fun i => ⟨e i,mem_filter.mpr ⟨mem_univ _,(row _).mpr ⟨i,rfl⟩⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h => e.injective (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨i,hi⟩ := (row x.val).mp (mem_filter.mp x.property).2
    exact ⟨i,Subtype.ext hi⟩
  let p := Equiv.ofBijective f bij
  let J := F.comap p.symm
  let iso : J ≃g F := SimpleGraph.Iso.comap p.symm F
  have extG (a b : {x // x ∈ markedNbrs G v}) (h : G.Adj a.val b.val) : J.Adj a b := by
    have eq (x : {x // x ∈ markedNbrs G v}) : e (p.symm x) = x.val :=
      congrArg Subtype.val (p.apply_symm_apply x)
    apply sub
    change G.Adj (e (p.symm a)) (e (p.symm b))
    rwa [eq,eq]
  have deg : G.degree v - bareDegree G v = markedDegree L v := by
    rw [original_partition, Nat.add_sub_cancel_left]
    exact (marked_original_card G v).symm
  have prof : ∃ m t, linkProfile (markedDegree L v) A.card = some (m,t) ∧
      m ≤ F.edgeFinset.card ∧
      (F.induce ((univ \ A : Finset _) : Set _)).edgeFinset.card + m ≤ F.edgeFinset.card + t := by
    by_cases h : 2 ≤ markedDegree L v
    · exact physical_link_profile F h tf sat A ind mx
    have ne : markedDegree L v ≠ 1 := by
      rw [show L = labelOriginal G from rfl,marked_original_card]
      exact marked_original_ne_one G v
    have zero : markedDegree L v = 0 := by omega
    have ac : A.card ≤ markedDegree L v := by simpa using card_le_univ A
    refine ⟨0,0,?_,Nat.zero_le _,?_⟩
    · rw [show A.card = 0 by omega,zero]
      rfl
    · have z := card_edgeFinset_add_card_compl_edgeFinset
        (F.induce ((univ \ A : Finset _) : Set _))
      change _ = (Fintype.card ↥(univ \ A)).choose 2 at z
      rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at z
      rw [show markedDegree L v - A.card = 0 by omega,show Nat.choose 0 2 = 0 by decide] at z
      omega
  obtain ⟨m,t,hp,hl,hj⟩ := prof
  have transport (K : LinkAt G v) (i : K ≃g F) :
      K.edgeFinset.card = F.edgeFinset.card := i.card_edgeFinset_eq
  refine ⟨⟨e,F,A,row,sub,tf,sat,ind,mx,I,rfl,marked,J,iso,extG,_,rfl,
    deleted_tail_bound L v e row F sub A,m,t,?_,?_,?_,?_,?_,
    root_deletion_child_safe_cap L s cap v I near indep marked⟩⟩
  · rw [deg,show I.card = A.card from card_map e]
    exact hp
  · rw [transport J iso]
    exact hl
  · rw [transport J iso]
    exact hj
  · have o := root_deletion_order L v I near
    rw [Fintype.card_fin] at o
    exact o
  · have bh := root_deletion_high_budget (labelOriginal G) v I marked
    rw [original_high_count, forbidden_degree_of_original] at bh
    simp only [highVertices,forbidden_degree_of_original] at bh
    exact bh

#print axioms shared_root_exists
end
end Erdos151.Order67.Generalisation12.Luna
