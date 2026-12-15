import Order67G11TriangleSevenCoverage
import Order67Generalisation11TriangleDeletion

/-! Two successive closed-neighbourhood deletions in a triangle-free comparison.
The second degree sum uses common neighbours in the original graph. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph TriangleSeven TriangleFloor
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

noncomputable def far (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => y ≠ x ∧ ¬ G.Adj x y

noncomputable def common (x y : Fin n) : Nat :=
  (G.neighborFinset x ∩ G.neighborFinset y).card

@[simp] theorem mem_far {x y : Fin n} : y ∈ far G x ↔ y ≠ x ∧ ¬ G.Adj x y := by
  simp [far]

private theorem nb_univ (x : Fin n) : nb G univ x = G.neighborFinset x := by
  ext y; simp

private theorem dg_univ (x : Fin n) : dg G univ x = G.degree x := by
  rw [dg,nb_univ,card_neighborFinset_eq_degree]

private theorem rest_univ (x : Fin n) : rest G univ x = far G x := by
  ext y; simp

theorem card_far (x : Fin n) : (far G x).card = n - 1 - G.degree x := by
  have s := rest_size (G := G) (mem_univ x)
  rw [rest_univ,dg_univ,card_univ,Fintype.card_fin] at s
  omega

theorem degree_split (x y : Fin n) (hy : y ∈ far G x) :
    G.degree y = common G x y + dg G (far G x) y := by
  have eq := dg_decompose (G := G) (x := y)
    (subset_univ (insert x (nb G univ x)))
  have a : nb G (insert x (nb G univ x)) y = G.neighborFinset x ∩ G.neighborFinset y := by
    ext z
    simp only [mem_nb,mem_insert,mem_univ,true_and,mem_inter,mem_neighborFinset]
    exact ⟨fun ⟨h,p⟩ => ⟨h.resolve_left (fun e => (mem_far G |>.mp hy).2 (e ▸ p.symm)),p⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [dg_univ,← rest,rest_univ] at eq
  unfold common
  rw [← a]
  exact eq

theorem sum_common (ht : G.CliqueFree 3) (x : Fin n) :
    (∑ y ∈ far G x, common G x y) + G.degree x =
      ∑ y ∈ G.neighborFinset x, G.degree y := by
  let N := nb G univ x
  have ind : G.IsIndepSet N := by
    intro i hi j hj ne ij
    exact ht _ (is3Clique_triple_iff.mpr ⟨(mem_nb.mp hi).2,(mem_nb.mp hj).2,ij⟩)
  have cm (y) : common G x y = dg G N y := by
    unfold common dg
    congr 1
    ext z; simp [N]
  have dis : x ∉ N := fun h => (mem_nb.mp h).2.ne rfl
  have add := sum_sdiff (f := dg G N) (subset_univ (insert x N))
  have root : dg G N x = G.degree x := by
    have eq : nb G N x = N := by ext z; simp [N]
    rw [dg,eq]; exact dg_univ G x
  rw [sum_insert dis,root,show (∑ y ∈ N, dg G N y) = 0 from edge_none ind,
    add_zero] at add
  change (∑ y ∈ rest G univ x, dg G N y) + G.degree x = arcs G univ N at add
  rw [arcs_comm,rest_univ] at add
  simp only [cm]
  rw [add]
  simp only [arcs,dg_univ,N,nb_univ]

/-- Relabel an induced row before applying either predecessor table. -/
private theorem feasible {r q E : Nat} {W : Finset (Fin n)}
    (R : Row G W r q E) : Feasible r q E := by
  rw [← R.size]
  let f : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (by simp)).symm
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  let J := G.comap e
  let : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  have inside (i) : e i ∈ W := (f i).property
  have hp : univ.map e = W := by
    ext y
    constructor
    · intro hy; obtain ⟨i,_,rfl⟩ := mem_map.mp hy; exact inside i
    · intro hy; obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hc (T : Finset (Fin W.card)) (hi : J.IsIndepSet T) : T.card ≤ r := by
    rw [← card_map (f := e)]
    refine R.cap _ (by intro y hy; obtain ⟨j,_,rfl⟩ := mem_map.mp hy; exact inside j) ?_
    intro a ha b hb ne adj
    obtain ⟨i,hiT,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hjT,rfl⟩ := mem_map.mp hb
    exact hi hiT hjT (fun h => ne (congrArg e h)) adj
  refine ⟨J,R.tri.comap (Embedding.comap e G).isContained,hc,?_⟩
  suffices 2*J.edgeFinset.card = arcs G W W by rw [R.sum] at this; omega
  rw [← J.sum_degrees_eq_twice_card_edges]
  unfold arcs
  refine sum_bij (fun i _ => e i) (fun i _ => inside i) (fun _ _ _ _ h => e.injective h)
    (fun y hy => by obtain ⟨a,ha,h⟩ := mem_map.mp (show y ∈ univ.map e from hp.symm ▸ hy); exact ⟨a,ha,h⟩) ?_
  intro i _
  have h : (J.neighborFinset i).map e = nb G W (e i) := by
    ext y
    simp only [mem_map,mem_nb,mem_neighborFinset]
    have mem : y ∈ W ↔ ∃ j, e j = y := by
      calc _ ↔ y ∈ univ.map e := by simp only [hp]
           _ ↔ _ := by simp
    rw [mem]
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,h⟩,h ▸ (show G.Adj (e i) (e j) from hj)⟩,
      fun ⟨⟨j,h⟩,hj⟩ => ⟨j,show G.Adj (e i) (e j) from h.symm ▸ hj,h⟩⟩
  rw [← J.card_neighborFinset_eq_degree,dg,← h,card_map]

private theorem row_bound {r q E : Nat} {W : Finset (Fin n)} {y : Fin n}
    {floors : List Nat} (R : Row G W (r+1) q E)
    (covered : Scalar.Covers (Feasible r) floors) (hy : y ∈ W) :
    arcs G (nb G W y) W + (floors[q-1-dg G W y]?).getD 10000 ≤ E := by
  obtain ⟨e,re,eq⟩ := row_delete R hy
  obtain ⟨t,h,b⟩ := covered (feasible G re)
  rw [h,Option.getD_some]
  omega

variable {s : Nat} {floors : List Nat} (ht : G.CliqueFree 3)
  (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ s+2)

include ht cap

theorem degree_le (x : Fin n) : G.degree x ≤ s+2 :=
  (degree_bounds G ht cap x).trans (Nat.min_le_left _ _)

private theorem original : Row G univ (s+2) n G.edgeFinset.card := by
  exact ⟨ht,fun S _ => cap S,by simp,by simp only [arcs,dg_univ,G.sum_degrees_eq_twice_card_edges]⟩

private theorem child (x : Fin n) :
    ∃ f, Row G (far G x) (s+1) (n - 1 - G.degree x) f ∧
      (∑ y ∈ G.neighborFinset x, G.degree y) + f = G.edgeFinset.card := by
  obtain ⟨f,r,e⟩ := row_delete (original G ht cap) (mem_univ x)
  exact ⟨f,by simpa only [rest_univ,dg_univ] using r,
    by simpa only [arcs,nb_univ,dg_univ] using e⟩

theorem child_degree (x y : Fin n) (hy : y ∈ far G x) :
    G.degree y - common G x y ≤ s+1 := by
  obtain ⟨f,r,_⟩ := child G ht cap x
  rw [degree_split G x y hy,Nat.add_sub_cancel_left]
  exact row_degree r hy

theorem one_step (covered : Scalar.Covers (Feasible (s+1)) floors) (x : Fin n) :
    (∑ y ∈ G.neighborFinset x, G.degree y) + (floors[n-1-G.degree x]?).getD 10000
      ≤ G.edgeFinset.card := by
  simpa only [arcs,nb_univ,dg_univ] using
    row_bound G (original G ht cap) covered (mem_univ x)

theorem two_step (covered : Scalar.Covers (Feasible s) floors) (x : Fin n) :
    (∑ y ∈ far G x, ((G.degree y - common G x y)^2 +
      (floors[n-1-G.degree x-1-(G.degree y-common G x y)]?).getD 10000)) +
      (n-1-G.degree x) * (∑ y ∈ G.neighborFinset x, G.degree y)
        ≤ (n-1-G.degree x)*G.edgeFinset.card := by
  obtain ⟨f,r,eq⟩ := child G ht cap x
  have bound := sum_le_sum (s := far G x) (fun y hy =>
    row_bound G r covered hy)
  rw [sum_add_distrib,dd,← sum_add_distrib,sum_const,smul_eq_mul,r.size] at bound
  rw [← eq,mul_add,add_comm (_ * _) (_ * f)]
  apply Nat.add_le_add_right
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro y hy
  rw [degree_split G x y hy,Nat.add_sub_cancel_left,pow_two]

#print axioms degree_le
#print axioms one_step
#print axioms two_step
#print axioms sum_common
#print axioms child_degree
#print axioms card_far
end Erdos151.Order67.G11.Pair
