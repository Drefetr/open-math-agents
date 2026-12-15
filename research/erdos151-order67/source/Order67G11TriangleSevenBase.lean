import Order67G11TriangleLiftCoverage

/-! Induced degree and independence bookkeeping in one ambient graph. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

noncomputable def nb (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (v : Fin n) :=
  W.filter (G.Adj v)
noncomputable def dg (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (v : Fin n) :=
  (nb G W v).card
noncomputable def arcs (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :=
  ∑ v ∈ A, dg G B v
def Cap (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (s : Nat) :=
  ∀ T : Finset (Fin n), T ⊆ W → G.IsIndepSet T → T.card ≤ s

structure Row (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (s q E : Nat) : Prop where
  tri : G.CliqueFree 3
  cap : Cap G W s
  size : W.card = q
  sum : arcs G W W = 2*E

@[simp] theorem mem_nb : y ∈ nb G W x ↔ y ∈ W ∧ G.Adj x y := mem_filter
theorem sub_nb : nb G W x ⊆ W := filter_subset _ _
theorem dg_mono (sub : A ⊆ B) : dg G A x ≤ dg G B x :=
  card_le_card (filter_subset_filter _ sub)
theorem dg_le : dg G W x ≤ W.card := card_le_card sub_nb
theorem dg_pos : 0 < dg G W x ↔ ∃ y ∈ W, G.Adj x y := by
  simp [dg,card_pos,Finset.Nonempty]
theorem dg_eq (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : Fin n) :
    dg G W x = ∑ y ∈ W, if G.Adj x y then 1 else 0 := card_filter _ _
theorem arcs_comm (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    arcs G A B = arcs G B A := by
  simp_rw [arcs,dg_eq]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [G.adj_comm]
theorem dg_union (h : Disjoint A B) : dg G (A ∪ B) x = dg G A x + dg G B x := by
  simp only [dg_eq,sum_union h]
theorem arcs_union (h : Disjoint A B) : arcs G (A ∪ B) W = arcs G A W + arcs G B W :=
  sum_union h
theorem arcs_expand (h : Disjoint A B) : arcs G (A ∪ B) (A ∪ B) =
    arcs G A A + 2*arcs G A B + arcs G B B := by
  rw [arcs_union h,arcs_comm G A (A ∪ B),arcs_comm G B (A ∪ B),
    arcs_union h,arcs_union h,arcs_comm G B A]
  omega
theorem arcs_split (sub : A ⊆ W) : arcs G W W + arcs G A A =
    2*arcs G A W + arcs G (W \ A) (W \ A) := by
  have dis : Disjoint A (W \ A) := disjoint_left.mpr fun _ ha hd => (mem_sdiff.mp hd).2 ha
  have a := arcs_expand (G := G) dis
  rw [union_sdiff_of_subset sub] at a
  have b : arcs G A W = arcs G A A + arcs G A (W \ A) := by
    conv_lhs => rw [arcs_comm,← union_sdiff_of_subset sub]
    rw [arcs_union dis,arcs_comm G (W \ A)]
  omega

theorem floor (tri : G.CliqueFree 3) (hs : s ≤ 13) (cap : Cap G W s) :
    ∃ t, (liftedTriangleRow s)[W.card]? = some t ∧ 2*t ≤ arcs G W W := by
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
  have hc (T : Finset (Fin W.card)) (hi : J.IsIndepSet T) : T.card ≤ s := by
    rw [← card_map (f := e)]
    refine cap _ (by intro y hy; obtain ⟨j,_,rfl⟩ := mem_map.mp hy; exact inside j) ?_
    intro a ha b hb ne adj
    obtain ⟨i,hiT,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hjT,rfl⟩ := mem_map.mp hb
    exact hi hiT hjT (fun h => ne (congrArg e h)) adj
  obtain ⟨t,ht,he⟩ := lifted_triangle_graph_bound hs J
    (tri.comap (Embedding.comap e G).isContained) hc
  refine ⟨t,ht,(Nat.mul_le_mul_left 2 he).trans_eq ?_⟩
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

theorem edge_none (ind : G.IsIndepSet A) : arcs G A A = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [dg_eq]
  exact sum_eq_zero fun j hj => if_neg (fun h => ind hi hj h.ne h)

theorem cap_mono (cap : Cap G W s) (sub : A ⊆ W) : Cap G A s :=
  fun T h => cap T (Subset.trans h sub)

theorem cap_residual {r : Nat} (cap : Cap G W s) (ind : G.IsIndepSet A)
    (sub : A ⊆ W) (size : A.card + r = s) (rest : B ⊆ W) (dis : Disjoint A B)
    (miss : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Cap G B r := by
  intro T hT hi
  have u : G.IsIndepSet (↑(A ∪ T) : Set (Fin n)) := by
    intro x hx y hy ne xy
    rcases mem_union.mp hx with ha|ha <;> rcases mem_union.mp hy with hb|hb
    · exact ind ha hb ne xy
    · exact miss x ha y (hT hb) xy
    · exact miss y hb x (hT ha) xy.symm
    · exact hi ha hb ne xy
  have h := cap _ (union_subset sub (Subset.trans hT rest)) u
  rw [card_union_of_disjoint (dis.mono_right hT)] at h
  omega

theorem dg_decompose (sub : A ⊆ W) : dg G W x = dg G A x + dg G (W \ A) x := by
  conv_lhs => rw [← union_sdiff_of_subset sub]
  apply dg_union
  exact disjoint_left.mpr fun _ a h => (mem_sdiff.mp h).2 a

theorem dd (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ∑ x ∈ W, arcs G (nb G W x) W = ∑ x ∈ W, dg G W x * dg G W x := by
  simp only [arcs,nb,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => lhs; rw [dg_eq]
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by rw [G.adj_comm]; split <;> simp

noncomputable def rest (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (v : Fin n) :=
  W \ insert v (nb G W v)

@[simp] theorem mem_rest : y ∈ rest G W x ↔ y ∈ W ∧ y ≠ x ∧ ¬ G.Adj x y := by
  simp only [rest,mem_sdiff,mem_insert,mem_nb]
  tauto

theorem rest_size (hx : x ∈ W) :
    (rest G W x).card + 1 + dg G W x = W.card := by
  have sub : insert x (nb G W x) ⊆ W := insert_subset hx sub_nb
  have h := card_le_card sub
  have no : x ∉ nb G W x := fun h => (mem_nb.mp h).2.ne rfl
  rw [card_insert_of_notMem no] at h
  rw [rest,card_sdiff_of_subset sub,card_insert_of_notMem no,dg]
  omega

theorem row_delete {q E : Nat} (R : Row G W (s+1) q E) (hx : x ∈ W) :
    ∃ f, Row G (rest G W x) s (q-1-dg G W x) f ∧
        arcs G (nb G W x) W + f = E := by
  let N := nb G W x
  have miss : x ∉ N := fun h => (mem_nb.mp h).2.ne rfl
  have ind : G.IsIndepSet N := by
    intro i hi j hj ne ij
    exact R.tri _ (is3Clique_triple_iff.mpr ⟨(mem_nb.mp hi).2,(mem_nb.mp hj).2,ij⟩)
  have add (X : Finset (Fin n)) : arcs G (insert x N) X =
      dg G X x + arcs G N X := sum_insert miss
  have diag : arcs G (insert x N) (insert x N) = 2*dg G W x := by
    rw [add,arcs_comm G N,add,edge_none ind]
    have eq : nb G (insert x N) x = N := by
      ext y
      simp only [mem_nb,mem_insert]
      exact ⟨fun ⟨h,a⟩ => h.resolve_left (fun e => a.ne e.symm),fun h => ⟨Or.inr h,(mem_nb.mp h).2⟩⟩
    have eq' : nb G N x = N := by
      ext y
      rw [mem_nb]
      exact ⟨And.left,fun h => ⟨h,(mem_nb.mp h).2⟩⟩
    simp only [dg,eq,eq',add_zero]
    exact (two_mul _).symm
  have e := arcs_split (G := G) (A := insert x N) (W := W) (insert_subset hx sub_nb)
  rw [R.sum,diag,add] at e
  have sz := rest_size (G := G) hx
  rw [R.size] at sz
  have cap : Cap G (rest G W x) s :=
    cap_residual R.cap (A := {x}) (by simp) (singleton_subset_iff.mpr hx) (by simp [Nat.add_comm])
      sdiff_subset (disjoint_left.mpr (by simp)) (by simp)
  change 2*E+_ = _ + arcs G (rest G W x) (rest G W x) at e
  refine ⟨E-arcs G N W, ⟨R.tri,cap,by omega,by omega⟩,?_⟩
  change arcs G N W + _ = _
  omega

theorem arcs_even (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : ∃ e, arcs G W W = 2*e := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp [arcs]⟩
  | @insert x W h ih =>
    obtain ⟨e,eq⟩ := ih
    have dis : Disjoint ({x} : Finset (Fin n)) W := by simpa
    have z : arcs G {x} {x} = 0 := edge_none (by simp)
    have a := arcs_expand (G := G) dis
    rw [singleton_union,z,eq] at a
    exact ⟨arcs G {x} W + e,by omega⟩

theorem dg_filter (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (p : Fin n → Prop) [DecidablePred p] (x : Fin n) :
    dg G (W.filter p) x = ∑ y ∈ nb G W x, if p y then 1 else 0 := by
  rw [← card_filter,dg,nb,nb,filter_filter,filter_filter]
  simp only [and_comm]

end Erdos151.Order67.G11.TriangleSeven
