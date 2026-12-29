import OuterGraph75

/-! Size identities, separation, guards and private prescriptions for the
old part of the ambient graph. No rankedness or cube hypothesis is used. -/

namespace Price58.R6.Outer75.Plan
open Finset Sum Walk Contracts
noncomputable section
variable {V : Type} [DecidableEq V] {h : ℕ} (p : Plan V h) (m : ℕ) (hm : p.threshold ≤ m)

theorem off : Disjoint (p.M m) (p.W m) := by
  refine disjoint_left.mpr ?_
  intro x hx hw
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  obtain ⟨w,_,eq⟩ := mem_map.mp hw
  cases eq

private theorem apart (i : V) (hi : i ∈ p.D.S) (j : V) (hj : j ∈ p.D.S) (ne : i ≠ j) :
    Disjoint (p.layer m i) (p.layer m j) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨u,rfl⟩ := p.layer_mem m hi hx
  obtain ⟨v,eq⟩ := p.layer_mem m hj hy
  have q : ((⟨j,hj⟩,v) : p.Copies) = (⟨i,hi⟩,u) := (p.priv m).injective eq
  exact ne (congrArg (fun t : p.Copies => t.1.val) q.symm)

private theorem cls_apart (j i : V) (hi : i ∈ p.D.S) :
    Disjoint (p.cls m j) (p.M m ∪ p.layer m i) := by
  refine disjoint_left.mpr ?_
  intro x hx h
  obtain ⟨u,rfl⟩ := p.cls_mem m hx
  rcases mem_union.mp h with h|h
  · obtain ⟨v,_,eq⟩ := mem_map.mp h
    cases eq
  · obtain ⟨v,eq⟩ := p.layer_mem m hi h
    cases eq

private theorem free (t : Finset V) (ht : p.D.A t ∨ p.D.B t) :
    (p.G m hm).oldPart.Free (t.biUnion (p.cls m)) := by
  intro x hx y hy edge
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  obtain ⟨u,rfl⟩ := p.cls_mem m hx
  obtain ⟨v,rfl⟩ := p.cls_mem m hy
  exact disjoint_left.mp (p.D.independent t ht i hi) (show j ∈ p.D.N i from edge) hj

private theorem freeW (t : Finset V) (dis : Disjoint t p.D.S)
    (ind : (p.G m hm).oldPart.Free (t.biUnion (p.cls m))) :
    (p.G m hm).oldPart.Free (t.biUnion (p.cls m) ∪ p.W m) := by
  refine ind.union ?_ ?_
  · intro x hx y hy edge
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hy
    exact edge
  · intro x hx y hy edge
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨u,rfl⟩ := p.cls_mem m hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hy
    exact disjoint_left.mp dis hi edge

private theorem guards (x : p.U m) (hx : x ∈ p.cls m p.D.zero ∪ p.W m)
    (y : p.U m) (hy : y ∈ p.cls m p.D.zero ∪ p.W m) :
    (p.G m hm).oldPart.Protected h x y := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt p.D.large)
  have sees (a : p.U m) (ha : a ∈ p.cls m p.D.zero ∪ p.W m)
      (z : p.U m) (hz : z ∈ p.cls m i) : (p.G m hm).oldPart.adj a z := by
    obtain ⟨v,rfl⟩ := p.cls_mem m hz
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨u,rfl⟩ := p.cls_mem m ha
      change i ∈ p.D.N p.D.zero
      rwa [p.D.origin]
    · obtain ⟨w,_,rfl⟩ := mem_map.mp ha
      exact hi
  refine ⟨?_,p.cls m i,by rw [p.cls_card]; exact (p.room m hm i).2.1,
    fun z hz => ⟨sees x hx z hz,sees y hy z hz⟩⟩
  have ind : (p.G m hm).oldPart.Free (({p.D.zero} : Finset V).biUnion (p.cls m)) := by
    rw [singleton_biUnion]
    intro u hu v hv e
    obtain ⟨_,rfl⟩ := p.cls_mem m hu
    obtain ⟨_,rfl⟩ := p.cls_mem m hv
    exact p.D.loopless p.D.zero e
  have b := p.freeW m hm _ (disjoint_singleton_left.mpr p.D.not_zero) ind
  rw [singleton_biUnion] at b
  exact b x hx y hy

/-- View a private cover as a set of subtype labels before mapping it
to a specific copy. -/
private def chosen (y : p.Y) := univ.filter (fun z : p.Y => z.val ∈ p.pool y)

private theorem chosen_card (y : p.Y) : (p.chosen y).card = p.L.k := by
  let inc : p.Y ↪ p.L.U := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (p.chosen y).map inc = p.pool y := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hz).2
    · intro hx
      exact mem_map.mpr ⟨⟨x,(p.pool_spec y).1 hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [← card_map inc, eq]
  exact (p.pool_spec y).2.2.1

private theorem prescribed (j : V) (x : p.U m) (hx : x ∈ p.cls m j)
    (i : V) (hi : i ∈ p.D.S) (adj : p.D.home i ∈ p.D.N j) :
    ∃ R : Finset (p.U m), R ⊆ p.layer m i ∧ R.card = p.L.k ∧
      ∀ y ∈ R, (p.G m hm).oldPart.adj x y := by
  obtain ⟨t,rfl⟩ := p.cls_mem m hx
  let y := p.pick m hm (p.slot m j t)
  rw [p.layer_eq m ⟨i,hi⟩]
  refine ⟨(p.chosen y).map (p.put m ⟨i,hi⟩),map_subset_map.mpr (subset_univ _),
    by rw [card_map,p.chosen_card],?_⟩
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hu
  exact ⟨adj,(mem_filter.mp hz).2⟩

theorem repeatCover (i : V) (hi : i ∈ p.D.S) (j : V) (adj : p.D.home i ∈ p.D.N j)
    (y : p.U m) (hy : y ∈ p.layer m i) :
    ∃ a ⊆ p.cls m j, (p.extra m).card + 2 < a.card ∧ ∀ x ∈ a, (p.G m hm).oldPart.adj x y := by
  obtain ⟨v,rfl⟩ := p.layer_mem m hi hy
  let rep : Fin (p.e + 3) ↪ p.Y × Fin (p.e + 3) :=
    ⟨fun t => (v,t),fun _ _ eq => congrArg Prod.snd eq⟩
  let label := (p.slot m j).trans (p.point m)
  refine ⟨univ.map ((rep.trans (p.tickets m hm j)).trans label),?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨p.tickets m hm j (v,t),mem_univ _,rfl⟩
  · rw [p.extra_card,card_map,card_univ,Fintype.card_fin]
    omega
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_map.mp hx
    refine ⟨adj,?_⟩
    change v.val ∈ p.pool (p.pick m hm (p.slot m j (p.tickets m hm j (v,t))))
    rw [p.pick_slot]
    exact (p.pool_spec v).2.1

def raw : Raw p.D (p.U m) (p.D.S.card * m) where
  H := (p.G m hm).oldPart
  cls := p.cls m
  layer := p.layer m
  M := p.M m
  W := p.W m
  tag := p.tag m
  k := p.L.k
  m := m
  link := imageLink (p.f m) p.C.link
  capacity := rfl
  cls_tag := by
    intro i u hu
    obtain ⟨_,rfl⟩ := p.cls_mem m hu
    rfl
  layer_tag := by
    intro i hi u hu
    obtain ⟨_,rfl⟩ := p.layer_mem m hi hu
    rfl
  layer_apart := p.apart m
  cls_apart := p.cls_apart m
  cls_W := by
    intro i
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,rfl⟩ := p.cls_mem m hx
    obtain ⟨v,_,eq⟩ := mem_map.mp hy
    cases eq
  cls_size := by
    intro j hj
    rw [p.cls_card]
    have eq := Nat.sub_add_cancel (p.room m hm j).1
    simpa only [n,debit,if_neg hj] using eq
  zero_size := by
    rw [p.cls_card, Nat.add_assoc]
    have eq := Nat.sub_add_cancel (p.room m hm p.D.zero).1
    simpa only [n,debit,if_true,W,card_map,card_univ,w] using eq
  cls_edges := by
    intro i j ij x hx y hy
    obtain ⟨_,rfl⟩ := p.cls_mem m hx
    obtain ⟨_,rfl⟩ := p.cls_mem m hy
    exact ij
  sees_W := by
    intro i hi x hx y hy
    obtain ⟨_,rfl⟩ := p.cls_mem m hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hy
    exact hi
  prescribed := p.prescribed m hm
  a_free t a := p.free m hm t (.inl a)
  a_cross := by
    intro t a i hi home x hx y hy edge
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,rfl⟩ := p.cls_mem m hx
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨_,_,rfl⟩ := mem_map.mp hy
      exact edge
    · obtain ⟨v,rfl⟩ := p.layer_mem m hi hy
      exact disjoint_left.mp (p.D.independent _ (.inl a) _ hj) edge.1 home
  b_free t b := p.freeW m hm t (p.D.b_disj t b) (p.free m hm t (.inr b))
  guards x hx y hy _ := p.guards m hm x hx y hy

include hm in
theorem slack : (p.extra m).card + p.D.S.card + 4 < m := by
  rw [p.extra_card]
  unfold threshold at hm
  omega

end
end Price58.R6.Outer75.Plan
