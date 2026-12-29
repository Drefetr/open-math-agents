import HostPrice

/-! Relabel one private selector inside a larger graph. Assignments to the
three roots stay unchanged. A retraction defines total markers and assignments
off the copy, but only values inside the copy enter the proofs. -/

namespace Price58.R6
open Finset

variable {T U : Type} {H : Graph T} {J : Graph U}

private theorem freeMap75 (f : T ↪ U) {D B : Finset T}
    (induced : ∀ x ∈ D, ∀ y ∈ D, J.adj (f x) (f y) ↔ H.adj x y)
    (sub : B ⊆ D) (free : H.Free B) : J.Free (B.map f) := by
  intro x hx y hy e
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact free u hu v hv ((induced u (sub hu) v (sub hv)).mp e)

variable [DecidableEq T] [DecidableEq U] {M Y : Finset T} {k : ℕ}

private def patternMap75 {O P : Finset ℕ} {last : ℕ} {zero one group : ℕ → Finset T}
    {marker : T ⊕ Fin 3 → T}
    (p : ProperPattern H M Y k O P last zero one group marker)
    (f : T ↪ U) (induced : ∀ x ∈ M ∪ Y, ∀ y ∈ M ∪ Y, J.adj (f x) (f y) ↔ H.adj x y)
    (points : ∀ i ∈ O, zero i ∪ (group i ∪ one i) ⊆ Y)
    (r : U → T) (left : Function.LeftInverse r f) :
    ProperPattern J (M.map f) (Y.map f) k O P last
      (fun i => (zero i).map f) (fun i => (one i).map f) (fun i => (group i).map f)
      (fun a => f (marker (Sum.map r id a))) := by
  have inB : p.B ⊆ M ∪ Y := p.subset.trans subset_union_right
  have inZ : p.Z ⊆ M ∪ Y := p.pattern.trans inB
  let e : T ⊕ Fin 3 → U ⊕ Fin 3 := Sum.map f id
  have back : Function.LeftInverse (Sum.map r id) e := by
    rintro (x|a)
    · exact congrArg Sum.inl (left x)
    · rfl
  have old (t : T ⊕ Fin 3) (u : U) (h : e t = .inl u) :
      ∃ v, t = .inl v ∧ f v = u := by
    cases t with
    | inl v => exact ⟨v, rfl, Sum.inl.inj h⟩
    | inr a => cases h
  refine {
    first := p.first
    valid := p.valid
    omitted := p.omitted
    last_only := p.last_only
    B := p.B.map f
    Z := p.Z.map f
    assign := fun u => e (p.assign (r u))
    subset := map_subset_map.mpr p.subset
    pattern := map_subset_map.mpr p.pattern
    size := (card_map _).trans p.size
    free := freeMap75 f induced inB p.free
    avoids := (disjoint_map f).mpr p.avoids
    shape := ?_
    sees_one := ?_
    sees_group := ?_
    distinct := ?_
    nonroot := ?_
    once := ?_
    core_edges := ?_
  }
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    simpa only [mem_map'] using p.shape x hx
  · intro u hu i hi skip v hv
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have yp := points i hi (mem_union_right _ (mem_union_right _ hy))
    exact (induced z (inZ hz) y (mem_union_right _ yp)).mpr (p.sees_one z hz i hi skip y hy)
  · intro u hu v hv ne
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    rw [left z, back (p.assign z)] at ne
    have yp := points p.first p.valid (mem_union_right _ (mem_union_left _ hy))
    exact (induced z (inZ hz) y (mem_union_right _ yp)).mpr
      (p.sees_group z hz y hy (fun eq => ne (congrArg f eq)))
  · intro u hu v hv eq
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    rw [left z, left w, back (p.assign z), back (p.assign w)] at eq
    rw [left z, left w]
    exact congrArg e (p.distinct z hz w hw (f.injective eq))
  · intro u hu v eq
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
    rw [left z] at eq
    obtain ⟨x, ax, rfl⟩ := old _ _ eq
    obtain ⟨xm, zx⟩ := p.nonroot z hz x ax
    exact ⟨mem_map_of_mem f xm, (induced z (inZ hz) x (mem_union_left _ xm)).mpr zx⟩
  · intro u hu v hv x eq eq'
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hu
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    rw [left z] at eq
    rw [left w] at eq'
    obtain ⟨y, ay, _⟩ := old _ _ eq
    exact congrArg f (p.once z hz w hw y ay ((back.injective (eq'.trans eq.symm)).trans ay))
  · intro u hu v hv adj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have xy := (induced x (inB hx) y (mem_union_left _ hy)).mp adj
    rcases p.core_edges x hx y hy xy with eq | ⟨hz, eq⟩
    · left
      change f x = f (marker (Sum.inl (r (f y))))
      rw [left y, eq]
    · right
      rw [left x, eq]
      exact ⟨mem_map_of_mem f hz, rfl⟩

/-- Embed the core and one entire private layer. Every ambient rim must
come from this copy. Only the forward direction is needed for links. -/
noncomputable def transportSelector75 {link : T → T → Prop} {rim : Fin 3 → T → T → Prop}
    (s : SelectorData H M Y link k rim)
    (f : T ↪ U) (induced : ∀ x ∈ M ∪ Y, ∀ y ∈ M ∪ Y, J.adj (f x) (f y) ↔ H.adj x y)
    {link' : U → U → Prop} {rim' : Fin 3 → U → U → Prop}
    (links : ∀ x y, link x y → link' (f x) (f y))
    (rims : ∀ a u v, rim' a u v → ∃ x y, rim a x y ∧ f x = u ∧ f y = v) :
    SelectorData J (M.map f) (Y.map f) link' k rim' := by
  letI : Nonempty T := ⟨s.marker (.inr 0)⟩
  let r : U → T := Function.invFun f
  have left : Function.LeftInverse r f := Function.leftInverse_invFun f.injective
  refine {
    separate := (disjoint_map f).mpr s.separate
    O := s.O
    last := s.last
    zero := fun i => (s.zero i).map f
    one := fun i => (s.one i).map f
    group := fun i => (s.group i).map f
    marker := fun a => f (s.marker (Sum.map r id a))
    grouped := fun i hi a ha => s.grouped i hi a ((mem_map' f).mp ha)
    private_points := ?_
    switches := ?_
    proper := fun P hp => patternMap75 (s.proper P hp) f induced s.private_points r left
    links := ?_
    leaf := ?_
  }
  · intro i hi
    rw [← map_union, ← map_union]
    exact map_subset_map.mpr (s.private_points i hi)
  · intro i hi u hu v hv
    rw [← map_union] at hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have xp := s.private_points i hi (mem_union_left _ hx)
    have yp := s.private_points i hi (mem_union_right _ hy)
    exact (induced x (mem_union_right _ xp) y (mem_union_right _ yp)).mpr
      (s.switches i hi x hx y hy)
  · intro a u v h
    obtain ⟨x, y, edge, rfl, rfl⟩ := rims a u v h
    obtain ⟨linkxy, hx, hy⟩ := s.links a x y edge
    exact ⟨links x y linkxy, mem_map_of_mem f hx, mem_map_of_mem f hy⟩
  · intro a u v h
    obtain ⟨x, y, edge, rfl, rfl⟩ := rims a u v h
    obtain ⟨B, sub, sz, free, cross, out, shape⟩ := s.leaf a x y edge
    obtain ⟨_, xm, ym⟩ := s.links a x y edge
    have inB : B ⊆ M ∪ Y := sub.trans subset_union_right
    refine ⟨B.map f, map_subset_map.mpr sub, ?_, freeMap75 f induced inB free, ?_,
      fun hit => out ((mem_map' f).mp hit), ?_⟩
    · rw [← map_singleton, ← map_insert, ← map_union, card_map]
      exact sz
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      exact ⟨fun e => (cross z hz).1 ((induced z (inB hz) x (mem_union_left _ xm)).mp e),
        fun e => (cross z hz).2 ((induced z (inB hz) y (mem_union_left _ ym)).mp e)⟩
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      obtain ⟨i, hi, zi⟩ := shape z hz
      exact ⟨i, hi, by rw [← map_union]; exact mem_map_of_mem f zi⟩

end Price58.R6
