import RootWalk
import OuterCap
import Mathlib.Data.Finset.Sum

/-!
Global safety from local caps in the ambient host, including all three roots.
The old part of a safe set need not be independent in either terminal side.
Only those side edges incident to the outer classes are used for the projection.
-/

namespace Price58.Walk
open Finset

/-- Safety forbids both ambient bare pairs and complete triangles. -/
def Safe {X : Type} (G : Graph X) (s : Finset X) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, ¬ Bare G x y) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.adj x y → G.adj y z → ¬ G.adj z x)

theorem Safe.mono {X : Type} {G : Graph X} {s t : Finset X} (hs : Safe G s) (sub : t ⊆ s) :
    Safe G t :=
  ⟨fun x hx y hy => hs.1 x (sub hx) y (sub hy),
    fun x hx y hy z hz => hs.2 x (sub hx) y (sub hy) z (sub hz)⟩

/-- A bare matching into W certifies the local marker cap, including when
the domain M contains both old core vertices and new roots. -/
theorem marker_safe {X : Type} [DecidableEq X] (G : Graph X) {M W : Finset X} (f : X → X)
    (matched : ∀ x ∈ M, f x ∈ W ∧ Bare G x (f x)) (inj : Set.InjOn f M) :
    ∀ s, Safe G s → s ⊆ M ∪ W → s.card ≤ W.card := by
  let H : Graph X := {
    adj := Bare G
    symm := fun ⟨e,b⟩ => ⟨G.symm e, fun ⟨z,u,v⟩ => b ⟨z,v,u⟩⟩
    loop := fun x e => G.loop x e.1
  }
  exact fun s hs => H.marker_bound f matched inj s hs.1

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ}
  {D : Design V h}

/-- The host inputs refer to one private layer at a time or to the marker block.
Both types of local region include the roots. -/
structure SafeData (G : Graph (U ⊕ Fin 3)) (P : Grouped D U C) : Prop where
  classBare : ∀ j, ∀ x ∈ P.cls j, ∀ y, P.H.adj x y → Bare G (.inl x) (.inl y)
  oneCap : ∀ i ∈ D.S, ∀ s, Safe G s → s ⊆ (P.M ∪ P.layer i).disjSum univ → s.card ≤ P.k
  markerCap : ∀ s, Safe G s → s ⊆ (P.M ∪ P.W).disjSum univ → s.card ≤ P.W.card

variable [Fintype V] {G : Graph (U ⊕ Fin 3)} {P : Grouped D U C} {s : Finset (U ⊕ Fin 3)}

namespace SafeData

theorem indices_free (a : SafeData G P) (hs : Safe G s) :
    ∀ i ∈ P.indices s.toLeft, Disjoint (D.N i) (P.indices s.toLeft) := by
  intro i hi
  obtain ⟨x,hx,cx⟩ := P.mem_indices.mp hi
  apply disjoint_left.mpr
  intro j hj mem
  obtain ⟨y,hy,cy⟩ := P.mem_indices.mp mem
  exact hs.1 _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy)
    (a.classBare i x cx y (P.cls_edges i j hj x cx y cy))

/-- If safety exceeded the cap then dropping the roots would cost at most
three points. This is why the same repetition as for the old traces suffices. -/
theorem large (o : Outer P) (rank : Ranked D) (a : SafeData G P) (hs : Safe G s)
    (big : C < s.card) :
    (P.indices s.toLeft).card = D.S.card ∧
    ((P.indices s.toLeft).biUnion P.cls \ s.toLeft).card ≤ o.extra.card + 2 := by
  have old : C ≤ s.toLeft.card + 2 := by
    have fin := card_le_univ s.toRight
    rw [Fintype.card_fin] at fin
    have eq : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
    omega
  have bound := o.coarse_with_omissions s.toLeft
  have cap := P.capacity
  have eq : (P.indices s.toLeft).card = D.S.card := by
    apply Nat.le_antisymm (rank _ (a.indices_free hs)).1
    by_contra bad
    have le : (P.indices s.toLeft).card + 1 ≤ D.S.card := by omega
    have cost := Nat.mul_le_mul_right P.m le
    rw [Nat.add_mul, one_mul] at cost
    have := o.slack
    omega
  rw [eq, ← cap] at bound
  exact ⟨eq, by omega⟩

theorem has_home (o : Outer P) (rank : Ranked D) (a : SafeData G P) (hs : Safe G s)
    (big : C < s.card) {i : V} (hi : i ∈ D.S) {y : U} (hy : Sum.inl y ∈ s)
    (lay : y ∈ P.layer i) : D.home i ∈ P.indices s.toLeft := by
  by_contra out
  obtain ⟨size, miss⟩ := a.large o rank hs big
  obtain ⟨j,hj,hij⟩ := Design.maximal_support rank size (a.indices_free hs) out
  obtain ⟨b,hb,many,edges⟩ := o.repeatCover i hi j hij y lay
  have sub : b ⊆ (P.indices s.toLeft).biUnion P.cls \ s.toLeft := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hb hx⟩,?_⟩
    intro xs
    exact hs.1 _ (mem_toLeft.mp xs) _ hy (a.classBare j x (hb hx) y (edges x hx))
  exact Nat.not_le_of_lt many ((card_le_card sub).trans miss)

/-- The class pool contains the represented old classes only. A single region
containing all roots can be counted several times across active layers. -/
private theorem pool_count {b : Finset U} {e : Finset (U ⊕ Fin 3)}
    (sub : s ⊆ b.disjSum ∅ ∪ e) : s.card ≤ b.card + e.card := by
  simpa only [card_disjSum,card_empty,Nat.add_zero] using
    (card_le_card sub).trans (card_union_le ..)

theorem bound_a (o : Outer P) (rank : Ranked D) (a : SafeData G P) (hs : Safe G s)
    (big : C < s.card) (ht : D.A (P.indices s.toLeft)) : s.card ≤ C := by
  let L := Grouped.active D (P.indices s.toLeft)
  let f (i : V) := s ∩ (P.M ∪ P.layer i).disjSum univ
  obtain ⟨i,hi,home⟩ := D.hit _ ht
  have active : i ∈ L := mem_filter.mpr ⟨hi,home⟩
  obtain ⟨x,hx,cx⟩ := P.mem_indices.mp home
  have sub : s ⊆ ((P.indices s.toLeft).biUnion P.cls).disjSum ∅ ∪ L.biUnion f := by
    intro v hv
    apply mem_union.mpr
    apply or_iff_not_imp_left.mpr
    intro out
    apply mem_biUnion.mpr
    cases v with
    | inr r => exact ⟨i,active,mem_inter.mpr ⟨hv,inr_mem_disjSum.mpr (mem_univ r)⟩⟩
    | inl y =>
      have miss := o.misses_extra (mem_toLeft.mpr hv) (fun h => out (inl_mem_disjSum.mpr h))
      rcases mem_union.mp (o.parts miss) with hw | hl
      · rcases mem_union.mp hw with hm | hw
        · exact ⟨i,active,mem_inter.mpr ⟨hv,inl_mem_disjSum.mpr (mem_union_left _ hm)⟩⟩
        · have e := P.sees_W _ (D.homes i hi) _ cx _ hw
          exact False.elim (hs.1 _ (mem_toLeft.mp hx) _ hv (a.classBare _ _ cx _ e))
      · obtain ⟨j,hj,hly⟩ := mem_biUnion.mp hl
        exact ⟨j,mem_filter.mpr ⟨hj,a.has_home o rank hs big hj hv hly⟩,
          mem_inter.mpr ⟨hv,inl_mem_disjSum.mpr (mem_union_right _ hly)⟩⟩
  have le : (L.biUnion f).card ≤ L.card * P.k := by
    refine card_biUnion_le.trans ?_
    rw [← sum_const_nat (s := L) (m := P.k) (f := fun _ => P.k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro j hj
    exact a.oneCap j (mem_filter.mp hj).1 (f j) (hs.mono inter_subset_left) inter_subset_right
  exact (pool_count sub).trans ((Nat.add_le_add_left le _).trans_eq (P.a_size ht))

theorem bound_b (o : Outer P) (rank : Ranked D) (a : SafeData G P) (hs : Safe G s)
    (big : C < s.card) (ht : D.B (P.indices s.toLeft)) : s.card + 1 ≤ C := by
  let b := (P.indices s.toLeft).biUnion P.cls
  let m := s ∩ (P.M ∪ P.W).disjSum univ
  have sub : s ⊆ b.disjSum ∅ ∪ m := by
    intro v hv
    apply mem_union.mpr
    apply or_iff_not_imp_left.mpr
    intro out
    refine mem_inter.mpr ⟨hv,?_⟩
    cases v with
    | inr r => exact inr_mem_disjSum.mpr (mem_univ r)
    | inl y =>
      have miss := o.misses_extra (mem_toLeft.mpr hv) (fun h => out (inl_mem_disjSum.mpr h))
      rcases mem_union.mp (o.parts miss) with hw | hl
      · exact inl_mem_disjSum.mpr hw
      obtain ⟨i,hi,hly⟩ := mem_biUnion.mp hl
      exact False.elim (disjoint_left.mp (D.b_disj _ ht)
        (a.has_home o rank hs big hi hv hly) (D.homes i hi))
  have dis : Disjoint b P.W := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨j,_,hy⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (P.cls_W _) hy
  have size := P.b_size ht
  rw [card_union_of_disjoint dis] at size
  have le := a.markerCap m (hs.mono inter_subset_left) inter_subset_right
  exact (Nat.add_le_add_right ((pool_count sub).trans (Nat.add_le_add_left le _)) 1).trans_eq size

end SafeData

/-- The global host cap follows from class contacts and the local safe bounds,
without a signing assumption and without assuming any route. -/
theorem safe_bound (o : Outer P) (rank : Ranked D) (a : SafeData G P) :
    ∀ s, Safe G s → s.card ≤ C := by
  intro s hs
  by_contra bad
  have big := Nat.lt_of_not_le bad
  have size := (a.large o rank hs big).1
  rcases (rank _ (a.indices_free hs)).2 size with ha | hb
  · exact bad (a.bound_a o rank hs big ha)
  · have := a.bound_b o rank hs big hb
    omega

end Price58.Walk
