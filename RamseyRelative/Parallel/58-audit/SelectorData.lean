import LayerResponse

/-!
Unsigned data for one private layer. Proper patterns and leaf sets only
use edges meeting the private layer. The core pairs themselves can thus
change status when restricting to either side of a signing.
-/

namespace Price58

open Finset

variable {U : Type} [DecidableEq U]

/-- All switches and proper patterns are witnessed in the original graph.
At a full pattern the private part of a leaf is supplied for *each* rim
edge, without a condition on its status. No signing is assumed here. -/
structure SelectorData (H : Graph U) (M Y : Finset U) (link : U → U → Prop) (k : ℕ)
    (rim : Fin 3 → U → U → Prop) where
  separate : Disjoint M Y
  O : Finset ℕ
  last : ℕ
  zero : ℕ → Finset U
  one : ℕ → Finset U
  group : ℕ → Finset U
  marker : U ⊕ Fin 3 → U
  grouped : ∀ i ∈ O, ∀ a, marker (.inr a) ∈ group i → i = last
  private_points : ∀ i ∈ O, zero i ∪ (group i ∪ one i) ⊆ Y
  switches : ∀ i ∈ O, ∀ x ∈ zero i, ∀ y ∈ group i ∪ one i, H.adj x y
  proper : ∀ P : Finset ℕ, P ⊂ O →
    ProperPattern H M Y k O P last zero one group marker
  links : ∀ a x y, rim a x y → link x y ∧ x ∈ M ∧ y ∈ M
  leaf : ∀ a x y, rim a x y →
    ∃ B : Finset U, B ⊆ Y ∧ (B ∪ {x,y}).card = k ∧ H.Free B ∧
      (∀ u ∈ B, ¬ H.adj u x ∧ ¬ H.adj u y) ∧ marker (.inr a) ∉ B ∧
      ∀ u ∈ B, ∃ i ∈ O, u ∈ group i ∪ one i

variable {H : Graph U} {M Y : Finset U} {k : ℕ}

private theorem private_free (K : Graph U)
    (same : ∀ x ∈ Y, ∀ y ∈ M ∪ Y, H.adj x y ↔ K.adj x y)
    {B : Finset U} (sub : B ⊆ Y) (free : H.Free B) : K.Free B :=
  fun u hu v hv e => free u hu v hv ((same u (sub hu) v (mem_union_right _ (sub hv))).mpr e)

/-- Transfer every proper pattern using only incidences to the layer.
This includes the restrictions on incidences to the core used for exchanges. -/
def ProperPattern.side {O P : Finset ℕ} {last : ℕ} {zero one group : ℕ → Finset U}
    {marker : U ⊕ Fin 3 → U} (p : ProperPattern H M Y k O P last zero one group marker)
    (K : Graph U) (same : ∀ x ∈ Y, ∀ y ∈ M ∪ Y, H.adj x y ↔ K.adj x y)
    (points : ∀ i ∈ O, zero i ∪ (group i ∪ one i) ⊆ Y) :
    ProperPattern K M Y k O P last zero one group marker where
  first := p.first
  valid := p.valid
  omitted := p.omitted
  last_only := p.last_only
  B := p.B
  Z := p.Z
  assign := p.assign
  subset := p.subset
  pattern := p.pattern
  size := p.size
  free := private_free K same p.subset p.free
  avoids := p.avoids
  shape := p.shape
  sees_one z hz i hi skipped y hy := by
    have yp := points i hi (mem_union_right _ (mem_union_right _ hy))
    exact (same z (p.subset (p.pattern hz)) y (mem_union_right _ yp)).mp
      (p.sees_one z hz i hi skipped y hy)
  sees_group z hz y hy ne := by
    have yp := points p.first p.valid (mem_union_right _ (mem_union_left _ hy))
    exact (same z (p.subset (p.pattern hz)) y (mem_union_right _ yp)).mp
      (p.sees_group z hz y hy ne)
  distinct := p.distinct
  nonroot z hz v eq := by
    obtain ⟨vm,e⟩ := p.nonroot z hz v eq
    exact ⟨vm,(same z (p.subset (p.pattern hz)) v (mem_union_left _ vm)).mp e⟩
  once := p.once
  core_edges u hu v hv e :=
    p.core_edges u hu v hv ((same u (p.subset hu) v (mem_union_left _ hv)).mpr e)

/-- A side with inconsistent links inherits the selector. The original
graph need not be triangle-free and no core-to-core edges are preserved
by hypothesis. -/
def SelectorData.side {link : U → U → Prop} {rim : Fin 3 → U → U → Prop}
    (d : SelectorData H M Y link k rim) (K : Graph U)
    (same : ∀ x ∈ Y, ∀ y ∈ M ∪ Y, H.adj x y ↔ K.adj x y)
    (bad : ∀ a, Inconsistent K (rim a)) : Selector K M Y link k where
  separate := d.separate
  O := d.O
  last := d.last
  zero := d.zero
  one := d.one
  group := d.group
  marker := d.marker
  grouped := d.grouped
  private_points := d.private_points
  switches i hi x hx y hy := by
    have xp := d.private_points i hi (mem_union_left _ hx)
    have yp := d.private_points i hi (mem_union_right _ hy)
    exact (same x xp y (mem_union_right _ yp)).mp (d.switches i hi x hx y hy)
  proper P hp := (d.proper P hp).side K same d.private_points
  rim := rim
  links := d.links
  inconsistent := bad
  leaf a x y edge _ := by
    obtain ⟨_,xm,ym⟩ := d.links a x y edge
    obtain ⟨B,sub,sz,free,cross,out,shape⟩ := d.leaf a x y edge
    refine ⟨B,sub,sz,private_free K same sub free,?_,out,shape⟩
    intro u hu
    exact ⟨fun e => (cross u hu).1 ((same u (sub hu) x (mem_union_left _ xm)).mpr e),
      fun e => (cross u hu).2 ((same u (sub hu) y (mem_union_left _ ym)).mpr e)⟩

end Price58
