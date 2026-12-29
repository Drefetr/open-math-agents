import SignalLinks
import SelectorData

/-! One unsigned host and its local construction data. None of the
inputs quantify over edited graphs, candidate rows or executions. -/
namespace Price58.Walk
open Finset Sum
variable {U V : Type} [DecidableEq V] [DecidableEq U] [Fintype U]
  {h C : ℕ} {D : Design V h} {G : Graph (U ⊕ Fin 3)}

def FourFreeOn {X : Type} (H : Graph X) (Q : Finset X) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, H.adj x y → H.adj x z → H.adj x w →
    H.adj y z → H.adj y w → ¬ H.adj z w

structure Host (D : Design V h) (G : Graph (U ⊕ Fin 3)) (C : ℕ)
    extends Raw D U C where
  ambient : H = G.oldPart
  positive : 0 < h
  free : G.Free (roots U)
  only : ∀ x y, Marked G x y → x ∈ M.disjSum univ
  four : FourFreeOn G (M.disjSum univ)
  surplus : ∀ x ∈ roots U, ∀ y ∈ M.disjSum univ, y ∉ roots U →
    bareCount G univ y + 3 * ((M.disjSum (univ : Finset (Fin 3))).card - 1) < bareCount G univ x
  start : Signing G
  signals : Signals G h link
  privateLayer : ∀ i ∈ D.S, SelectorData G.oldPart M (layer i) link k (rim G)
  triangleLeaf : ∀ i ∈ D.S, ∀ x y z, link x y → G.oldPart.adj x z → G.oldPart.adj y z →
    ∃ B : Finset U, B ⊆ layer i ∧ (B ∪ {x,y,z}).card = k + 1 ∧
      ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ G.oldPart.adj u v
  off : Disjoint M W
  extra : Finset U
  slack : extra.card + D.S.card + 4 < m
  cover : ∀ x : U, (∀ j, x ∉ cls j) → x ∈ extra
  parts : extra ⊆ M ∪ W ∪ D.S.biUnion layer
  repeatCover : ∀ i ∈ D.S, ∀ j, D.home i ∈ D.N j →
    ∀ y ∈ layer i, ∃ a ⊆ cls j, extra.card + 2 < a.card ∧ ∀ x ∈ a, G.oldPart.adj x y
  oneCap : ∀ i ∈ D.S, ∀ s, Safe G s → s ⊆ (M ∪ layer i).disjSum univ → s.card ≤ k
  markerCap : ∀ s, Safe G s → s ⊆ (M ∪ W).disjSum univ → s.card ≤ W.card

namespace Host
variable (p : Host D G C) (s : Signing G) (b : Bool)

theorem class_out {j : V} {x : U} (hx : x ∈ p.cls j) : x ∉ p.M := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt D.large)
  exact fun h => disjoint_left.mp (p.cls_apart j i hi) hx (mem_union_left _ h)

theorem unm {x : U} (hx : x ∉ p.M) (y : U) : ¬ Marked G (inl x) (inl y) :=
  fun e => hx (inl_mem_disjSum.mp (p.only _ _ e))

theorem private_edge {x : U} (hx : x ∉ p.M) (y : U) :
    G.oldPart.adj x y ↔ (s.side b).adj x y :=
  ⟨fun e => ⟨e,fun m => False.elim (p.unm hx y m)⟩,And.left⟩

theorem class_edge {j : V} {x : U} (hx : x ∈ p.cls j) (y : U) :
    p.H.adj x y ↔ (s.side b).adj x y := by
  rw [p.ambient]
  exact p.private_edge s b (p.class_out hx) y

/-- All the size and adjacency data of Raw survive restriction. -/
def rawSide : Raw D U C where
  H := s.side b
  cls := p.cls
  layer := p.layer
  M := p.M
  W := p.W
  tag := p.tag
  k := p.k
  m := p.m
  link := p.link
  capacity := p.capacity
  cls_tag := p.cls_tag
  layer_tag := p.layer_tag
  layer_apart := p.layer_apart
  cls_apart := p.cls_apart
  cls_W := p.cls_W
  cls_size := p.cls_size
  zero_size := p.zero_size
  cls_edges i j ij x hx y hy := (p.class_edge s b hx y).mp (p.cls_edges i j ij x hx y hy)
  sees_W i hi x hx y hy := (p.class_edge s b hx y).mp (p.sees_W i hi x hx y hy)
  prescribed j u hu i hi adj := by
    obtain ⟨R,sub,sz,touch⟩ := p.prescribed j u hu i hi adj
    exact ⟨R,sub,sz,fun x hx => (p.class_edge s b hu x).mp (touch x hx)⟩
  a_free t a x hx y hy e := p.a_free t a x hx y hy (by rw [p.ambient]; exact e.1)
  a_cross t a i hi h x hx y hy e := p.a_cross t a i hi h x hx y hy (by rw [p.ambient]; exact e.1)
  b_free t a x hx y hy e := p.b_free t a x hx y hy (by rw [p.ambient]; exact e.1)
  guards x hx y hy ne := by
    obtain ⟨absent,Z,sz,touch⟩ := p.guards x hx y hy ne
    have out (u : U) (hu : u ∈ p.cls D.zero ∪ p.W) : u ∉ p.M := by
      rcases mem_union.mp hu with c|w
      · exact p.class_out c
      · exact fun m => disjoint_left.mp p.off m w
    rw [p.ambient] at absent touch
    exact ⟨fun e => absent e.1,Z,sz,fun z hz =>
      ⟨(p.private_edge s b (out x hx) z).mp (touch z hz).1,
       (p.private_edge s b (out y hy) z).mp (touch z hz).2⟩⟩

def grouped : Grouped D U C where
  toRaw := p.rawSide s b
  opposite x y l absent := by
    obtain ⟨Z,sz,all⟩ := p.signals.centres s b l
    exact ⟨absent,Z,sz,fun z hz => ⟨(all z hz).2.2.1.mpr absent,(all z hz).2.2.2.mpr absent⟩⟩
  witness i hi x y l e := by
    obtain ⟨Z,sz,all⟩ := p.signals.centres s b l
    refine ⟨Z,sz,?_⟩
    intro z hz
    obtain ⟨xz,yz,f,g⟩ := all z hz
    obtain ⟨B,sub,n,free⟩ := p.triangleLeaf i hi x y z l xz yz
    have m := p.signals.marked l
    have mz : Marked G (inl z) (inl x) := ⟨G.symm xz,_,yz,G.symm m.1⟩
    refine ⟨fun eq => G.oldPart.loop x (eq ▸ xz), fun eq => G.oldPart.loop y (eq ▸ yz),
      fun a => f.mp a e, fun a => g.mp a e,B,sub,?_,n,fun u hu v hv q => free u hu v hv q.1⟩
    exact insert_subset (inl_mem_disjSum.mp (p.only _ _ m))
      (insert_subset (inl_mem_disjSum.mp (p.only _ _ m.symm))
        (singleton_subset_iff.mpr (inl_mem_disjSum.mp (p.only _ _ mz))))
  response := layer_response D.S (s.side b) p.M p.layer p.link p.k fun i hi =>
    (p.privateLayer i hi).side (s.side b)
      (fun x hx y _ => p.private_edge s b
        (fun m => disjoint_left.mp (p.privateLayer i hi).separate m hx) y)
      (fun a => (p.signals.five s b p.positive a).bad)

def outer : Outer (p.grouped s b) where
  extra := p.extra
  slack := p.slack
  cover := p.cover
  parts := p.parts
  repeatCover i hi j adj y hy := by
    obtain ⟨A,sub,sz,f⟩ := p.repeatCover i hi j adj y hy
    exact ⟨A,sub,sz,fun x hx => (p.private_edge s b (p.class_out (sub hx)) y).mp (f x hx)⟩
  oneCap i hi t f sub := by
    have le := p.oneCap i hi _ (s.safe (b := b) f) (disjSum_mono sub (empty_subset _))
    simp only [card_disjSum, card_empty, add_zero] at le
    exact le
  markerCap t f sub := by
    have le := p.markerCap _ (s.safe (b := b) f) (disjSum_mono sub (empty_subset _))
    simp only [card_disjSum, card_empty, add_zero] at le
    exact le

theorem safeData : SafeData G (p.grouped s b) where
  classBare _ _ hx y e := ⟨e.1,fun w => p.unm (p.class_out hx) y ⟨e.1,w⟩⟩
  oneCap := p.oneCap
  markerCap := p.markerCap

end Host
end Price58.Walk
