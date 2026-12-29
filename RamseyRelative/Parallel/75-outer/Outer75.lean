import OuterCopies75

/-! Realisation on all finite designs. The constructor and the optional
frame adapter use the same graph, class map, link, and embeddings. -/
namespace Price58.R6
open Finset Sum Walk Contracts Outer75
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {h : ℕ}

namespace Outer75.Plan

variable (p : Plan V h) (m : ℕ) (hm : p.threshold ≤ m)

/-- All unsigned host fields, before invoking any terminal-side theorem. -/
def host (pos : 0 < h) : Host p.D (p.G m hm) (p.D.S.card * m) where
  toRaw := p.raw m hm
  ambient := rfl
  positive := pos
  free := liftFree75 (p.f m) (p.induced m hm) p.C.free
  only := p.only m hm
  four := liftFour75 (p.f m) (p.induced m hm) p.C.four
  surplus := p.surplus m hm
  start := liftStart75 (p.f m) (p.induced m hm) (p.only m hm) p.C.start
  signals := p.signals m hm
  privateLayer i hi := p.privateLayer m hm ⟨i,hi⟩
  triangleLeaf i hi := p.triangleLeaf m hm ⟨i,hi⟩
  off := p.off m
  extra := p.extra m
  slack := p.slack m hm
  cover := p.cover m
  parts := p.parts m
  repeatCover := p.repeatCover m hm
  oneCap i hi := p.oneCap m hm ⟨i,hi⟩
  markerCap := p.markerCap m hm

omit [Fintype V] in
/-- Class contacts are bare even with all three roots present. -/
theorem classBare (j : V) (x : p.U m) (hx : x ∈ p.cls m j) (z : p.U m ⊕ Fin 3)
    (edge : (p.G m hm).adj (inl x) z) : Bare (p.G m hm) (inl x) z := by
  refine ⟨edge,fun a => ?_⟩
  have mem := inl_mem_disjSum.mp (p.only m hm _ _ ⟨edge,a⟩)
  obtain ⟨_,rfl⟩ := p.cls_mem m hx
  obtain ⟨_,_,e⟩ := mem_map.mp mem
  cases e

/-- The stronger frame contract requests induced copies on *all* local
labels, including any outside the selector and the core. Exhaustion
suffices for this additional interface. It is not required by host. -/
def frame (all : ∀ x : p.L.U, x ∈ univ.map p.L.e ∪ p.L.Y) : OuterFrame p.D p.L m where
  U := p.U m
  G := p.G m hm
  p := p.raw m hm
  ambient := rfl
  f := p.f m
  core := rfl
  link := rfl
  size := rfl
  only := by
    intro x y a
    obtain ⟨v,_,eq⟩ := mem_map.mp (inl_mem_disjSum.mp (p.only m hm _ _ a))
    exact ⟨v,eq⟩
  copies := by
    intro i hi
    have mem : ∀ t, t ∈ p.region := by
      rintro (x|a)
      · exact inl_mem_disjSum.mpr (all x)
      · exact inr_mem_disjSum.mpr (mem_univ _)
    exact ⟨p.copy m ⟨i,hi⟩,p.copy_e m ⟨i,hi⟩,(p.mapped_layer m ⟨i,hi⟩).symm,
      fun x y => (p.copy_induced m hm ⟨i,hi⟩ x (mem x) y (mem y)).symm⟩
  surplus := p.surplus m hm
  off := p.off m
  extra := p.extra m
  slack := p.slack m hm
  cover := p.cover m
  parts := p.parts m
  repeatCover := p.repeatCover m hm
  markerCap := p.markerCap m hm

include hm in
theorem realised (pos : 0 < h) : Realised p.D m :=
  ⟨p.U m,inferInstance,inferInstance,p.G m hm,⟨p.host m hm pos⟩⟩

end Outer75.Plan

/-- The finite design alone supplies every index property used by the construction. -/
theorem outer75 (pos : 0 < h) (D : Design V h) (C : CoreKit h) (L : LayerKit C) :
    ∃ m₀, ∀ m ≥ m₀, Realised D m :=
  let p : Plan V h := ⟨D,C,L⟩
  ⟨p.threshold,fun m hm => p.realised m hm pos⟩

/-- Ranking is used for the price and run conclusions on this same family. -/
theorem target75 (pos : 0 < h) (D : Design V h) (rank : Ranked D)
    (C : CoreKit h) (L : LayerKit C) :
    ∃ m₀, ∀ m ≥ m₀, Achieved h D.S.card m := by
  obtain ⟨m₀,make⟩ := outer75 pos D C L
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨U,dec,fin,G,⟨host⟩⟩ := make m hm
  exact ⟨U,dec,fin,G,host.target rank⟩

/-- Interface to the budget-uniform theorem. Both local constructions
are explicit inputs and the layer depends on the chosen core. -/
theorem unbounded75 (kits : ∀ h : ℕ, 0 < h → ∃ C : CoreKit h, Nonempty (LayerKit C)) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m := by
  apply unbounded_host
  intro h pos _ _ D _ _
  obtain ⟨C,⟨L⟩⟩ := kits h pos
  exact outer75 pos D C L

end
end Price58.R6
