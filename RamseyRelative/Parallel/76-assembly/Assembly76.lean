import Transport76
import Core72
import NegativeContract71
import Leaves73
import Switches74
import Outer75

/-! Construct a Host on the actual outer graph. The conditional proof
is independent of the implementation of the six constructors. -/
namespace Price58.R6
open Finset Sum Walk Contracts
namespace Contracts.OuterFrame
variable {h m : ℕ} {V : Type} [DecidableEq V] {D : Design V h}
  {C : CoreKit h} {L : Contracts.LayerKit C} (F : OuterFrame D L m)

/-- Any one of the layers certifies the induced copy of the same core. -/
theorem induced (x y : C.M ⊕ Fin 3) :
    C.Q.adj x y ↔ F.G.adj (Sum.map F.f id x) (Sum.map F.f id y) := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt D.large)
  obtain ⟨g,agree,_,ind⟩ := F.copies i hi
  have comp (z : C.M ⊕ Fin 3) : Sum.map g id (Sum.map L.e id z) = Sum.map F.f id z := by
    cases z <;> simp [agree]
  exact (L.induced x y).trans ((ind _ _).trans (by rw [comp,comp]))

private theorem layerData (i : V) (hi : i ∈ D.S) :
    Nonempty (SelectorData F.G.oldPart F.p.M (F.p.layer i) F.p.link F.p.k (rim F.G)) ∧
    (∀ x y z, F.p.link x y → F.G.oldPart.adj x z → F.G.oldPart.adj y z →
      ∃ B : Finset F.U, B ⊆ F.p.layer i ∧ (B ∪ {x,y,z}).card = F.p.k + 1 ∧
        ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ F.G.oldPart.adj u v) ∧
    (∀ s, Safe F.G s → s ⊆ (F.p.M ∪ F.p.layer i).disjSum univ → s.card ≤ F.p.k) := by
  obtain ⟨g,agree,layer,ind⟩ := F.copies i hi
  have old (x y : L.U) : F.G.oldPart.adj (g x) (g y) ↔ L.G.oldPart.adj x y :=
    (ind (inl x) (inl y)).symm
  have inside (x y) (hxy : Marked F.G (inl x) y) : ∃ w, g w = x := by
    obtain ⟨v,rfl⟩ := F.only x y hxy
    exact ⟨_,agree v⟩
  have M : F.p.M = (univ.map L.e).map g := by
    rw [F.core,Finset.map_map,show L.e.trans g = F.f from Function.Embedding.ext agree]
  rw [M,layer,F.link,F.size]
  refine ⟨⟨mapSelector g old L.selector ?_ ?_⟩,?_,?_⟩
  · rintro _ _ ⟨x,y,rfl,rfl,l⟩
    exact ⟨x,y,(agree x).symm,(agree y).symm,l⟩
  · exact fun a x y => (imageRim g ind inside a x y).mp
  · rintro _ _ z ⟨x,y,rfl,rfl,l⟩ xz yz
    have xy := (F.induced (inl x) (inl y)).mp (C.signals.marked l).1
    obtain ⟨v,rfl⟩ := inside z (inl (F.f x)) ⟨F.G.symm xz,inl (F.f y),yz,F.G.symm xy⟩
    rw [← agree x] at xz ⊢
    rw [← agree y] at yz ⊢
    exact mapTriangleLeaf g old (L.triangleLeaf _ _ _ ⟨x,y,rfl,rfl,l⟩
      ((old _ _).mp xz) ((old _ _).mp yz))
  · rw [← map_union,← rooted_image]
    exact mapSafeCap (rooted g) ind (rooted_only g inside) L.oneCap

/-- Assemble on F.G itself, including the original Raw fields. -/
noncomputable def host (positive : 0 < h) : Host D F.G (D.S.card * m) where
  toRaw := F.p
  ambient := F.ambient
  positive := positive
  free := mapRoots F.f F.induced C.free
  only := by
    rintro (x|i) y mark
    · obtain ⟨u,rfl⟩ := F.only _ _ mark
      rw [F.core]
      exact inl_mem_disjSum.mpr (mem_map_of_mem F.f (mem_univ u))
    · exact inr_mem_disjSum.mpr (mem_univ i)
  four := by rw [F.core]; exact mapFour F.f F.induced C.four
  surplus := F.surplus
  start := extendSigning F.f F.induced F.only C.start
  signals := by rw [F.link]; exact mapSignals F.f F.induced F.only C.signals
  privateLayer i hi := Classical.choice (F.layerData i hi).1
  triangleLeaf i hi := (F.layerData i hi).2.1
  oneCap i hi := (F.layerData i hi).2.2
  off := F.off
  extra := F.extra
  slack := F.slack
  cover := F.cover
  parts := F.parts
  repeatCover := F.repeatCover
  markerCap := F.markerCap

include F in
theorem realised (positive : 0 < h) : Realised D m :=
  ⟨F.U,F.dec,F.fin,F.G,⟨F.host positive⟩⟩

theorem target [Fintype V] (positive : 0 < h) (rank : Ranked D) :
    Target F.G (D.S.card * m) h D.S.card :=
  (F.host positive).target rank

end Contracts.OuterFrame

theorem from_constructors (amp : FibreAmplification) (negative : MakeNegative)
    (core : MakeCore) (leaves : MakeLeaves) (layer : MakeLayer) (outer : MakeOuter) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m := by
  apply unbounded_host
  intro h pos k hk D cube rank
  obtain ⟨N⟩ := negative amp
  obtain ⟨C⟩ := core N h pos
  obtain ⟨T,fin,dec,⟨K⟩⟩ := leaves C
  obtain ⟨L⟩ := layer C K
  obtain ⟨m₀,build⟩ := outer h pos k hk D cube rank C L
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨F⟩ := build m hm
  exact F.realised pos

theorem amplification76 : Contracts.FibreAmplification := @amplify

/-- Forget the listing and coordinate refinements of 73. Preserve its
graph, marker map, cap, full set, parts and all unordered witnesses. -/
def leavesAdapter {h : ℕ} {C : CoreKit h} {T : Type} [Fintype T] [DecidableEq T]
    (K : Price58.R6.LeafKit C.Q T) : Contracts.LeafKit C T where
  H := K.H
  marker := K.marker
  tf := K.tf
  c := K.c
  cap S P miss := K.cap S P (by
    rintro _ ⟨x,y,z,xy,xz,yz,rfl⟩
    exact miss x y z xy xz yz)
  full := K.full
  full_size := K.full_size
  full_free := K.full_free
  full_mark := K.full_mark
  witness x y z xy xz yz := K.witness _ ⟨x,y,z,xy,xz,yz,rfl⟩
  O := K.O
  last := K.last
  part := K.part
  last_mem := K.last_mem
  greatest := K.greatest
  two := K.two
  apart := K.apart
  cover := K.cover
  final_part := K.final_part
  free := K.free

theorem leaves76 : MakeLeaves := by
  intro h C
  obtain ⟨T,fin,dec,⟨K⟩⟩ := hasLeafKit C.Q C.triangle
  exact ⟨T,fin,dec,⟨leavesAdapter K⟩⟩

theorem three_constructors (core : MakeCore) (layer : MakeLayer) (outer : MakeOuter) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m :=
  from_constructors amplification76 Negative.makeNegative core leaves76 layer outer

/-- Use 74's explicit switch construction on precisely the supplied
selector. Its old labels exhaust the embedded core and the private set. -/
theorem spanning_layer {h : ℕ} (C : CoreKit h) {T : Type} [Fintype T] [DecidableEq T]
    (K : Contracts.LeafKit C T) :
    ∃ L : Contracts.LayerKit C, ∀ u : L.U, u ∈ univ.map L.e ∪ L.Y := by
  classical
  let B := Switches.build (Switches.Input.ofContract C K)
  refine ⟨LayerKit.toContract C B,?_⟩
  rintro (x|y)
  · exact mem_union_left _ (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
  · exact mem_union_right _ (mem_map.mpr ⟨y,mem_univ _,rfl⟩)

/-- Choose the core and the layer once per budget. For each design the
outer frame, host certificate and ranked conclusion refer to one graph.
The construction of the frame requires neither ranking nor a cube. -/
theorem actual_frames (h : ℕ) (pos : 0 < h) :
    ∃ (C : CoreKit h) (L : Contracts.LayerKit C),
      ∀ (V : Type) [DecidableEq V] [Fintype V] (D : Design V h),
        ∃ m₀, ∀ m ≥ m₀, ∃ F : OuterFrame D L m,
          Nonempty (Host D F.G (D.S.card * m)) ∧
          (Ranked D → Target F.G (D.S.card * m) h D.S.card) := by
  obtain ⟨N⟩ := Negative.makeNegative amplification76
  obtain ⟨C⟩ := makeCore72 N h pos
  obtain ⟨T,fin,dec,⟨K⟩⟩ := leaves76 C
  obtain ⟨L,span⟩ := spanning_layer C K
  refine ⟨C,L,?_⟩
  intro V decV finV D
  let p : Outer75.Plan V h := ⟨D,C,L⟩
  refine ⟨p.threshold,fun m hm => ?_⟩
  let F : OuterFrame D L m := p.frame m hm span
  exact ⟨F,⟨F.host pos⟩,F.target pos⟩

theorem realise_design {h : ℕ} (pos : 0 < h) {V : Type}
    [DecidableEq V] [Fintype V] (D : Design V h) :
    ∃ m₀, ∀ m ≥ m₀, Realised D m := by
  obtain ⟨C,L,frames⟩ := actual_frames h pos
  obtain ⟨m₀,build⟩ := frames V D
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨F,host,_⟩ := build m hm
  exact ⟨F.U,F.dec,F.fin,F.G,host⟩

/-- Every sufficiently large cube parameter works, with its explicit
ball volume as the number of star erasures. -/
theorem cube_three_roots (h k : ℕ) (pos : 0 < h) (size : 2^(32*(2*h+1)) ≤ k) :
    let r := ∑ i ∈ range (k+1), (3*k+1).choose i
    h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m := by
  obtain ⟨_,D,cube⟩ := grouped_cube_at h k size
  have eq : D.S.card = ∑ i ∈ range (k+1), (3*k+1).choose i := by
    rw [cube.S,N_card cube.dim,ball_volume (empty_subset _),card_univ,cube.dim]
  intro r
  have er : r = D.S.card := eq.symm
  rw [er]
  obtain ⟨m₀,build⟩ := realise_design pos D
  refine ⟨D.large,m₀,fun m hm => ?_⟩
  obtain ⟨U,dec,fin,G,⟨p⟩⟩ := build m hm
  exact ⟨U,dec,fin,G,p.target cube.ranked⟩

theorem unbounded_three_roots :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Walk.Achieved h r m :=
  Walk.unbounded_host fun _ pos _ _ D _ _ => realise_design pos D

/-- Suffices to extend the particular core provided by 72 and accept 73's
selector. The outer construction need only handle the chosen layer. -/
theorem chosen_constructors
    (layer : ∀ (h : ℕ) (pos : 0 < h) {T : Type} [Fintype T] [DecidableEq T],
      Price58.R6.LeafKit (core72 h pos).Q T →
      ∃ L : Contracts.LayerKit (core72 h pos), ∀ k : ℕ, h < k →
        ∀ D : Design (Finset (Fin (3*k+1))) h, IsCube k D → Ranked D →
          ∃ m₀, ∀ m ≥ m₀, Nonempty (OuterFrame D L m)) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m := by
  apply unbounded_host
  intro h pos k hk D cube rank
  obtain ⟨T,fin,dec,⟨K⟩⟩ := hasLeafKit _ (core72 h pos).triangle
  obtain ⟨L,outer⟩ := layer h pos K
  obtain ⟨m₀,build⟩ := outer k hk D cube rank
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨F⟩ := build m hm
  exact F.realised pos

end Price58.R6
