import Order67G11TenRootCommon
import Order67ResidualDensity

/-! Spectators can be one outsider or the private pair of one
deleted anchor. All labels and all safe sets are in the mother graph. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph
open scoped Classical

structure Root (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop where
  h4 : G.CliqueFree 4
  cap : ∀ T, Safe G T → T.card ≤ 13
  pure : G.degree x = bareDegree G x
  d : G.degree x = 10
  positive : ∀ v ∈ Z G x, 1 ≤ a G x v

structure Projection (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (D B U : Finset (Fin 67)) : Prop where
  anchors : D ⊆ S G x
  zero : U ⊆ Z G x
  independent : G.IsIndepSet B
  dis : Disjoint D B
  apart : Disjoint B U
  clear : ∀ y ∈ D, ∀ b ∈ B, ¬ Bare G y b
  away : ∀ b ∈ B, ∀ u ∈ U, ¬ G.Adj b u
  size : D.card + B.card = 11

noncomputable def remaining (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (B : Finset (Fin 67)) (y : Fin 67) :=
  (P G x y).filter (fun p => ∀ b ∈ B, ¬ G.Adj b p)

noncomputable def projected (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (B : Finset (Fin 67)) (y : Fin 67) := 3 - (remaining G x B y).card

/-- The numerical conclusions needed at a projection. -/
structure Estimates (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (U : Finset (Fin 67)) (b : Nat) : Prop where
  six : U.card = 6 → 4 ≤ (U.filter fun u => 2 ≤ a G x u).card
  six_low : U.card = 6 → b ≤ 7 →
    ∀ u ∈ U, 2 ≤ a G x u ∧ 3 ≤ (U.filter (G.Adj u)).card
  seven : U.card = 7 → 12 ≤ b ∧ (∀ u ∈ U, 2 ≤ a G x u) ∧ 16 ≤ ∑ u ∈ U, a G x u
  eight : U.card = 8 → 14 ≤ b ∧ (∀ u ∈ U, 2 ≤ a G x u) ∧ 21 ≤ ∑ u ∈ U, a G x u

def LocalBound : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {x : Fin 67} {D B U : Finset (Fin 67)},
    Root G x → Projection G x D B U → Estimates G x U (∑ y ∈ D, projected G x B y)

variable {G : SimpleGraph (Fin 67)} {x u v y : Fin 67} {D B U T : Finset (Fin 67)}

theorem link_subset (G : SimpleGraph (Fin 67)) (x z : Fin 67) : link G x z ⊆ Z G x :=
  (filter_subset _ _).trans (erase_subset _ _)

theorem mem_link :
    u ∈ link G x v ↔ u ≠ v ∧ u ∈ Z G x ∧ ¬ G.Adj v u := by
  simp [link,and_assoc]

theorem Root.single_view (R : Root G x) (hu : u ∈ Z G x) :
    Projection G x (S G x) {u} (link G x u) where
  anchors := Subset.rfl
  zero := link_subset _ _ _
  independent := by simp [IsIndepSet]
  dis := disjoint_singleton_right.mpr fun h => disjoint_left.mp (disjoint_Z G x) h hu
  apart := disjoint_singleton_left.mpr fun h => (mem_link.mp h).1 rfl
  clear := by
    intro y hy b hb
    exact zero_contact hy ((mem_singleton.mp hb).symm ▸ hu)
  away := by
    intro b hb t ht
    rw [mem_singleton.mp hb]
    exact (mem_link.mp ht).2.2
  size := by rw [card_S,R.d,card_singleton]

noncomputable def avoided (G : SimpleGraph (Fin 67)) (x y : Fin 67) :=
  (Z G x).filter fun z => ∀ p ∈ P G x y, ¬ G.Adj p z

theorem Root.pair_view (R : Root G x) (hy : y ∈ S G x) (my : m G x y = 2) :
    Projection G x ((S G x).erase y) (P G x y) (avoided G x y) where
  anchors := erase_subset _ _
  zero := filter_subset _ _
  independent := private_independent _ _ _
  dis := (disjoint_P G x y).mono_left (erase_subset _ _)
  apart := (P_disjoint_Z hy).mono_right (filter_subset _ _)
  clear := fun a ha b hb => (private_contact hb).2 a ha
  away := fun p hp _ hz => (mem_filter.mp hz).2 _ hp
  size := by
    rw [card_erase_of_mem hy,card_S,R.d]
    unfold m r at my
    rw [R.d] at my
    omega

namespace Projection

theorem small (V : Projection G x D B U) (R : Root G x) :
    U.card ≤ 8 := by
  apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
    (by simpa using R.h4)
  intro T hsub hT
  have sub : T ⊆ U := coe_subset.mp hsub
  have ind : G.IsIndepSet T := by simpa only [isClique_compl] using hT.1
  have both : G.IsIndepSet ((B ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
    intro i hi j hj ij e
    rcases mem_union.mp hi with bi|ti <;> rcases mem_union.mp hj with bj|tj
    · exact V.independent bi bj ij e
    · exact V.away i bi j (sub tj) e
    · exact V.away j bj i (sub ti) e.symm
    · exact ind ti tj ij e
  have free := safe_union_of_independent
    (show G.IsIndepSet D from fun _ hi _ hj => PureAnchor.independent R.pure (V.anchors hi) (V.anchors hj))
    both (fun a ha b hb => (mem_union.mp hb).elim (V.clear a ha b)
      (fun h => zero_contact (V.anchors ha) (V.zero (sub h))))
  have lim := R.cap _ free
  rw [card_union_of_disjoint (disjoint_union_right.mpr
    ⟨V.dis,(disjoint_Z G x).mono V.anchors (sub.trans V.zero)⟩),
    card_union_of_disjoint (V.apart.mono_right sub),hT.2] at lim
  have := V.size
  omega

end Projection
end Erdos151.Order67.G11.PureAnchor.Ten
