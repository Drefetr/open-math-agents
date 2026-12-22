import Order67G11TwelveClipOne

/-! If both outsiders have two anchors they have the same two.
At each outsider the ten selected vertices, the mate and the two
anchors exhaust its entire neighbourhood. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical

structure Side (G : SimpleGraph (Fin 67)) (x z v : Fin 67) (R T : Finset (Fin 67)) : Prop where
  root : Short G x
  hz : z ∈ Z G x
  hv : v ∈ Z G x
  ne : z ≠ v
  guards : Guards G x z R
  za : A G x z = T
  va : A G x v = T

variable {G : SimpleGraph (Fin 67)} {x z v a : Fin 67} {R T : Finset (Fin 67)}

theorem Short.same (H : Short G x) (hz : z ∈ Z G x) (hv : v ∈ Z G x) :
    A G x z = A G x v := by
  have ub := H.union_bound hz hv
  have left := eq_of_subset_of_card_le (show A G x z ⊆ A G x z ∪ A G x v from
    subset_union_left) (ub.trans_eq (H.two_anchors hz).symm)
  have right := eq_of_subset_of_card_le (show A G x v ⊆ A G x z ∪ A G x v from
    subset_union_right) (ub.trans_eq (H.two_anchors hv).symm)
  exact left.trans right.symm

noncomputable def visits (G : SimpleGraph (Fin 67)) (R T : Finset (Fin 67)) :=
  ∑ a ∈ T, (R.filter (G.Adj a)).card

namespace Side
variable (D : Side G x z v R T)
include D

theorem edge : G.Adj z v := twelve_adj D.root.pure D.root.cap D.root.d D.hz D.hv D.ne

theorem anchors : T.card = 2 := D.za ▸ D.root.two_anchors D.hz

theorem pair (ha : a ∈ T) : a ∈ S G x ∧ G.Adj a z ∧ G.Adj a v := by
  obtain ⟨s,az⟩ := mem_filter.mp (show a ∈ A G x z from D.za.symm ▸ ha)
  have av := (mem_filter.mp (show a ∈ A G x v from D.va.symm ▸ ha)).2
  exact ⟨s,az,av⟩

theorem off_R (ha : a ∈ T) : a ∉ R :=
  fun mem => D.guards.outside mem (D.pair ha).1

theorem separate : Disjoint R T := disjoint_left.mpr fun _ hr ht => D.off_R ht hr

theorem fresh : v ∉ R ∪ T := by
  intro h
  rcases mem_union.mp h with r|t
  · exact D.guards.off D.hv r
  · exact (D.pair t).2.2.ne rfl

theorem nbr : G.neighborFinset z = insert v (R ∪ T) := by
  symm
  apply eq_of_subset_of_card_le
  · intro q hq
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hq with rfl|u
    · exact D.edge
    rcases mem_union.mp u with r|t
    · exact D.guards.touch q r
    · exact (D.pair t).2.1.symm
  · rw [card_insert_of_notMem D.fresh,card_union_of_disjoint D.separate,
      D.anchors,D.guards.size,card_neighborFinset_eq_degree]
    exact D.root.degree z

theorem degree : G.degree z = 13 := by
  rw [← card_neighborFinset_eq_degree,D.nbr,card_insert_of_notMem D.fresh,
    card_union_of_disjoint D.separate,D.anchors,D.guards.size]

theorem bare : (R.filter (Bare G z)).card = bareDegree G z := by
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨And.right,fun b => ⟨?_,b⟩⟩
  have mem := (G.mem_neighborFinset _ _).mpr b.1
  rw [D.nbr] at mem
  rcases mem_insert.mp mem with rfl|h
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card from D.anchors ▸ (by decide : 0 < 2))
    exact (b.2 ⟨a,(D.pair ha).2⟩).elim
  rcases mem_union.mp h with r|t
  · exact r
  exact (b.2 ⟨v,D.edge.symm,(D.pair t).2.2.symm⟩).elim

theorem demand : 10 ≤ visits G R T + bareDegree G z := by
  have each (q) (hq : q ∈ R) :
      1 ≤ (∑ a ∈ T, if G.Adj a q then 1 else 0) + (if Bare G z q then 1 else 0) := by
    by_cases b : Bare G z q
    · rw [if_pos b];omega
    obtain ⟨a,ha,e⟩ := D.guards.repair q hq b
    have paid : 1 ≤ ∑ a ∈ T, if G.Adj a q then 1 else 0 := by
      rw [← card_filter]
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨D.za ▸ ha,e⟩⟩
    omega
  have lb := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,D.guards.size,sum_add_distrib,← card_filter,D.bare,sum_comm] at lb
  simpa only [visits,card_filter] using lb

#print axioms demand
end Side
end Erdos151.Order67.G11.PureAnchor.TwelveClip
