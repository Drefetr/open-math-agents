import Order67G11TwelveClipBase

/-! Select ten distinct private neighbours, one for each of ten full
anchors. A selected edge that is not bare belongs to a triangle with
an anchor adjacent to the zero-contact outsider. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical

structure Guards (G : SimpleGraph (Fin 67)) (x z : Fin 67) (R : Finset (Fin 67)) : Prop where
  size : R.card = 10
  group : ∀ q ∈ R, ∃ y ∈ full G x, q ∈ P G x y
  touch : ∀ q ∈ R, G.Adj z q
  repair : ∀ q ∈ R, ¬ Bare G z q → ∃ a ∈ A G x z, G.Adj a q

variable {G : SimpleGraph (Fin 67)} {x z v a q : Fin 67} {R : Finset (Fin 67)}

theorem Short.select (H : Short G x) (hz : z ∈ Z G x) :
    ∃ R, Guards G x z R := by
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq H.stats.2.2
  choose! f mem edge cost using fun y (hy : y ∈ T) => protect H.pure H.cap hz (sub hy)
  have inj : Set.InjOn f (↑T : Set (Fin 67)) := by
    intro y hy b hb eq
    by_contra ne
    exact disjoint_left.mp (P_disjoint (mem_filter.mp (sub hy)).1 ne) (mem y hy)
      (eq.symm ▸ mem b hb)
  refine ⟨T.image f,(card_image_of_injOn inj).trans size,?_,?_,?_⟩
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact ⟨y,sub hy,mem y hy⟩
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact edge y hy
  · intro p hp no
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨a,ha,za,pa⟩ := (cost y hy).resolve_left no
    exact ⟨a,mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩,pa.symm⟩

namespace Guards
variable (F : Guards G x z R)
include F

theorem outside (hq : q ∈ R) : q ∉ S G x := by
  obtain ⟨y,_,hy⟩ := F.group q hq
  exact fun h => disjoint_left.mp (disjoint_P G x y) h hy

theorem off (hv : v ∈ Z G x) : v ∉ R := by
  intro h
  obtain ⟨y,hy,j⟩ := F.group v h
  exact disjoint_left.mp (P_disjoint_Z (mem_filter.mp hy).1) j hv

theorem low (H : Short G x) (hq : q ∈ R) : bareDegree G q ≤ 5 := by
  obtain ⟨_,_,j⟩ := F.group q hq
  exact H.low_P j

theorem avoid (H : Short G x) (e : G.Adj z v)
    (sub : A G x z ⊆ A G x v) (hq : q ∈ R) : ¬ G.Adj v q := by
  intro vq
  obtain ⟨b,hb,bq⟩ := F.repair q hq (fun h => h.2 ⟨v,e.symm,vq⟩)
  apply H.h4 _ ((G.is3Clique_triple_iff.mpr ⟨e,F.touch q hq,vq⟩).insert (a := b) ?_)
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact (mem_filter.mp hb).2
  · exact (mem_filter.mp (sub hb)).2
  · exact bq

end Guards
#print axioms Short.select
end Erdos151.Order67.G11.PureAnchor.TwelveClip
