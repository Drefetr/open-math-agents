import Order67G11ElevenRootSmallRepair
import Order67G11ElevenRootPrice

/-! A vertex whose degree budget is exhausted inside the private
groups, zero vertices and anchors has few available bare edges. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

noncomputable def fullHits (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  ∑ y ∈ full G x, hits G x y z

noncomputable def partHits (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  ∑ y ∈ activeS G x, hits G x y z

noncomputable def load (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  (A G x z).card + rZ G x z + fullHits G x z + partHits G x z

noncomputable def neighbours (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  A G x z ∪ ((Z G x).filter (G.Adj z) ∪
    (S G x).biUnion (fun y => (P G x y).filter (G.Adj z)))

noncomputable def cheapBare (G : SimpleGraph (Fin 67)) (z : Fin 67) :=
  ((univ.filter (Bare G z)).filter fun p => bareDegree G p ≤ 5).card

theorem neigh (G : SimpleGraph (Fin 67)) (x z : Fin 67) :
    neighbours G x z ⊆ G.neighborFinset z := by
  intro p hp
  apply (G.mem_neighborFinset _ _).mpr
  rcases mem_union.mp hp with a|b
  · exact (mem_filter.mp a).2.symm
  rcases mem_union.mp b with c|e
  · exact (mem_filter.mp c).2
  obtain ⟨_,_,d⟩ := mem_biUnion.mp e
  exact (mem_filter.mp d).2

theorem load_eq (G : SimpleGraph (Fin 67)) (x z : Fin 67) :
    (neighbours G x z).card = load G x z := by
  let T := (S G x).biUnion (fun y => (P G x y).filter (G.Adj z))
  have d : Disjoint (A G x z) T := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,_,f⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (disjoint_P G x y) (mem_filter.mp hp).1 (mem_filter.mp f).1
  have e : Disjoint ((Z G x).filter (G.Adj z)) T := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,f⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (P_disjoint_Z hy) (mem_filter.mp f).1 (mem_filter.mp hp).1
  have q := disjoint_union_right.mpr
    ⟨(disjoint_Z G x).mono (show A G x z ⊆ S G x from filter_subset _ _)
      (show (Z G x).filter (G.Adj z) ⊆ Z G x from filter_subset _ _),d⟩
  rw [neighbours,card_union_of_disjoint q,card_union_of_disjoint e]
  unfold T load fullHits partHits activeS hits rZ
  rw [card_biUnion (fun y hy a _ ne => (P_disjoint hy ne).mono (filter_subset _ _) (filter_subset _ _)),
    ← sum_sdiff (show full G x ⊆ S G x from filter_subset _ _)]
  omega

theorem load_le (G : SimpleGraph (Fin 67)) (x z : Fin 67) : load G x z ≤ G.degree z := by
  simpa only [load_eq,card_neighborFinset_eq_degree] using card_le_card (neigh G x z)

theorem cheap_le (G : SimpleGraph (Fin 67)) (z : Fin 67) : cheapBare G z ≤ bareDegree G z :=
  card_le_card (filter_subset _ _)

theorem all_cheap (eq : cheapBare G z = bareDegree G z) :
    ∀ p, Bare G z p → bareDegree G p ≤ 5 := by
  intro p zp
  have cut := eq_of_subset_of_card_le
    (show ((univ.filter (Bare G z)).filter fun p => bareDegree G p ≤ 5) ⊆
      univ.filter (Bare G z) from filter_subset _ _) eq.ge
  exact (mem_filter.mp (cut.symm ▸ (mem_filter.mpr ⟨mem_univ _,zp⟩ :
    p ∈ univ.filter (Bare G z)) : p ∈ ((univ.filter (Bare G z)).filter fun p => bareDegree G p ≤ 5))).2

namespace Scarce
variable (H : Scarce G x)
include H

theorem full_min (hz : z ∈ Z G x) : (full G x).card ≤ fullHits G x z := by
  have t := sum_le_sum (s:=full G x) (fun y hy => show 1 ≤ hits G x y z from has_contact H.pure H.cap hz hy)
  rw [sum_const,smul_eq_mul,mul_one] at t
  exact t

theorem paid_hits (hz : z ∈ Z G x) :
    2*(full G x).card ≤ fullHits G x z + (bills G x z).card + cheapBare G z := by
  let F := fun y => (P G x y).filter (Bare G z)
  have each (y) (hy : y ∈ full G x) :
      2 ≤ hits G x y z + (if repair G x z y then 1 else 0) + (F y).card := by
    obtain ⟨p,hp,e,_⟩ := protect H.pure H.cap hz hy
    have lo : 1 ≤ hits G x y z := has_contact H.pure H.cap hz hy
    by_cases b : Bare G z p
    · have := card_pos.mpr (show (F y).Nonempty from ⟨p,mem_filter.mpr ⟨hp,b⟩⟩)
      omega
    by_cases one : hits G x y z = 1
    · rw [if_pos (show repair G x z y from ⟨one,p,hp,e,b⟩)]
      omega
    omega
  have dis : ((full G x).biUnion F).card ≤ cheapBare G z := by
    apply card_le_card
    intro p hp
    obtain ⟨y,_,py⟩ := mem_biUnion.mp hp
    obtain ⟨pr,b⟩ := mem_filter.mp py
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,H.low_P pr⟩
  rw [count_private G x F (fun _ _ => filter_subset _ _)] at dis
  have q := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← card_filter] at q
  change _ ≤ fullHits G x z + (bills G x z).card + _ at q
  omega

theorem high_cap (hz : z ∈ Z G x) (sat : load G x z = G.degree z) :
    (G.neighborFinset z ∩ highSet G).card ≤ (A G x z ∩ highSet G).card ∧
    cheapBare G z = bareDegree G z := by
  have eq := eq_of_subset_of_card_le (neigh G x z) (by rw [load_eq,sat,card_neighborFinset_eq_degree])
  have ext (p) (hp : p ∈ G.neighborFinset z) (hi : 6 ≤ bareDegree G p) : p ∈ A G x z := by
    rw [← eq] at hp
    refine (mem_union.mp hp).resolve_right ?_
    intro h
    rcases mem_union.mp h with h|h
    · have := H.low_Z (mem_filter.mp h).1
      omega
    obtain ⟨y,_,f⟩ := mem_biUnion.mp h
    have := H.low_P (mem_filter.mp f).1
    omega
  constructor
  · apply card_le_card
    intro p hp
    obtain ⟨h,i⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨ext p h (mem_filter.mp i).2,i⟩
  apply Nat.le_antisymm (cheap_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨_,zp⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  by_contra! high
  have sy := (mem_filter.mp (ext p ((G.mem_neighborFinset _ _).mpr zp.1) high)).1
  exact zero_contact sy hz ⟨zp.1.symm,fun ⟨w,u,v⟩ => zp.2 ⟨w,v,u⟩⟩

theorem price13 (hz : z ∈ Z G x) (sat : load G x z = 13) :
    8*cheapBare G z ≤ 22 + 6*(A G x z ∩ highSet G).card := by
  have := H.degree z
  have := load_le G x z
  obtain ⟨le,eq⟩ := H.high_cap hz (by omega)
  have := thirteen_low H.h4 H.cap z (by omega) (all_cheap eq)
  omega

theorem price12 (hz : z ∈ Z G x) (sat : load G x z = 12)
    (small : (A G x z ∩ highSet G).card ≤ 1) : cheapBare G z ≤ 4 := by
  by_contra! many
  have := H.degree z
  have le := load_le G x z
  have := H.low_Z hz
  have := cheap_le G z
  have low := all_cheap (G:=G) (z:=z) (by omega)
  by_cases d : G.degree z = 12
  · exact twelve_low H.h4 H.cap z d (by omega) low ((H.high_cap hz (by omega)).1.trans small)
  have diff := card_le_card (show G.neighborFinset z ∩ highSet G ⊆
      (A G x z ∩ highSet G) ∪ (G.neighborFinset z \ neighbours G x z) by
    intro p hp
    obtain ⟨pn,hi⟩ := mem_inter.mp hp
    by_cases a : p ∈ A G x z
    · exact mem_union_left _ (mem_inter.mpr ⟨a,hi⟩)
    refine mem_union_right _ (mem_sdiff.mpr ⟨pn,?_⟩)
    intro h
    have high := (mem_filter.mp hi).2
    rcases mem_union.mp ((mem_union.mp h).resolve_left a) with i|i
    · have := H.low_Z (mem_filter.mp i).1
      omega
    obtain ⟨y,_,f⟩ := mem_biUnion.mp i
    have := H.low_P (mem_filter.mp f).1
    omega)
  have b := diff.trans (card_union_le _ _)
  rw [card_sdiff_of_subset (neigh G x z),load_eq,card_neighborFinset_eq_degree] at b
  have := thirteen_low H.h4 H.cap z (by omega) low
  omega

end Scarce
end Erdos151.Order67.G11.PureAnchor.Eleven
