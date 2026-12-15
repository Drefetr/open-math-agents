import Order67G11ElevenRootSmallSlice

/-! Count the weight of each neighbor twice, divided over its one or
two anchors. Weight spent on a common anchor cannot protect a missing
group. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

noncomputable def credit (G : SimpleGraph (Fin 67)) (x z y : Fin 67) :=
  ((J G x y).filter (G.Adj z)).card + ((single G x y).filter (G.Adj z)).card

noncomputable def wasted (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  ∑ y ∈ A G x z, credit G x z y

namespace Quad
variable (Q : Quad G x)
include Q

theorem cover (hz : z ∈ Z G x) (hy : y ∈ S G x) (no : y ∉ A G x z)
    (small : credit G x z y ≤ 1) :
    ∃ p ∈ P G x y, G.Adj z p ∧ (Bare G z p ∨
      ∃ a ∈ (S G x).erase y, G.Adj z a ∧ G.Adj p a) := by
  let D := (J G x y).filter (G.Adj z)
  have one : D.card ≤ 1 := (Nat.le_add_right _ _).trans small
  have miss : Disjoint D (single G x y) := by
    refine disjoint_left.mpr ?_
    intro p h d
    have := card_pos.mpr (show ((single G x y).filter (G.Adj z)).Nonempty from
      ⟨p,mem_filter.mpr ⟨d,(mem_filter.mp h).2⟩⟩)
    have := card_pos.mpr (show D.Nonempty from ⟨p,h⟩)
    change D.card + _ ≤ _ at small
    omega
  obtain ⟨C,sub,sz,dis,unique⟩ := Q.slice hy one miss
  exact protect_with Q.h4 Q.pure Q.cap hy hz sub sz unique (fun h => no (mem_A hy (sub h)))
    (fun u hu e => disjoint_left.mp dis (mem_filter.mpr ⟨sub hu,e⟩) hu)

theorem credits (z) : (∑ y ∈ activeS G x, credit G x z y) = 2*rZ G x z := by
  let f (u) := 1 + (if (A G x u).card ≤ 1 then 1 else 0)
  let B := (Z G x).filter (G.Adj z)
  have point (y) : credit G x z y = ∑ u ∈ B, if G.Adj y u then f u else 0 := by
    rw [← sum_filter]
    have e : B.filter (G.Adj y) = (J G x y).filter (G.Adj z) := by
      ext u; simp only [B,J,mem_filter]; tauto
    rw [e]
    simp only [f,sum_add_distrib,sum_const,smul_eq_mul,mul_one,credit,single,card_filter]
    congr 1
    rw [← card_filter,← card_filter]
    congr 1
    ext u; simp only [mem_filter]; tauto
  simp_rw [point]
  rw [sum_comm]
  have eq (u) (hu : u ∈ B) : (activeS G x).filter (fun y => G.Adj y u) = A G x u := by
    ext y
    exact mem_filter.trans ⟨fun h => mem_filter.mpr ⟨(mem_sdiff.mp h.1).1,h.2⟩,
      fun h => ⟨Q.live (mem_filter.mp hu).1 h,(mem_filter.mp h).2⟩⟩
  calc
    _ = ∑ _ ∈ B, 2 := by
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,eq u hu]
      unfold f
      rcases Q.anchors (mem_filter.mp hu).1 with e|e <;> rw [e] <;> decide
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]; rfl

theorem load_min (hz : z ∈ Z G x) :
    22 + wasted G x z ≤ 2*((A G x z).card + rZ G x z + partHits G x z + (full G x).card) := by
  have each (y) (hy : y ∈ activeS G x) :
      2 + (if y ∈ A G x z then credit G x z y else 0) ≤
        2*(if y ∈ A G x z then 1 else 0) + credit G x z y + 2*hits G x y z := by
    split
    · omega
    next h =>
      by_cases small : credit G x z y ≤ 1
      · obtain ⟨p,hp,zp,_⟩ := Q.cover hz (mem_sdiff.mp hy).1 h small
        have lo : 1 ≤ hits G x y z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,zp⟩⟩
        omega
      omega
  have cut : (activeS G x).filter (· ∈ A G x z) = A G x z := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp fun h => Q.live hz h)
  have s := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,← sum_filter,cut,sum_const,sum_const,smul_eq_mul,smul_eq_mul,Q.credits] at s
  have num : (activeS G x).card + (full G x).card = 11 := by
    rw [activeS,card_sdiff_add_card_eq_card (show full G x ⊆ S G x from filter_subset _ _),
      card_S,Q.d]
  unfold wasted partHits
  omega

theorem overlap (hz : z ∈ Z G x) (two : (A G x z).card = 2) :
    2 ≤ wasted G x z ∧ (∀ u ∈ Z G x, Rivals G x z u → 3 ≤ wasted G x z) := by
  obtain ⟨v,hv,zv,eq⟩ := Q.twin hz two
  have low (a) (ha : a ∈ A G x z) : 1 ≤ credit G x z a := by
    have h : a ∈ A G x v := eq ▸ ha
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,(mem_filter.mp h).2⟩,zv⟩⟩
  constructor
  · have s := sum_le_sum low
    rw [sum_const,smul_eq_mul,two] at s
    exact s
  rintro u hu ⟨zu,⟨a,ha⟩,ne,_⟩
  obtain ⟨az,au⟩ := mem_inter.mp ha
  have av : a ∈ A G x v := eq ▸ az
  have vu : v ≠ u := fun e => ne (le_of_eq (e ▸ eq))
  have high : 2 ≤ credit G x z a := by
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact one_lt_card_iff.mpr ⟨v,u,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,(mem_filter.mp av).2⟩,zv⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hu,(mem_filter.mp au).2⟩,zu⟩,vu⟩
  have rem := sum_le_sum (s:=(A G x z).erase a) (fun b hb => low b (mem_of_mem_erase hb))
  rw [sum_const,smul_eq_mul,card_erase_of_mem az,two] at rem
  rw [wasted,← add_sum_erase _ _ az]
  omega

theorem occupied (hz : z ∈ Z G x) :
    fullHits G x z ≤ (full G x).card + 2 ∧
    ((A G x z).card = 2 → fullHits G x z ≤ (full G x).card + 1) := by
  have := Q.load_min hz
  have := (load_le G x z).trans (Q.degree z)
  unfold load at *
  exact ⟨by omega,fun two => by have := (Q.overlap hz two).1; omega⟩

end Quad
end Erdos151.Order67.G11.PureAnchor.Eleven
