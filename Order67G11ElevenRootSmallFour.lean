import Order67G11ElevenRootSmallShield

/-! A saturated vertex forces its sole anchor to be short of bare
neighbors. There are too few such anchors for the required total. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

theorem Quad.impossible (Q : Quad G x) : False := by
  let B := (activeS G x).filter fun a => bareDegree G a ≤ 4
  let D := activeS G x \ B
  let T := (Z G x).filter fun z => load G x z < 13
  have sub : B ⊆ S G x \ high G x := by
    intro a ha
    obtain ⟨ia,lo⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ia).1,fun h => ?_⟩
    have := (mem_filter.mp (mem_filter.mp h).1).2
    omega
  have small : B.card ≤ 2 := by
    have each (a) (ha : a ∈ B) : 1 ≤ 5 - bareDegree G a := by
      have := (mem_filter.mp ha).2
      omega
    have q : (∑ _ ∈ B, 1) ≤ deficit G x :=
      (sum_le_sum each).trans (sum_le_sum_of_subset sub)
    rw [sum_const,smul_eq_mul,mul_one] at q
    have := Q.reserve
    have := Q.four
    omega
  have need : D.card ≤ T.card := by
    have pick (a) (ha : a ∈ D) : ∃ z ∈ T, a ∈ A G x z := by
      obtain ⟨act,hi⟩ := mem_sdiff.mp ha
      obtain ⟨z,jz⟩ := Q.own act
      have hz := (mem_filter.mp jz).1
      have az := mem_A (mem_sdiff.mp act).1 jz
      have lt : load G x z < 13 := by
        have le := (load_le G x z).trans (Q.degree z)
        exact lt_of_le_of_ne le (fun sat => hi (mem_filter.mpr ⟨act,Q.light hz az sat⟩))
      exact ⟨z,mem_filter.mpr ⟨hz,lt⟩,az⟩
    choose! f mem anchor using pick
    apply card_le_card_of_injOn f mem
    intro i hi j hj eq
    exact card_le_one.mp (Q.one (mem_filter.mp (mem _ hi)).1).le i (anchor _ hi) j
      (eq.symm ▸ anchor _ hj)
  have each (z) (hz : z ∈ Z G x) :
      fullHits G x z + (if load G x z < 13 then 1 else 0) ≤ (full G x).card + 2 := by
    split
    next low =>
      have := Q.load_min hz
      unfold load at low
      omega
    next => simpa using (Q.occupied hz).1
  have t := sum_le_sum each
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,Q.four] at t
  have fc := full_count G x
  rw [Q.d] at fc
  have rem : D.card+B.card=(activeS G x).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have := Q.expense
  unfold T at need
  omega

theorem Scarce.exclude_four (H : Scarce G x) (size : (Z G x).card = 4) : False :=
  Quad.impossible ⟨H,size⟩

#print axioms Scarce.exclude_four
end Erdos151.Order67.G11.PureAnchor.Eleven
