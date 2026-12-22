import Order67G11CoreCharge
import Order67G11LowPoint

/-! A marked neighbour of low bare degree contributes at most sixteen
to the raw contact sum. At degree thirteen the lower bound is 186. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem mark_price (X : ∀ y, SharedRoot G y 13) (hd : ∀ y, G.degree y ≤ 13)
    {y z : Fin 67} (hy : y ∈ markedNbrs G z) :
    markedPrice G X y z ≤ 16 + if y ∈ highSet G then 6 else 0 := by
  have hz := low_marked_flip G hy
  obtain ⟨yz,nb⟩ := (mem_filter.mp hz).2
  obtain ⟨w,wy,wz⟩ := Classical.byContradiction fun hn => nb ⟨yz,hn⟩
  have hw : w ∈ markedNbrs G y := mem_filter.mpr
    ⟨mem_univ _,wy.symm,fun bad => bad.2 ⟨z,yz.symm,wz.symm⟩⟩
  let a : {v // v ∈ markedNbrs G y} := ⟨z,hz⟩
  have pos : 1 ≤ (X y).link.degree a := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨⟨w,hw⟩,((X y).link.mem_neighborFinset _ _).mpr ((X y).extendsG a ⟨w,hw⟩ wz.symm)⟩
  have two : 2 ≤ (markedNbrs G y).card := by
    have e := marked_original_ne_one G y
    have p := card_pos.mpr (show (markedNbrs G y).Nonempty from ⟨z,hz⟩)
    omega
  have := original_partition G y
  have := hd y
  rw [markedPrice,dif_pos hz]
  change 1 ≤ (X y).link.degree ⟨z,hz⟩ at pos
  split
  · omega
  next h =>
    have low : ¬ 6 ≤ bareDegree G y := fun b => h (mem_filter.mpr ⟨mem_univ _,b⟩)
    omega

theorem local_price (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (z : Fin 67) (low : ∀ y, Bare G z y → bareDegree G y ≤ 5) :
    strongContactFloor (G.degree z) (bareDegree G z) + 8 * bareDegree G z ≤
      16 * G.degree z + 6 * ((G.neighborFinset z) ∩ highSet G).card := by
  let X : ∀ y, SharedRoot G y 13 := fun y => Classical.choice (shared_root_exists G y 13 h4 cap)
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have lb := (strongContactFloor_le_lambdaSum G z h4 cap).trans (low_price_bound G X z)
  have p := original_partition G z
  have b := sum_le_sum (s := univ.filter (Bare G z)) (f := fun y => bareDegree G y - 1)
    (g := fun _ => 4) fun y hy => Nat.sub_le_sub_right (low y (mem_filter.mp hy).2) 1
  rw [sum_const,smul_eq_mul] at b
  change _ ≤ bareDegree G z * 4 at b
  have m := sum_le_sum (s := markedNbrs G z) fun y hy => mark_price X hd hy
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at m
  have sub : (markedNbrs G z).filter (· ∈ highSet G) ⊆ G.neighborFinset z ∩ highSet G := by
    intro y hy
    obtain ⟨ay,h⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp ay).2.1,h⟩
  have := card_le_card sub
  omega

theorem thirteen_low (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (z : Fin 67) (d : G.degree z = 13) (low : ∀ y, Bare G z y → bareDegree G y ≤ 5) :
    8 * bareDegree G z ≤ 22 + 6 * ((G.neighborFinset z) ∩ highSet G).card := by
  have p := original_partition G z
  have lb := local_price h4 cap z low
  rw [d] at lb p
  have eq : strongContactFloor 13 (bareDegree G z) = 186 := by
    have each : ∀ i ∈ List.range 14, strongContactFloor 13 i = 186 := by decide +kernel
    exact each _ (List.mem_range.mpr (by omega))
  omega

theorem twelve_low (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (z : Fin 67) (d : G.degree z = 12) (b : bareDegree G z = 5)
    (low : ∀ y, Bare G z y → bareDegree G y ≤ 5)
    (few : ((G.neighborFinset z) ∩ highSet G).card ≤ 1) : False := by
  have lb := local_price h4 cap z low
  rw [d,b,show strongContactFloor 12 5 = 161 by decide] at lb
  omega

#print axioms twelve_low
#print axioms thirteen_low
end Erdos151.Order67.G11.PureAnchor.Eleven
