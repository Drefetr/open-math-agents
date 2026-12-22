import Order67G11SurgePath
import Order67G11SurgeStart

/-! The active population is at most 42 because all live vertices
are low. Use one quoted value at the actual initial internal excess
for both the basic and odd-weight payments. -/
namespace Erdos151.Order67.G11Core.Surge
open Finset SimpleGraph G11 G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)}

theorem population (hd : ∀ v, G.degree v ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25) :
    (live G univ).card ≤ 42 := by
  have := live_card_add_le G univ
  have := energy_high G hd
  omega

theorem reach (cover : Covers first) (prior : Tide.firstStart.Covers)
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25)
    (X : ∀ z, SharedRoot G z 13) (ne : (live G univ).Nonempty)
    (lo : 16 ≤ poolExcess G) (he : poolEnergy G ≤ 99) :
    ∃ v, 3*v ≤ Flow.afterLeaves X ∧
      (poolExcess G ≤ 49 → 61 ≤ Pair.total G .odd → 3*(v+4) ≤ Flow.afterLeaves X) ∧
      (poolExcess G ≤ 27 → 131604 ≤ 100*v + 42*poolEnergy G + 55*poolExcess G +
        48*(densePool G univ).card + 82*poolShortfall G) ∧
      (28 ≤ poolExcess G → poolExcess G ≤ 49 → 134020 ≤ 100*v + 62*poolEnergy G +
        90*poolExcess G + 83*(densePool G univ).card + 63*poolShortfall G) ∧
      (50 ≤ poolExcess G → 40826 ≤ 30*v + 20*poolEnergy G + 36*poolExcess G +
        17*(densePool G univ).card + 22*poolShortfall G) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have pop := population hd hc
  have legal := Tide.initial hd le_rfl ne (by omega) he
  have upper := excess_le_pool G
  have dense := Flow.excess_cap hd
  have active := card_le_card (show densePool G univ ⊆ live G univ from sdiff_subset)
  obtain ⟨_,mass,ed,_,dt⟩ := pool_caps G hd ne
  rw [pool_mass_eq] at mass
  have init : Tide.Initial (live G univ).card (poolExcess G)
      (poolShortfall G) (densePool G univ).card := by
    have := pool_add G
    have := legal.low
    have := legal.minimum
    have := legal.density
    have := legal.contacts
    unfold Tide.Initial
    omega
  obtain ⟨v,quoted,rest⟩ := first_reach cover prior init pop lo
  rw [pool_add] at rest
  have value := quoted _ upper legal
  have paid := Tide.solve h4 cap X le_rfl (Tide.win_closed _) legal value
  exact ⟨v,Nat.le_sub_of_add_le paid,fun low odd => gain h4 cap X le_rfl low odd legal value,rest⟩

#print axioms reach
end Erdos151.Order67.G11Core.Surge
