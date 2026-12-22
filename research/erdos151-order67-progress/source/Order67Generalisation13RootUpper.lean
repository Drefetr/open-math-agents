import Order67Generalisation13RootContacts

/-! Eight fixed low bare spokes save sixty-four incidence units at their root. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem contacts_upper_of_eight_low {G : Graph} {v : Fin 67} {P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13)
    (hp : P.card = 8) (hP : ∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) :
    contacts G v + 64 ≤ 12 * G.degree v := by
  classical
  let S := G.neighborFinset v
  let row (y : Fin 67) := ((outside G v).filter (Eligible G v y)).card
  have hSub : P ⊆ S := fun y hy => (G.mem_neighborFinset _ _).mpr (hP y hy).1.1
  have hNot (x : Fin 67) (hx : x ∈ outside G v) : x ≠ v := (mem_filter.mp hx).2.1
  have hRow (y : Fin 67) (hy : y ∈ S) : row y ≤ 12 := by
    have hv : v ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm
    have hs : (outside G v).filter (Eligible G v y) ⊆ (G.neighborFinset y).erase v := by
      intro x hx
      obtain ⟨ho,he⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hNot x ho,(G.mem_neighborFinset _ _).mpr he.1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv] at h
    have hDeg := hc (G.neighborFinset y) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y)
    dsimp [row]
    omega
  have hSmall (y : Fin 67) (hy : y ∈ P) : row y ≤ 4 := by
    obtain ⟨hb,hl⟩ := hP y hy
    have hb' : Bare G y v := ⟨hb.1.symm,fun ⟨z,hzy,hzv⟩ => hb.2 ⟨z,hzv,hzy⟩⟩
    let B := univ.filter (Bare G y)
    have hv : v ∈ B := mem_filter.mpr ⟨mem_univ _,hb'⟩
    have hs : (outside G v).filter (Eligible G v y) ⊆ B.erase v := by
      intro x hx
      obtain ⟨ho,he⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hNot x ho,mem_filter.mpr ⟨mem_univ _,he.2 hb⟩⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv] at h
    change B.card ≤ 5 at hl
    dsimp [row]
    omega
  have h1 := sum_le_sum (s := P) hSmall
  have h2 := sum_le_sum (s := S \ P) (fun y hy => hRow y (mem_sdiff.mp hy).1)
  have hSplit := sum_sdiff hSub (f := row)
  have hCard := card_sdiff_add_card_eq_card hSub
  have hCnt : contacts G v = ∑ y ∈ S, row y := contacts_by_neighbor G v
  have hDeg : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  simp only [sum_const,smul_eq_mul] at h1 h2
  omega

theorem lower_incompatible_with_eight_low {G : Graph} {v : Fin 67} {P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13)
    (hp : P.card = 8) (hP : ∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5)
    (hL : 12 * G.degree v ≤ contacts G v + 63) : False := by
  have h := contacts_upper_of_eight_low hG hc hp hP
  omega

#print axioms contacts_upper_of_eight_low
#print axioms lower_incompatible_with_eight_low
end Erdos151.Order67.G13