import Order67ElevenAnchorProfilesPhysical
import Order67ElevenAnchorTwoOrThree

/-! Apply repeated-pair counting to the physical private-size profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_residue_le_size_two_of_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    c 0 = 0 → c 1 = 0 → (residue (G := G) I).card ≤ c 2 := by
  classical
  intro c h0 h1
  have hCount (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  have noSmall (j : Fin 4) (hj : c j = 0) (a : Fin 67) (ha : a ∈ I) :
      (privateGroup (G := G) I a).card ≠ j.val := by
    intro hp
    have e := card_eq_zero.mp ((hCount j).trans hj)
    have hm : a ∈ I.filter (fun t => (privateGroup (G := G) I t).card = j.val) :=
      mem_filter.mpr ⟨ha,hp⟩
    rw [e] at hm
    exact notMem_empty a hm
  have types (a : Fin 67) (ha : a ∈ I) :
      (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 3 := by
    have n0 : (privateGroup (G := G) I a).card ≠ 0 := noSmall 0 h0 a ha
    have n1 : (privateGroup (G := G) I a).card ≠ 1 := noSmall 1 h1 a ha
    have top := eleven_anchor_private_size_le_three hNo14 hI hSize ha
    omega
  exact (eleven_anchor_residue_le_number_of_size_two hG hNo14 hI hLocal hSize types).trans_eq (hCount 2)

end Erdos151.Order67
