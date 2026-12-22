import Order67BareComplementarySupports

/-! Counts on the two zero/full classes of a two-element marked support. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem bare_four_support_full_empty_counts
    {G : SimpleGraph (Fin 67)} {P T : Finset (Fin 67)}
    (hP : P.card = 2) (hT : T.card = 7)
    (hRows : ∀ p ∈ P, bareContacts G T p = 5) :
    let M := T.filter (fun x => bareContacts G P x = 2)
    let N := T.filter (fun x => bareContacts G P x = 0)
    M.card = N.card + 3 ∧ M.card ≤ 5 ∧ N.card ≤ 2 := by
  intro M N
  let F := T.filter (fun x => 0 < bareContacts G P x)
  have hF : T \ N = F := by
    ext x
    simp only [F,N,mem_sdiff,mem_filter,Nat.pos_iff_ne_zero]
    tauto
  have hN : N ⊆ T := filter_subset _ _
  have hPart := card_sdiff_add_card_eq_card hN
  rw [hF,hT] at hPart
  have hRowSum : (∑ p ∈ P, bareContacts G T p) = 10 := by
    calc
      _ = ∑ _p ∈ P, (5 : ℕ) := sum_congr rfl hRows
      _ = _ := by rw [sum_const,smul_eq_mul,hP]
  rw [sum_bareContacts_comm] at hRowSum
  have hCount (x : Fin 67) : bareContacts G P x ≤ 2 := (card_le_card (filter_subset _ _)).trans_eq hP
  have hSum : (∑ x ∈ T, bareContacts G P x) = F.card + M.card := by
    calc
      _ = ∑ x ∈ T, ((if 0 < bareContacts G P x then 1 else 0) +
            (if bareContacts G P x = 2 then 1 else 0)) := by
        apply sum_congr rfl
        intro x _
        have hx := hCount x
        split <;> split <;> omega
      _ = _ := by rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have hSub : M ⊆ T.filter (Bare G p) := by
    intro x hx
    obtain ⟨hxT,hx2⟩ := mem_filter.mp hx
    have hh : P.filter (Bare G x) = P :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP]; exact hx2.ge)
    have hxP : p ∈ P.filter (Bare G x) := hh.symm ▸ hp
    have hxp := (mem_filter.mp hxP).2
    exact mem_filter.mpr ⟨hxT,⟨hxp.1.symm,fun ⟨z,hzp,hzx⟩ => hxp.2 ⟨z,hzx,hzp⟩⟩⟩
  have hM5 := card_le_card hSub
  change M.card ≤ bareContacts G T p at hM5
  rw [hRows p hp] at hM5
  exact ⟨by omega,hM5,by omega⟩

#print axioms bare_four_support_full_empty_counts
end Erdos151.Order67
