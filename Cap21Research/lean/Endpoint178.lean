import PairGate178
import All178

/-! Safe sets of size 22 from the full paired cover at order 178. -/
namespace Erdos151.Cap21.Paired
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap21_178 {G : SimpleGraph (Fin 178)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) : False :=
  no_cap21_of_covered covered178 h4 cap

theorem no_cap21_of_178_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 178 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 21 :=
  Erdos151.Cap18.lift_exclusion lo no_cap21_178 h4

theorem twenty_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 178 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 22 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap21_of_178_le lo h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem safe22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 178 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), S.card = 22 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨T,ht,h⟩ := twenty_two lo h4
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq ht
  exact ⟨S,size,fun a ha b hb c hc => h.1 a (sub ha) b (sub hb) c (sub hc),
    fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

#print axioms safe22
#print axioms covered178
#print axioms no_cap21_178
#print axioms no_cap21_of_178_le
#print axioms twenty_two
end
end Erdos151.Cap21.Paired
