import ReachGate176
import All176

/-! Safe sets of size 22 from the full contact and suffix cover at order 176. -/
namespace Erdos151.Cap21.Reach
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap21_176 {G : SimpleGraph (Fin 176)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) : False :=
  no_cap21_of_covered covered176 h4 cap

theorem no_cap21_of_176_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 176 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 21 :=
  Erdos151.Cap18.lift_exclusion lo no_cap21_176 h4

theorem twenty_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 176 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 22 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap21_of_176_le lo h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem safe22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 176 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), S.card = 22 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨T,ht,h⟩ := twenty_two lo h4
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq ht
  exact ⟨S,size,fun a ha b hb c hc => h.1 a (sub ha) b (sub hb) c (sub hc),
    fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

/-- Check a specific selected table against its full scalar contract
    and identify the strict surplus in the same integer units. -/
def surplus (t : Table) (s k : ℕ) (m gap : ℤ) : Prop :=
  let l := t.bounds s k (m+23).toNat
  Fits t.dir s k m l ∧ total l s k + gap = target t.dir s k m

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem limiting176 : surplus table32 71 36 (-18) 113856 := by
  exact ⟨Table.hit (i:=5) valid32 (by decide) (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

#print axioms limiting176

#print axioms safe22
#print axioms covered176
#print axioms no_cap21_176
#print axioms no_cap21_of_176_le
#print axioms twenty_two
end
end Erdos151.Cap21.Reach
