import DuoGate173
import TrioGate173
import DuoAll173
import TrioAll173

/-! The support is known before the deletion sequence is chosen. -/
namespace Erdos151.Cap21.Nested
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap21_173 {G : SimpleGraph (Fin 173)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) : False :=
  by
    by_cases h : supportSize G ≤ 43
    · exact Trio.no_cap21_of_covered Trio.covered173 h h4 cap
    exact Duo.no_cap21_of_covered Duo.covered173 (by omega) h4 cap

theorem no_cap21_of_173_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 173 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 21 :=
  Erdos151.Cap18.lift_exclusion lo no_cap21_173 h4

theorem twenty_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 173 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 22 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap21_of_173_le lo h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem safe22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 173 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), S.card = 22 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨T,ht,h⟩ := twenty_two lo h4
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq ht
  exact ⟨S,size,fun a ha b hb c hc => h.1 a (sub ha) b (sub hb) c (sub hc),
    fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩


set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem limiting173 :
    let t := Duo.table62
    let l := t.bounds 55 25 5
    Duo.Fits t.dir 55 25 7 l ∧ total l 55 25 + 148 = target t.dir 55 25 7 := by
  exact ⟨Duo.Table.hit (i:=5) Duo.valid62 (by decide) (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem covered173 : Duo.Covered ∧ Trio.Covered := ⟨Duo.covered173,Trio.covered173⟩

#print axioms limiting173
#print axioms safe22
#print axioms covered173
#print axioms no_cap21_173
#print axioms no_cap21_of_173_le
#print axioms twenty_two
end
end Erdos151.Cap21.Nested
