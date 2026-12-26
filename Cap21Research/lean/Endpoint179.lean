import Gate179
import All179
import Generator179

namespace Erdos151.Cap21
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

/-- Every cell passes the scalar generator. Column proofs let the kernel
    avoid recalculating maxima separately in each of the 476,560 cells. -/
theorem checked179 : ∀ s k : ℕ, 20+k ≤ s → s ≤ 179 → ∀ m : ℤ, -23 ≤ m → m ≤ 13 →
    ∃ b : Bid, Scalar.accepts model179 b s k m := by
  intro s k sk sn m lo hi
  obtain ⟨b,l,h⟩ := Replay.covered179 s k sk sn m lo hi
  exact ⟨b, Scalar.accepts_of_fits lo hi h⟩

theorem covered179 : Covered := by
  intro s k sk sn m lo hi
  obtain ⟨b,ok⟩ := checked179 s k sk sn m lo hi
  exact ⟨b,_,Scalar.fits ok⟩

theorem no_cap21_179 {G : SimpleGraph (Fin 179)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) : False :=
  no_cap21_of_covered covered179 h4 cap

theorem no_cap21_of_179_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 179 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 21 :=
  Erdos151.Cap18.lift_exclusion lo no_cap21_179 h4

theorem twenty_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 179 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 22 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap21_of_179_le lo h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem safe22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 179 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), S.card = 22 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨T,ht,h⟩ := twenty_two lo h4
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq ht
  exact ⟨S,size,fun a ha b hb c hc => h.1 a (sub ha) b (sub hb) c (sub hc),
    fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

#print axioms safe22
#print axioms checked179
#print axioms covered179
#print axioms no_cap21_179
#print axioms no_cap21_of_179_le
#print axioms twenty_two
end
end Erdos151.Cap21
