import Gate162
import All162
import Generator162

namespace Erdos151.Cap20
open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

/-- Every cell passes the scalar generator. Column proofs let the kernel
    avoid recalculating maxima separately in each of the 350,064 cells. -/
theorem checked162 : ∀ s k : ℕ, 20+k ≤ s → s ≤ 162 → ∀ m : ℤ, -21 ≤ m → m ≤ 12 →
    ∃ b : Bid, Scalar.accepts model162 b s k m := by
  intro s k sk sn m lo hi
  obtain ⟨b,l,h⟩ := Replay.covered162 s k sk sn m lo hi
  exact ⟨b, Scalar.accepts_of_fits lo hi h⟩

theorem covered162 : Covered := by
  intro s k sk sn m lo hi
  obtain ⟨b,ok⟩ := checked162 s k sk sn m lo hi
  exact ⟨b,_,Scalar.fits ok⟩

theorem no_cap20_162 {G : SimpleGraph (Fin 162)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 20) : False :=
  no_cap20_of_covered covered162 h4 cap

theorem no_cap20_of_162_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 162 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 20 :=
  Erdos151.Cap18.lift_exclusion lo no_cap20_162 h4

theorem twenty_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 162 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 21 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap20_of_162_le lo h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

theorem safe21 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 162 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), S.card = 21 ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨T,ht,h⟩ := twenty_one lo h4
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq ht
  exact ⟨S,size,fun a ha b hb c hc => h.1 a (sub ha) b (sub hb) c (sub hc),
    fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

#print axioms safe21
#print axioms checked162
#print axioms covered162
#print axioms no_cap20_162
#print axioms no_cap20_of_162_le
#print axioms twenty_one
end
end Erdos151.Cap20
