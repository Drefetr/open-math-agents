import Balance147
import Grid147
import Route147
import Lift

/-! A finite price criterion for the literal cap. The proof takes no
witness, comparison, or noncolourability assumptions from the caller. -/
namespace Erdos151.Cap19
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap19_of_covered (cover : Covered) {G : SimpleGraph (Fin 147)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 19) : False := by
  obtain ⟨k,F,p,a,U,L,_,size,_,_,_⟩ := necessary_route147 h4 cap
  obtain ⟨T,z,D,rfl,s⟩ := L.route.record
  obtain ⟨m,bot,top,low,pre,last,many⟩ := s.peak147 h4 cap
  have hi : supportSize G ≤ 147 := by
    exact (card_le_univ (activeSet G)).trans_eq (Fintype.card_fin _)
  obtain ⟨b,l,fit⟩ := cover _ _ size hi _ bot top
  obtain ⟨d,t⟩ := terminal147 h4 cap L
  have bound := balance147 s L h4 cap low many b
  have prices := add_le_add (group_bound147 s h4 cap fit pre last) (t.price fit)
  have strict := fit.2.2.2.2.2.2
  unfold Bounds.total at strict
  rw [add_assoc _ (2*((147-supportSize G:ℕ):ℤ)*l.d0)] at strict
  exact (not_lt_of_ge (bound.trans prices)) strict

/-- Any list passing the executable checker proves the hereditary result. -/
theorem twenty_of_check {bids : List Bid} (ok : Grid147.check bids = true)
    {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 147 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 20 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := Erdos151.Cap18.lift_exclusion lo (no_cap19_of_covered (Grid147.sound ok)) h4
  rw [Erdos151.Cap18.graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

#print axioms no_cap19_of_covered
#print axioms twenty_of_check
end
end Erdos151.Cap19
