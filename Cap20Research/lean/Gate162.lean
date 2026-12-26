import Balance162
import Route162
import Lift

/-! A finite price criterion for the literal cap. The proof takes no
witness, comparison, or noncolourability assumptions from the caller. -/
namespace Erdos151.Cap20
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap20_of_covered (cover : Covered) {G : SimpleGraph (Fin 162)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 20) : False := by
  obtain ⟨k,F,p,a,U,L,size⟩ := necessary_route162 h4 cap
  obtain ⟨T,z,D,rfl,s⟩ := L.route.record
  obtain ⟨m,bot,top,low,pre,last,many⟩ := s.peak162 h4 cap
  have hi : supportSize G ≤ 162 := by
    exact (card_le_univ (activeSet G)).trans_eq (Fintype.card_fin _)
  obtain ⟨b,l,fit⟩ := cover _ _ size hi _ bot top
  obtain ⟨d,t⟩ := terminal162 h4 cap L
  have bound := balance162 s L h4 cap low many b
  have prices := add_le_add (group_bound162 s h4 cap fit pre last) (t.price fit)
  have strict := fit.2.2.2.2.2.2
  unfold total162 at strict
  rw [add_assoc _ (2*((162-supportSize G:ℕ):ℤ)*l.d0)] at strict
  exact (not_lt_of_ge (bound.trans prices)) strict

#print axioms no_cap20_of_covered
end
end Erdos151.Cap20
