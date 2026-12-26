import Balance179
import Route179
import Lift

/-! A finite price criterion for the literal cap. The proof takes no
witness, comparison, or noncolourability assumptions from the caller. -/
namespace Erdos151.Cap21
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap21_of_covered (cover : Covered) {G : SimpleGraph (Fin 179)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) : False := by
  obtain ⟨k,F,p,a,U,L,size⟩ := necessary_route179 h4 cap
  have test : Trial.Solves model179 (fun _ s k m => ∃ b : Bid, ∃ l, b.fits s k m l) :=
    fun _ _ sk sn _ _ m lo hi => cover _ _ sk sn m lo hi
  refine Trial.reduce (M:=model179) (H:=G) test L size ?_
  intro T z D eq s _ _ answers
  subst F
  obtain ⟨m,bot,top,low,pre,last,many⟩ := s.peak179 h4 cap
  obtain ⟨b,l,fit⟩ := answers _ bot top
  obtain ⟨d,t⟩ := terminal179 h4 cap L
  have bound := balance179 s L h4 cap low many b
  have prices := add_le_add (group_bound179 s h4 cap fit pre last) (t.price fit)
  have strict := fit.2.2.2.2.2.2
  unfold total179 at strict
  rw [add_assoc] at strict
  exact (not_lt_of_ge (bound.trans prices)) strict

#print axioms no_cap21_of_covered
end
end Erdos151.Cap21
