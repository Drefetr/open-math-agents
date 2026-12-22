import Order67NineAnchorEighteenThreePrivateExclusion
import Order67NineAnchorEighteenActualLedger
import Order67NineAnchorSeventeenFiftyTwo

/-! The effective bare-contact floor for every ordinary local independent nine-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem effective_floor_at_local_nine {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hEff
  have hEff51 : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51 := by omega
  obtain ⟨hOrder, hEdges⟩ := nine_anchor_effective_fifty_one_forces_eighteen hG hNo14 hI hLocal hSize hEff51
  obtain ⟨hExact, hOne, hThree, hRows⟩ :=
    nine_anchor_eighteen_actual_tight_ledger hG hNo14 hI hLocal hSize hOrder hEdges hEff51
  exact nine_anchor_eighteen_excluded_of_exact_ledger eight_untouched_covers_excluded
    hG hNo14 hI hSize hOrder (ten_anchor_exact_ordinary_contacts_le_two hLocal hExact) hOne hThree hRows

end Erdos151.Order67
