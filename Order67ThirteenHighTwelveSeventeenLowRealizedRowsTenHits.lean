import Order67ThirteenHighTwelveIndependentFourBareMissClique

/-! Every actual realized row has ten other reservoir lows with bare contacts. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_seventeen_low_realized_rows_ten_hits
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S X D : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S ∧ X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      D = (lows H).filter (fun l => bareContacts G S l = 0) ∧ 17 ≤ D.card ∧
      (∀ T ⊆ D, Safe G T → T.card ≤ 5) ∧
      ∀ x ∈ X, let R := D.filter (Bare G x)
        R.card = 4 ∧ 10 ≤ ((D \ R).filter fun l => 0 < bareContacts G R l).card := by
  obtain ⟨S,X,D,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,hDef,hD17,hOrd,hAlphaD,hSafe⟩ :=
    three_marks_regular_seventeen_low_envelope ctx hH hAlpha hP h hm hRows
  refine ⟨S,X,D,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,hDef,hD17,hSafe,?_⟩
  intro x hx
  let R := D.filter (Bare G x)
  have hR : R.card = 4 := by
    obtain ⟨e,_,hn,hw,hk,hr,hCharge,heq⟩ := hRoot x hx
    have hh := (regular_root_four_row_given_support ctx hH hAlpha hP h hm hRows e hn hw hk hr hCharge).1
    simpa only [heq,← hDef] using hh
  have hRind : G.IsIndepSet R := bareNeighbors_independent G D x
  exact ⟨hR,independent_four_bare_contact_count ctx.fourFree hSafe (filter_subset _ _) hRind hR hD17⟩

#print axioms three_marks_seventeen_low_realized_rows_ten_hits
end Erdos151.Order67.AfterIsolation
