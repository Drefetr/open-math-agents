import Order67ThirteenHighTenRootedHighContactChildLuna
import Order67ThirteenHighTenJointWeights

/-! Root the checked joint score inequalities at the actual ten-spoke high row.
The independent set used below is the genuine bare neighborhood of the hub. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem top_high_contact_rooted_joint_score
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hxContacts : bareContacts G H x = 10)
    (w : ℕ) (degreeScore lowScore : Fin 67 → ℕ)
    (hDegreeScore : ∀ y ∈ H.filter (Bare G x),
      w * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y)
    (hLowScore : ∀ y ∈ H.filter (Bare G x),
      w * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤ lowScore y + purity G y) :
    let P := H.filter (Bare G x)
    let E := bareHighExcess G H P
    w * (13 + E) + 264 + E ≤ (∑ y ∈ P, degreeScore y) + 170 ∧
      w * (13 + E) + 258 ≤ (∑ y ∈ P, lowScore y) + 170 := by
  classical
  dsimp
  let P : Finset (Fin 67) := H.filter (Bare G x)
  have hProfile := top_high_contact_root_row_profile ctx hH hAlpha hHigh hxContacts
  change bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧
    OrdinaryLocal G P ∧ G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
    63 ≤ ElevenHighThirteen.effective G P ∧ 13 + spokeDeficit G H P ≤ 26 ∧
    57 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ ElevenHighThirteen.spokes G H y ∧ ElevenHighThirteen.spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) at hProfile
  rcases hProfile with ⟨hx10, hxH, hPcard, hPind, hLocal, hN, hPure,
    hDegree, hFloor, hBudget, hSpokes, hRows⟩
  have hxNotP : x ∉ P := by
    simp only [P, mem_filter]
    intro ⟨_, hxx⟩
    exact G.irrefl hxx.1
  have hxOutside : x ∈ H \ P := mem_sdiff.mpr ⟨hxH,hxNotP⟩
  have hFloor' : 5 * P.card + 13 ≤ ElevenHighThirteen.effective G P := by
    rw [hPcard]
    exact hFloor
  have hBareRoot : bareContacts G P x = 10 := by
    have hPFilter : P.filter (Bare G x) = P := by
      apply filter_eq_self.mpr
      intro y hy
      have hy' : y ∈ H.filter (Bare G x) := by simpa [P] using hy
      exact (mem_filter.mp hy').2
    calc
      bareContacts G P x = P.card := by
        change (P.filter (Bare G x)).card = P.card
        rw [hPFilter]
      _ = 10 := hPcard
  have hOrdRoot : 10 ≤ ordinaryContacts G P x := by
    have hSub : P ⊆ P.filter (G.Adj x) := by
      intro y hy
      have hyAdj : G.Adj x y := by
        apply (G.mem_neighborFinset x y).mp
        simpa only [hN] using hy
      exact mem_filter.mpr ⟨hy,hyAdj⟩
    change 10 ≤ (P.filter (G.Adj x)).card
    calc
      10 = P.card := hPcard.symm
      _ ≤ (P.filter (G.Adj x)).card := card_le_card hSub
  have hNoLow : 0 ≤ ordinaryContacts G (P \ H) x := Nat.zero_le _
  have hHigh5 : ∀ y ∈ H, 5 ≤ bareDegree G y := by
    intro y hy
    exact le_trans (by decide : 5 ≤ 6) (hHigh y hy)
  have hPHigh : P ∩ H = P := inter_eq_left.mpr (filter_subset _ _)
  have hDegreeScore' : ∀ y ∈ P ∩ H,
      w * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y := by
    intro y hy
    exact hDegreeScore y (by simpa only [hPHigh] using hy)
  have hLowScore' : ∀ y ∈ P ∩ H,
      w * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤ lowScore y + purity G y := by
    intro y hy
    exact hLowScore y (by simpa only [hPHigh] using hy)
  have hBounds := rooted_weighted_scores (G := G) (H := H) (I := P)
    ctx hH hHigh5 hPind hLocal hxOutside hFloor' (le_of_eq hBareRoot.symm) hOrdRoot hNoLow
    w degreeScore lowScore hDegreeScore' hLowScore'
  have hT : max 2 (bareContacts G (P ∩ H) x) = 10 := by
    rw [hPHigh]
    rw [hBareRoot]
    decide
  simpa [hPcard,hPHigh,hT,hBareRoot] using hBounds

#print axioms top_high_contact_rooted_joint_score

end Erdos151.Order67.RankTenJoint
