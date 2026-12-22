import Order67ThirteenHighTenJointProbe
import Order67ThirteenHighTenJointWeights

/-! Necessary probe window inequalities while retaining the original graph witnesses. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective lows)
open scoped Classical

theorem probe_window_bounds {n a j u h s t w raw ord low : ℕ}
    (hSize : n = j + u) (hGrade : a ≤ j)
    (hCross : h ≤ t + u)
    (hWidth : s ≤ t + 2 * u + min w (j - a))
    (hRaw : (a - u) - max 2 t ≤ raw)
    (hOrd : (j - u) - max 2 t ≤ ord)
    (hLow : j - u - t - min w (j - a) ≤ low) :
    j + h ≤ n + t ∧ a + j ≤ n + max 2 t + raw ∧
    2 * j ≤ n + max 2 t + ord ∧
    2 * j + s ≤ 2 * n + t + w ∧ j + a + s ≤ 2 * n + t ∧
    2 * j ≤ n + t + w + low ∧ j + a ≤ n + t + low := by
  have hw : min w (j - a) ≤ w := min_le_left _ _
  have hk : min w (j - a) ≤ j - a := min_le_right _ _
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Actual start of bare grade `a` and total length `j`. A selected extra can
be charged only in the witnessed retained set `F`; the caller may use any
sound upper bound `w` for the cardinality of that set. -/
theorem mixed_probe_root_inputs {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hxH : x ∈ H)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y)
    (hStart : 7 ≤ bareDegree G x + K.card) :
    ∃ (J : Finset (Fin 67)) (u f : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ x ∉ J ∧
      OrdinaryEnlargementChain G (ManyHigh.bareRow G x ∪ K) J u ∧
      ((J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) ∧
      let a := bareDegree G x
      let j := a + K.card
      let t := bareContacts G (J ∩ H) x
      let F := (K ∩ J) ∩ H
      let q (w : ℕ) := j - u - t - min w K.card
      let E := bareHighExcess G H J
      J.card = j + u ∧ bareContacts G H x ≤ t + u ∧
      F ⊆ eligibleHighExtras G H J x ∧ (∀ y ∈ F, ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y) ∧
      (∀ w ≥ F.card, (J ∩ H).card ≤ t + 2 * u + min w K.card ∧
        q w ≤ ordinaryContacts G (J \ H) x ∧
        f + E + ((a - u) - max 2 t) ≤ gradeBonus G H J ∧
        134 + ordinaryCost G H J + E + ((j - u) - max 2 t) ≤ 17 * J.card ∧
        108 + lowCost G H J + q w ≤ 17 * J.card) := by
  obtain ⟨J,u,hJ,hLoc,hChain,hxJ,hOrder,hSize,hBare,hOrd,hCross,hF,hFK,hWidth,hLows,hImpure⟩ :=
    actual_mixed_probe ctx hAlpha hK hExtra hStart
  let f := if J.card = 9 then 7 else 13
  have hCases : (J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13) := by
    rcases hOrder with h9 | h10
    · exact Or.inl ⟨h9, by simp [f,h9]⟩
    · exact Or.inr ⟨h10, by simp [f,h10]⟩
  have hFloor := local_nine_or_ten_floors ctx hJ hLoc
  have hf : 5 * J.card + f ≤ effective G J := by
    rcases hCases with ⟨h9,hf⟩ | ⟨h10,hf⟩
    · rw [hf]; exact hFloor.1 h9
    · rw [hf]; exact hFloor.2 h10
  have hx : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hD : ∀ y ∈ J, G.degree y ≤ 13 := fun y _ => degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) y
  have hb : bareDegree G x - u ≤ bareContacts G J x := by omega
  have ho : bareDegree G x + K.card - u ≤ ordinaryContacts G J x := by omega
  refine ⟨J,u,f,hJ,hLoc,hxJ,hChain,hCases,hSize,hCross,hF,hImpure,?_⟩
  intro w hw
  have hwk : ((K ∩ J) ∩ H).card ≤ min w K.card := le_min hw hFK
  have hq : bareDegree G x + K.card - u - bareContacts G (J ∩ H) x - min w K.card ≤
      ordinaryContacts G (J \ H) x := by omega
  have hLow := low_cost_bound_root ctx.fourFree hJ hLoc hD hx hq
  rw [hH] at hLow
  change 134 + lowCost G H J +
    (bareDegree G x + K.card - u - bareContacts G (J ∩ H) x - min w K.card) ≤ 17 * J.card + 2 * 13 at hLow
  exact ⟨by omega,hq,raw_joint_root ctx hHigh hJ hx hf hb,
    ordinary_joint_root ctx.fourFree hJ hLoc hD hx ho,by
      change 108 + lowCost G H J +
        (bareDegree G x + K.card - u - bareContacts G (J ∩ H) x - min w K.card) ≤ 17 * J.card
      omega⟩

/-- The necessary order-ten row in the screen comes from a genuine
maximum independent set. Its score uses the full omitted-high excess. -/
theorem maximum_ten_probe {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      13 + bareHighExcess G H J ≤ gradeBonus G H J ∧
      (∀ (w : ℕ) (degreeScore lowScore : Fin 67 → ℕ),
        (∀ y ∈ J ∩ H, w * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y) →
        (∀ y ∈ J ∩ H, w * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤ lowScore y + purity G y) →
        w * (13 + bareHighExcess G H J) + 13 * (J ∩ H).card + 134 + bareHighExcess G H J ≤
          (∑ y ∈ J ∩ H, degreeScore y) + 170 ∧
        w * (13 + bareHighExcess G H J) + 15 * (J ∩ H).card + 108 ≤
          (∑ y ∈ J ∩ H, lowScore y) + 170) := by
  obtain ⟨J,hJ⟩ := G.exists_isNIndepSet_indepNum
  have hInd := hJ.1
  have hN : J.card = 10 := hJ.2.trans hAlpha
  have hLoc := ordinary_local_of_maximum_independent hInd hJ.2
  have hF := (local_nine_or_ten_floors ctx hInd hLoc).2 hN
  have hInter : (J ∩ H).card ≤ J.card := card_le_card inter_subset_left
  have hO : 0 < (H \ J).card := by
    have hCount := card_sdiff_add_card_inter H J
    rw [inter_comm H J,hH] at hCount
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hO
  have hRaw := raw_joint_root ctx hHigh hInd hx hF (Nat.zero_le (bareContacts G J x))
  refine ⟨J,hInd,hLoc,hN,by simpa using hRaw,?_⟩
  intro w degreeScore lowScore hDS hLS
  have h := rooted_weighted_scores ctx hH hHigh hInd hLoc hx hF
    (Nat.zero_le (bareContacts G J x)) (Nat.zero_le (ordinaryContacts G J x))
    (Nat.zero_le (ordinaryContacts G (J \ H) x)) w degreeScore lowScore hDS hLS
  simpa [hN] using h

#print axioms probe_window_bounds
#print axioms mixed_probe_root_inputs
#print axioms maximum_ten_probe
end Erdos151.Order67.RankTenJoint
