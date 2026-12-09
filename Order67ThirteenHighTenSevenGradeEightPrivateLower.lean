import Order67ThirteenHighTenSevenGradeEightDomination
import Order67PrivateGroups

/-!
# Thirteen highs at independence ten: the ordinary private count at `C_v + u`

Let `v` be a `(7,8)` seven-spoke high with sole high bare mate `u` and low bare
set `C`.  The independent eight-set `A = C + u` dominates, so the ordinary private
identity gives

`|Priv(A)| = 2*59 + (excess outside A) - (degree sum of A)`.

The vertex `v` supplies excess `8 - 2 = 6`, and the seven low anchors contribute at
most `7*13 = 91` to the degree sum, while `u` contributes exactly `d_G(u)`.
Hence `33 - d_G(u) ≤ |Priv(A)|`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (oneContact)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The ordinary private count of `C_v + u` is at least `33 - d_G(u)`. -/
theorem thirteen_ten_seven_spoke_grade_eight_private_lower
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hb : bareDegree G v = 8)
    (huv : Bare G v u) :
    33 - G.degree u ≤
      (oneContact G (univ.filter (Bare G v))
        (univ \ univ.filter (Bare G v))).card := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hDom := thirteen_ten_seven_spoke_grade_eight_dominates hG hNo14 hAlpha hLow hB hv hc hb
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hbc : bareContacts G H v = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hAH : A ∩ H = {u} := by
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext y
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
    rw [hw] at huMem
    have huw : u = w := mem_singleton.mp huMem
    rw [hw, ← huw]
  have hALowCard : (A \ H).card = 7 := by
    have hEq : A \ H = (lows H).filter (Bare G v) := by
      ext y
      simp only [A, mem_sdiff, mem_filter, mem_univ, true_and, lows]
      tauto
    rw [hEq]
    simpa [spokes, bareContacts] using hc
  -- the ordinary private identity
  have hOrd := ordinary_private_card_add_degree_sum hAind
    (show ∀ x ∉ A, ∃ a ∈ A, G.Adj x a from hDom)
  change (∑ a ∈ A, G.degree a) + (oneContact G A (univ \ A)).card =
    2 * (67 - A.card) + ∑ z ∈ univ \ A, ((A.filter (G.Adj z)).card - 2) at hOrd
  -- excess from `v`
  have hContactsV : (A.filter (G.Adj v)).card = 8 := by
    rw [filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2.1), hA8]
  have hCharge := single_le_sum (s := univ \ A)
    (f := fun z => (A.filter (G.Adj z)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  -- degree bounds
  have hDegreeCap (a : Fin 67) : G.degree a ≤ 13 := by
    simpa using hNo14 (G.neighborFinset a)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG a)
  have hDegSplit : (∑ a ∈ A, G.degree a) =
      (∑ a ∈ A \ H, G.degree a) + ∑ a ∈ A ∩ H, G.degree a := by
    have := sum_sdiff (f := fun a => G.degree a)
      (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left] at this
    exact this.symm
  have hLowDeg : (∑ a ∈ A \ H, G.degree a) ≤ 91 := by
    have h := sum_le_sum (s := A \ H) (fun a _ => hDegreeCap a)
    rw [sum_const, smul_eq_mul] at h
    rw [hALowCard] at h
    norm_num at h
    exact h
  have hHighDeg : (∑ a ∈ A ∩ H, G.degree a) = G.degree u := by
    rw [hAH, sum_singleton]
  have hDegTotal : (∑ a ∈ A, G.degree a) ≤ G.degree u + 91 := by
    rw [hDegSplit, hHighDeg]
    omega
  change 33 - G.degree u ≤ (oneContact G A (univ \ A)).card
  omega

#print axioms thirteen_ten_seven_spoke_grade_eight_private_lower

end

end Erdos151.Order67.ElevenHighThirteen
