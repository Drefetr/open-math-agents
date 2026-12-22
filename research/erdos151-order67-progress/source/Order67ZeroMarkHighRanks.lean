import Order67HighRowProjection

/-! Rooted high-width bounds in the zero-mark, no-`(10,6)`/no-`(10,7)` branch.

The raw inequalities below include the excess at the original grade-ten
center coming from all its retained bare neighbors. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- At an XI endpoint, total retained center contacts force width at least six.
Here `q` counts selected grade-ten highs, whose spoke deficits cost at least
two each; `e` is the total zero-mark spoke excess. -/
theorem zero_mark_xi_root_width_bound {h w g q e : Nat}
    (hhLo : 6 ≤ h) (hhHi : h ≤ 10) (hRetain : h - 1 ≤ w)
    (hRaw : 26 + 5 * w ≤ g) (hGrade : g ≤ 9 * w + q)
    (hTenCost : 2 * q ≤ e) (hExcess : e ≤ h) :
    6 ≤ w ∧ h - 1 ≤ w := by
  have hCore : 52 ≤ 8 * w + h := by omega
  have hw : 6 ≤ w := by omega
  exact ⟨hw, hRetain⟩

/-- At a XII endpoint, retainment and the total-contact raw bound give the
following width split. The `h-4` excess cap is the zero-mark XII budget. -/
theorem zero_mark_xii_root_width_bound {h w g q e : Nat}
    (hhLo : 6 ≤ h) (hhHi : h ≤ 10) (hRetain : h - 2 ≤ w)
    (hRaw : 30 + 5 * w ≤ g) (hGrade : g ≤ 9 * w + q)
    (hTenCost : 2 * q ≤ e) (hExcess : e ≤ h - 4) :
    (h = 6 ∨ h = 7 → 8 ≤ w) ∧
    (h = 8 ∨ h = 9 → 7 ≤ w) ∧
    (h = 10 → 8 ≤ w) := by
  have hCases : h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 := by omega
  rcases hCases with h6 | h7 | h8 | h9 | h10
  · subst h
    have hw : 8 ≤ w := by omega
    exact ⟨by omega, by omega, by omega⟩
  · subst h
    have hw : 8 ≤ w := by omega
    exact ⟨by omega, by omega, by omega⟩
  · subst h
    have hw : 7 ≤ w := by omega
    exact ⟨by omega, by omega, by omega⟩
  · subst h
    have hw : 7 ≤ w := by omega
    exact ⟨by omega, by omega, by omega⟩
  · subst h
    have hw : 8 ≤ w := by omega
    exact ⟨by omega, by omega, by omega⟩

/-- The rooted width bounds applied to an actual terminal reached from the
bare ten of a grade-ten center. -/
theorem zero_mark_ten_terminal_high_width
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {x : Fin n} {m : Nat}
    (hx : x ∈ H) (hH : H.card = 14) (hI : I.card = 10)
    (hOld : ∀ a ∈ I, Bare G x a)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K m)
    (hWidth : 6 ≤ (I ∩ H).card)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hFloor : let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (m = 1 → 74 ≤ pack) ∧ (m = 2 → 84 ≤ pack)) :
    let h := (I ∩ H).card
    let w := (K ∩ H).card
    (m = 1 → 6 ≤ w ∧ h - 1 ≤ w) ∧
      (m = 2 → (h = 6 ∨ h = 7 → 8 ≤ w) ∧
        (h = 8 ∨ h = 9 → 7 ≤ w) ∧ (h = 10 → 8 ≤ w)) := by
  classical
  dsimp only
  let S := K ∩ H
  let h := (I ∩ H).card
  let p := ((I ∩ H) ∩ K).card
  let w := S.card
  let g := ∑ v ∈ S, bareDegree G v
  let c := fun v => bareContacts G (univ \ H) v
  let e := ∑ v ∈ S, (7 - c v)
  let t := fun v => if bareDegree G v = 10 then 1 else 0
  let q := ∑ v ∈ S, t v
  have hhHi : h ≤ 10 := (card_le_card inter_subset_left).trans (le_of_eq hI)
  have hpH : p ≤ h := card_le_card inter_subset_left
  have hpW : p ≤ w := card_le_card fun v hv =>
    mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp (mem_inter.mp hv).1).2⟩
  have hSpokes (v : Fin n) (hv : v ∈ H) : c v ≤ 8 :=
    (hNoMark v hv).trans (by decide)
  have hg : g ≤ 9 * w + q := by
    have hSum : g ≤ ∑ v ∈ S, (9 + t v) := by
      apply sum_le_sum
      intro v hv
      have hb := hHigh v (mem_inter.mp hv).2
      by_cases ht : bareDegree G v = 10
      · simp [t, ht]
      · have hbNine : bareDegree G v ≤ 9 := by omega
        simpa [t, ht] using hbNine
    simpa [sum_add_distrib, w, q, Nat.mul_comm] using hSum
  have hq : 2 * q ≤ e := by
    have hSum : (∑ v ∈ S, 2 * t v) ≤ e := by
      apply sum_le_sum
      intro v hv
      by_cases ht : bareDegree G v = 10
      · have hc : c v ≤ 5 := hNoTD v (mem_inter.mp hv).2 ht
        simp [t, ht]
        omega
      · simp [t, ht]
    simpa [q, mul_sum] using hSum
  have hDelta : (∑ v ∈ S, (8 - c v)) = w + e := by
    calc
      _ = ∑ v ∈ S, (1 + (7 - c v)) := by
        apply sum_congr rfl
        intro v hv
        have hc : c v ≤ 7 := hNoMark v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [sum_add_distrib, w, e]
  have hSplit := card_inter_add_card_sdiff K H
  change w + (K \ H).card = K.card at hSplit
  have hBudgets {F : Nat} (hm : m < I.card)
      (hPack : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2) :
      K.card = 10 + m ∧ h ≤ p + m ∧
      F + (10 - m - 2) ≤ 5 * (K \ H).card + g ∧
      F + (10 - m - p) + e ≤ 5 * K.card + 28 := by
    obtain ⟨hCard, _, hKeep, _, hRaw, hMarked⟩ :=
      terminal_high_row_budgets hx hH hm hOld hInd hChain hLow hSpokes hPack
    change h ≤ p + m at hKeep
    change F + (I.card - m - 2) + _ ≤ 5 * (K \ H).card + g at hRaw
    change F + (I.card - m - p) + (∑ v ∈ S, (8 - c v)) + _ ≤ 5 * K.card + 28 + w at hMarked
    rw [hI] at hCard hRaw hMarked
    rw [hDelta] at hMarked
    exact ⟨hCard, hKeep, by omega, by omega⟩
  constructor
  · intro hm
    obtain ⟨hCard, hKeep, hRaw, hMarked⟩ :=
      hBudgets (by omega) (hFloor.1 hm)
    have hRetain : h - 1 ≤ w := by omega
    have hgFloor : 26 + 5 * w ≤ g := by omega
    have hCap : e ≤ h := by omega
    exact zero_mark_xi_root_width_bound hWidth hhHi hRetain hgFloor hg hq hCap
  · intro hm
    obtain ⟨hCard, hKeep, hRaw, hMarked⟩ :=
      hBudgets (by omega) (hFloor.2 hm)
    have hRetain : h - 2 ≤ w := by omega
    have hgFloor : 30 + 5 * w ≤ g := by omega
    have hCap : e ≤ h - 4 := by omega
    exact zero_mark_xii_root_width_bound hWidth hhHi hRetain hgFloor hg hq hCap

/-- The centered budgets at a five-spoke grade ten restrict its terminal
width and the number of selected grade tens. Here `p` is the retained old
high count, `e` the excess spoke deficit above the zero-mark baseline, and
`s` the total shortage at omitted noncenter highs. -/
theorem zero_mark_five_spoke_ten_terminal_shape {m p w g q e s : Nat}
    (hRetained : 5 ≤ p + m) (hp : p ≤ 5) (hChosen : p ≤ w)
    (hGrowth : w ≤ p + 2 * m)
    (hGrade : g ≤ 9 * w + q) (hDeficit : 2 * q ≤ e)
    (hX : m = 0 → 21 + 5 * w ≤ g)
    (hXI : m = 1 → 26 + 5 * w ≤ g ∧ e + s ≤ p)
    (hXII : m = 2 → 30 + 5 * w ≤ g ∧ e + s + 4 ≤ p) :
    (m = 0 → w = 5 ∧ 1 ≤ q) ∧
      (m = 1 → (w = 6 ∨ w = 7) ∧
        (w = 6 → q = 2 ∧ (p = 4 → e = 4 ∧ s = 0)) ∧ (w = 7 → p = 5)) ∧
      (m = 2 → (w = 8 ∨ w = 9) ∧ q = 0 ∧ 4 ≤ p ∧ (w = 9 → p = 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hLower := hX hm
    omega
  · intro hm
    obtain ⟨hLower, hCap⟩ := hXI hm
    refine ⟨by omega, ?_, by omega⟩
    intro hw
    exact ⟨by omega, by intro hpFour; omega⟩
  · intro hm
    obtain ⟨hLower, hCap⟩ := hXII hm
    exact ⟨by omega, by omega, by omega, by omega⟩

end Erdos151.Order67
