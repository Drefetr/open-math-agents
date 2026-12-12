import Order67ThirteenHighElevenActualLowIncidence
import Order67ThirteenHighTwelveMaximumCutLabels

/-! Actual graph projection of a grade-nine seven-spoke root to a six-by-seven
bare crossing array. The terminal is obtained from the actual bare row. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence
open RankTwelveSupport
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}

theorem rooted_nine_seven_crossing_projection
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ (e : Endpoint G H (bareRow G p)) (o : Fin 7 ↪ Fin 67)
      (B : SimpleGraph (Fin 7)) (m : Fin 6 → ℕ) (f : Fin 13 ↪ Fin 67),
      e.J.card = 11 ∧ e.width = 6 ∧ e.floor + 47 = 11 * e.J.card ∧
      p ∉ e.J ∧ bareContacts G e.J p = 7 ∧
      (e.J ∩ H).card = 6 ∧ (∀ y ∈ e.J ∩ H, bareDegree G y = 9) ∧
      (bareRow G p ∩ H) ⊆ e.J ∧
      5 ≤ bareContacts G (e.J \ H) p ∧
      (∀ z ∈ H \ e.J, z ≠ p → bareContacts G (e.J ∩ H) z ≤ 2) ∧
      univ.map o = H \ e.J ∧
      (∀ i j, B.Adj i j ↔ Bare G (o i) (o j)) ∧
      Monotone m ∧ (∀ j, m j < 2^7) ∧ univ.map f = H ∧
      (∀ i j, (indexedCut (r := 7) (w := 6) (by omega) B m).Adj i j ↔ Bare G (f i) (f j)) ∧
      (∀ i : Fin 7, f (cutIndex (r := 7) (w := 6) (by omega) (.inl i)) = o i) ∧
      (∀ j, f (insideLabel (r := 7) (w := 6) (by omega) j) ∈ e.J ∩ H) ∧
      (∀ x ∈ e.J ∩ H, ∃ j, f (insideLabel (r := 7) (w := 6) (by omega) j) = x) := by
  classical
  obtain ⟨e, hProf⟩ := actual_grade_nine_probe (G := G) (H := H) ctx hAlpha hp9
  rcases hProf with ⟨hOrders,hFloorEq,hpNot,hRootTotal,hWidth,hRetLow,hBudget⟩
  have hsize : e.J.card = 9 + e.steps := by
    simpa [hp9] using e.bare_row_bounds.1
  have hRawUpper : e.raw ≤ 5 * e.J.card + 4 * e.width := by
    have hLo := sum_le_sum (s := e.J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    have hHi := sum_le_sum (s := e.J ∩ H) (fun x hx => hGrade x (mem_inter.mp hx).2)
    have hlo : (∑ x ∈ e.J \ H, bareDegree G x) ≤ 5 * (e.J \ H).card := by
      simpa [Nat.mul_comm] using hLo
    have hhi : (∑ x ∈ e.J ∩ H, bareDegree G x) ≤ 9 * (e.J ∩ H).card := by
      simpa [Nat.mul_comm] using hHi
    have hsplit := sum_sdiff (f := bareDegree G) (inter_subset_left : e.J ∩ H ⊆ e.J)
    rw [sdiff_inter_self_left] at hsplit
    change (∑ x ∈ e.J \ H, bareDegree G x) + (∑ x ∈ e.J ∩ H, bareDegree G x) = e.raw at hsplit
    have hwidthEq : e.width = (e.J ∩ H).card := rfl
    have hc : (e.J \ H).card + e.width = e.J.card := by
      simpa [LocalEndpoint.Endpoint.width, inter_comm] using card_sdiff_add_card_inter e.J H
    omega
  have hNo9 : e.J.card ≠ 9 := by
    intro h9
    have hs := e.bare_row_bounds.2.1
    change e.width + ((bareRow G p ∩ H) \ e.J).card + spokes G H p ≤ bareDegree G p + 2 * e.steps at hs
    have hstep : e.steps = 0 := by omega
    have hw : e.width ≤ 2 := by omega
    have htotal : 9 ≤ e.totalContacts p + e.steps := by
      simpa [hp9] using e.bare_row_bounds.2.2.2
    have hfloor : e.floor = 52 := by simp [LocalEndpoint.Endpoint.floor, h9]
    have hlow := e.raw_root_floor ctx hpH hpNot
    have hrawlow : 59 ≤ e.raw := by omega
    have hrawhigh : e.raw ≤ 53 := by omega
    omega
  have hNo10 : e.J.card ≠ 10 := by
    intro h10
    have hs := e.bare_row_bounds.2.1
    change e.width + ((bareRow G p ∩ H) \ e.J).card + spokes G H p ≤ bareDegree G p + 2 * e.steps at hs
    have hstep : e.steps = 1 := by omega
    have hw : e.width ≤ 4 := by omega
    have htotal : 9 ≤ e.totalContacts p + e.steps := by
      simpa [hp9] using e.bare_row_bounds.2.2.2
    have hfloor : e.floor = 63 := by simp [LocalEndpoint.Endpoint.floor, h10]
    have hlow := e.raw_root_floor ctx hpH hpNot
    have hrawlow : 69 ≤ e.raw := by omega
    have hrawhigh : e.raw ≤ 66 := by omega
    omega
  have hn : e.J.card = 11 := by
    rcases hOrders with h9 | h10 | h11
    · exact (hNo9 h9).elim
    · exact (hNo10 h10).elim
    · exact h11
  have hWidthLe6 : e.width ≤ 6 := by
    have hs := e.bare_row_bounds.2.1
    change e.width + ((bareRow G p ∩ H) \ e.J).card + spokes G H p ≤ bareDegree G p + 2 * e.steps at hs
    have hstep : e.steps = 2 := by omega
    omega
  have hCardHighLe6 : (e.J ∩ H).card ≤ 6 := by
    simpa [LocalEndpoint.Endpoint.width] using hWidthLe6
  have hRawLo : 79 ≤ e.raw := by
    have hstep : e.steps = 2 := by omega
    have hcontacts := e.bare_row_bounds.2.2.2
    have hRet : 7 ≤ e.totalContacts p := by omega
    have hEx : e.totalContacts p - 2 ≥ 5 := by omega
    have hf : e.floor = 74 := by simp [LocalEndpoint.Endpoint.floor, hn]
    have h := e.raw_root_floor ctx hpH hpNot
    omega
  have hRawHi : e.raw ≤ 79 := by
    have hLo := sum_le_sum (s := e.J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    have hHi := sum_le_sum (s := e.J ∩ H) (fun x hx => hGrade x (mem_inter.mp hx).2)
    have hlo : (∑ x ∈ e.J \ H, bareDegree G x) ≤ 5 * (e.J \ H).card := by
      simpa [Nat.mul_comm] using hLo
    have hhi : (∑ x ∈ e.J ∩ H, bareDegree G x) ≤ 9 * (e.J ∩ H).card := by
      simpa [Nat.mul_comm] using hHi
    have hsplit := sum_sdiff (f := bareDegree G) (inter_subset_left : e.J ∩ H ⊆ e.J)
    rw [sdiff_inter_self_left] at hsplit
    change (∑ x ∈ e.J \ H, bareDegree G x) + (∑ x ∈ e.J ∩ H, bareDegree G x) = e.raw at hsplit
    have hwidthEq : e.width = (e.J ∩ H).card := rfl
    have hc : (e.J \ H).card + e.width = e.J.card := by
      simpa [LocalEndpoint.Endpoint.width, inter_comm] using card_sdiff_add_card_inter e.J H
    omega
  have hRawEq : e.raw = 79 := by omega
  have hWidth6 : e.width = 6 := by omega
  have hCardHigh : (e.J ∩ H).card = 6 := by
    simpa [LocalEndpoint.Endpoint.width] using hWidth6
  have hGrades : ∀ y ∈ e.J ∩ H, bareDegree G y = 9 := by
    have hsum : (∑ y ∈ e.J ∩ H, bareDegree G y) = 54 := by
      have hLo := sum_le_sum (s := e.J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
      have hlo : (∑ x ∈ e.J \ H, bareDegree G x) ≤ 5 * (e.J \ H).card := by
        simpa [Nat.mul_comm] using hLo
      have hHi := sum_le_sum (s := e.J ∩ H) (fun x hx => hGrade x (mem_inter.mp hx).2)
      have hhi : (∑ x ∈ e.J ∩ H, bareDegree G x) ≤ 9 * (e.J ∩ H).card := by
        simpa [Nat.mul_comm] using hHi
      have hCounts := card_sdiff_add_card_inter e.J H
      have hsplit := sum_sdiff (f := bareDegree G) (inter_subset_left : e.J ∩ H ⊆ e.J)
      rw [sdiff_inter_self_left] at hsplit
      change (∑ x ∈ e.J \ H, bareDegree G x) + (∑ x ∈ e.J ∩ H, bareDegree G x) = e.raw at hsplit
      have hc : (e.J \ H).card = 5 := by omega
      omega
    have hEach : ∀ y ∈ e.J ∩ H, bareDegree G y ≤ 9 := fun y hy => hGrade y (mem_inter.mp hy).2
    have hsum' : (∑ y ∈ e.J ∩ H, bareDegree G y) = ∑ y ∈ e.J ∩ H, (9 : ℕ) := by
      rw [hsum]
      simp [hCardHigh]
    exact fun y hy => ((sum_eq_sum_iff_of_le hEach).mp hsum') y hy
  have hOld : (bareRow G p ∩ H) ⊆ e.J := by
    have hstep := e.bare_row_bounds.2.1
    change e.width + ((bareRow G p ∩ H) \ e.J).card + spokes G H p ≤ bareDegree G p + 2 * e.steps at hstep
    intro y hy
    by_contra hnot
    have hmiss : y ∈ (bareRow G p ∩ H) \ e.J := mem_sdiff.mpr ⟨hy, hnot⟩
    have hmissCard : 1 ≤ ((bareRow G p ∩ H) \ e.J).card := card_pos.mpr ⟨y, hmiss⟩
    have hSteps : e.steps = 2 := by omega
    have : e.width + 1 + 7 ≤ 9 + 2 * e.steps := by omega
    omega
  have hLowRet : 5 ≤ e.retainedLow p := by
    have h := e.bare_row_bounds.2.2.1
    omega
  have hOther : ∀ z ∈ H \ e.J, z ≠ p → bareContacts G (e.J ∩ H) z ≤ 2 := by
    intro z hz hzp
    have hU : z ∈ (H \ e.J).erase p := by
      exact mem_erase.mpr ⟨fun heq => hzp heq, hz⟩
    have hzCap : bareContacts G (e.J ∩ H) z - 2 ≤ 0 := by
      have hRootBudget : e.floor + (bareContacts G (e.J ∩ H) p +
          (18 - e.J.card - bareContacts G (e.J ∩ H) p) - 2) +
          (∑ j ∈ (H \ e.J).erase p, (bareContacts G (e.J ∩ H) j - 2)) +
          (∑ j ∈ (H \ e.J).erase p,
            (bareContacts G ((e.J \ H).filter (Bare G p)) j -
              (2 - bareContacts G (e.J ∩ H) j))) ≤ e.raw := by
        simpa [bareContacts, retained, LocalEndpoint.Endpoint.retainedLow,
          LocalEndpoint.Endpoint.totalContacts] using hBudget
      have hzTerm := single_le_sum (s := (H \ e.J).erase p)
        (f := fun j => bareContacts G (e.J ∩ H) j - 2) (fun _ _ => Nat.zero_le _) hU
      have hfloor : e.floor = 74 := by simp [LocalEndpoint.Endpoint.floor, hn]
      have hrootTerm : 5 ≤ bareContacts G (e.J ∩ H) p +
          (18 - e.J.card - bareContacts G (e.J ∩ H) p) - 2 := by omega
      omega
    have hsub : (e.J ∩ H).filter (Bare G z) ⊆ e.J.filter (Bare G z) :=
      filter_subset_filter _ inter_subset_left
    have hc := card_le_card hsub
    change bareContacts G (e.J ∩ H) z ≤ e.totalContacts z at hc
    omega
  let O := H \ e.J
  have hOcard : O.card = 7 := by
    have hpart : O.card + (e.J ∩ H).card = H.card := by
      simpa [O, inter_comm] using card_sdiff_add_card_inter H e.J
    have hwc : (e.J ∩ H).card = 6 := by simpa [LocalEndpoint.Endpoint.width] using hWidth6
    rw [hwc, hH] at hpart
    omega
  let equiv : Fin 7 ≃ O := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hOcard)).symm
  let o : Fin 7 ↪ Fin 67 := ⟨fun i => (equiv i).val, fun i j hij => equiv.injective (Subtype.ext hij)⟩
  have hOm : univ.map o = O := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := mem_map.mp hx
      exact hix ▸ (equiv i).property
    · intro hx
      obtain ⟨i, hi⟩ := equiv.surjective ⟨x, hx⟩
      refine mem_map.mpr ⟨i, mem_univ _, ?_⟩
      change (equiv i).val = x
      exact congrArg Subtype.val hi
  let B : SimpleGraph (Fin 7) := {
    Adj i j := Bare G (o i) (o j)
    symm := ⟨fun i j h => ⟨h.1.symm, fun htri => h.2 ⟨htri.choose, htri.choose_spec.2, htri.choose_spec.1⟩⟩⟩
    loopless := ⟨fun i h => h.1.ne rfl⟩ }
  have hB (i j) : B.Adj i j ↔ Bare G (o i) (o j) := Iff.rfl
  obtain ⟨m,f,hm,hmlt,hMap,hAdj,hLeft,hRight,hOnto⟩ :=
    sorted_incidence_cut (r := 7) (w := 6) (by omega) (by simpa [LocalEndpoint.Endpoint.width] using hWidth6)
      e.independent hOm hB
  refine ⟨e,o,B,m,f,hn,hWidth6,by omega,hpNot,?_,by simpa [LocalEndpoint.Endpoint.width] using hWidth6,
    hGrades,hOld,hLowRet,hOther,by simpa [O] using hOm,hB,hm,hmlt,hMap,hAdj,hLeft,hRight,hOnto⟩
  have hterm := e.raw_root_floor ctx hpH hpNot
  have hstep : e.steps = 2 := by omega
  have hcontacts := e.bare_row_bounds.2.2.2
  have hroot : 7 ≤ e.totalContacts p := by omega
  have hupper := hRawEq
  have hfloor : e.floor = 74 := by simp [LocalEndpoint.Endpoint.floor, hn]
  have hlow : e.lowExcess = 0 := by omega
  have hrootEq : e.totalContacts p - 2 = 5 := by omega
  have hTotalEq : e.totalContacts p = 7 := by omega
  simpa [LocalEndpoint.Endpoint.totalContacts] using hTotalEq

#print axioms rooted_nine_seven_crossing_projection
end Erdos151.Order67
