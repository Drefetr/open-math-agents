import Order67ThirteenHighElevenNoEightAllGradeNineElevenARetainedBudget
import Order67ThirteenHighTwelveElevenAWeightedLows
import Order67ThirteenHighThirteenQEmpty
import Order67ThirteenHighThirteenQEmpty

/-! The eleven grade-nine seven-spoke highs force both exceptional spokes to be six. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)

theorem eleven_a_flip_bare_cap {G : SimpleGraph (Fin 67)} {x y : Fin 67} :
    Bare G x y → Bare G y x := by
  intro h
  refine ⟨h.1.symm,?_⟩
  intro hc
  exact h.2 ⟨hc.choose,hc.choose_spec.2,hc.choose_spec.1⟩

open Classical in
theorem rank_eleven_eleven_a_exception_spokes_eq_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p ≤ 6) (hq6 : spokes G H q ≤ 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11)
    (hDPair : H \ H.filter (fun v => spokes G H v = 7) = {p,q}) :
    spokes G H p = 6 ∧ spokes G H q = 6 ∧ ¬ Bare G p q := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let L := lows H
  let R := Classical.choose (rank_eleven_eleven_a_retained_rows_budget
    ctx hH hAlpha hSp hGrade hpH hqH hpq hp6 hq6 hA11 hDPair)
  have hRows := Classical.choose_spec (rank_eleven_eleven_a_retained_rows_budget
    ctx hH hAlpha hSp hGrade hpH hqH hpq hp6 hq6 hA11 hDPair)
  have hA11' : A.card = 11 := by simpa [A] using hA11
  have hDPair' : D = {p,q} := by simpa [D,A] using hDPair
  have hDCard : D.card = 2 := by rw [hDPair']; simp [hpq]
  have hAH : A ⊆ H := filter_subset _ _
  have hDH : D ⊆ H := sdiff_subset
  have hAD : Disjoint A D := disjoint_left.mpr (by
    intro x hxA hxD
    exact (mem_sdiff.mp hxD).2 hxA)
  have hL54 : L.card = 54 := by
    simp [L,lows,card_sdiff_of_subset (subset_univ H),hH]
  have hRowCard : (∑ a ∈ A, (R a).card) = 55 := by
    rw [show (∑ a ∈ A, (R a).card) = ∑ _a ∈ A, (5 : ℕ) from
      sum_congr rfl (fun a ha => (hRows.1 a ha).2.1), sum_const, smul_eq_mul,hA11']
  have hRowBound :
      (∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1)) +
        (∑ a ∈ A, bareContacts G D a) ≤ 22 := by
    simpa [A,D] using hRows.2
  let C := ∑ v ∈ D, spokes G H v
  have hC12 : C ≤ 12 := by
    have hCeq : C = spokes G H p + spokes G H q := by
      simp [C,hDPair',hpq]
    rw [hCeq]
    omega
  have hLInc : (∑ l ∈ L, bareContacts G H l) = 77 + C := by
    have hSumA : (∑ v ∈ A, spokes G H v) = 77 := by
      rw [show (∑ v ∈ A, spokes G H v) = ∑ _v ∈ A, (7 : ℕ) from
        sum_congr rfl (fun v hv => (mem_filter.mp hv).2),sum_const,smul_eq_mul,hA11']
    have hSplit := sum_sdiff (f := spokes G H) hAH
    change (∑ v ∈ D, spokes G H v) + (∑ v ∈ A, spokes G H v) =
      (∑ v ∈ H, spokes G H v) at hSplit
    rw [hSumA] at hSplit
    have hSumH : (∑ v ∈ H, spokes G H v) = 77 + C := by
      change C + 77 = _ at hSplit
      simpa [C, Nat.add_comm] using hSplit.symm
    rw [sum_bareContacts_comm L H]
    simpa [L,lows,spokes] using hSumH
  have hLDInc : (∑ l ∈ L, bareContacts G D l) = C := by
    rw [sum_bareContacts_comm L D]
  have hDGrade (v : Fin 67) (hv : v ∈ D) : bareContacts G H v + spokes G H v = 9 := by
    have hcut := (bare_row_cut (G := G) (H := H) v).1
    rw [hGrade v (hDH hv)] at hcut
    have hrow : bareContacts G H v = #(bareRow G v ∩ H) := by
      unfold bareContacts bareRow
      congr 1
      ext x
      simp [and_comm]
    rw [← hrow] at hcut
    exact hcut
  have hDTotal : (∑ v ∈ D, bareContacts G H v) + C = 18 := by
    have hsum := sum_congr rfl (fun v hv => hDGrade v hv)
    rw [sum_add_distrib,sum_const,smul_eq_mul,hDCard] at hsum
    change (∑ v ∈ D, bareContacts G H v) + (∑ v ∈ D, spokes G H v) = 18 at hsum
    simpa [C] using hsum
  have hpD : p ∈ D := by rw [hDPair']; simp
  have hqD : q ∈ D := by rw [hDPair']; simp [hpq]
  have hSelf (v : Fin 67) : ¬ Bare G v v := by
    intro h
    exact h.1.ne rfl
  have hDInternalP : bareContacts G D p = if Bare G p q then 1 else 0 := by
    by_cases hB : Bare G p q
    · unfold bareContacts
      rw [hDPair',filter_insert,if_neg (hSelf p),filter_singleton,if_pos hB]
      simp [hB]
    · unfold bareContacts
      rw [hDPair',filter_insert,if_neg (hSelf p),filter_singleton,if_neg hB]
      simp [hB]
  have hDInternalQ : bareContacts G D q = if Bare G p q then 1 else 0 := by
    by_cases hB : Bare G p q
    · have hBqp := eleven_a_flip_bare_cap hB
      unfold bareContacts
      rw [hDPair',filter_insert,if_pos hBqp,filter_singleton,if_neg (hSelf q)]
      simp [hB]
    · have hBqp : ¬ Bare G q p := fun h => hB (eleven_a_flip_bare_cap h)
      unfold bareContacts
      rw [hDPair',filter_insert,if_neg hBqp,filter_singleton,if_neg (hSelf q)]
      simp [hB]
  have hDInternalP' : bareContacts G {p,q} p = if Bare G p q then 1 else 0 := by
    simpa [hDPair'] using hDInternalP
  have hDInternalQ' : bareContacts G {p,q} q = if Bare G p q then 1 else 0 := by
    simpa [hDPair'] using hDInternalQ
  have hDDsum : (∑ v ∈ D, bareContacts G D v) = if Bare G p q then 2 else 0 := by
    rw [hDPair']
    by_cases h : Bare G p q
    · simp [hDInternalP',hDInternalQ',h,hpq]
    · simp [hDInternalP',hDInternalQ',h,hpq]
  have hADinc :
      (∑ v ∈ D, bareContacts G A v) + (∑ v ∈ D, bareContacts G D v) =
        ∑ v ∈ D, bareContacts G H v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    have h := bareContacts_union_disjoint (G := G) hAD v
    rw [show A ∪ D = H from union_sdiff_of_subset hAH] at h
    exact h.symm
  have hAtoD :
      (∑ a ∈ A, bareContacts G D a) =
        18 - C - (if Bare G p q then 2 else 0) := by
    rw [sum_bareContacts_comm A D]
    have := hADinc
    rw [hDDsum] at this
    omega
  have hRowTranspose := retained_rows_transpose R
    (fun a ha => (hRows.1 a ha).1 |>.trans (filter_subset _ _))
    (fun l => bareContacts G H l - 1)
  have hWeightedCost :
      (∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1)) =
        ∑ l ∈ L, (A.filter fun a => l ∈ R a).card * (bareContacts G H l - 1) := by
    simpa [A,D,L] using hRowTranspose
  let r := fun l => (A.filter fun a => l ∈ R a).card
  have hRowCountTranspose : (∑ l ∈ L, r l) = 55 := by
    have h := retained_rows_transpose R
      (fun a ha => (hRows.1 a ha).1 |>.trans (filter_subset _ _)) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    change (∑ a ∈ A, (R a).card) = ∑ l ∈ L, r l at h
    exact hRowCard.symm.trans h |>.symm
  have hRT (l : Fin 67) :
      (A.filter fun a => l ∈ R a).card + bareContacts G D l ≤ bareContacts G H l := by
    let X := A.filter fun a => l ∈ R a
    let Y := D.filter (Bare G l)
    have hDX : Disjoint X Y := hAD.mono (filter_subset _ _) (filter_subset _ _)
    have hX : X ⊆ H.filter (Bare G l) := by
      intro a ha
      obtain ⟨haA,hla⟩ := mem_filter.mp ha
      have h := (mem_filter.mp ((hRows.1 a haA).1 hla)).2
      exact mem_filter.mpr ⟨hAH haA,⟨h.1.symm,fun ⟨x,hxl,hxa⟩ => h.2 ⟨x,hxa,hxl⟩⟩⟩
    have hY : Y ⊆ H.filter (Bare G l) := by
      intro v hv
      exact mem_filter.mpr ⟨hDH (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
    have hxy := card_le_card (union_subset hX hY)
    rw [card_union_of_disjoint hDX] at hxy
    exact hxy
  have hLow5 (l : Fin 67) (hl : l ∈ L) : bareContacts G H l ≤ 5 := by
    exact (card_le_card (filter_subset_filter _ (subset_univ H))).trans
      (ctx.lowGrade l (mem_sdiff.mp hl).2)
  have hCostAdj (hB : Bare G p q) :
      8 + C ≤ ∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1) := by
    have ht (l : Fin 67) (hl : l ∈ L) : bareContacts G D l ≤ 1 := by
      by_cases hpl : Bare G l p
      · have hql : ¬ Bare G l q := by
          intro hq
          exact hB.2 ⟨l,hpl.1,hq.1⟩
        unfold bareContacts
        rw [hDPair',filter_insert,if_pos hpl,filter_singleton,if_neg hql]
        simp
      · unfold bareContacts
        rw [hDPair',filter_insert,if_neg hpl]
        exact (card_filter_le _ _).trans (by simp)
    have hPoint (l : Fin 67) (hl : l ∈ L) :=
      adjacent_two_exterior_retained_row_weight (d := bareContacts G H l)
        (r := r l) (t := bareContacts G D l) (hLow5 l hl) (hRT l) (ht l hl)
    have hsum := sum_le_sum (s := L)
      (f := fun l => bareContacts G H l + 7 * r l +
        3 * bareContacts G D l)
      (g := fun l => 8 + 4 * (r l * (bareContacts G H l - 1)))
      hPoint
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hL54,hLInc,hLDInc] at hsum
    rw [← hWeightedCost] at hsum
    rw [hRowCountTranspose] at hsum
    omega
  have hCostNonadj (hB : ¬ Bare G p q) :
      54 + 2 * C ≤ 5 * (∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1)) := by
    have hPoint (l : Fin 67) (hl : l ∈ L) :=
      retained_row_weight (d := bareContacts G H l) (r := r l)
        (hLow5 l hl) ((Nat.le_add_right _ _).trans (hRT l))
    have hsum := sum_le_sum (s := L)
      (f := fun l => 2 * bareContacts G H l +
        8 * r l)
      (g := fun l => 10 + 5 * (r l * (bareContacts G H l - 1)))
      hPoint
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hL54,hLInc,hRowCard] at hsum
    rw [← hWeightedCost] at hsum
    rw [hRowCountTranspose] at hsum
    omega
  by_cases hB : Bare G p q
  · have hContra := hCostAdj hB
    have hRowBound' := hRowBound
    have hAtoD' : (∑ a ∈ A, bareContacts G D a) = 16 - C := by
      have h := hAtoD
      simp [hB] at h
      omega
    rw [hAtoD'] at hRowBound'
    omega
  · have hSbound := hCostNonadj hB
    have hAtoD' : (∑ a ∈ A, bareContacts G D a) = 18 - C := by
      simpa [hB] using hAtoD
    rw [hAtoD'] at hRowBound
    have hCeq : C = 12 := by omega
    have hpqSp : spokes G H p + spokes G H q = 12 := by
      have hsum := hCeq
      change (∑ v ∈ D, spokes G H v) = 12 at hsum
      rw [hDPair'] at hsum
      simp [hpq] at hsum
      omega
    have hpEq : spokes G H p = 6 := by omega
    have hqEq : spokes G H q = 6 := by omega
    exact ⟨hpEq,hqEq,hB⟩

end Erdos151.Order67
