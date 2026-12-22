import Order67ThirteenHighThirteenPSevenSupport

/-! Low outsider contact cap at a terminal of an isolated ten-eight hub. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes effective)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem six_P_isolate_terminal_low_cap
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {I : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u I)
    {z : Fin 67} (hzI : z ∉ I) (hzH : z ∉ H) : bareContacts G I z ≤ 2 := by
  classical
  let P := eightTenHighs G H
  let X := (I ∩ H) \ P
  have hPsub : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hP4 : (I ∩ P).card = 4 := (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T).2.2
  obtain ⟨⟨x, y, hXY, hxy, htypes⟩, _⟩ := isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  have hXY' : X = {x, y} := hXY
  have hdec : I ∩ H = (I ∩ P) ∪ X := by
    ext v
    simp only [X, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨hvI, hvH⟩
      by_cases hvP : v ∈ P
      · exact Or.inl ⟨hvI, hvP⟩
      · exact Or.inr ⟨⟨hvI, hvH⟩, hvP⟩
    · rintro (⟨hvI, hvP⟩ | ⟨⟨hvI, hvH⟩, _⟩)
      · exact ⟨hvI, hPsub hvP⟩
      · exact ⟨hvI, hvH⟩
  have hdisj : Disjoint (I ∩ P) X := by
    apply Finset.disjoint_left.mpr
    intro v hv hvX
    exact (mem_sdiff.mp hvX).2 (mem_inter.mp hv).2
  have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 40 := by
    have heach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
      intro v hv
      exact (mem_filter.mp (mem_inter.mp hv).2).2.2
    rw [sum_congr rfl heach, sum_const, smul_eq_mul, hP4]
  have hxySum : bareDegree G x + bareDegree G y = 20 := by
    rcases htypes with h | h | h <;> simp_all [IsRHigh, IsT1High, IsZHigh] <;> omega
  have hHigh : (∑ v ∈ I ∩ H, bareDegree G v) = 60 := by
    rw [hdec, sum_union hdisj, hXY', sum_pair hxy, hPsum]
    omega
  have hLowCard : (I \ H).card = 6 := by
    have hc := card_sdiff_add_card_inter I H
    rw [T.size, T.width] at hc
    omega
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 30 := by
    have h := sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    rw [sum_const, smul_eq_mul, hLowCard] at h
    exact h
  have hSplit := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hRaw : (∑ v ∈ I, bareDegree G v) ≤ 90 := by omega
  have huI : u ∉ I := omitted_of_positive_low_contacts T.independent (by rw [T.retain]; omega)
  have hne : u ≠ z := fun e => hzH (e ▸ (mem_filter.mp huP).1)
  have hCenter : 8 ≤ bareContacts G I u := by
    have hHighC : 2 ≤ bareContacts G (I ∩ H) u := by
      have hsub : H.filter (Bare G u) ⊆ (I ∩ H).filter (Bare G u) := by
        intro v hv
        exact mem_filter.mpr ⟨T.oldHighs hv, (mem_filter.mp hv).2⟩
      have hc := card_le_card hsub
      have hp : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two huP
      change 2 ≤ ((I ∩ H).filter (Bare G u)).card
      omega
    have hSplitC : bareContacts G I u = bareContacts G (I ∩ H) u + bareContacts G (I \ H) u := by
      unfold bareContacts
      have hd : Disjoint ((I ∩ H).filter (Bare G u)) ((I \ H).filter (Bare G u)) := by
        apply Finset.disjoint_left.mpr
        intro v hv hw
        exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp (mem_filter.mp hv).1).2
      have heq : ((I ∩ H).filter (Bare G u)) ∪ ((I \ H).filter (Bare G u)) = I.filter (Bare G u) := by
        ext v
        simp only [mem_union, mem_filter, mem_inter, mem_sdiff]
        tauto
      have hc := card_union_of_disjoint hd
      rw [heq] at hc
      omega
    have hr := T.retain
    omega
  have hFloor := effective_floor_at_local_twelve hG hNo14 T.independent T.localRow T.size
  change 84 ≤ effective G I at hFloor
  have hBoth := effective_sum_add_two_excess_le_bare_sum T.independent huI hzI hne
  change effective G I + (bareContacts G I u - 2) + (bareContacts G I z - 2) ≤ _ at hBoth
  omega

#print axioms six_P_isolate_terminal_low_cap
end Erdos151.Order67.ThirteenHighThirteen
