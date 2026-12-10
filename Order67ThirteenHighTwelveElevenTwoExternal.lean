import Order67ThirteenHighTwelveElevenTwoLeaf

/-! Marked-row restrictions for external highs of an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)
open Classical in
/-- A high bare neighbor of the hub that also meets an external high has at
most six low spokes. -/
theorem rank_twelve_eleven_two_shared_external_neighbor_deficient
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqu : q ≠ u) (hxH : x ∈ H)
    (hux : Bare G u x) (hqx : Bare G q x) : spokes G H x ≤ 6 := by
  have hs := hSpokes x hxH
  by_contra! h
  have hx7 : spokes G H x = 7 := by omega
  have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
    huH hqH hqu hxH hx7 hux hqx
  exact rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu2 hxH hux hx9 hx7


open Classical in
/-- Refined marked cap when every selected high is in the (11,2) hub's bare
row and the marked omitted high lies outside that row. -/
theorem rank_twelve_eleven_two_row_marked_deficit_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqI : q ∉ I) (hqB : q ∉ bareRow G u)
    (hI : G.IsIndepSet I) (hSelected : I ∩ H ⊆ bareRow G u) :
    effective G I + bareContacts G (I \ H) q +
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤ 5 * I.card + 2 * (I ∩ H).card + 8 := by
  let B := bareRow G u
  let S := I ∩ H
  let Z := (B ∩ H) \ I
  have hB : G.IsIndepSet B := bare_row_independent u
  have hWidth : (B ∩ H).card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hIS : (B ∩ H) ∩ I = S := by
    ext x
    simp only [S, mem_inter]
    constructor
    · rintro ⟨⟨_, hxH⟩, hxI⟩
      exact ⟨hxI, hxH⟩
    · rintro ⟨hxI, hxH⟩
      exact ⟨⟨hSelected (mem_inter.mpr ⟨hxI, hxH⟩), hxH⟩, hxI⟩
  have hZCard : Z.card + S.card = 9 := by
    have h := card_sdiff_add_card_inter (B ∩ H) I
    change Z.card + ((B ∩ H) ∩ I).card = (B ∩ H).card at h
    rw [hIS, hWidth] at h
    exact h
  have hSub : Z ⊆ (H \ I).erase q := by
    intro x hx
    obtain ⟨hxBH, hxI⟩ := mem_sdiff.mp hx
    have hxB := (mem_inter.mp hxBH).1
    have hxH := (mem_inter.mp hxBH).2
    have hxq : x ≠ q := fun e => hqB (e ▸ hxB)
    exact mem_erase.mpr ⟨hxq, mem_sdiff.mpr ⟨hxH, hxI⟩⟩
  have hZero (x : Fin 67) (hx : x ∈ Z) : bareContacts G S x = 0 := by
    have hxB := (mem_inter.mp (mem_sdiff.mp hx).1).1
    unfold bareContacts
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    exact hB hxB (hSelected hyS) hxy.ne hxy
  have hShort : 2 * Z.card ≤ markedShortage G H I q := by
    unfold markedShortage
    have hSubSum := sum_le_sum_of_subset_of_nonneg (s := Z) (t := (H \ I).erase q)
      (f := fun x => 2 - bareContacts G (I ∩ H) x) hSub (fun _ _ _ => Nat.zero_le _)
    have hEq : (∑ x ∈ Z, (2 - bareContacts G (I ∩ H) x)) = 2 * Z.card := by
      calc
        _ = ∑ _x ∈ Z, (2 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          change 2 - bareContacts G S x = 2
          rw [hZero x hx]
        _ = _ := by simp [Nat.mul_comm]
    omega
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hqH, hqI⟩)
  change effective G I + bareContacts G (I \ H) q + spokeDeficit G H I +
    markedShortage G H I q ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hH, hDef] at hBudget
  change effective G I + bareContacts G (I \ H) q +
    (∑ x ∈ S, (7 - spokes G H x)) ≤ 5 * I.card + 2 * S.card + 8
  omega


open Classical in
/-- An external grade-ten high with at least three spokes cannot have a local
bare row if all of its high bare neighbors lie in the (11,2) hub's row. -/
theorem rank_twelve_eleven_two_external_ten_row_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqu : q ≠ u) (hqB : q ∉ bareRow G u)
    (hq10 : bareDegree G q = 10) (hqLow : 3 ≤ spokes G H q)
    (hSelected : bareRow G q ∩ H ⊆ bareRow G u) : ¬ OrdinaryLocal G (bareRow G q) := by
  let C := bareRow G q
  let S := C ∩ H
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  change S.card + spokes G H q = bareDegree G q at hCut
  have hRet : bareContacts G (C \ H) q = spokes G H q := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hEach : ∀ x ∈ S, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx : Bare G q x := (mem_filter.mp (mem_inter.mp hx).1).2
    have hux : Bare G u x := (mem_filter.mp (hSelected hx)).2
    have hs := rank_twelve_eleven_two_shared_external_neighbor_deficient c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hxH hux hqx
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  intro hLocal
  have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
  have hCap := rank_twelve_eleven_two_row_marked_deficit_cap c hH hSpokes hu11 hu2 hqH hqC hqB hC hSelected
  change effective G C + bareContacts G (C \ H) q + (∑ x ∈ S, (7 - spokes G H x)) ≤
    5 * C.card + 2 * S.card + 8 at hCap
  omega


open Classical in
/-- No external grade-ten high with three through five low spokes can have all
its high bare neighbors inside the (11,2) hub's bare row. -/
theorem rank_twelve_eleven_two_external_ten_mid_spokes_requires_external_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqu : q ≠ u) (hqB : q ∉ bareRow G u)
    (hq10 : bareDegree G q = 10) (hqLow : 3 ≤ spokes G H q)
    (hqHigh : spokes G H q ≤ 5)
    (hSelected : bareRow G q ∩ H ⊆ bareRow G u) : False := by
  let C := bareRow G q
  let S := C ∩ H
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  change S.card + spokes G H q = bareDegree G q at hCut
  have hRet : bareContacts G (C \ H) q = spokes G H q := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hEach : ∀ x ∈ S, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx : Bare G q x := (mem_filter.mp (mem_inter.mp hx).1).2
    have hux : Bare G u x := (mem_filter.mp (hSelected hx)).2
    have hs := rank_twelve_eleven_two_shared_external_neighbor_deficient c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hxH hux hqx
    omega
  have hDefRet (K : Finset (Fin 67)) (m : ℕ) (hLost : (C \ K).card ≤ m) :
      S.card ≤ m + ∑ x ∈ K ∩ H, (7 - spokes G H x) := by
    have hSubLost : S \ K ⊆ C \ K := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have hLostS := card_le_card hSubLost
    have hPart := card_sdiff_add_card_inter S K
    have hEachRet : ∀ x ∈ S ∩ K, 1 ≤ 7 - spokes G H x := fun x hx => hEach x (mem_inter.mp hx).1
    have hSum := sum_le_sum hEachRet
    rw [sum_const, smul_eq_mul, mul_one] at hSum
    have hSub : S ∩ K ⊆ K ∩ H := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hxS).2⟩
    have hSumSub := sum_le_sum_of_subset_of_nonneg (s := S ∩ K) (t := K ∩ H)
      (f := fun x => 7 - spokes G H x) hSub (fun _ _ _ => Nat.zero_le _)
    omega
  have hNotLocal := rank_twelve_eleven_two_external_ten_row_not_local c hH hAlpha hSpokes
    huH hu11 hu2 hqH hqu hqB hq10 hqLow hSelected
  change ¬ OrdinaryLocal G C at hNotLocal
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK12 : K.card = 12 := by rw [hStep2.size, hJ11]
    have hChain : EnlargementChain C K 2 := .step hStep.size hStep.lost (.step hStep2.size hStep2.lost (.refl K))
    have hLost := (enlargement_chain_bounds hChain).2.1
    have hLower := hDefRet K 2 hLost
    have hUpper := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hK hK12
    omega
  have hJRet : 0 < bareContacts G (J \ H) q := by omega
  have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ hJRet
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨hqH, hqJ⟩)
  change effective G J + bareContacts G (J \ H) q + spokeDeficit G H J +
    markedShortage G H J q ≤ 5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
  have hDef : spokeDeficit G H J = (J ∩ H).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ J ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hJ11, hH, hDef] at hBudget
  have hLower := hDefRet J 1 hStep.lost
  omega


#print axioms rank_twelve_eleven_two_shared_external_neighbor_deficient
#print axioms rank_twelve_eleven_two_row_marked_deficit_cap
#print axioms rank_twelve_eleven_two_external_ten_row_not_local
#print axioms rank_twelve_eleven_two_external_ten_mid_spokes_requires_external_neighbor
end Erdos151.Order67