import Order67ThirteenHighTenLowPureNine

/-!
# The tight `(9,5)` low-purity case

Suppose an eight-spoke high `u` exists and a high `v` has `b = 9`, `c = 5`.  A
non-bare low neighbour `x` of `v` produces the independent ten-set
`I = C ∪ {x} ∪ N_H(v)`, where `C` is the five-element low bare neighbourhood.

The set `I` is tight: the floor `63` and the excess `7` at `v` force bare sum
`70`; hence all four selected highs have bare degree ten.  The spoke/grade
trade-off then gives total spoke deficit at least `12`.

On the other hand the eight-spoke high `u` is omitted by `I`, has no high
neighbours, and therefore contributes the full marked shortage `2`.  The marked
budget at `v` gives
`63 + 5 + 12 + 2 <= 80`, a contradiction.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A `(9,5)` high is low-pure whenever an eight-spoke high exists. -/
theorem ten_low_pure_of_nine_five_spokes_of_eight_spoke
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hb : bareDegree G v = 9) (hc : spokes G H v = 5) :
    LowPure G H v := by
  classical
  obtain ⟨hzeroU, hb8U, hnoHighU⟩ :=
    thirteen_ten_eight_spoke_isolated hG hNo14 hH hAlpha hLow hu hu8
  intro x hxLow hvx
  by_contra hxNotBare
  let C := (lows H).filter (Bare G v)
  let B := H.filter (Bare G v)
  let CB : Finset (Fin 67) := C ∪ B
  have hCcard : C.card = 5 := by simpa [C, spokes, bareContacts] using hc
  have hBcard : B.card = bareContacts G H v := rfl
  have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
  have hBsize : B.card = 4 := by omega
  have hCind : G.IsIndepSet ((C : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G (lows H) v
  have hBind : G.IsIndepSet ((B : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G H v
  have hxNotC : x ∉ C := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotB : x ∉ B := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotCB : x ∉ CB := by
    intro h
    have h' : x ∈ C ∪ B := by simpa [CB] using h
    rcases mem_union.mp h' with hC | hB
    exacts [hxNotC hC, hxNotB hB]
  have hxNonadjC : ∀ c ∈ C, ¬ G.Adj x c := by
    intro c hcC hxc
    exact (mem_filter.mp hcC).2.2 ⟨x, hvx.symm, hxc⟩
  have hxNonadjB : ∀ b ∈ B, ¬ G.Adj x b := by
    intro b hbB hxb
    exact (mem_filter.mp hbB).2.2 ⟨x, hvx.symm, hxb⟩
  have hCB : ∀ c ∈ C, ∀ b ∈ B, ¬ G.Adj c b := by
    intro c hcC b hbB hcb
    exact (mem_filter.mp hbB).2.2 ⟨c, (mem_filter.mp hcC).2.1.symm, hcb⟩
  have hCBind : G.IsIndepSet ((CB : Finset (Fin 67)) : Set (Fin 67)) := by
    intro a ha b hb hab hadj
    have ha' : a ∈ C ∪ B := by simpa [CB] using ha
    have hb' : b ∈ C ∪ B := by simpa [CB] using hb
    rcases mem_union.mp ha' with haC | haB <;> rcases mem_union.mp hb' with hbC | hbB
    · exact hCind haC hbC hab hadj
    · exact hCB a haC b hbB hadj
    · exact hCB b hbC a haB hadj.symm
    · exact hBind haB hbB hab hadj
  have hI : G.IsIndepSet (((insert x CB) : Finset (Fin 67)) : Set (Fin 67)) :=
    indep_insert_of_misses (I := CB) (x := x) hCBind (by
      intro z hz
      have hz' : z ∈ C ∪ B := by simpa [CB] using hz
      rcases mem_union.mp hz' with hzC | hzB
      · exact hxNonadjC z hzC
      · exact hxNonadjB z hzB)
  have hIdisj : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzB
    exact (mem_sdiff.mp (filter_subset _ _ hzC)).2 (mem_filter.mp hzB).1
  have hIcard : (insert x CB).card = 10 := by
    change (insert x (C ∪ B)).card = 10
    rw [card_insert_of_notMem (by simpa [CB] using hxNotCB),
      card_union_of_disjoint hIdisj, hCcard, hBsize]
  have hFloor : 63 ≤ effective G (insert x CB) :=
    effective_floor_at_local_ten hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hIcard.trans hAlpha.symm)) hIcard
  have hHighEq : (insert x CB) ∩ H = B := by
    apply Finset.ext
    intro z
    simp only [CB, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hz, hzH⟩
      rcases hz with rfl | hzC | hzB
      · exact absurd hzH hxLow
      · exact absurd hzH (mem_sdiff.mp (mem_filter.mp hzC).1).2
      · exact hzB
    · rintro hzB
      exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).1⟩
  have hLowEq : (insert x CB) \ H = insert x C := by
    apply Finset.ext
    intro z
    simp only [CB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hz, hzH⟩
      rcases hz with rfl | hzC | hzB
      · exact Or.inl rfl
      · exact Or.inr hzC
      · exact absurd (mem_filter.mp hzB).1 hzH
    · rintro (rfl | hzC)
      · exact ⟨Or.inl rfl, hxLow⟩
      · exact ⟨Or.inr (Or.inl hzC), (mem_sdiff.mp (filter_subset _ _ hzC)).2⟩
  have hLowSum : (∑ z ∈ (insert x CB) \ H, bareDegree G z) ≤ 30 := by
    have hle : (∑ z ∈ (insert x CB) \ H, bareDegree G z) ≤
        5 * ((insert x CB) \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := (insert x CB) \ H) (fun z hz => hLow z (mem_sdiff.mp hz).2)
    have hcard : ((insert x CB) \ H).card = 6 := by
      rw [hLowEq, card_insert_of_notMem hxNotC, hCcard]
    omega
  have hHighSum : (∑ z ∈ (insert x CB) ∩ H, bareDegree G z) ≤ 40 := by
    have hle : (∑ z ∈ (insert x CB) ∩ H, bareDegree G z) ≤
        10 * ((insert x CB) ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := (insert x CB) ∩ H)
          (fun z _ => thirteen_ten_bare_degree_le_ten hAlpha z)
    have hcard : ((insert x CB) ∩ H).card = 4 := by rw [hHighEq, hBsize]
    omega
  have hCut := sum_sdiff (f := bareDegree G)
    (show (insert x CB) ∩ H ⊆ insert x CB from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hBle : (∑ z ∈ insert x CB, bareDegree G z) ≤ 70 := by omega
  have hExcessV : 7 ≤ ∑ z ∈ univ \ insert x CB,
      (bareContacts G (insert x CB) z - 2) := by
    have hvNot : v ∉ insert x CB := by
      intro h
      have h' : v ∈ insert x (C ∪ B) := by simpa [CB] using h
      rcases mem_insert.mp h' with rfl | hCB'
      · exact hvx.ne rfl
      rcases mem_union.mp hCB' with hC | hB
      · exact (mem_filter.mp hC).2.1.ne rfl
      · exact (mem_filter.mp hB).2.1.ne rfl
    have hmem : v ∈ univ \ insert x CB := mem_sdiff.mpr ⟨mem_univ _, hvNot⟩
    have hsingle := single_le_sum (s := univ \ insert x CB)
      (f := fun z => bareContacts G (insert x CB) z - 2)
      (fun _ _ => Nat.zero_le _) hmem
    have hcontacts : bareContacts G (insert x CB) v = 9 := by
      change ((insert x CB).filter (Bare G v)).card = 9
      have hEq : (insert x CB).filter (Bare G v) = C ∪ B := by
        apply Finset.ext
        intro z
        simp only [CB, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hz, hzBare⟩
          rcases hz with rfl | hzC | hzB
          · exact absurd hzBare hxNotBare
          · exact Or.inl hzC
          · exact Or.inr hzB
        · rintro (hzC | hzB)
          · exact ⟨Or.inr (Or.inl hzC), (mem_filter.mp hzC).2⟩
          · exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).2⟩
      rw [hEq, card_union_of_disjoint hIdisj, hCcard, hBsize]
    have hcontact : 7 ≤ bareContacts G (insert x CB) v - 2 := by omega
    exact hcontact.trans hsingle
  have hBeq : (∑ z ∈ insert x CB, bareDegree G z) = 70 := by
    have hEff := bareDegree_sum_eq_effective_add_excess hI
    change (∑ z ∈ insert x CB, bareDegree G z) = effective G (insert x CB) +
      ∑ z ∈ univ \ insert x CB, (bareContacts G (insert x CB) z - 2) at hEff
    omega
  have hDefEq : (∑ z ∈ (insert x CB) ∩ H, (10 - bareDegree G z)) = 0 := by
    have hDefSum : (∑ z ∈ (insert x CB) ∩ H, bareDegree G z) +
        (∑ z ∈ (insert x CB) ∩ H, (10 - bareDegree G z)) =
        10 * ((insert x CB) ∩ H).card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _z ∈ (insert x CB) ∩ H, (10 : Nat) := by
          apply sum_congr rfl
          intro z _
          exact Nat.add_sub_of_le (thirteen_ten_bare_degree_le_ten hAlpha z)
        _ = _ := by simp [Nat.mul_comm]
    have hcard : ((insert x CB) ∩ H).card = 4 := by rw [hHighEq, hBsize]
    omega
  have hSelectedTen (z : Fin 67) (hz : z ∈ (insert x CB) ∩ H) :
      bareDegree G z = 10 := by
    have hsingle := single_le_sum (s := (insert x CB) ∩ H)
      (f := fun z => 10 - bareDegree G z) (fun _ _ => Nat.zero_le _) hz
    have hzle : bareDegree G z ≤ 10 := thirteen_ten_bare_degree_le_ten hAlpha z
    omega
  have hDelta : 12 ≤ spokeDeficit G H (insert x CB) := by
    have hEach (z : Fin 67) (hz : z ∈ (insert x CB) ∩ H) :
        3 ≤ (8 - spokes G H z) + 2 * (10 - bareDegree G z) :=
      thirteen_ten_spoke_grade_tradeoff hG hNo14 hAlpha hLow z
    have hsum := sum_le_sum (s := (insert x CB) ∩ H) hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    have hD0 : (∑ z ∈ (insert x CB) ∩ H, 2 * (10 - bareDegree G z)) = 0 := by
      rw [← Finset.mul_sum, hDefEq]
      simp
    rw [hD0, add_zero] at hsum
    have hcard : ((insert x CB) ∩ H).card = 4 := by rw [hHighEq, hBsize]
    change 12 ≤ ∑ z ∈ (insert x CB) ∩ H, (8 - spokes G H z)
    omega
  have hDeltaSum : 12 ≤ ∑ z ∈ (insert x CB) ∩ H, (8 - spokes G H z) := hDelta
  have hLowContacts : bareContacts G ((insert x CB) \ H) v = 5 := by
    change (((insert x CB) \ H).filter (Bare G v)).card = 5
    have hEq : ((insert x CB) \ H).filter (Bare G v) = C := by
      apply Finset.ext
      intro z
      rw [hLowEq]
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hzBare⟩
        rcases hz with rfl | hzC
        · exact absurd hzBare hxNotBare
        · exact hzC
      · intro hzC
        exact ⟨Or.inr hzC, (mem_filter.mp hzC).2⟩
    rw [hEq, hCcard]
  have huNotI : u ∉ insert x CB := by
    intro h
    have h' : u ∈ insert x (C ∪ B) := by simpa [CB] using h
    rcases mem_insert.mp h' with hux | hCB'
    · subst u
      exact hxLow hu
    rcases mem_union.mp hCB' with huC | huB
    · exact (mem_sdiff.mp (filter_subset _ _ huC)).2 hu
    · have huAdj : G.Adj v u := (mem_filter.mp huB).2.1
      have hvu : v ≠ u := by intro h; rw [h] at hb; omega
      exact hnoHighU v hv hvu huAdj
  have huErase : u ∈ (H \ insert x CB).erase v := by
    refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hu, huNotI⟩⟩
    intro huv
    rw [huv] at hb8U
    omega
  have hShortage : 2 ≤ ∑ z ∈ (H \ insert x CB).erase v, (2 - bareContacts G ((insert x CB) ∩ H) z) := by
    have hsingle := single_le_sum (s := (H \ insert x CB).erase v)
      (f := fun z => 2 - bareContacts G ((insert x CB) ∩ H) z)
      (fun _ _ => Nat.zero_le _) huErase
    have hzero : bareContacts G ((insert x CB) ∩ H) u = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzB : z ∈ B := by
        have hmemI := (mem_filter.mp hz).1
        rwa [hHighEq] at hmemI
      have hbare : Bare G u z := (mem_filter.mp hz).2
      exact hnoHighU z (mem_filter.mp hzB).1 hbare.1.ne.symm hbare.1.symm
    omega
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow,
      fun z _ => Erdos151.Order67.ElevenHighThirteen.ten_spokes_le_eight_of_low_grades
        hG hNo14 hAlpha hLow z⟩
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hv, by
    intro hvI
    have h' : v ∈ insert x (C ∪ B) := by simpa [CB] using hvI
    rcases mem_insert.mp h' with hxv | hCB'
    · subst hxv
      exact hvx.ne rfl
    rcases mem_union.mp hCB' with hC | hB
    · exact (mem_filter.mp hC).2.1.ne rfl
    · exact (mem_filter.mp hB).2.1.ne rfl⟩)
  change effective G (insert x CB) + bareContacts G ((insert x CB) \ H) v +
    (∑ z ∈ (insert x CB) ∩ H, (8 - spokes G H z)) +
    (∑ z ∈ (H \ insert x CB).erase v, (2 - bareContacts G ((insert x CB) ∩ H) z)) ≤
      5 * (insert x CB).card + 2 * H.card + ((insert x CB) ∩ H).card at hMark
  have hEffEq : effective G (insert x CB) = 63 := by
    have hEff := bareDegree_sum_eq_effective_add_excess hI
    change (∑ z ∈ insert x CB, bareDegree G z) = effective G (insert x CB) +
      ∑ z ∈ univ \ insert x CB, (bareContacts G (insert x CB) z - 2) at hEff
    omega
  have hcardH : ((insert x CB) ∩ H).card = 4 := by rw [hHighEq, hBsize]
  omega

#print axioms ten_low_pure_of_nine_five_spokes_of_eight_spoke

end Erdos151.Order67.ThirteenHighTen
