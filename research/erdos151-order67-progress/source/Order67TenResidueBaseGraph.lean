import Order67TenResidueBaseCoverage

/-! Graph hypotheses imply the executable six-vertex base predicates. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem bit_of_land_full {code mask k : Nat}
    (hFull : code &&& mask = mask) (hMask : mask.testBit k = true) :
    code.testBit k = true := by
  have h := congrArg (fun n : Nat => n.testBit k) hFull
  rw [Nat.testBit_land] at h
  simpa [hMask] using h

private theorem bit_of_land_zero {code mask k : Nat}
    (hZero : code &&& mask = 0) (hMask : mask.testBit k = true) :
    code.testBit k = false := by
  have h := congrArg (fun n : Nat => n.testBit k) hZero
  rw [Nat.testBit_land] at h
  simpa [hMask] using h

private theorem baseAdj_full {code mask : Nat} {i j : Fin 6}
    (hFull : code &&& mask = mask) (hMask : residueBaseAdj mask i j = true) :
    residueBaseAdj code i j = true := by
  unfold residueBaseAdj at hMask ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMask ⊢
  refine ⟨hMask.1, ?_⟩
  exact bit_of_land_full hFull hMask.2

private theorem baseAdj_zero {code mask : Nat} {i j : Fin 6}
    (hZero : code &&& mask = 0) (hMask : residueBaseAdj mask i j = true) :
    residueBaseAdj code i j = false := by
  unfold residueBaseAdj at hMask ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMask
  simp [bit_of_land_zero hZero hMask.2]

private theorem no_full_four (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (mask : Nat) (S : Finset (Fin 6)) (hCard : S.card = 4)
    (hMask : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → residueBaseAdj mask i j = true) :
    residueBaseCode G &&& mask ≠ mask := by
  intro hFull
  apply hClique S
  apply G.isNClique_iff.mpr
  refine ⟨?_, hCard⟩
  intro i hi j hj hij
  exact (residueBaseCode_adj G i j).mp (baseAdj_full hFull (hMask i hi j hj hij))

private theorem no_empty_four (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (mask : Nat) (S : Finset (Fin 6)) (hCard : S.card = 4)
    (hMask : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → residueBaseAdj mask i j = true) :
    residueBaseCode G &&& mask ≠ 0 := by
  intro hZero
  have hS : G.IsIndepSet S := by
    intro i hi j hj hij hAdj
    have he := (residueBaseCode_adj G i j).mpr hAdj
    have hf := baseAdj_zero hZero (hMask i hi j hj hij)
    rw [hf] at he
    contradiction
  have hBound := hIndep S hS
  omega

private theorem no_bare_triangle (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    {mask : Nat} {a b w : Fin 6} (hBare : Bare G a b)
    (ha : residueBaseAdj mask a w = true) (hb : residueBaseAdj mask b w = true) :
    residueBaseCode G &&& mask ≠ mask := by
  intro hFull
  have haw := (residueBaseCode_adj G a w).mp (baseAdj_full hFull ha)
  have hbw := (residueBaseCode_adj G b w).mp (baseAdj_full hFull hb)
  exact hBare.2 ⟨w, haw.symm, hbw.symm⟩

private def residueFourData : List (Nat × Finset (Fin 6)) := [
  (615, {0, 1, 2, 3}),
  (1195, {0, 1, 2, 4}),
  (2355, {0, 1, 2, 5}),
  (4301, {0, 1, 3, 4}),
  (8533, {0, 1, 3, 5}),
  (16793, {0, 1, 4, 5}),
  (5646, {0, 2, 3, 4}),
  (10774, {0, 2, 3, 5}),
  (19482, {0, 2, 4, 5}),
  (28700, {0, 3, 4, 5}),
  (5856, {1, 2, 3, 4}),
  (11104, {1, 2, 3, 5}),
  (19872, {1, 2, 4, 5}),
  (29120, {1, 3, 4, 5}),
  (32256, {2, 3, 4, 5}),
]

private def residueMatchingBareData : List (Nat × Fin 6 × Fin 6 × Fin 6) := [
  (34, 0, 1, 2),
  (68, 0, 1, 3),
  (136, 0, 1, 4),
  (272, 0, 1, 5),
  (6, 2, 3, 0),
  (96, 2, 3, 1),
  (5120, 2, 3, 4),
  (10240, 2, 3, 5),
  (24, 4, 5, 0),
  (384, 4, 5, 1),
  (3072, 4, 5, 2),
  (12288, 4, 5, 3),
]

private def residuePathsBareData : List (Nat × Fin 6 × Fin 6 × Fin 6) := [
  (34, 0, 1, 2),
  (68, 0, 1, 3),
  (136, 0, 1, 4),
  (272, 0, 1, 5),
  (129, 0, 4, 1),
  (1026, 0, 4, 2),
  (4100, 0, 4, 3),
  (16400, 0, 4, 5),
  (6, 2, 3, 0),
  (96, 2, 3, 1),
  (5120, 2, 3, 4),
  (10240, 2, 3, 5),
  (18, 2, 5, 0),
  (288, 2, 5, 1),
  (8704, 2, 5, 3),
  (17408, 2, 5, 4),
]

private theorem baseAdj_pair_code (code : Nat) (k : Fin 15) :
    residueBaseAdj code (residueBasePairs k).1 (residueBasePairs k).2 = code.testBit k.val := by
  fin_cases k <;> rfl

private theorem pins_in_code (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (pins : Nat) (hBound : pins < 32768)
    (hPins : ∀ a b, residueBaseAdj pins a b = true → Bare G a b) :
    residueBaseCode G &&& pins = pins := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_land]
  by_cases hk : k < 15
  · let i : Fin 15 := ⟨k, hk⟩
    by_cases hp : pins.testBit k = true
    · have hPin : residueBaseAdj pins (residueBasePairs i).1 (residueBasePairs i).2 = true := by
        rw [baseAdj_pair_code]
        exact hp
      have hEdge := (hPins _ _ hPin).1
      have hCode := (residueBaseCode_adj G _ _).mpr hEdge
      rw [baseAdj_pair_code] at hCode
      change (residueBaseCode G).testBit k = true at hCode
      simp [hp, hCode]
    · have hpFalse : pins.testBit k = false := Bool.eq_false_iff.mpr hp
      simp [hpFalse]
  · have hpFalse : pins.testBit k = false :=
      Nat.testBit_eq_false_of_lt (hBound.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ k)))
    simp [hpFalse]

private def fourDataValid (t : Nat × Finset (Fin 6)) : Prop :=
  t.2.card = 4 ∧ ∀ i ∈ t.2, ∀ j ∈ t.2, i ≠ j → residueBaseAdj t.1 i j = true

private instance (t : Nat × Finset (Fin 6)) : Decidable (fourDataValid t) := by
  unfold fourDataValid
  infer_instance

private theorem residueFourData_checked : residueFourData.all (fun t => decide (fourDataValid t)) = true := by
  decide +kernel

private def bareDataValid (pins : Nat) (t : Nat × Fin 6 × Fin 6 × Fin 6) : Prop :=
  residueBaseAdj pins t.2.1 t.2.2.1 = true ∧
    residueBaseAdj t.1 t.2.1 t.2.2.2 = true ∧ residueBaseAdj t.1 t.2.2.1 t.2.2.2 = true

private instance (pins : Nat) (t : Nat × Fin 6 × Fin 6 × Fin 6) :
    Decidable (bareDataValid pins t) := by
  unfold bareDataValid
  infer_instance

private theorem residueMatchingBareData_checked :
    residueMatchingBareData.all (fun t => decide (bareDataValid 16897 t)) = true := by decide +kernel

private theorem residuePathsBareData_checked :
    residuePathsBareData.all (fun t => decide (bareDataValid 2569 t)) = true := by decide +kernel

private theorem bare_masks_valid (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (pins : Nat) (data : List (Nat × Fin 6 × Fin 6 × Fin 6))
    (hData : data.all (fun t => decide (bareDataValid pins t)) = true)
    (hPins : ∀ a b, residueBaseAdj pins a b = true → Bare G a b) :
    (data.map Prod.fst).all (fun b => (residueBaseCode G &&& b) != b) = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  obtain ⟨⟨m, a, b, w⟩, ht, rfl⟩ := List.mem_map.mp hm
  have h := of_decide_eq_true (List.all_eq_true.mp hData _ ht)
  have hne := no_bare_triangle G (hPins a b h.1) h.2.1 h.2.2
  simp [hne]

private theorem four_masks_valid (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3) :
    (residueFourData.map Prod.fst).all
      (fun b => (residueBaseCode G &&& b) != 0 && (residueBaseCode G &&& b) != b) = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  obtain ⟨⟨m, S⟩, ht, rfl⟩ := List.mem_map.mp hm
  have h := of_decide_eq_true (List.all_eq_true.mp residueFourData_checked _ ht)
  have hZero := no_empty_four G hIndep m S h.1 h.2
  have hFull := no_full_four G hClique m S h.1 h.2
  simp [hZero, hFull]

/-- The actual matching pins and four-vertex restrictions imply the
executable matching-code predicate. -/
theorem residueMatchingBaseGood_of_pins (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (hPins : ∀ a b, residueBaseAdj 16897 a b = true → Bare G a b) :
    residueMatchingBaseGood (residueBaseCode G) = true := by
  have hPin := pins_in_code G 16897 (by decide) hPins
  have hBare := bare_masks_valid G 16897 residueMatchingBareData residueMatchingBareData_checked hPins
  have hFour := four_masks_valid G hClique hIndep
  change ([34,68,136,272,6,96,5120,10240,24,384,3072,12288] : List Nat).all
    (fun b => (residueBaseCode G &&& b) != b) = true at hBare
  change ([615,1195,2355,4301,8533,16793,5646,10774,19482,28700,5856,11104,19872,29120,32256] : List Nat).all
    (fun b => (residueBaseCode G &&& b) != 0 && (residueBaseCode G &&& b) != b) = true at hFour
  change ((residueBaseCode G &&& 16897 == 16897) &&
    ([34,68,136,272,6,96,5120,10240,24,384,3072,12288] : List Nat).all
      (fun b => (residueBaseCode G &&& b) != b) &&
    ([615,1195,2355,4301,8533,16793,5646,10774,19482,28700,5856,11104,19872,29120,32256] : List Nat).all
      (fun b => (residueBaseCode G &&& b) != 0 && (residueBaseCode G &&& b) != b)) = true
  simp [hPin, hBare, hFour]

/-- The actual two-path pins and four-vertex restrictions imply the
executable two-path-code predicate. -/
theorem residuePathsBaseGood_of_pins (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (hPins : ∀ a b, residueBaseAdj 2569 a b = true → Bare G a b) :
    residuePathsBaseGood (residueBaseCode G) = true := by
  have hPin := pins_in_code G 2569 (by decide) hPins
  have hBare := bare_masks_valid G 2569 residuePathsBareData residuePathsBareData_checked hPins
  have hFour := four_masks_valid G hClique hIndep
  change ([34,68,136,272,129,1026,4100,16400,6,96,5120,10240,18,288,8704,17408] : List Nat).all
    (fun b => (residueBaseCode G &&& b) != b) = true at hBare
  change ([615,1195,2355,4301,8533,16793,5646,10774,19482,28700,5856,11104,19872,29120,32256] : List Nat).all
    (fun b => (residueBaseCode G &&& b) != 0 && (residueBaseCode G &&& b) != b) = true at hFour
  change ((residueBaseCode G &&& 2569 == 2569) &&
    ([34,68,136,272,129,1026,4100,16400,6,96,5120,10240,18,288,8704,17408] : List Nat).all
      (fun b => (residueBaseCode G &&& b) != b) &&
    ([615,1195,2355,4301,8533,16793,5646,10774,19482,28700,5856,11104,19872,29120,32256] : List Nat).all
      (fun b => (residueBaseCode G &&& b) != 0 && (residueBaseCode G &&& b) != b)) = true
  simp [hPin, hBare, hFour]

private theorem matching_pin_cases (a b : Fin 6) : residueBaseAdj 16897 a b = true ↔
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by
  revert a b
  decide +kernel

private theorem paths_pin_cases (a b : Fin 6) : residueBaseAdj 2569 a b = true ↔
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) := by
  revert a b
  decide +kernel

private theorem base_bare_reverse {G : SimpleGraph (Fin 6)} {a b : Fin 6} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩

theorem residueMatchingBaseGood_of_graph (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (h01 : Bare G 0 1) (h23 : Bare G 2 3) (h45 : Bare G 4 5) :
    residueMatchingBaseGood (residueBaseCode G) = true := by
  apply residueMatchingBaseGood_of_pins G hClique hIndep
  intro a b hp
  rcases (matching_pin_cases a b).mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact base_bare_reverse h01
  · exact h23
  · exact base_bare_reverse h23
  · exact h45
  · exact base_bare_reverse h45

theorem residuePathsBaseGood_of_graph (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (h01 : Bare G 0 1) (h04 : Bare G 0 4) (h23 : Bare G 2 3) (h25 : Bare G 2 5) :
    residuePathsBaseGood (residueBaseCode G) = true := by
  apply residuePathsBaseGood_of_pins G hClique hIndep
  intro a b hp
  rcases (paths_pin_cases a b).mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact base_bare_reverse h01
  · exact h04
  · exact base_bare_reverse h04
  · exact h23
  · exact base_bare_reverse h23
  · exact h25
  · exact base_bare_reverse h25

/-- An actual six-vertex graph with the matching pins is a pin-preserving
relabeling of one of the 19 checked bases. -/
theorem residue_matching_graph_coverage (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (h01 : Bare G 0 1) (h23 : Bare G 2 3) (h45 : Bare G 4 5) :
    ∃ r ∈ residueMatchingBaseCodes, ∃ p : Fin 6 ≃ Fin 6,
      (∀ i j, residueBaseAdj 16897 i j = residueBaseAdj 16897 (p i) (p j)) ∧
      (∀ i j, decide (G.Adj i j) = residueBaseAdj r (p i) (p j)) := by
  obtain ⟨r, hr, p, hPins, hEdges⟩ := residue_matching_code_coverage (residueBaseCode_bound G)
    (residueMatchingBaseGood_of_graph G hClique hIndep h01 h23 h45)
  refine ⟨r, hr, p, hPins, ?_⟩
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [← hEdges i j]
  simp only [decide_eq_true_eq]
  exact (residueBaseCode_adj G i j).symm

/-- An actual six-vertex graph with the two-path pins is a pin-preserving
relabeling of one of the 13 checked bases. -/
theorem residue_paths_graph_coverage (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ S : Finset (Fin 6), G.IsIndepSet S → S.card ≤ 3)
    (h01 : Bare G 0 1) (h04 : Bare G 0 4) (h23 : Bare G 2 3) (h25 : Bare G 2 5) :
    ∃ r ∈ residuePathsBaseCodes, ∃ p : Fin 6 ≃ Fin 6,
      (∀ i j, residueBaseAdj 2569 i j = residueBaseAdj 2569 (p i) (p j)) ∧
      (∀ i j, decide (G.Adj i j) = residueBaseAdj r (p i) (p j)) := by
  obtain ⟨r, hr, p, hPins, hEdges⟩ := residue_paths_code_coverage (residueBaseCode_bound G)
    (residuePathsBaseGood_of_graph G hClique hIndep h01 h04 h23 h25)
  refine ⟨r, hr, p, hPins, ?_⟩
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [← hEdges i j]
  simp only [decide_eq_true_eq]
  exact (residueBaseCode_adj G i j).symm

end Erdos151.Order67
