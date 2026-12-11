import Order67ThirteenHighTwelveSevenAMixedBoolean

/-! Kernel evaluation of all fifteen-bit mixed exteriors in bounded blocks. -/
namespace Erdos151.Order67.RankTwelveCrossing

private def blockCheck (t : ℕ) (b : Fin 16) : Bool :=
  (List.finRange 2048).all (fun g => !sevenAMixedCheck t (sevenAMixedBlock b g))

private def checkedBlock (b : Fin 16) : Prop := blockCheck 2 b = true ∧ blockCheck 4 b = true

local macro "check_mixed_block " n:num : command => do
  let name := Lean.mkIdent (Lean.Name.mkSimple s!"mixed_block_{n.getNat}")
  `(set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    private theorem $name : checkedBlock $n := ⟨by decide +kernel, by decide +kernel⟩)

check_mixed_block 0
check_mixed_block 1
check_mixed_block 2
check_mixed_block 3
check_mixed_block 4
check_mixed_block 5
check_mixed_block 6
check_mixed_block 7
check_mixed_block 8
check_mixed_block 9
check_mixed_block 10
check_mixed_block 11
check_mixed_block 12
check_mixed_block 13
check_mixed_block 14
check_mixed_block 15

private theorem allBlocks (b : Fin 16) : checkedBlock b := by
  fin_cases b
  · exact mixed_block_0
  · exact mixed_block_1
  · exact mixed_block_2
  · exact mixed_block_3
  · exact mixed_block_4
  · exact mixed_block_5
  · exact mixed_block_6
  · exact mixed_block_7
  · exact mixed_block_8
  · exact mixed_block_9
  · exact mixed_block_10
  · exact mixed_block_11
  · exact mixed_block_12
  · exact mixed_block_13
  · exact mixed_block_14
  · exact mixed_block_15

theorem seven_a_mixed_exterior_checked (t : ℕ) (ht : t = 2 ∨ t = 4) (g : Fin 32768) :
    ¬ sevenAMixedCandidate t g := by
  obtain ⟨b, u, rfl⟩ := seven_a_mixed_block_split g
  have hAll : blockCheck t b = true := by
    rcases ht with rfl | rfl
    · exact (allBlocks b).1
    · exact (allBlocks b).2
  have hn : (!sevenAMixedCheck t (sevenAMixedBlock b u)) = true :=
    List.all_eq_true.mp hAll u (by simp)
  intro h
  rw [(seven_a_mixed_check_iff _ _).mpr h] at hn
  cases hn

#print axioms seven_a_mixed_exterior_checked
end Erdos151.Order67.RankTwelveCrossing
