import Order67ResidualRootCut
import Order67TriangleFreeAtlasEightComplete
import Mathlib.Tactic.IntervalCases

/-! Checked packed pair-compatibility tables for the three outside graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def pairTableEntry (size : Nat) (outside : Array Nat) (common touching i : Nat) : Prop :=
  residualRootPackedLookup common i = residualRootIntersectionCheck size outside i ∧
    residualRootPackedLookup touching i = residualRootUnionCheck size outside i

def residualRootCommon40 : Nat := 79229371458530697400235921695
def residualRootTouching40 : Nat := 317523898573639890474068543595436048384

private theorem pairTable40Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable40Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable40Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable40Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_40 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable40Block0 low
    | exact pairTable40Block1 low
    | exact pairTable40Block2 low
    | exact pairTable40Block3 low

def residualRootCommon46 : Nat := 79229371532317673695074128159
def residualRootTouching46 : Nat := 317523898573639890471609578198891757568

private theorem pairTable46Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable46Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable46Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable46Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_46 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable46Block0 low
    | exact pairTable46Block1 low
    | exact pairTable46Block2 low
    | exact pairTable46Block3 low

def residualRootCommon55 : Nat := 79229371458530697400235918655
def residualRootTouching55 : Nat := 312082368929356250623329414398515085312

private theorem pairTable55Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable55Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable55Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable55Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_55 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable55Block0 low
    | exact pairTable55Block1 low
    | exact pairTable55Block2 low
    | exact pairTable55Block3 low

def residualRootCommon56 : Nat := 1213961781029399385408831
def residualRootTouching56 : Nat := 312081882782255155188271455993096830976

private theorem pairTable56Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable56Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable56Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable56Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_56 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable56Block0 low
    | exact pairTable56Block1 low
    | exact pairTable56Block2 low
    | exact pairTable56Block3 low

def residualRootCommon57 : Nat := 79229371753678602596784341311
def residualRootTouching57 : Nat := 312259094624312664869215731036717056000

private theorem pairTable57Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable57Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable57Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable57Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_57 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable57Block0 low
    | exact pairTable57Block1 low
    | exact pairTable57Block2 low
    | exact pairTable57Block3 low

def residualRootCommon63 : Nat := 1213961781029399385408287
def residualRootTouching63 : Nat := 317243101918674787544794859146533928960

private theorem pairTable63Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable63Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable63Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable63Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_63 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable63Block0 low
    | exact pairTable63Block1 low
    | exact pairTable63Block2 low
    | exact pairTable63Block3 low

def residualRootCommon70 : Nat := 1213961781029347845669207
def residualRootTouching70 : Nat := 336277334564429234432037219711389270016

private theorem pairTable70Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable70Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable70Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable70Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_70 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable70Block0 low
    | exact pairTable70Block1 low
    | exact pairTable70Block2 low
    | exact pairTable70Block3 low

def residualRootCommon76 : Nat := 79228167550225751212704335639
def residualRootTouching76 : Nat := 339662546687955026173369973484671729664

private theorem pairTable76Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable76Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable76Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable76Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_76 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable76Block0 low
    | exact pairTable76Block1 low
    | exact pairTable76Block2 low
    | exact pairTable76Block3 low

def residualRootCommon88 : Nat := 1213740420099423948837151
def residualRootTouching88 : Nat := 317524182503426881149922732773920997376

private theorem pairTable88Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable88Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable88Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable88Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_88 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable88Block0 low
    | exact pairTable88Block1 low
    | exact pairTable88Block2 low
    | exact pairTable88Block3 low

def residualRootCommon211 : Nat := 6277101735386703152033556252591221224735761190757565006647
def residualRootTouching211 : Nat := 113379904754063446484605396734027438853412806599109687270709542313524694351872

private theorem pairTable211Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable211Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_211 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable211Block0 low
    | exact pairTable211Block1 low
    | exact pairTable211Block2 low
    | exact pairTable211Block3 low
    | exact pairTable211Block4 low
    | exact pairTable211Block5 low
    | exact pairTable211Block6 low
    | exact pairTable211Block7 low

def residualRootCommon215 : Nat := 6277101735386703152033556252591221224735761190757565006655
def residualRootTouching215 : Nat := 106142899176731184270239891312522777064822428070624114213270585184786636079104

private theorem pairTable215Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable215Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_215 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable215Block0 low
    | exact pairTable215Block1 low
    | exact pairTable215Block2 low
    | exact pairTable215Block3 low
    | exact pairTable215Block4 low
    | exact pairTable215Block5 low
    | exact pairTable215Block6 low
    | exact pairTable215Block7 low

def residualRootCommon243 : Nat := 1461524025528669747587240850275508379479124939039
def residualRootTouching243 : Nat := 108047409337361090734318084105256749856096934184878864583656989250711980081152

private theorem pairTable243Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

private theorem pairTable243Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_243 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable243Block0 low
    | exact pairTable243Block1 low
    | exact pairTable243Block2 low
    | exact pairTable243Block3 low
    | exact pairTable243Block4 low
    | exact pairTable243Block5 low
    | exact pairTable243Block6 low
    | exact pairTable243Block7 low

end Erdos151.Order67
