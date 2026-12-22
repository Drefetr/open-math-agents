import Order67RootCoverageGroup398Geometry
import Order67RootCoverageGroup398Arithmetic

/-! The global XII budget at topology 398. The projection accepts any pointwise
selected spoke deficit which dominates the optimistic degree-based deficit. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

def globalPrice (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) : Nat :=
  (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, (2 - (S ∩ neighbors outside rows v).card)

def oldDef (O : Finset Old) (d : Vertex → Nat) : Nat := ∑ i ∈ O, d (oldVertex i)
def outsideDef (U : Finset Outside) (d : Vertex → Nat) : Nat := ∑ j ∈ U, d (outsideVertex j)

def outsideShort (rows : Rows) (O : Finset Old) (U : Finset Outside) : Nat :=
  ∑ j ∈ univ \ U, (2 - (outsideCross U j + attachments rows O j))

def oldShort (rows : Rows) (O : Finset Old) (U : Finset Outside) : Nat :=
  ∑ i ∈ univ \ O, (2 - (rows i ∩ U).card)

theorem global_price_lower (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hRoot : rootVertex ∉ S) :
    oldDef (oldSelected S) d + outsideDef (outsideSelected S) d +
      outsideShort rows (oldSelected S) (outsideSelected S) +
      oldShort rows (oldSelected S) (outsideSelected S) ≤ globalPrice rows S d := by
  let O := oldSelected S
  let U := outsideSelected S
  let s := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  rw [if_neg hRoot, Nat.zero_add] at hD
  change (∑ v ∈ S, d v) = oldDef O d + outsideDef U d at hD
  have hS := sum_selected (univ \ S) s
  rw [oldSelected_compl, outsideSelected_compl] at hS
  have hOld : (∑ i ∈ univ \ O, s (oldVertex i)) = oldShort rows O U := by
    simp only [s, oldShort, cross_old, if_neg hRoot, Nat.zero_add, U]
  have hOutside : (∑ j ∈ univ \ U, s (outsideVertex j)) = outsideShort rows O U := by
    simp only [s, outsideShort, cross_outside, O, U]
  change (∑ v ∈ univ \ S, s v) = (if rootVertex ∈ univ \ S then s rootVertex else 0) +
    (∑ i ∈ univ \ O, s (oldVertex i)) + ∑ j ∈ univ \ U, s (outsideVertex j) at hS
  rw [hOld, hOutside] at hS
  change oldDef O d + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤
    (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v
  omega

theorem outside_price_lower (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) :
    outsideDef (outsideSelected S) d + outsideShort rows (oldSelected S) (outsideSelected S) ≤
      globalPrice rows S d := by
  let O := oldSelected S
  let U := outsideSelected S
  let s := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  have hS := sum_selected (univ \ S) s
  rw [outsideSelected_compl] at hS
  have hOut : (∑ j ∈ univ \ U, s (outsideVertex j)) = outsideShort rows O U := by
    simp only [s, outsideShort, cross_outside, O, U]
  change (∑ v ∈ S, d v) = (if rootVertex ∈ S then d rootVertex else 0) +
    (∑ i ∈ O, d (oldVertex i)) + outsideDef U d at hD
  change (∑ v ∈ univ \ S, s v) = (if rootVertex ∈ univ \ S then s rootVertex else 0) +
    (∑ i ∈ oldSelected (univ \ S), s (oldVertex i)) + ∑ j ∈ univ \ U, s (outsideVertex j) at hS
  rw [hOut] at hS
  change outsideDef U d + outsideShort rows O U ≤ (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v
  omega

theorem degree_deficit_large {h : Nat} (hh : 4 ≤ h) : spokeDeficit h = 2 := by
  unfold spokeDeficit
  rw [if_neg (by omega), if_neg (by omega)]

private theorem deficit_mono {h k : Nat} (hh : h ≤ k) : spokeDeficit h ≤ spokeDeficit k := by
  by_cases h3 : h < 3
  · simp [spokeDeficit, h3]
  · have k3 : ¬ k < 3 := by omega
    by_cases h4 : h < 4
    · by_cases k4 : k < 4 <;> simp [spokeDeficit, h3, k3, h4, k4]
    · have k4 : ¬ k < 4 := by omega
      simp [spokeDeficit, h3, k3, h4, k4]

def outsideBaseline (U : Finset Outside) : Nat :=
  (∑ j ∈ U, spokeDeficit (outsideDegree j)) +
    ∑ j ∈ univ \ U, (2 - (outsideCross U j + outsideCap j))

private theorem outside_baseline_table : ∀ U : Finset Outside,
    (∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) → outsideBaseline U ≤ 4 →
      U ⊆ B ∨ U = {7} ∨ U = {0, 5} ∨ U = {0, 6} := by decide +kernel

theorem outside_def_lower (rows : Rows) (d : Vertex → Nat) (U : Finset Outside)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) :
    (∑ j ∈ U, spokeDeficit (outsideDegree j)) ≤ outsideDef U d := by
  apply sum_le_sum
  intro j _
  apply le_trans _ (hD (outsideVertex j))
  rw [degree_outside]
  exact deficit_mono (Nat.le_add_right _ _)

theorem outside_short_lower (rows : Rows) (O : Finset Old) (U : Finset Outside)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    (∑ j ∈ univ \ U, (2 - (outsideCross U j + outsideCap j))) ≤ outsideShort rows O U := by
  apply sum_le_sum
  intro j _
  have hC := attachment_le rows hDegree O j
  omega

theorem global_root_and_outside (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    rootVertex ∉ S ∧ (outsideSelected S ⊆ B ∨ outsideSelected S = {7} ∨
      outsideSelected S = {0, 5} ∨ outsideSelected S = {0, 6}) := by
  let U := outsideSelected S
  let O := oldSelected S
  have hIndU : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j := fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hDL := outside_def_lower rows d U hD
  have hSL := outside_short_lower rows O U hDegree
  have hOut := outside_price_lower rows S d
  change outsideDef U d + outsideShort rows O U ≤ _ at hOut
  have hBaseline : outsideBaseline U ≤ 4 := by unfold outsideBaseline; omega
  have hs := outside_baseline_table U hIndU hBaseline
  refine ⟨?_, hs⟩
  intro hr
  have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    hInd _ hr _ (mem_filter.mp hi).2 (adj_root_old rows i)
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  rw [if_pos hr, hEmpty, card_empty] at hSplit
  have hU5 : U = B := by
    rcases hs with hB | hSeven | hFive | hSix
    · exact eq_of_subset_of_card_le hB (by rw [B_card]; omega)
    · have hCard : U.card = 1 := by rw [hSeven]; decide
      omega
    · have hCard : U.card = 2 := by rw [hFive]; decide
      omega
    · have hCard : U.card = 2 := by rw [hSix]; decide
      omega
  have hR : 2 ≤ d rootVertex := by
    have hd := hD rootVertex
    have hRootDegree : (neighbors outside rows rootVertex).card = 5 := by
      simpa [oldSelected] using cross_root rows (univ : Finset Vertex)
    rw [hRootDegree, degree_deficit_large (by decide)] at hd
    exact hd
  have hFour : 4 ≤ outsideDef U d := by
    rw [hU5, show (∑ j ∈ B, spokeDeficit (outsideDegree j)) = 4 by decide +kernel] at hDL
    rwa [hU5]
  have hSum := sum_selected S d
  change (∑ v ∈ S, d v) = (if rootVertex ∈ S then d rootVertex else 0) +
    oldDef O d + outsideDef U d at hSum
  rw [if_pos hr] at hSum
  unfold globalPrice at hBudget
  omega

theorem outside_tight (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRoot : rootVertex ∉ S) (hBudget : globalPrice rows S d ≤ 4)
    (hBase : outsideBaseline (outsideSelected S) = 4) :
    oldDef (oldSelected S) d = 0 ∧ oldShort rows (oldSelected S) (outsideSelected S) = 0 ∧
      (∀ j ∈ outsideSelected S, d (outsideVertex j) = spokeDeficit (outsideDegree j)) ∧
      ∀ j ∉ outsideSelected S,
        2 - (outsideCross (outsideSelected S) j + attachments rows (oldSelected S) j) =
          2 - (outsideCross (outsideSelected S) j + outsideCap j) := by
  let U := outsideSelected S
  let O := oldSelected S
  let dl := fun j : Outside => spokeDeficit (outsideDegree j)
  let dh := fun j : Outside => d (outsideVertex j)
  let sl := fun j : Outside => 2 - (outsideCross U j + outsideCap j)
  let sh := fun j : Outside => 2 - (outsideCross U j + attachments rows O j)
  have hDefPoint (j : Outside) : dl j ≤ dh j := by
    have h := hD (outsideVertex j)
    rw [degree_outside] at h
    exact (deficit_mono (Nat.le_add_right _ _)).trans h
  have hShortPoint (j : Outside) : sl j ≤ sh j := by
    have := attachment_le rows hDegree O j
    unfold sl sh
    omega
  have hDef := sum_le_sum (s := U) (fun j _ => hDefPoint j)
  have hShort := sum_le_sum (s := univ \ U) (fun j _ => hShortPoint j)
  have hLower := global_price_lower rows S d hRoot
  change oldDef O d + (∑ j ∈ U, dh j) + (∑ j ∈ univ \ U, sh j) + oldShort rows O U ≤ _ at hLower
  change (∑ j ∈ U, dl j) + ∑ j ∈ univ \ U, sl j = 4 at hBase
  refine ⟨by change oldDef O d = 0; omega, by change oldShort rows O U = 0; omega, ?_, ?_⟩
  · intro j hj
    change j ∈ U at hj
    have hL := sum_erase_add U dl hj
    have hH := sum_erase_add U dh hj
    have hLe := sum_le_sum (s := U.erase j) (fun k _ => hDefPoint k)
    change dh j = dl j
    have := hDefPoint j
    omega
  · intro j hj
    have hj' : j ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, hj⟩
    have hL := sum_erase_add (univ \ U) sl hj'
    have hH := sum_erase_add (univ \ U) sh hj'
    have hLe := sum_le_sum (s := (univ \ U).erase j) (fun k _ => hShortPoint k)
    change sh j = sl j
    have := hShortPoint j
    omega

theorem old_defs_point (rows : Rows) (O : Finset Old) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) (i : Old) (hi : i ∈ O) :
    spokeDeficit (1 + (rows i).card) ≤ d (oldVertex i) ∧ d (oldVertex i) ≤ oldDef O d := by
  constructor
  · simpa only [degree_old] using hD (oldVertex i)
  · exact single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) hi

theorem old_def_zero_width (rows : Rows) (O : Finset Old) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hZero : oldDef O d = 0) (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 := by
  obtain ⟨hd, hle⟩ := old_defs_point rows O d hD i hi
  unfold spokeDeficit at hd
  split at hd <;> (try split at hd) <;> omega

theorem zero_def_attachment_count (rows : Rows) (O : Finset Old) (Z : Finset Outside) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hZero : oldDef O d = 0) :
    (∑ j ∈ Z, attachments rows O j) ≤ O.card := by
  rw [← attachment_cut]
  calc
    _ ≤ ∑ i ∈ O, (1 : Nat) := sum_le_sum fun i hi =>
      (card_le_card inter_subset_left).trans (old_def_zero_width rows O d hD hZero i hi)
    _ = _ := by simp

theorem unattached_in_chosen_old {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    {i : Old} (hi : i ∈ oldSelected S) {j : Outside} (hj : j ∈ outsideSelected S) : j ∉ rows i :=
  fun hij => hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_old_outside rows i j).mpr hij)

private theorem seven_tight_impossible (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRoot : rootVertex ∉ S) (hBudget : globalPrice rows S d ≤ 4)
    (hSeven : outsideSelected S = {7}) : False := by
  let O := oldSelected S
  let U := outsideSelected S
  let Z := univ \ ({7} : Finset Outside)
  have hZ : Z.card = 7 := by decide +kernel
  have hBaseline : outsideBaseline U = 4 := by unfold U; rw [hSeven]; decide +kernel
  obtain ⟨hDef, _, _, hShort⟩ := outside_tight rows S d hDegree hD hRoot hBudget hBaseline
  have hOne (j : Outside) (hj : j ∈ Z) : 1 ≤ attachments rows O j := by
    have hjU : j ∉ U := by change j ∉ outsideSelected S; rw [hSeven]; exact (mem_sdiff.mp hj).2
    have hEq := hShort j hjU
    rw [hSeven] at hEq
    have ht : ∀ j ∈ Z, ∀ k : Fin 5,
        2 - (outsideCross {7} j + k.val) = 2 - (outsideCross {7} j + outsideCap j) → 1 ≤ k.val := by
      decide +kernel
    have hAtt := attachment_le rows hDegree O j
    have hCap : outsideCap j ≤ 4 := by
      have h : ∀ j : Outside, outsideCap j ≤ 4 := by decide +kernel
      exact h j
    exact ht j hj ⟨attachments rows O j, by omega⟩ hEq
  have hLower : Z.card ≤ ∑ j ∈ Z, attachments rows O j := by
    simpa using sum_le_sum (s := Z) hOne
  have hUpper := zero_def_attachment_count rows O Z d hD hDef
  have hSize : O.card ≤ 5 := by simpa using card_le_univ O
  omega

private theorem mixed_tight_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRoot : rootVertex ∉ S) (hBudget : globalPrice rows S d ≤ 4)
    {u : Outside} (hu : u ∈ weakA) (hPair : outsideSelected S = {0, u}) :
    oldSelected S = univ ∧ oldDef (oldSelected S) d = 0 ∧ ∀ i : Old, (rows i).card = 1 := by
  let O := oldSelected S
  let U := outsideSelected S
  let Z := regular ∪ weakA.erase u
  have hZ : Z.card = 5 := by
    have hZ' : ∀ k ∈ weakA, (regular ∪ weakA.erase k).card = 5 := by decide +kernel
    exact hZ' u hu
  have hBaseline : outsideBaseline U = 4 := by
    have hc : ∀ k ∈ weakA, outsideBaseline {0, k} = 4 := by decide +kernel
    unfold U
    rw [hPair]
    exact hc u hu
  obtain ⟨hDef, _, _, hShort⟩ := outside_tight rows S d hDegree hD hRoot hBudget hBaseline
  have hOne (j : Outside) (hj : j ∈ Z) : 1 ≤ attachments rows O j := by
    have hb : ∀ k ∈ weakA, ∀ j ∈ regular ∪ weakA.erase k, j ∉ ({0, k} : Finset Outside) := by decide +kernel
    have hjU : j ∉ U := by change j ∉ outsideSelected S; rw [hPair]; exact hb u hu j hj
    have hEq := hShort j hjU
    rw [hPair] at hEq
    have ht : ∀ k ∈ weakA, ∀ j ∈ regular ∪ weakA.erase k, ∀ m : Fin 5,
        2 - (outsideCross {0, k} j + m.val) = 2 - (outsideCross {0, k} j + outsideCap j) → 1 ≤ m.val := by
      decide +kernel
    have hAtt := attachment_le rows hDegree O j
    have hCap : outsideCap j ≤ 4 := by
      have h : ∀ j : Outside, outsideCap j ≤ 4 := by decide +kernel
      exact h j
    exact ht u hu j hj ⟨attachments rows O j, by omega⟩ hEq
  have hLower : Z.card ≤ ∑ j ∈ Z, attachments rows O j := by
    simpa using sum_le_sum (s := Z) hOne
  have hUpper := zero_def_attachment_count rows O Z d hD hDef
  have hSize : O.card ≤ 5 := by simpa using card_le_univ O
  have hAll : O = univ := O.eq_univ_of_card (by simpa using (show O.card = 5 by omega))
  refine ⟨hAll, hDef, fun i => ?_⟩
  have hRow (j : Old) : (rows j).card ≤ 1 :=
    old_def_zero_width rows O d hD hDef j (hAll.symm ▸ mem_univ j)
  have hTotal : 5 ≤ ∑ j : Old, (rows j).card := by
    have hAtt : 5 ≤ ∑ j ∈ Z, attachments rows univ j := by
      rw [hAll] at hLower
      omega
    rw [← attachment_cut] at hAtt
    exact hAtt.trans (sum_le_sum fun _ _ => card_le_card inter_subset_left)
  have hSplit := sum_erase_add (univ : Finset Old) (fun j => (rows j).card) (mem_univ i)
  have hRest : (∑ j ∈ (univ : Finset Old).erase i, (rows j).card) ≤ 4 := by
    calc
      _ ≤ ∑ _ ∈ (univ : Finset Old).erase i, (1 : Nat) := sum_le_sum fun j _ => hRow j
      _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hThis := hRow i
  omega

/-- A global support outside the five-vertex side would force every old
vertex to be selected, with zero old deficit and exactly one attachment. -/
theorem global_mixed_or_B (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    rootVertex ∉ S ∧ (outsideSelected S ⊆ B ∨
      ((0 : Outside) ∈ outsideSelected S ∧ oldSelected S = univ ∧
        oldDef (oldSelected S) d = 0 ∧ ∀ i : Old, (rows i).card = 1)) := by
  obtain ⟨hRoot, hKinds⟩ := global_root_and_outside rows S d hDegree hD hInd hWidth hBudget
  refine ⟨hRoot, ?_⟩
  rcases hKinds with hB | hSeven | hFive | hSix
  · exact Or.inl hB
  · exact False.elim (seven_tight_impossible rows S d hDegree hD hRoot hBudget hSeven)
  · exact Or.inr ⟨by rw [hFive]; decide, mixed_tight_layout rows S d hDegree hD hRoot hBudget (by decide) hFive⟩
  · exact Or.inr ⟨by rw [hSix]; decide, mixed_tight_layout rows S d hDegree hD hRoot hBudget (by decide) hSix⟩

end Erdos151.Order67.RootCoverageGroup398
