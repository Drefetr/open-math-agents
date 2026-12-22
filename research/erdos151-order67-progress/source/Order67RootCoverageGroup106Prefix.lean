import Order67RootCoverageGroup106Anchor

/-! Necessary prefix constraints for an anchored XII high support. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected attachments)

def prefixPrice (rows : Rows) (i : Nat) (U : Finset Outside) (k : Nat) : Nat :=
  let seen := oldPrefix k
  let chosen := oldPrefix (min k i)
  (∑ v ∈ chosen, spokeDeficit (1 + (rows v).card)) +
    (∑ v ∈ seen \ oldPrefix i, (2 - (rows v ∩ U).card)) +
    (∑ j ∈ U, spokeDeficit (outsideDegree j + attachments rows seen j)) +
    ∑ j ∈ univ \ U, (2 - (outsideCross U j + min (outsideCap j) (attachments rows chosen j + (i - k))))

private theorem prefix_subset {i j : Nat} (h : i ≤ j) : oldPrefix i ⊆ oldPrefix j := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans_le h⟩

private theorem attachments_mono (rows : Rows) {X Y : Finset Old} (h : X ⊆ Y) (j : Outside) :
    attachments rows X j ≤ attachments rows Y j := by
  apply card_le_card
  intro v hv
  obtain ⟨hx, hj⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h hx, hj⟩

private theorem attachments_prefix (rows : Rows) (i k : Nat) (hi : i ≤ 5) (j : Outside) :
    attachments rows (oldPrefix i) j ≤ attachments rows (oldPrefix (min k i)) j + (i - k) := by
  let C := oldPrefix (min k i)
  let O := oldPrefix i
  let F := O.filter fun v => j ∈ rows v
  have hC : C ⊆ O := prefix_subset (Nat.min_le_right _ _)
  have hPart : F ∩ C = C.filter fun v => j ∈ rows v := by
    ext v
    simp only [F, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hC h.1, h.2⟩, h.1⟩⟩
  have hParts := card_sdiff_add_card_inter F C
  rw [hPart] at hParts
  change (F \ C).card + attachments rows C j = attachments rows O j at hParts
  have hSubset : F \ C ⊆ O \ C := fun v hv => mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
  have hCard : (O \ C).card = i - k := by
    rw [card_sdiff_of_subset hC]
    change (oldPrefix i).card - (oldPrefix (min k i)).card = _
    rw [oldPrefix_card hi, oldPrefix_card ((Nat.min_le_right _ _).trans hi)]
    omega
  have hBound := card_le_card hSubset
  change attachments rows O j ≤ attachments rows C j + (i - k)
  omega

theorem prefixPrice_le {rows : Rows} {S : Finset Vertex} {i : Nat} {U : Finset Outside}
    (hOld : oldSelected S = oldPrefix i) (hOut : outsideSelected S = U)
    (hi : i ≤ 5) (hRoot : rootVertex ∉ S) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (k : Nat) : prefixPrice rows i U k ≤
      globalPrice rows S (fun v => spokeDeficit (neighbors outside rows v).card) := by
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  let O := oldPrefix i
  let C := oldPrefix (min k i)
  let P := oldPrefix k
  have hBase := global_price_lower rows S d hRoot
  rw [hOld, hOut] at hBase
  have hOldDef : (∑ v ∈ C, spokeDeficit (1 + (rows v).card)) ≤ oldDef O d := by
    unfold oldDef
    have hh (v : Old) : d (oldVertex v) = spokeDeficit (1 + (rows v).card) := by
      simp [d, degree_old]
    simp only [hh]
    exact sum_le_sum_of_subset_of_nonneg (prefix_subset (Nat.min_le_right k i)) (fun _ _ _ => Nat.zero_le _)
  have hOldShort : (∑ v ∈ P \ O, (2 - (rows v ∩ U).card)) ≤ oldShort rows O U := by
    unfold oldShort
    exact sum_le_sum_of_subset_of_nonneg
      (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩) (fun _ _ _ => Nat.zero_le _)
  have hOutDef : (∑ j ∈ U, spokeDeficit (outsideDegree j + attachments rows P j)) ≤ outsideDef U d := by
    apply sum_le_sum
    intro j _
    dsimp [d]
    rw [degree_outside]
    exact deficit_mono (Nat.add_le_add_left (attachments_mono rows (subset_univ P) j) _)
  have hOutShort : (∑ j ∈ univ \ U,
      (2 - (outsideCross U j + min (outsideCap j) (attachments rows C j + (i - k))))) ≤ outsideShort rows O U := by
    apply sum_le_sum
    intro j _
    have hFull : attachments rows O j ≤ min (outsideCap j) (attachments rows C j + (i - k)) :=
      Nat.le_min.mpr ⟨attachment_le rows hDegree O j, attachments_prefix rows i k hi j⟩
    exact Nat.sub_le_sub_left (Nat.add_le_add_left hFull _) _
  change (∑ v ∈ C, spokeDeficit (1 + (rows v).card)) + (∑ v ∈ P \ O, (2 - (rows v ∩ U).card)) +
    (∑ j ∈ U, spokeDeficit (outsideDegree j + attachments rows P j)) +
    (∑ j ∈ univ \ U, (2 - (outsideCross U j + min (outsideCap j) (attachments rows C j + (i - k))))) ≤
    globalPrice rows S d
  change oldDef O d + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤ _ at hBase
  omega

theorem prefixPrice_congr {rows rows' : Rows} {i k : Nat} {U : Finset Outside}
    (hRows : ∀ v : Old, v.val < k → rows v = rows' v) :
    prefixPrice rows i U k = prefixPrice rows' i U k := by
  let C := oldPrefix (min k i)
  let P := oldPrefix k
  have hC : C ⊆ P := prefix_subset (Nat.min_le_left _ _)
  have hAtt (X : Finset Old) (hX : X ⊆ P) (j : Outside) :
      attachments rows X j = attachments rows' X j := by
    unfold attachments
    congr 1
    ext v
    simp only [mem_filter]
    constructor <;> rintro ⟨hv, hj⟩ <;> exact ⟨hv, by
      simpa only [← hRows v (mem_filter.mp (hX hv)).2] using hj⟩
  have h1 : (∑ v ∈ C, spokeDeficit (1 + (rows v).card)) = ∑ v ∈ C, spokeDeficit (1 + (rows' v).card) :=
    sum_congr rfl fun v hv => by rw [hRows v (mem_filter.mp (hC hv)).2]
  have h2 : (∑ v ∈ P \ oldPrefix i, (2 - (rows v ∩ U).card)) =
      ∑ v ∈ P \ oldPrefix i, (2 - (rows' v ∩ U).card) :=
    sum_congr rfl fun v hv => by rw [hRows v (mem_filter.mp (mem_sdiff.mp hv).1).2]
  have h3 : (∑ j ∈ U, spokeDeficit (outsideDegree j + attachments rows P j)) =
      ∑ j ∈ U, spokeDeficit (outsideDegree j + attachments rows' P j) :=
    sum_congr rfl fun j _ => by rw [hAtt P Subset.rfl j]
  have h4 : (∑ j ∈ univ \ U, (2 - (outsideCross U j + min (outsideCap j) (attachments rows C j + (i - k))))) =
      ∑ j ∈ univ \ U, (2 - (outsideCross U j + min (outsideCap j) (attachments rows' C j + (i - k)))) :=
    sum_congr rfl fun j _ => by rw [hAtt C hC j]
  unfold prefixPrice
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4

end Erdos151.Order67.RootCoverageGroup106
