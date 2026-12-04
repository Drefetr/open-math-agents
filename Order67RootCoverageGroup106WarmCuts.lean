import Order67RootCoverageGroup106SingletonRoot

/-! Singleton spoke drops in the all-old profiles with outside zero omitted. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  attachments attachment_cut B A regular A_card disjoint_sides)

private theorem two_selected_at_most_nine {L : DegreeSixLabel} (hB : ∀ v, L.grade v ≤ 10)
    {V : Finset Vertex} {u v : Vertex} (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v)
    (hU : L.grade u ≤ 9) (hV : L.grade v ≤ 9) : (∑ j ∈ V, L.grade j) + 2 ≤ 10 * V.card := by
  have hv' : v ∈ V.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
  have hS := sum_erase_add V L.grade hu
  have hCap := grade_sum_erase_vertex L (V.erase u) v hv' hB
  rw [card_erase_of_mem hu] at hCap
  have hCard : 2 ≤ V.card := by
    have hh := card_pos.mpr ⟨v, hv'⟩
    rw [card_erase_of_mem hu] at hh
    omega
  omega

theorem warm_exact_positive_tens {rows : Rows} {spokes : Vertex → Nat} {V : Finset Vertex}
    (bounds : Bounds outside rows spokes) (hZero : (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 9)
    (hz : (0 : Outside) ∈ outsideSelected V)
    (hExact : (∑ v ∈ V, (degreeSixLabel outside rows spokes).grade v) + 1 = 10 * V.card) :
    ∀ j ∈ (outsideSelected V).erase 0, (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10 := by
  intro j hj
  have hd := bounds.grade (outsideVertex j)
  by_contra hNot
  have h9 : (degreeSixLabel outside rows spokes).grade (outsideVertex j) ≤ 9 := by omega
  have hNe : outsideVertex 0 ≠ outsideVertex j := fun he => (mem_erase.mp hj).1
    ((Sum.inr.inj (Option.some.inj ((rootMaskLabelEquiv 5 8).symm.injective he))).symm)
  have hCap := two_selected_at_most_nine bounds.grade (mem_filter.mp hz).2
    (mem_filter.mp (mem_erase.mp hj).2).2 hNe hZero h9
  omega

private theorem zero_excess_attachment_bound {rows : Rows} {spokes : Vertex → Nat} {x : Old} {V : Finset Vertex}
    (hx : (rows x).card = 1) (hRoot : rootVertex ∈ V)
    (hI : ∀ i ∈ V, ∀ j ∈ V, ¬ (graph outside rows).Adj i j)
    (hE : (degreeSixLabel outside rows spokes).excess (oldVertex x) V = 0) :
    (∑ j ∈ outsideSelected V, attachments rows univ j) ≤ 5 ∧
      ((rows x ∩ outsideSelected V).card = 0 → (∑ j ∈ outsideSelected V, attachments rows univ j) ≤ 4) := by
  rw [← attachment_cut]
  have hHit := zero_excess_old_hits x V hx hRoot hI hE
  refine ⟨?_, ?_⟩
  · simpa using sum_le_sum (s := (univ : Finset Old)) (fun i _ => hHit i)
  · intro hX
    have hPart := sum_erase_add (univ : Finset Old) (fun i => (rows i ∩ outsideSelected V).card) (mem_univ x)
    have hRest : (∑ i ∈ (univ : Finset Old).erase x, (rows i ∩ outsideSelected V).card) ≤ 4 := by
      have hb := sum_le_sum (s := (univ : Finset Old).erase x) (fun i _ => hHit i)
      simpa [card_erase_of_mem (mem_univ x)] using hb
    rw [hX, Nat.add_zero] at hPart
    omega

private theorem local_outside_side {rows : Rows} {V : Finset Vertex}
    (hI : ∀ i ∈ V, ∀ j ∈ V, ¬ (graph outside rows).Adj i j) :
    outsideSelected V ⊆ B ∨ outsideSelected V ⊆ insert 0 A :=
  outsideSupportKind _ fun i hi j hj ha => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
    ((adj_outside_outside rows i j).mpr ha)

private theorem regular_of_local_mate {rows : Rows} {V : Finset Vertex}
    (hI : ∀ i ∈ V, ∀ j ∈ V, ¬ (graph outside rows).Adj i j) {j : Outside}
    (hjR : j ∈ regular) (hj : j ∈ outsideSelected V) : outsideSelected V ⊆ B := by
  apply (local_outside_side hI).resolve_right
  intro hA
  exact (mem_insert.mp (hA hj)).elim (mem_erase.mp hjR).1
    (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hjR))

private theorem positive_subset_regular {U : Finset Outside} (hU : U ⊆ B) : U.erase 0 ⊆ regular :=
  fun _ hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, hU (mem_erase.mp hj).2⟩

private theorem positive_subset_A {U : Finset Outside} (hU : U ⊆ insert 0 A) : U.erase 0 ⊆ A :=
  fun _ hj => (mem_insert.mp (hU (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1

private theorem all_old_warm_third_fails {rows : Rows} {spokes : Vertex → Nat} {S V : Finset Vertex} {x : Old}
    (bounds : Bounds outside rows spokes) (h : GlobalSupport rows S (fun v => 7 - spokes v))
    (hAll : oldSelected S = univ) (hb : 2 ≤ attachments rows univ 0)
    (hRoot : rootVertex ∉ V) (hz : (0 : Outside) ∈ outsideSelected V) (hw : V.card = 7)
    (hI : ∀ i ∈ V, ∀ j ∈ V, ¬ (graph outside rows).Adj i j)
    (hTens : ((outsideSelected V).filter fun j =>
      (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10).card ≤ 2)
    (hRaw : 63 + (degreeSixLabel outside rows spokes).excess (oldVertex x) V ≤
      ∑ v ∈ V, (degreeSixLabel outside rows spokes).grade v) : False := by
  let L := degreeSixLabel outside rows spokes
  have hO3 : (oldSelected V).card ≤ 3 := by
    have hA := selected_attachment_upper hI hz
    omega
  have hU4 : 4 ≤ (outsideSelected V).card := by
    have hp := selected_card V
    rw [if_neg hRoot, Nat.zero_add] at hp
    omega
  have hE := outside_high_excess (rows := rows) (spokes := spokes) x V (local_outside_side hI)
  rw [card_erase_of_mem hz] at hE
  have hNoOld : ((oldSelected V).filter fun i => L.grade (oldVertex i) = 10) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hw := degree_five_of_ten bounds (oldVertex i) (mem_filter.mp hi).2
    rw [degree_old] at hw
    have hRow := all_old_width_four_hits_A_zero h hAll (show (rows i).card = 4 by omega)
    exact hI _ (mem_filter.mp (mem_filter.mp hi).1).2 _ (mem_filter.mp hz).2
      ((adj_old_outside rows i 0).mpr (by rw [hRow]; exact mem_insert_self _ _))
  have hCount := highTens_count L V hRoot
  rw [hNoOld, card_empty, Nat.zero_add] at hCount
  have hCap (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
  have hSum := grade_sum_tens hCap V
  rw [hw, hCount] at hSum
  change ((outsideSelected V).filter fun j => L.grade (outsideVertex j) = 10).card ≤ 2 at hTens
  have hG : (∑ v ∈ V, L.grade v) ≤ 65 := hSum.trans (by omega)
  change 63 + L.excess (oldVertex x) V ≤ (∑ v ∈ V, L.grade v) at hRaw
  change _ ≤ L.excess (oldVertex x) V at hE
  omega

theorem all_old_regular_singleton_drop {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex} {x : Old} {j : Outside}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hAll : oldSelected S = univ)
    (hb : 2 ≤ attachments rows univ 0) (hj : j ∈ regular) (hxJ : rows x = {j}) : spokes (oldVertex x) ≤ 6 := by
  let L := degreeSixLabel outside rows spokes
  have hx1 : (rows x).card = 1 := by rw [hxJ, card_singleton]
  have hB4 : attachments rows univ 0 ≤ 4 := by
    have hSub : (univ.filter fun i : Old => (0 : Outside) ∈ rows i) ⊆ univ.erase x := by
      intro i hi
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      have h0 := (mem_filter.mp hi).2
      rw [hxJ, mem_singleton] at h0
      exact (mem_erase.mp hj).1 h0.symm
    have hc := card_le_card hSub
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc
    exact hc
  have hP := all_old_warm_profile bounds h hAll hB4
  by_contra! hNo
  have hx7 : spokes (oldVertex x) = 7 := by have := bounds.zeroMark (oldVertex x); omega
  obtain ⟨V, ⟨hz, hRank⟩, _, hI⟩ := warm_singleton_rank ambient bounds hP hx1 hx7
  let W := outsideSelected V
  let Y := W.erase 0
  let b := attachments rows univ 0
  have hAttach (w : Outside) (hw : w ∈ Y) (hB : W ⊆ B) (hTen : L.grade (outsideVertex w) = 10) :
      attachments rows univ w = 2 := by
    have hd := degree_five_of_ten bounds (outsideVertex w) hTen
    have hr := positive_subset_regular hB hw
    have hBase := outsideDegree_eq w
    rw [if_neg (mem_erase.mp hr).1, if_pos hr] at hBase
    rw [degree_outside, hBase] at hd
    omega
  have hSum : (∑ w ∈ W, attachments rows univ w) = (∑ w ∈ Y, attachments rows univ w) + b :=
    (sum_erase_add W (attachments rows univ) hz).symm
  rcases hRank with ⟨hRoot, hW, hU, hKeep, hG, hE⟩ | ⟨hRoot, hW, hU, hG, hE⟩ |
    ⟨hRoot, hW, _, hKeep, hRaw⟩
  · have hjW : j ∈ W := hKeep (hxJ.symm ▸ mem_singleton_self j)
    have hB := regular_of_local_mate hI hj hjW
    change (∑ v ∈ V, L.grade v) = 39 at hG
    have hExact : (∑ v ∈ V, L.grade v) + 1 = 10 * V.card := by rw [hG, hW]
    have hHot := warm_exact_positive_tens bounds hP.zeroGrade hz hExact
    have hPrice := (zero_excess_attachment_bound hx1 hRoot hI hE).1
    have hY2 : Y.card = 2 := by rw [show Y = W.erase 0 by rfl, card_erase_of_mem hz, hU]
    have he : (∑ w ∈ Y, attachments rows univ w) = 4 := by
      calc
        _ = ∑ _ ∈ Y, (2 : Nat) := sum_congr rfl fun a ha => hAttach a ha hB (hHot a ha)
        _ = _ := by simp [hY2]
    rw [he] at hSum
    change (∑ w ∈ W, attachments rows univ w) ≤ 5 at hPrice
    change 2 ≤ b at hb
    omega
  · change (∑ v ∈ V, L.grade v) = 49 at hG
    have hExact : (∑ v ∈ V, L.grade v) + 1 = 10 * V.card := by rw [hG, hW]
    have hHot := warm_exact_positive_tens bounds hP.zeroGrade hz hExact
    have hY3 : Y.card = 3 := by rw [show Y = W.erase 0 by rfl, card_erase_of_mem hz, hU]
    rcases local_outside_side hI with hB | hA
    · have hTwo := all_old_regular_tens_le_two bounds h hAll Y (positive_subset_regular hB) hHot
      omega
    · have hxMiss : (rows x ∩ W).card = 0 := by
        have hh : j ∉ W := fun hm => (mem_insert.mp (hA hm)).elim (mem_erase.mp hj).1
          (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hj))
        rw [hxJ, singleton_inter_of_notMem hh, card_empty]
      have hPrice := (zero_excess_attachment_bound hx1 hRoot hI hE).2 hxMiss
      have hA3 : 3 ≤ ∑ w ∈ Y, attachments rows univ w := by
         calc
           3 = ∑ _ ∈ Y, (1 : Nat) := by simp [hY3]
           _ ≤ _ := sum_le_sum fun a ha => outside_ten_attached bounds (hHot a ha)
      change (∑ w ∈ W, attachments rows univ w) ≤ 4 at hPrice
      change 2 ≤ b at hb
      omega
  · have hjW : j ∈ W := hKeep (hxJ.symm ▸ mem_singleton_self j)
    have hB := regular_of_local_mate hI hj hjW
    have hT : (W.filter fun a => L.grade (outsideVertex a) = 10) ⊆ Y := fun a ha =>
       mem_erase.mpr ⟨fun he => by
         subst a
         have ht := (mem_filter.mp ha).2
         exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt hP.zeroGrade (by decide : 9 < 10))) ht,
        (mem_filter.mp ha).1⟩
    have hCount := all_old_regular_tens_le_two bounds h hAll _
      (hT.trans (positive_subset_regular hB)) (fun a ha => (mem_filter.mp ha).2)
    exact all_old_warm_third_fails bounds h hAll hb hRoot hz hW hI hCount hRaw

theorem all_old_zero_singleton_drop {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex} {x : Old}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hAll : oldSelected S = univ)
    (hLayout : TightRegular rows S (fun v => 7 - spokes v))
    (hb : 2 ≤ attachments rows univ 0) (hb4 : attachments rows univ 0 ≤ 4)
    (ha : (attachedA rows).card ≤ 1) (hx0 : rows x = {0}) : spokes (oldVertex x) ≤ 6 := by
  let L := degreeSixLabel outside rows spokes
  let Q := leftRegular S
  have hA (Y : Finset Outside) (hY : Y ⊆ A)
      (hTen : ∀ j ∈ Y, L.grade (outsideVertex j) = 10) : Y.card ≤ 1 :=
    (card_le_card fun j hj => mem_filter.mpr ⟨hY hj, outside_ten_attached bounds (hTen j hj)⟩).trans ha
  have hx1 : (rows x).card = 1 := by rw [hx0, card_singleton]
  have hP := all_old_warm_profile bounds h hAll hb4
  by_contra! hNo
  have hX7 : spokes (oldVertex x) = 7 := by have := bounds.zeroMark (oldVertex x); omega
  obtain ⟨V, ⟨hz, hRank⟩, _, hI⟩ := warm_singleton_rank ambient bounds hP hx1 hX7
  let U := outsideSelected V
  let Y := U.erase 0
  have hSide := local_outside_side hI
  have hBound (Y' : Finset Outside) (hY' : Y' ⊆ Y)
      (hTen : ∀ j ∈ Y', L.grade (outsideVertex j) = 10) : Y'.card ≤ 2 := by
    rcases hSide with hB | hA'
    · exact all_old_regular_tens_le_two bounds h hAll Y' (hY'.trans (positive_subset_regular hB)) hTen
    · exact (hA Y' (hY'.trans (positive_subset_A hA')) hTen).trans (by decide)
  rcases hRank with ⟨hRoot, hw, hu, _, hg, he⟩ | ⟨hRoot, hw, hu, hg, he⟩ |
    ⟨hRoot, hw, _, _, hRaw⟩
  · change (∑ v ∈ V, L.grade v) = 39 at hg
    have hExact : (∑ v ∈ V, L.grade v) + 1 = 10 * V.card := by rw [hg, hw]
    have hHot := warm_exact_positive_tens bounds hP.zeroGrade hz hExact
    have hY2 : Y.card = 2 := by rw [show Y = U.erase 0 by rfl, card_erase_of_mem hz, hu]
    rcases hSide with hB | hA'
    · have hS : Y ⊆ Q := fun j hj => mem_sdiff.mpr ⟨positive_subset_regular hB hj, fun hu => by
          have hN := chosen_column_empty h hAll hu
          exact (Nat.ne_of_gt (outside_ten_attached bounds (hHot j hj))) hN⟩
      have hCard := card_le_card hS
      have hBal := regular_left_count S
      have hMin := h.twoRegular
      change 2 ≤ (chosenRegular S).card at hMin
      change Q.card + (chosenRegular S).card = 4 at hBal
      have hQ2 : Q.card = 2 := by omega
      have hQeq : Y = Q := eq_of_subset_of_card_le hS (by omega)
      have hF := hLayout.fullCount
      change (univ.filter fun i : Old => 0 < 7 - spokes (oldVertex i)).card = Q.card at hF
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [hF, hQ2]; decide :
        0 < (univ.filter fun i : Old => 0 < 7 - spokes (oldVertex i)).card)
      have hRow : rows i = Q := by
        have hp := (mem_filter.mp hi).2
        rcases hLayout.rowShape i with ⟨hD, _, _⟩ | ⟨_, _, hR⟩
        · omega
        · exact hR
      have hSub : Q ⊆ U := hQeq ▸ erase_subset _ _
      have hh := zero_excess_old_hits x V hx1 hRoot hI he i
      change (rows i ∩ U).card ≤ 1 at hh
      rw [hRow, inter_eq_left.mpr hSub, hQ2] at hh
      omega
    · have hh := hA Y (positive_subset_A hA') hHot
      omega
  · change (∑ v ∈ V, L.grade v) = 49 at hg
    have hExact : (∑ v ∈ V, L.grade v) + 1 = 10 * V.card := by rw [hg, hw]
    have hHot := warm_exact_positive_tens bounds hP.zeroGrade hz hExact
    have hh := hBound Y Subset.rfl hHot
    have hu3 : Y.card = 3 := by rw [show Y = U.erase 0 by rfl, card_erase_of_mem hz, hu]
    omega
  · have hY : (U.filter fun j => L.grade (outsideVertex j) = 10) ⊆ Y := fun j hj =>
       mem_erase.mpr ⟨fun he => by
         subst j
         have ht := (mem_filter.mp hj).2
         exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt hP.zeroGrade (by decide : 9 < 10))) ht,
        (mem_filter.mp hj).1⟩
    have hCount := hBound _ hY (fun j hj => (mem_filter.mp hj).2)
    exact all_old_warm_third_fails bounds h hAll hb hRoot hz hw hI hCount hRaw

theorem no_tight_singleton_zero {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hAll : oldSelected S = univ)
    (hT : TightRegular rows S (fun v => 7 - spokes v))
    (hb : 2 ≤ attachments rows univ 0) (hb4 : attachments rows univ 0 ≤ 4)
    (ha : (attachedA rows).card ≤ 1) : False := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < attachments rows univ 0 by omega)
  have hi0 := (mem_filter.mp hi).2
  have hNo : (0 : Outside) ∉ leftRegular S := fun hj => (mem_erase.mp (mem_sdiff.mp hj).1).1 rfl
  rcases hT.rowShape i with ⟨hd, hw, _⟩ | ⟨_, _, he⟩
  · have he : rows i = {0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi0) (by rw [card_singleton]; exact hw)).symm
    have h6 := all_old_zero_singleton_drop ambient bounds h hAll hT hb hb4 ha he
    omega
  · exact hNo (he ▸ hi0)

theorem no_all_old_zero_omitted {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows (selected false) (fun v => 7 - spokes v)) (hn : RootCoverageCircuit.Witnesses outside rows selected rank)
    (hAll : oldSelected (selected false) = univ) (hMiss : (0 : Outside) ∉ outsideSelected (selected false)) : False := by
  let S := selected false
  let Q := leftRegular S
  let d := fun v => 7 - spokes v
  let F := univ.filter fun i : Old => 0 < d (oldVertex i)
  let b := attachments rows univ 0
  by_cases hb : 2 ≤ b
  · have hT := tight_regular_layout h hAll (fun i j hj he => by
      have h6 := all_old_regular_singleton_drop ambient bounds h hAll hb (mem_sdiff.mp hj).1 he
      omega)
    have hF : F.card = Q.card := hT.fullCount
    have hBal := regular_left_count S
    have hMin := h.twoRegular
    change 2 ≤ (chosenRegular S).card at hMin
    change Q.card + (chosenRegular S).card = 4 at hBal
    have hWidth (i : Old) (hi : i ∉ F) : (rows i).card ≤ 1 := by
      rcases hT.rowShape i with ⟨_, hw, _⟩ | ⟨hd, _, _⟩
      · exact hw
      · exfalso
        apply hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change 0 < d (oldVertex i)
        change d (oldVertex i) = 1 at hd
        omega
    by_cases hQ0 : Q.card = 0
    · have hFE : F = ∅ := card_eq_zero.mp (hF.trans hQ0)
      have hQE : Q = ∅ := card_eq_zero.mp hQ0
      have hEach (i : Old) : (rows i).card ≤ 1 := hWidth i (by rw [hFE]; exact notMem_empty i)
      have hSub (i : Old) : rows i ⊆ insert 0 A := by
        rcases all_old_row_side h hAll i with hB | hA
        · intro j hj
          have hk : j ∈ insert (0 : Outside) Q := hB hj
          rw [hQE, insert_empty_eq] at hk
          exact mem_insert.mpr (Or.inl (mem_singleton.mp hk))
        · exact hA
      by_cases ha : (attachedA rows).card = 1
      · obtain ⟨a, ha'⟩ := card_pos.mp (by omega : 0 < (attachedA rows).card)
        obtain ⟨i, hi⟩ := card_pos.mp (mem_filter.mp ha').2
        have ha0 : a ≠ 0 := fun he => (show (0 : Outside) ∉ A by decide) (he ▸ (mem_filter.mp ha').1)
        have hRow : rows i = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hi).2)
          (by rw [card_singleton]; exact hEach i)).symm
        have hSub0 : (univ.filter fun j : Old => (0 : Outside) ∈ rows j) ⊆ univ.erase i := by
          intro j hj
          refine mem_erase.mpr ⟨fun he => ?_, mem_univ _⟩
          have h0 := (mem_filter.mp hj).2
          rw [he, hRow, mem_singleton] at h0
          exact ha0 h0.symm
        have hb4 := card_le_card hSub0
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hb4
        exact no_tight_singleton_zero ambient bounds h hAll hT hb hb4 ha.le
      · exact no_singleton_root hn hSub hEach hb ha
    · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < F.card by omega)
      have hiD : 0 < d (oldVertex i) := (mem_filter.mp hi).2
      have hQ2 : Q.card = 2 := by
        rcases hT.rowShape i with ⟨hd, _, _⟩ | ⟨_, hQ, _⟩
        · change d (oldVertex i) = 0 at hd
          omega
        · exact hQ
      have hFull (i : Old) (hi : i ∈ F) : rows i = Q := by
        have hiD : 0 < d (oldVertex i) := (mem_filter.mp hi).2
        rcases hT.rowShape i with ⟨hd, _, _⟩ | ⟨_, _, he⟩
        · change d (oldVertex i) = 0 at hd
          omega
        · exact he
      let Z := insert (0 : Outside) A
      have hDis : Disjoint Q Z := by
        apply Finset.disjoint_left.mpr
        intro j hj hZ
        have hReg := (mem_sdiff.mp hj).1
        exact (mem_insert.mp hZ).elim (mem_erase.mp hReg).1
          (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hReg))
      have hThree : (∑ j ∈ Z, attachments rows univ j) ≤ 3 := by
        rw [← attachment_cut]
        have hS := sum_sdiff (f := fun i : Old => (rows i ∩ Z).card) (subset_univ F)
        have hE : (∑ i ∈ F, (rows i ∩ Z).card) = 0 := sum_eq_zero fun i hi => by
          rw [hFull i hi, disjoint_iff_inter_eq_empty.mp hDis, card_empty]
        rw [hE, Nat.add_zero] at hS
        rw [← hS]
        have hC : (univ \ F).card = 3 := by
          rw [card_sdiff_of_subset (subset_univ F), hF, hQ2, card_univ, Fintype.card_fin]
        simpa [hC] using sum_le_sum (s := univ \ F) (fun i hi =>
          (card_le_card (inter_subset_left : rows i ∩ Z ⊆ rows i)).trans (hWidth i (mem_sdiff.mp hi).2))
      change (∑ j ∈ insert 0 A, attachments rows univ j) ≤ 3 at hThree
      rw [sum_insert (by decide : (0 : Outside) ∉ A)] at hThree
      change b + (∑ j ∈ A, attachments rows univ j) ≤ 3 at hThree
      have hAa : (attachedA rows).card ≤ ∑ j ∈ A, attachments rows univ j := by
        calc
          _ = ∑ _ ∈ attachedA rows, (1 : Nat) := by simp
          _ ≤ ∑ j ∈ attachedA rows, attachments rows univ j := sum_le_sum fun _ hj => (mem_filter.mp hj).2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      exact no_tight_singleton_zero ambient bounds h hAll hT hb (by omega) (by omega)
  · exact no_cold_zero_omitted ambient bounds h hAll hMiss (by omega)

end Erdos151.Order67.RootCoverageGroup106
