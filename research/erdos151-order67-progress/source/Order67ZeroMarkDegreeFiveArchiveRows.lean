import Order67SoleIsolateDegreeSixAmbient

/-! Exact terminal menus for three sources in the first archived zero-mark degree-five case. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The typed high graph for archive case `360b36b6`. -/
def zeroMarkH5ArchiveLabel : DegreeSixLabel where
  mask x := #[8224, 8224, 8256, 8320, 8448, 3, 516, 1032, 2064, 4160, 4224, 4352, 3584, 31][x.val]?.getD 0
  spokes x := #[7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 5][x.val]?.getD 0

def zeroMarkH5ArchiveS : Finset (Fin 14) := {5, 6, 7, 8, 12, 13}
def zeroMarkH5ArchiveS0 : Finset (Fin 14) := {0, 1, 6, 7, 8, 12}
def zeroMarkH5ArchiveT : Finset (Fin 14) := {0, 1, 2, 3, 4, 9, 10, 11}

/-- Each entry records the number of ordinary enlargements and the high support. -/
def zeroMarkH5ArchiveMenu (x : Fin 14) : List (Nat × Finset (Fin 14)) :=
  if x = 0 then [(2, zeroMarkH5ArchiveS)]
  else if x = 5 then [(2, zeroMarkH5ArchiveS0), (3, zeroMarkH5ArchiveT)]
  else if x = 10 then [(2, zeroMarkH5ArchiveS), (2, zeroMarkH5ArchiveS0)]
  else []

private def archiveSupports : List (Fin 14) → List (Finset (Fin 14))
  | [] => [∅]
  | v :: tail =>
    let rest := archiveSupports tail
    rest ++ ((rest.filter fun S => decide (Disjoint S (zeroMarkH5ArchiveLabel.neighbors v))).map
      (insert v))

private theorem mem_archiveSupports (vertices : List (Fin 14))
    {S : Finset (Fin 14)} (hSub : ∀ v ∈ S, v ∈ vertices)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5ArchiveLabel.neighbors i) :
    S ∈ archiveSupports vertices := by
  induction vertices generalizing S with
  | nil =>
    have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      simpa using hSub v hv
    simp [archiveSupports, hEmpty]
  | cons v tail ih =>
    rw [archiveSupports, List.mem_append]
    by_cases hv : v ∈ S
    · have hSubErase (j : Fin 14) (hj : j ∈ S.erase v) : j ∈ tail :=
        (List.mem_cons.mp (hSub j (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
      have hIndErase (i : Fin 14) (hi : i ∈ S.erase v) (j : Fin 14) (hj : j ∈ S.erase v) :
          j ∉ zeroMarkH5ArchiveLabel.neighbors i :=
        hInd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      have hDis : Disjoint (S.erase v) (zeroMarkH5ArchiveLabel.neighbors v) :=
        Finset.disjoint_left.mpr fun j hj => hInd v hv j (mem_of_mem_erase hj)
      exact Or.inr (List.mem_map.mpr ⟨S.erase v,
        List.mem_filter.mpr ⟨ih hSubErase hIndErase, decide_eq_true hDis⟩, insert_erase hv⟩)
    · exact Or.inl (ih (fun j hj => (List.mem_cons.mp (hSub j hj)).resolve_left
        (fun he => hv (he ▸ hj))) hInd)

private def archiveRowArithmetic (x : Fin 14) (m : Nat) (S : Finset (Fin 14)) : Prop :=
  let L := zeroMarkH5ArchiveLabel
  let p := L.crossings x S
  2 ≤ p + m ∧ S.card ≤ p + 2 * m ∧
    degreeSixFloor m + (9 - m - 2) + L.excess x S ≤
      5 * (9 + m - S.card) + ∑ v ∈ S, L.grade v ∧
    degreeSixFloor m + (9 - m - p) + (∑ v ∈ S, (8 - L.spokes v)) + L.shortage x S ≤
      5 * (9 + m) + 28 + S.card

private instance (x : Fin 14) (m : Nat) (S : Finset (Fin 14)) :
    Decidable (archiveRowArithmetic x m S) := by
  unfold archiveRowArithmetic
  infer_instance

private def archiveRowCheck (x : Fin 14) : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun m =>
    (archiveSupports ((List.finRange 14).filter (· != x))).all fun S =>
      decide (archiveRowArithmetic x m S → (m, S) ∈ zeroMarkH5ArchiveMenu x)

private theorem archiveRowCheck_sound {x : Fin 14} {m : Nat} {S : Finset (Fin 14)}
    (hCheck : archiveRowCheck x = true)
    (h : DegreeSixRowCandidate zeroMarkH5ArchiveLabel x m S) :
    (m, S) ∈ zeroMarkH5ArchiveMenu x := by
  have hm : m ∈ ([0, 1, 2, 3] : List Nat) := by
    have := h.moves
    simp
    omega
  have hS : S ∈ archiveSupports ((List.finRange 14).filter (· != x)) :=
    mem_archiveSupports _ (fun v hv => by
      have hNe : v ≠ x := fun he => h.center_omitted (he ▸ hv)
      simp [hNe]) h.independent
  have hChecked := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hS
  exact (of_decide_eq_true hChecked) ⟨h.retains, h.width, h.raw, h.marked⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem zero_mark_h5_archive_source0_row {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5ArchiveLabel 0 m S) :
    (m, S) ∈ zeroMarkH5ArchiveMenu 0 :=
  archiveRowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem zero_mark_h5_archive_source5_row {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5ArchiveLabel 5 m S) :
    (m, S) ∈ zeroMarkH5ArchiveMenu 5 :=
  archiveRowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem zero_mark_h5_archive_source10_row {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5ArchiveLabel 10 m S) :
    (m, S) ∈ zeroMarkH5ArchiveMenu 10 :=
  archiveRowCheck_sound (by decide +kernel) h

theorem zero_mark_h5_archive_menu_saturated :
    ∀ x, ∀ r ∈ zeroMarkH5ArchiveMenu x,
      zeroMarkH5ArchiveLabel.neighbors x ⊆ r.2 ∧
      r.2.card = (zeroMarkH5ArchiveLabel.neighbors x).card + 2 * r.1 := by
  decide +kernel

theorem zero_mark_h5_archive_support_grades :
    (∑ v ∈ zeroMarkH5ArchiveS, zeroMarkH5ArchiveLabel.grade v) = 55 ∧
    (∑ v ∈ zeroMarkH5ArchiveS0, zeroMarkH5ArchiveLabel.grade v) = 54 ∧
    (∑ v ∈ zeroMarkH5ArchiveT, zeroMarkH5ArchiveLabel.grade v) = 72 := by
  decide +kernel

theorem zero_mark_h5_archive_high_excess :
    zeroMarkH5ArchiveLabel.excess 0 zeroMarkH5ArchiveS = 0 ∧
    zeroMarkH5ArchiveLabel.excess 5 zeroMarkH5ArchiveS0 = 0 ∧
    zeroMarkH5ArchiveLabel.excess 5 zeroMarkH5ArchiveT = 4 ∧
    zeroMarkH5ArchiveLabel.excess 10 zeroMarkH5ArchiveS = 0 ∧
    zeroMarkH5ArchiveLabel.excess 10 zeroMarkH5ArchiveS0 = 0 := by
  decide +kernel

theorem zero_mark_h5_archive_source10_crossings :
    ∀ y ∈ (univ \ zeroMarkH5ArchiveS).erase 10,
      zeroMarkH5ArchiveLabel.crossings y zeroMarkH5ArchiveS = 2 := by
  decide +kernel

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- The ambient graph supplies a saturated terminal from each checked menu. -/
theorem zero_mark_h5_archive_exists_terminal
    (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) (x : Fin 14)
    (hx : x = 0 ∨ x = 5 ∨ x = 10) :
    ∃ (K : Finset (Fin n)) (m : Nat), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m ∧
      (m, highLabels e K) ∈ zeroMarkH5ArchiveMenu x ∧
      zeroMarkH5ArchiveLabel.neighbors x ⊆ highLabels e K ∧
      (highLabels e K).card = (zeroMarkH5ArchiveLabel.neighbors x).card + 2 * m := by
  have hNine : zeroMarkH5ArchiveLabel.grade x = 9 := by
    rcases hx with rfl | rfl | rfl <;> decide
  have hTwo : (zeroMarkH5ArchiveLabel.neighbors x).card = 2 := by
    rcases hx with rfl | rfl | rfl <;> decide
  have hSpokes : ∀ i, zeroMarkH5ArchiveLabel.spokes i ≤ 8 := by decide
  obtain ⟨K, m, hInd, hLocal, hChain, hRow⟩ := degreeSix_exists_terminal h x hNine hTwo hSpokes
  have hMenu : (m, highLabels e K) ∈ zeroMarkH5ArchiveMenu x := by
    rcases hx with rfl | rfl | rfl
    · exact zero_mark_h5_archive_source0_row hRow
    · exact zero_mark_h5_archive_source5_row hRow
    · exact zero_mark_h5_archive_source10_row hRow
  exact ⟨K, m, hInd, hLocal, hChain, hMenu, zero_mark_h5_archive_menu_saturated _ _ hMenu⟩

end Erdos151.Order67
