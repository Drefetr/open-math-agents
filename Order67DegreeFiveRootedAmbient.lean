import Order67ZeroMarkRootGeometry
import Order67RootCoverageAmbient

/-! The rooted model of the actual bare high graph at a degree-five center. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

def degreeFiveOldIndex (i : Fin 5) : Fin 14 := (Fin.castAdd 8 i).castSucc
def degreeFiveOutsideIndex (j : Fin 8) : Fin 14 := (Fin.natAdd 5 j).castSucc

private theorem degreeFiveOldIndex_lt (i : Fin 5) : (degreeFiveOldIndex i).val < 5 := i.isLt

private theorem degreeFiveOutsideIndex_not_lt (j : Fin 8) : ¬ (degreeFiveOutsideIndex j).val < 5 := by
  change ¬ 5 + j.val < 5
  omega

private theorem degree_five_bare_reverse {v w : Fin n} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨z, hzv, hzw⟩ => h.2 ⟨z, hzw, hzv⟩⟩

/-- The induced bare high graph beyond the root and its five old neighbors. -/
def degreeFiveOutsideGraph (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) : SimpleGraph (Fin 8) where
  Adj i j := Bare G (e (degreeFiveOutsideIndex i)) (e (degreeFiveOutsideIndex j))
  symm := ⟨fun _ _ h => degree_five_bare_reverse h⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable instance (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) :
    DecidableRel (degreeFiveOutsideGraph G e).Adj := fun _ _ => Classical.propDecidable _

noncomputable def degreeFiveCrossRows (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n)
    (i : Fin 5) : Finset (Fin 8) := by
  classical
  exact univ.filter fun j => Bare G (e (degreeFiveOldIndex i)) (e (degreeFiveOutsideIndex j))

theorem degree_five_outside_triangle_free (e : Fin 14 ↪ Fin n) :
    ∀ i j k : Fin 8, (degreeFiveOutsideGraph G e).Adj i j →
      (degreeFiveOutsideGraph G e).Adj j k → ¬ (degreeFiveOutsideGraph G e).Adj i k := by
  intro i j k hij hjk hik
  exact hij.2 ⟨e (degreeFiveOutsideIndex k), hik.1.symm, hjk.1.symm⟩

/-- Reconstruct every bare edge from the actual outside graph and cross masks. -/
theorem degree_five_rooted_adj (e : Fin 14 ↪ Fin n)
    (hRoot : ∀ i : Fin 14, Bare G (e 13) (e i) ↔ i.val < 5) (i j : Fin 14) :
    (rootMaskFinGraph (degreeFiveOutsideGraph G e) (degreeFiveCrossRows G e)).Adj i j ↔
      Bare G (e i) (e j) := by
  classical
  let F := rootMaskLabelEquiv 5 8
  have hAtRoot : F.symm none = (13 : Fin 14) := by
    apply F.injective
    rw [F.apply_symm_apply]
    exact (rootMaskLabelEquiv_root 5 8).symm
  have hAtOld (i : Fin 5) : F.symm (some (.inl i)) = degreeFiveOldIndex i := by
    apply F.injective
    simp [F, degreeFiveOldIndex]
  have hAtOutside (j : Fin 8) : F.symm (some (.inr j)) = degreeFiveOutsideIndex j := by
    apply F.injective
    rw [F.apply_symm_apply]
    exact (rootMaskLabelEquiv_outside (old := 5) (outside := 8) j).symm
  obtain ⟨a, rfl⟩ := F.symm.surjective i
  obtain ⟨b, rfl⟩ := F.symm.surjective j
  change (rootMaskGraph (degreeFiveOutsideGraph G e) (degreeFiveCrossRows G e)).Adj
      (F (F.symm a)) (F (F.symm b)) ↔ Bare G (e (F.symm a)) (e (F.symm b))
  rw [F.apply_symm_apply, F.apply_symm_apply]
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp only [hAtRoot, hAtOld, hAtOutside]
  · change False ↔ Bare G (e 13) (e 13)
    simp [Bare]
  · change True ↔ Bare G (e 13) (e (degreeFiveOldIndex _))
    simp [hRoot, degreeFiveOldIndex_lt]
  · change False ↔ Bare G (e 13) (e (degreeFiveOutsideIndex _))
    simp [hRoot, degreeFiveOutsideIndex_not_lt]
  · change True ↔ Bare G (e (degreeFiveOldIndex _)) (e 13)
    exact ⟨fun _ => degree_five_bare_reverse ((hRoot _).mpr (degreeFiveOldIndex_lt _)), fun _ => trivial⟩
  · change False ↔ Bare G (e (degreeFiveOldIndex _)) (e (degreeFiveOldIndex _))
    exact ⟨False.elim, fun h => zero_mark_root_neighbors_independent e 5 hRoot _ _
      (degreeFiveOldIndex_lt _) (degreeFiveOldIndex_lt _) h.1⟩
  · change _ ∈ degreeFiveCrossRows G e _ ↔ _
    simp [degreeFiveCrossRows]
  · change False ↔ Bare G (e (degreeFiveOutsideIndex _)) (e 13)
    exact ⟨False.elim, fun h => degreeFiveOutsideIndex_not_lt _ ((hRoot _).mp (degree_five_bare_reverse h))⟩
  · change _ ∈ degreeFiveCrossRows G e _ ↔ _
    simp only [degreeFiveCrossRows, mem_filter, mem_univ, true_and]
    exact ⟨degree_five_bare_reverse, degree_five_bare_reverse⟩
  · rfl

noncomputable def degreeFiveRootedLabel (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) : DegreeSixLabel :=
  RootCoverageAmbient.degreeSixLabel (degreeFiveOutsideGraph G e) (degreeFiveCrossRows G e)
    (fun i => bareContacts G (univ \ univ.map e) (e i))

/-- Label the high graph through the rooted construction without changing
its physical low vertices or local packing assumptions. -/
theorem degree_five_rooted_ambient (e : Fin 14 ↪ Fin n)
    (hRoot : ∀ i : Fin 14, Bare G (e 13) (e i) ↔ i.val < 5)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    DegreeSixAmbient G e (degreeFiveRootedLabel G e) := by
  classical
  refine ⟨?_, fun _ => rfl, hLow, hMax, hFloors⟩
  intro i j
  change j ∈ (RootCoverageAmbient.degreeSixLabel (degreeFiveOutsideGraph G e) (degreeFiveCrossRows G e)
    (fun i => bareContacts G (univ \ univ.map e) (e i))).neighbors i ↔ Bare G (e i) (e j)
  rw [RootCoverageAmbient.mem_degreeSixLabel_neighbors]
  exact degree_five_rooted_adj e hRoot i j

/-- Obtain the rooted model directly at a physical bare degree-ten center. -/
theorem degree_five_rooted_ambient_exists
    (H : Finset (Fin n)) (hH : H.card = 14) {x : Fin n} (hx : x ∈ H)
    (hTen : bareDegree G x = 10) (hHigh : bareContacts G H x ≤ 5)
    (hSpokes : bareContacts G (univ \ H) x ≤ 5)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    ∃ e : Fin 14 ↪ Fin n, univ.map e = H ∧ e 13 = x ∧
      DegreeSixAmbient G e (degreeFiveRootedLabel G e) ∧ (degreeFiveRootedLabel G e).grade 13 = 10 := by
  obtain ⟨e, hMap, hRoot, _, hGeometry⟩ := zero_mark_degree_five_root_label H hH hx hTen hHigh hSpokes
  have hAmbient := degree_five_rooted_ambient e hGeometry
    (fun z hz => hLow z (hMap ▸ hz)) hMax hFloors
  exact ⟨e, hMap, hRoot, hAmbient, (hAmbient.labelGrade 13).symm.trans (hRoot.symm ▸ hTen)⟩

theorem DegreeSixAmbient.high_degree_eq {L : DegreeSixLabel} {e : Fin 14 ↪ Fin n}
    (h : DegreeSixAmbient G e L) (i : Fin 14) :
    (L.neighbors i).card = bareContacts G (univ.map e) (e i) := by
  simpa only [univ_inter] using (bareContacts_map_high_labels e L.neighbors h.bare univ i).symm

/-- Every outside degree is bounded by the corresponding physical bare high degree. -/
theorem degree_five_outside_degree_le (e : Fin 14 ↪ Fin n) (j : Fin 8) :
    (univ.filter ((degreeFiveOutsideGraph G e).Adj j)).card ≤
      bareContacts G (univ.map e) (e (degreeFiveOutsideIndex j)) := by
  classical
  let f : Fin 8 ↪ Fin n := ⟨fun k => e (degreeFiveOutsideIndex k), by
    intro a b hab
    have hVal := congrArg Fin.val (e.injective hab)
    change 5 + a.val = 5 + b.val at hVal
    exact Fin.ext (by omega)⟩
  let S := univ.filter ((degreeFiveOutsideGraph G e).Adj j)
  have hSub : S.map f ⊆ (univ.map e).filter (Bare G (e (degreeFiveOutsideIndex j))) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_map.mpr ⟨degreeFiveOutsideIndex k, mem_univ _, rfl⟩, (mem_filter.mp hk).2⟩
  simpa only [card_map, S, bareContacts] using card_le_card hSub

end Erdos151.Order67
