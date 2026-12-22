import Order67TenHighThirteenSupport

/-! Pair avoidance and width seven force a star or an independent high graph. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem exists_nonbare_pair {A : Finset (Fin 67)} (hSize : 3 ≤ A.card) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ¬ Bare G u v := by
  by_contra! hAll
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hvE : v ∈ A.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have hCard : ((A.erase u).erase v).card = A.card - 1 - 1 := by
    rw [card_erase_of_mem hvE, card_erase_of_mem hu]
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((A.erase u).erase v).card by omega)
  have hwA := mem_of_mem_erase (mem_of_mem_erase hw)
  have hwu := ne_of_mem_erase (mem_of_mem_erase hw)
  have hwv := ne_of_mem_erase hw
  exact (hAll u hu v hv huv).2 ⟨w, (hAll w hwA u hu hwu).1, (hAll w hwA v hv hwv).1⟩

open Classical in
private theorem Context.protected_high_set_impossible (c : Context G H)
    (hWidth : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → 7 ≤ (I ∩ H).card)
    (hAvoid : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ Bare G u v →
      ∃ I ⊆ univ \ {u, v}, G.IsIndepSet I ∧ I.card = 9)
    {P : Finset (Fin 67)} (hPH : P ⊆ H) (hSmall : P.card ≤ 4)
    (hProtect : ∀ A ⊆ P, G.IsIndepSet A → A.card + 2 ≤ P.card) : False := by
  have hRest := card_sdiff_add_card_eq_card hPH
  rw [c.ten] at hRest
  obtain ⟨u, hu, v, hv, huv, hNonbare⟩ :=
    exists_nonbare_pair (G := G) (A := H \ P) (by omega)
  obtain ⟨I, hIOut, hI, hI9⟩ := hAvoid u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv hNonbare
  have hOmit := c.high_partition I
  have hSelect := hWidth I hI hI9
  have hMissing := hProtect (I ∩ P) inter_subset_right (hI.mono (coe_subset.mpr inter_subset_left))
  have hCut := card_sdiff_add_card_inter P I
  rw [inter_comm P I] at hCut
  let D : Finset (Fin 67) := {u, v}
  have hD2 : D.card = 2 := by simp [D, huv]
  have hDis : Disjoint D (P \ I) := disjoint_left.mpr (by
    intro x hxD hxP
    rcases mem_insert.mp hxD with rfl | hxD
    · exact (mem_sdiff.mp hu).2 (mem_sdiff.mp hxP).1
    · rw [mem_singleton.mp hxD] at hxP
      exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hxP).1)
  have hDSub : D ⊆ H \ I := by
    intro x hxD
    refine mem_sdiff.mpr ⟨?_, fun hxI => (mem_sdiff.mp (hIOut hxI)).2 hxD⟩
    rcases mem_insert.mp hxD with rfl | hxD
    · exact (mem_sdiff.mp hu).1
    · exact (mem_singleton.mp hxD).symm ▸ (mem_sdiff.mp hv).1
  have hPSub : P \ I ⊆ H \ I := fun x hx =>
    mem_sdiff.mpr ⟨hPH (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hCount := card_le_card (union_subset hDSub hPSub)
  rw [card_union_of_disjoint hDis, hD2] at hCount
  omega

open Classical in
private theorem indep_inter_edge_card_le_one {I : Finset (Fin 67)} {u v : Fin 67}
    (hI : G.IsIndepSet I) (huv : G.Adj u v) : (I ∩ {u, v}).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxI, hxPair⟩ := mem_inter.mp hx
  obtain ⟨hyI, hyPair⟩ := mem_inter.mp hy
  simp only [mem_insert, mem_singleton] at hxPair hyPair
  rcases hxPair with rfl | rfl <;> rcases hyPair with rfl | rfl
  · rfl
  · exact (hI hxI hyI huv.ne huv).elim
  · exact (hI hxI hyI huv.ne.symm huv.symm).elim
  · rfl

open Classical in
/-- Seven independent highs after each nonbare pair deletion force the
ordinary high graph to be independent or have a single edge cover vertex. -/
theorem Context.six_grade_high_erase_independent (c : Context G H)
    (hWidth : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → 7 ≤ (I ∩ H).card)
    (hAvoid : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ Bare G u v →
      ∃ I ⊆ univ \ {u, v}, G.IsIndepSet I ∧ I.card = 9) :
    ∃ p ∈ H, G.IsIndepSet (H.erase p : Finset (Fin 67)) := by
  have hNoTriangle {a b d : Fin 67} (ha : a ∈ H) (hb : b ∈ H) (hd : d ∈ H)
      (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False := by
    let P : Finset (Fin 67) := {a, b, d}
    have hP : P ⊆ H := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
    have hP3 : P.card = 3 := by simp [P, hab.ne, had.ne, hbd.ne]
    have hClique : G.IsClique (P : Set (Fin 67)) := by
      intro x hx y hy hxy
      simp only [P, mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact had | exact hbd |
        exact hab.symm | exact had.symm | exact hbd.symm
    refine c.protected_high_set_impossible hWidth hAvoid hP (by omega) ?_
    intro A hAP hA
    have hA1 : A.card ≤ 1 := card_le_one.mpr (by
      intro x hx y hy
      by_contra hne
      exact hA hx hy hne (hClique (hAP hx) (hAP hy) hne))
    omega
  have hMeet {a b d e : Fin 67} (ha : a ∈ H) (hb : b ∈ H) (hd : d ∈ H) (he : e ∈ H)
      (hab : G.Adj a b) (hde : G.Adj d e) : a = d ∨ a = e ∨ b = d ∨ b = e := by
    by_contra! hSep
    let A : Finset (Fin 67) := {a, b}
    let B : Finset (Fin 67) := {d, e}
    let P := A ∪ B
    have hA : A ⊆ H := insert_subset ha (singleton_subset_iff.mpr hb)
    have hB : B ⊆ H := insert_subset hd (singleton_subset_iff.mpr he)
    have hDis : Disjoint A B := disjoint_left.mpr (by
      intro x hxA hxB
      simp only [A, B, mem_insert, mem_singleton] at hxA hxB
      rcases hxA with rfl | rfl <;> rcases hxB with h | h
      · exact hSep.1 h
      · exact hSep.2.1 h
      · exact hSep.2.2.1 h
      · exact hSep.2.2.2 h)
    have hP4 : P.card = 4 := by rw [card_union_of_disjoint hDis]; simp [A, B, hab.ne, hde.ne]
    refine c.protected_high_set_impossible hWidth hAvoid (P := P) (union_subset hA hB) (by omega) ?_
    intro I hIP hI
    have hA1 := indep_inter_edge_card_le_one hI hab
    have hB1 := indep_inter_edge_card_le_one hI hde
    have hSplit : I = (I ∩ A) ∪ (I ∩ B) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hIP]
    have hParts := card_union_le (I ∩ A) (I ∩ B)
    rw [← hSplit] at hParts
    change (I ∩ A).card ≤ 1 at hA1
    change (I ∩ B).card ≤ 1 at hB1
    omega
  by_cases hInd : G.IsIndepSet H
  · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < H.card by rw [c.ten]; decide)
    exact ⟨p, hp, hInd.mono (coe_subset.mpr (erase_subset _ _))⟩
  · obtain ⟨p, hp, v, hv, hpv⟩ : ∃ p ∈ H, ∃ v ∈ H, G.Adj p v := by
      by_contra! hNone
      exact hInd (fun p hp v hv _ => hNone p hp v hv)
    by_cases hStar : G.IsIndepSet (H.erase p : Finset (Fin 67))
    · exact ⟨p, hp, hStar⟩
    · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ H.erase p, ∃ b ∈ H.erase p, G.Adj a b := by
        by_contra! hNone
        exact hStar (fun a ha b hb _ => hNone a ha b hb)
      have hEnd : v = a ∨ v = b := by
        rcases hMeet hp hv (mem_of_mem_erase ha) (mem_of_mem_erase hb) hpv hab with h | h | h | h
        · exact ((ne_of_mem_erase ha) h.symm).elim
        · exact ((ne_of_mem_erase hb) h.symm).elim
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨w, hw, hwp, hvw⟩ : ∃ w ∈ H, w ≠ p ∧ G.Adj v w := by
        rcases hEnd with rfl | rfl
        · exact ⟨b, mem_of_mem_erase hb, ne_of_mem_erase hb, hab⟩
        · exact ⟨a, mem_of_mem_erase ha, ne_of_mem_erase ha, hab.symm⟩
      refine ⟨v, hv, ?_⟩
      intro x hx y hy _ hxy
      have hEndP : x = p ∨ y = p := by
        rcases hMeet (mem_of_mem_erase hx) (mem_of_mem_erase hy) hp hv hxy hpv with h | h | h | h
        · exact Or.inl h
        · exact ((ne_of_mem_erase hx) h).elim
        · exact Or.inr h
        · exact ((ne_of_mem_erase hy) h).elim
      have hEndW : x = w ∨ y = w := by
        rcases hMeet (mem_of_mem_erase hx) (mem_of_mem_erase hy) hv hw hxy hvw with h | h | h | h
        · exact ((ne_of_mem_erase hx) h).elim
        · exact Or.inl h
        · exact ((ne_of_mem_erase hy) h).elim
        · exact Or.inr h
      have hPW : G.Adj p w := by
        rcases hEndP with hxP | hyP <;> rcases hEndW with hxW | hyW
        · exact (hwp (hxW.symm.trans hxP)).elim
        · simpa only [hxP, hyW] using hxy
        · simpa only [hyP, hxW] using hxy.symm
        · exact (hwp (hyW.symm.trans hyP)).elim
      exact hNoTriangle hp hv hw hpv hPW hvw

#print axioms Context.six_grade_high_erase_independent

end
end Erdos151.Order67.TenHighThirteen
