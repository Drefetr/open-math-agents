import Order67ThirteenHighTwelveNoEightSixAPathSharedExternal

/-! The three-vertex path on six A highs is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_six_a_path_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let I := sixAIsolates G H
  let W := sixAIsolateSpokes G H
  let C := (H \ A) \ W
  have hPack := rank_twelve_no_eight_six_a_path_isolate_spokes c hH hAlpha hSpokes hA6 ha hb hd hab hbd had
  obtain ⟨q, hqOut, hqW, haq, hdq⟩ := rank_twelve_no_eight_six_a_path_shared_external_high
    c hH hAlpha hSpokes hA6 ha hb hd hab hbd had
  have hCq : q ∈ C := mem_sdiff.mpr ⟨hqOut, hqW⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hOutside : (H \ A).card = 7 := by
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 6 at hA6
    omega
  have hC1 : C.card = 1 := by
    change ((H \ A) \ W).card = 1
    rw [card_sdiff_of_subset hPack.2.1, hOutside, hPack.1]
  have hCeq : C = {q} := by
    have hSub : ({q} : Finset (Fin 67)) ⊆ C := by simp [hCq]
    exact (eq_of_subset_of_card_le hSub (by simp [hC1])).symm
  have haType := (mem_filter.mp ha).2
  have habBare := rank_twelve_nine_seven_pure c hH hAlpha hSpokes (mem_filter.mp ha).1 haType.1 haType.2 b hab
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes (mem_filter.mp ha).1 haType.1 haType.2
  let O := A \ J
  let X := A ∩ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    (mem_filter.mp ha).1 hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z
    simp [X, A, and_assoc, and_left_comm, and_comm]
  rw [hEq] at hFour
  have hParts := card_sdiff_add_card_inter A J
  change O.card + X.card = A.card at hParts
  change A.card = 6 at hA6
  have hO2 : O.card ≤ 2 := by omega
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hbJ : b ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, habBare⟩, (mem_filter.mp hb).1⟩)
  have hdJ : d ∉ J := fun hdJ => (hJ hbJ hdJ hbd.ne) hbd
  have hPairSub : ({a,d} : Finset (Fin 67)) ⊆ O := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact mem_sdiff.mpr ⟨ha, haJ⟩
    . exact mem_sdiff.mpr ⟨hd, hdJ⟩
  have hPair2 : ({a,d} : Finset (Fin 67)).card = 2 := by simp [had]
  have hOeq : O = {a,d} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hIsoJ : I ⊆ J := by
    intro x hx
    have hxA := (mem_filter.mp hx).1
    have hxIso := (mem_filter.mp hx).2
    have hxa : x ≠ a := by intro he; subst x; exact (hxIso b hb) hab
    have hxd : x ≠ d := by intro he; subst x; exact (hxIso b hb) hbd.symm
    by_contra hxJ
    have hxO : x ∈ O := mem_sdiff.mpr ⟨hxA, hxJ⟩
    rw [hOeq] at hxO
    simp only [mem_insert, mem_singleton] at hxO
    rcases hxO with he | he
    . exact hxa he
    . exact hxd he
  have hWnot : Disjoint W J := by
    apply Finset.disjoint_left.mpr
    intro z hzW hzJ
    obtain ⟨x, hxI, hzF⟩ := mem_biUnion.mp hzW
    have hxJ := hIsoJ hxI
    have hxz := (mem_filter.mp (mem_inter.mp hzF).1).2
    exact (hJ hxJ hzJ hxz.1.ne) hxz.1
  have hSelected : J ∩ H ⊆ insert q (A \ {a,d}) := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . have hxNot : x ∉ ({a,d} : Finset (Fin 67)) := by
        intro hxPair
        have hxO : x ∈ O := hOeq.symm ▸ hxPair
        exact (mem_sdiff.mp hxO).2 hxJ
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxA, hxNot⟩)
    . have hxW : x ∉ W := fun hxW => (Finset.disjoint_left.mp hWnot hxW) hxJ
      have hxC : x ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH, hxA⟩, hxW⟩
      rw [hCeq] at hxC
      exact mem_insert.mpr (Or.inl (mem_singleton.mp hxC))
  have hOutsideA : (A \ {a,d}).card = 4 := by
    rw [card_sdiff_of_subset (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption), hPair2, hA6]
  have hc := card_le_card hSelected
  have hins := card_insert_le q (A \ {a,d})
  omega

#print axioms rank_twelve_no_eight_six_a_path_impossible
end Erdos151.Order67
