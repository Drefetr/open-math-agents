import Order67ThirteenHighTwelveTwoMarkOutsideDegree

/-! Exact old/new/outside high incidence for a saturated two-mark terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_terminal_old_new_incidence
    (hH : H.card = 13) (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxJ : x ∉ e.J) (hm : e.marks.card = 2) (hM : e.marks ⊆ e.J) (hWidth : e.width = 8)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ y ∈ (e.J ∩ H) \ e.marks, bareDegree G y = 9 ∧ spokes G H y = 7)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) :
    let O := bareRow G x ∩ H
    let T := (e.J ∩ H) \ e.marks
    let Z := T \ O
    let Y := (H \ e.J).erase x
    O.card = 4 ∧ T.card = 6 ∧ Z.card = 2 ∧ Y.card = 4 ∧ O ⊆ T ∧
      (∀ a ∈ O, bareContacts G Y a = 1) ∧
      (∀ z ∈ Z, bareContacts G Y z = 2) ∧
      (∀ y ∈ Y, bareContacts G T y = 2) := by
  intro O T Z Y
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨t,hbt,hat⟩ => h.2 ⟨t,hat,hbt⟩⟩
  have hO4 : O.card = 4 := by
    obtain ⟨hc,_⟩ := bare_row_cut (G := G) (H := H) x
    change O.card + spokes G H x = bareDegree G x at hc
    omega
  have hOU : Disjoint O e.marks := Finset.disjoint_left.mpr fun y hyO hyM => by
    have hyH := (mem_inter.mp hyO).2
    have hy8 := (mem_filter.mp hyM).2
    have hxy := (mem_filter.mp (mem_inter.mp hyO).1).2
    have hPos : 0 < bareContacts G H y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,hSymm hxy⟩⟩
    have hZero := hIso y hyH hy8
    omega
  have hOT : O ⊆ T := by
    intro y hyO
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep hyO,(mem_inter.mp hyO).2⟩,?_⟩
    exact fun h => (Finset.disjoint_left.mp hOU) hyO h
  have hMarkS : e.marks ⊆ e.J ∩ H := by
    intro y hy
    exact mem_inter.mpr ⟨hM hy,(mem_filter.mp hy).1⟩
  have hT6 : T.card = 6 := by
    change ((e.J ∩ H) \ e.marks).card = 6
    rw [card_sdiff_of_subset hMarkS]
    change e.width - e.marks.card = 6
    omega
  have hZ2 : Z.card = 2 := by
    change (T \ O).card = 2
    rw [card_sdiff_of_subset hOT,hT6,hO4]
  have hY4 : Y.card = 4 := (two_mark_outside_high_degree_le_five hH e hxH hxJ hWidth hKeep hCols).1
  have hxOut : x ∉ e.J := hxJ
  have hOutPart : H \ e.J = insert x Y := by
    ext y
    simp only [Y,mem_sdiff,mem_insert,mem_erase]
    by_cases hyx : y = x
    · subst y; simp [hxH,hxJ]
    · simp [hyx]
  have hxY : x ∉ Y := by simp [Y]
  have hYH : Y ⊆ H := (erase_subset _ _).trans sdiff_subset
  have hSInd {a b : Fin 67} (ha : a ∈ e.J) (hb : b ∈ e.J) : ¬ Bare G a b :=
    fun h => e.independent ha hb h.1.ne h.1
  have hOld (a : Fin 67) (ha : a ∈ O) : bareContacts G Y a = 1 := by
    have haT := hOT ha
    obtain ⟨ha9,ha7⟩ := hQ a haT
    have haJ := hKeep ha
    have hax := hSymm ((mem_filter.mp (mem_inter.mp ha).1).2)
    have haHigh : bareContacts G H a = 2 := by
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) a
      rw [he] at hc
      omega
    have hEq : H.filter (Bare G a) = insert x (Y.filter (Bare G a)) := by
      ext y
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hyH,hay⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · have hyJ : y ∉ e.J := fun h => hSInd haJ h hay
          exact Or.inr ⟨mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩,hay⟩
      · rintro (rfl | ⟨hyY,hay⟩)
        · exact ⟨hxH,hax⟩
        · exact ⟨hYH hyY,hay⟩
    have hh : x ∉ Y.filter (Bare G a) := fun h => hxY (mem_filter.mp h).1
    change (H.filter (Bare G a)).card = 2 at haHigh
    rw [hEq,card_insert_of_notMem hh] at haHigh
    change bareContacts G Y a + 1 = 2 at haHigh
    omega
  have hNew (z : Fin 67) (hz : z ∈ Z) : bareContacts G Y z = 2 := by
    have hzT := (mem_sdiff.mp hz).1
    have hzO := (mem_sdiff.mp hz).2
    obtain ⟨hz9,hz7⟩ := hQ z hzT
    have hzJ := (mem_inter.mp (mem_sdiff.mp hzT).1).1
    have hzH := (mem_inter.mp (mem_sdiff.mp hzT).1).2
    have hzx : ¬ Bare G z x := by
      intro h
      exact hzO (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm h⟩,hzH⟩)
    have hzHigh : bareContacts G H z = 2 := by
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) z
      rw [he] at hc
      omega
    have hEq : H.filter (Bare G z) = Y.filter (Bare G z) := by
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨haH,hza⟩
        have haJ : a ∉ e.J := fun h => hSInd hzJ h hza
        have hax : a ≠ x := fun he => hzx (he ▸ hza)
        exact ⟨mem_erase.mpr ⟨hax,mem_sdiff.mpr ⟨haH,haJ⟩⟩,hza⟩
      · rintro ⟨haY,hza⟩
        exact ⟨hYH haY,hza⟩
    change (H.filter (Bare G z)).card = 2 at hzHigh
    rw [hEq] at hzHigh
    exact hzHigh
  have hOutside (y : Fin 67) (hy : y ∈ Y) : bareContacts G T y = 2 := by
    have hEq : (e.J ∩ H).filter (Bare G y) = T.filter (Bare G y) := by
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨haS,hya⟩
        have haM : a ∉ e.marks := by
          intro haM
          have hZero := hIso a (mem_inter.mp haS).2 (mem_filter.mp haM).2
          have hPos : 0 < bareContacts G H a := card_pos.mpr
            ⟨y,mem_filter.mpr ⟨hYH hy,hSymm hya⟩⟩
          omega
        exact ⟨mem_sdiff.mpr ⟨haS,haM⟩,hya⟩
      · rintro ⟨haT,hya⟩
        exact ⟨(mem_sdiff.mp haT).1,hya⟩
    have hh := hCols y hy
    change ((e.J ∩ H).filter (Bare G y)).card = 2 at hh
    rw [hEq] at hh
    exact hh
  exact ⟨hO4,hT6,hZ2,hY4,hOT,hOld,hNew,hOutside⟩

#print axioms two_mark_terminal_old_new_incidence
end Erdos151.Order67.AfterIsolation
