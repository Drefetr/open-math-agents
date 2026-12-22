import Order67ThirteenHighThirteenPSevenOneEdge

/-!
# Structural reduction for the path `P3` plus four isolates at seven `P` highs

This module isolates the combinatorial skeleton of the source proof
(lines 8101--8136): the path `a-v-b` with four isolates, the selected-`P`
dichotomy at an isolate terminal, the twin pairing of the remaining isolates,
and the `R,R` classification of the twin exterior pairs.

An isolate terminal either selects the centre `v` (a "first-kind" terminal, which
then omits both endpoints and selects the other three isolates) or omits `v`
(a "second-kind" terminal, which then selects both endpoints, omits one other
isolate `j`, and forces `H.filter (Bare G j) = H.filter (Bare G u)`).
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- The concrete path `a-v-b` plus isolated vertices structure on `P`. -/
structure PathThreeConfig (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (a b v : Fin 67) : Prop where
  aP : a ∈ eightTenHighs G H
  bP : b ∈ eightTenHighs G H
  vP : v ∈ eightTenHighs G H
  av : a ≠ v
  vb : v ≠ b
  ab : a ≠ b
  edges : ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H,
    Bare G x y ↔ (x = a ∧ y = v) ∨ (x = v ∧ y = a) ∨
      (x = v ∧ y = b) ∨ (x = b ∧ y = v)

variable {a b v : Fin 67}

/-- The four isolates of the path configuration. -/
noncomputable def pathIsolates (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (a b v : Fin 67) : Finset (Fin 67) :=
  eightTenHighs G H \ {a, b, v}

theorem pathIsolates_card (C : PathThreeConfig G H a b v)
    (hp7 : (eightTenHighs G H).card = 7) : (pathIsolates G H a b v).card = 4 := by
  classical
  have hsub : ({a, b, v} : Finset (Fin 67)) ⊆ eightTenHighs G H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact C.aP
    rcases mem_insert.mp hx with rfl | hx
    · exact C.bP
    exact mem_singleton.mp hx ▸ C.vP
  have hcard3 : ({a, b, v} : Finset (Fin 67)).card = 3 := by
    have habv : a ∉ (insert b {v} : Finset (Fin 67)) := by
      simp [C.ab, C.av]
    have hbv : b ∉ ({v} : Finset (Fin 67)) := by
      simp [Ne.symm C.vb]
    rw [card_insert_of_notMem habv, card_insert_of_notMem hbv, card_singleton]
  unfold pathIsolates
  rw [card_sdiff_of_subset hsub, hp7, hcard3]

open Classical in
/-- The `P`-neighbours of an endpoint of the path are exactly the previous
neighbour. -/
theorem path_endpoint_P_filter (C : PathThreeConfig G H a b v) :
    (eightTenHighs G H).filter (Bare G a) = {v} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hax⟩ := mem_filter.mp hx
    rcases (C.edges a C.aP x hxP).mp hax with ⟨-, rfl⟩ | ⟨hav, -⟩ | ⟨hav, -⟩ | ⟨hab, -⟩
    · simp
    · exact absurd hav C.av
    · exact absurd hav C.av
    · exact absurd hab C.ab
  · intro hx
    have hxv : x = v := mem_singleton.mp hx
    rw [hxv]
    exact mem_filter.mpr ⟨C.vP, (C.edges a C.aP v C.vP).mpr (Or.inl ⟨rfl, rfl⟩)⟩

open Classical in
/-- The `P`-neighbours of the centre are exactly the two endpoints. -/
theorem path_center_P_filter (C : PathThreeConfig G H a b v) :
    (eightTenHighs G H).filter (Bare G v) = {a, b} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hvx⟩ := mem_filter.mp hx
    rcases (C.edges v C.vP x hxP).mp hvx with ⟨hva, -⟩ | ⟨-, hxa⟩ | ⟨-, hxb⟩ | ⟨hvb, -⟩
    · exact absurd hva.symm C.av
    · rw [hxa]; simp
    · rw [hxb]; simp
    · exact absurd hvb C.vb
  · intro hx
    rcases mem_insert.mp hx with hxa | hxb
    · rw [hxa]
      exact mem_filter.mpr ⟨C.aP,
        (C.edges v C.vP a C.aP).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · have hxb' : x = b := mem_singleton.mp hxb
      rw [hxb']
      exact mem_filter.mpr ⟨C.bP,
        (C.edges v C.vP b C.bP).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

open Classical in
/-- The `P`-neighbours of the other endpoint are again exactly the previous
neighbour. -/
theorem path_endpoint_b_P_filter (C : PathThreeConfig G H a b v) :
    (eightTenHighs G H).filter (Bare G b) = {v} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hbx⟩ := mem_filter.mp hx
    rcases (C.edges b C.bP x hxP).mp hbx with ⟨hba, -⟩ | ⟨hvb, -⟩ | ⟨hvb, -⟩ | ⟨-, rfl⟩
    · exact absurd hba.symm C.ab
    · exact absurd hvb.symm C.vb
    · exact absurd hvb.symm C.vb
    · simp
  · intro hx
    have hxv : x = v := mem_singleton.mp hx
    rw [hxv]
    exact mem_filter.mpr ⟨C.vP, (C.edges b C.bP v C.vP).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

open Classical in
/-- An isolate of the path has no `P`-neighbours. -/
theorem path_isolate_P_filter (C : PathThreeConfig G H a b v) {u : Fin 67}
    (huP : u ∈ eightTenHighs G H) (hua : u ≠ a) (huv : u ≠ v) (hub : u ≠ b) :
    (eightTenHighs G H).filter (Bare G u) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxP, hux⟩ := mem_filter.mp hx
  rcases (C.edges u huP x hxP).mp hux with ⟨hua', -⟩ | ⟨huv', -⟩ | ⟨huv', -⟩ | ⟨hub', -⟩
  · exact hua hua'
  · exact huv huv'
  · exact huv huv'
  · exact hub hub'

open Classical in
/-- The unique exterior high neighbour of an endpoint. -/
theorem path_endpoint_exterior (_C : PathThreeConfig G H a b v) {e : Fin 67}
    (heP : e ∈ eightTenHighs G H)
    (heF : (eightTenHighs G H).filter (Bare G e) = {v}) :
    ∃ w ∈ H \ eightTenHighs G H, Bare G e w ∧
      ∀ x ∈ H \ eightTenHighs G H, Bare G e x → x = w := by
  classical
  have hPcontacts : bareContacts G (eightTenHighs G H) e = 1 := by
    change ((eightTenHighs G H).filter (Bare G e)).card = 1
    rw [heF]; simp
  have hout := P_out_eq_two_sub (G := G) (H := H) (u := e) heP
  have hout1 : ((H \ eightTenHighs G H).filter (Bare G e)).card = 1 := by
    change bareContacts G (H \ eightTenHighs G H) e = 1
    rw [hout, hPcontacts]
  obtain ⟨w, hw⟩ := card_eq_one.mp hout1
  have hwmem : w ∈ (H \ eightTenHighs G H).filter (Bare G e) := by rw [hw]; simp
  refine ⟨w, (mem_filter.mp hwmem).1, (mem_filter.mp hwmem).2, ?_⟩
  intro x hxH hxB
  have hxmem : x ∈ (H \ eightTenHighs G H).filter (Bare G e) := mem_filter.mpr ⟨hxH, hxB⟩
  rw [hw] at hxmem
  exact mem_singleton.mp hxmem

open Classical in
/-- The `P`-neighbours of `a` split out of the selected contacts when `v` is
selected. -/
theorem path_endpoint_selected_contacts (C : PathThreeConfig G H a b v)
    {e : Fin 67} (_heP : e ∈ eightTenHighs G H)
    (heF : (eightTenHighs G H).filter (Bare G e) = {v})
    {Iu : Finset (Fin 67)} (hvIu : v ∈ Iu) :
    bareContacts G (Iu ∩ H) e =
      1 + bareContacts G (((Iu ∩ H) \ eightTenHighs G H)) e := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun x hx => (mem_filter.mp hx).1
  have hdisj : Disjoint (Iu ∩ P) ((Iu ∩ H) \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have hunion : (Iu ∩ P) ∪ ((Iu ∩ H) \ P) = Iu ∩ H := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (⟨hxI, hxP⟩ | ⟨⟨hxI, hxH⟩, -⟩)
      · exact ⟨hxI, hPsubH hxP⟩
      · exact ⟨hxI, hxH⟩
    · rintro ⟨hxI, hxH⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxI, hxP⟩
      · exact Or.inr ⟨⟨hxI, hxH⟩, hxP⟩
  have hsplit := bareContacts_union_disjoint (G := G) hdisj e
  rw [hunion] at hsplit
  have hvB : Bare G e v := by
    have hv : v ∈ P.filter (Bare G e) := by rw [heF]; simp
    exact (mem_filter.mp hv).2
  have hPone : bareContacts G (Iu ∩ P) e = 1 := by
    have hfil : (Iu ∩ P).filter (Bare G e) = ({v} : Finset (Fin 67)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxIP, hex⟩ := mem_filter.mp hx
        have hxP : x ∈ P := (mem_inter.mp hxIP).2
        have hxE : x ∈ P.filter (Bare G e) := mem_filter.mpr ⟨hxP, hex⟩
        rwa [heF] at hxE
      · intro hx
        have hxv : x = v := mem_singleton.mp hx
        rw [hxv]
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvIu, C.vP⟩, hvB⟩
    change ((Iu ∩ P).filter (Bare G e)).card = 1
    rw [hfil]; simp
  rw [hsplit, hPone]

open Classical in
/-- The induced graph on `P` is the four isolates together with the path
vertices. -/
theorem path_P_eq_union (C : PathThreeConfig G H a b v) :
    eightTenHighs G H = pathIsolates G H a b v ∪ {a, b, v} := by
  classical
  unfold pathIsolates
  ext x
  simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases h : x = a ∨ x = b ∨ x = v
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  · rintro (⟨hx, -⟩ | hx)
    · exact hx
    · rcases hx with rfl | rfl | rfl
      · exact C.aP
      · exact C.bP
      · exact C.vP

open Classical in
/-- At a terminal of an isolate, either the centre is selected (and both
endpoints are omitted), or the centre is omitted (and both endpoints are
selected).  In the first case three isolates remain selected, in the second
only two. -/
theorem path_isolate_dichotomy
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H) (hua : u ≠ a) (huv : u ≠ v)
    (hub : u ≠ b)
    (hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    (v ∈ Iu ∧ a ∉ Iu ∧ b ∉ Iu ∧ (Iu ∩ pathIsolates G H a b v).card = 3) ∨
      (v ∉ Iu ∧ a ∈ Iu ∧ b ∈ Iu ∧ (Iu ∩ pathIsolates G H a b v).card = 2) := by
  classical
  obtain ⟨-, -, hP4⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  have hSinter : Iu ∩ pathIsolates G H a b v =
      (Iu ∩ eightTenHighs G H) \ {a, b, v} := by
    unfold pathIsolates
    ext x
    simp only [mem_inter, mem_sdiff]
    tauto
  by_cases hv : v ∈ Iu
  · have haNot : a ∉ Iu := by
      intro ha
      exact T.independent ha hv C.av
        ((C.edges a C.aP v C.vP).mpr (Or.inl ⟨rfl, rfl⟩)).1
    have hbNot : b ∉ Iu := by
      intro hb
      exact T.independent hb hv (Ne.symm C.vb)
        ((C.edges b C.bP v C.vP).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
    have hcardt : ((Iu ∩ eightTenHighs G H) ∩ {a, b, v}).card = 1 := by
      have heq : (Iu ∩ eightTenHighs G H) ∩ {a, b, v} = ({v} : Finset (Fin 67)) := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨hxI, -⟩, rfl | rfl | rfl⟩
          · exact absurd hxI haNot
          · exact absurd hxI hbNot
          · exact rfl
        · intro hx
          rw [hx]
          exact ⟨⟨hv, C.vP⟩, Or.inr (Or.inr rfl)⟩
      rw [heq]; simp
    have h := card_sdiff_add_card_inter (Iu ∩ eightTenHighs G H)
      ({a, b, v} : Finset (Fin 67))
    rw [← hSinter, hcardt, hP4] at h
    exact Or.inl ⟨hv, haNot, hbNot, by omega⟩
  · have haIn : a ∈ Iu := by
      by_contra haNot
      have hle := isolated_terminal_P_neighbours_selected hG hNo14 hH hLow hSpokes
        hAlpha hQ huP hIso T C.aP haNot (fun h => hua h.symm)
      have hP1 : bareContacts G (eightTenHighs G H) a = 1 := by
        change ((eightTenHighs G H).filter (Bare G a)).card = 1
        rw [path_endpoint_P_filter C]; simp
      have hI0 : bareContacts G (Iu ∩ eightTenHighs G H) a = 0 := by
        apply card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxIP, hax⟩ := mem_filter.mp hx
        have hxP : x ∈ eightTenHighs G H := (mem_inter.mp hxIP).2
        have hxE : x ∈ (eightTenHighs G H).filter (Bare G a) := mem_filter.mpr ⟨hxP, hax⟩
        rw [path_endpoint_P_filter C] at hxE
        have hxv : x = v := mem_singleton.mp hxE
        exact hv (hxv ▸ (mem_inter.mp hxIP).1)
      omega
    have hbIn : b ∈ Iu := by
      by_contra hbNot
      have hle := isolated_terminal_P_neighbours_selected hG hNo14 hH hLow hSpokes
        hAlpha hQ huP hIso T C.bP hbNot (fun h => hub h.symm)
      have hP1 : bareContacts G (eightTenHighs G H) b = 1 := by
        change ((eightTenHighs G H).filter (Bare G b)).card = 1
        rw [path_endpoint_b_P_filter C]; simp
      have hI0 : bareContacts G (Iu ∩ eightTenHighs G H) b = 0 := by
        apply card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxIP, hbx⟩ := mem_filter.mp hx
        have hxP : x ∈ eightTenHighs G H := (mem_inter.mp hxIP).2
        have hxE : x ∈ (eightTenHighs G H).filter (Bare G b) := mem_filter.mpr ⟨hxP, hbx⟩
        rw [path_endpoint_b_P_filter C] at hxE
        have hxv : x = v := mem_singleton.mp hxE
        exact hv (hxv ▸ (mem_inter.mp hxIP).1)
      omega
    have hcardt : ((Iu ∩ eightTenHighs G H) ∩ {a, b, v}).card = 2 := by
      have heq : (Iu ∩ eightTenHighs G H) ∩ {a, b, v} = ({a, b} : Finset (Fin 67)) := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨hxI, -⟩, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxI hv
        · rintro (rfl | rfl)
          · exact ⟨⟨haIn, C.aP⟩, Or.inl rfl⟩
          · exact ⟨⟨hbIn, C.bP⟩, Or.inr (Or.inl rfl)⟩
      rw [heq, card_pair C.ab]
    have h := card_sdiff_add_card_inter (Iu ∩ eightTenHighs G H)
      ({a, b, v} : Finset (Fin 67))
    rw [← hSinter, hcardt, hP4] at h
    exact Or.inr ⟨hv, haIn, hbIn, by omega⟩

open Classical in
/-- An isolate omitted from another isolate's terminal shares its exterior
pair. -/
theorem path_second_kind_twin
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u j : Fin 67} (huP : u ∈ eightTenHighs G H) (_hua : u ≠ a) (_huv : u ≠ v)
    (_hub : u ≠ b) (hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    (hjP : j ∈ eightTenHighs G H) (hja : j ≠ a) (hjv : j ≠ v) (hjb : j ≠ b)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hjNotI : j ∉ Iu) (hjNeU : j ≠ u) :
    H.filter (Bare G j) = H.filter (Bare G u) := by
  classical
  have hNj : (eightTenHighs G H).filter (Bare G j) = ∅ :=
    path_isolate_P_filter C hjP hja hjv hjb
  have hIsoJ : ∀ w ∈ eightTenHighs G H, ¬ Bare G j w := by
    intro w hw hB
    have hmem : w ∈ (eightTenHighs G H).filter (Bare G j) := mem_filter.mpr ⟨hw, hB⟩
    rw [hNj] at hmem
    exact absurd hmem (by simp)
  have houtJ : H.filter (Bare G j) ⊆ H \ eightTenHighs G H :=
    isolated_high_neighbours_outside hjP hIsoJ
  have hcardJ : (H.filter (Bare G j)).card = 2 := P_high_contacts_eq_two hjP
  have hcardU : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two huP
  have hjH : j ∈ H := (mem_filter.mp hjP).1
  have hjErase : j ∈ (H \ Iu).erase u :=
    mem_erase.mpr ⟨hjNeU, mem_sdiff.mpr ⟨hjH, hjNotI⟩⟩
  have hcont : bareContacts G (Iu ∩ H) j = 2 :=
    isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hIsoU T j hjErase
  have hcont' : ((Iu ∩ H).filter (Bare G j)).card = 2 := hcont
  have hselSub : (Iu ∩ H).filter (Bare G j) ⊆ H.filter (Bare G j) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
  have hselEq : (Iu ∩ H).filter (Bare G j) = H.filter (Bare G j) :=
    eq_of_subset_of_card_le hselSub (by rw [hcardJ, hcont'])
  obtain ⟨hXeq, hX2, -⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T
  have hsub1 : H.filter (Bare G j) ⊆ (Iu ∩ H) \ eightTenHighs G H := by
    intro x hx
    have hx' : x ∈ (Iu ∩ H).filter (Bare G j) := by rw [hselEq]; exact hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx').1, (mem_sdiff.mp (houtJ hx)).2⟩
  have hsub2 : H.filter (Bare G j) ⊆ H.filter (Bare G u) := by
    intro x hx
    rw [← hXeq]
    exact hsub1 hx
  exact eq_of_subset_of_card_le hsub2 (by rw [hcardU, hcardJ])

#print axioms pathIsolates_card
#print axioms path_endpoint_P_filter
#print axioms path_endpoint_b_P_filter
#print axioms path_center_P_filter
#print axioms path_isolate_P_filter
#print axioms path_endpoint_exterior
#print axioms path_P_eq_union
#print axioms path_isolate_dichotomy
#print axioms path_second_kind_twin

end Erdos151.Order67.ThirteenHighThirteen
