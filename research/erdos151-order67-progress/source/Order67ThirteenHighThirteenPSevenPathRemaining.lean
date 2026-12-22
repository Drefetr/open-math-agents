import Order67ThirteenHighThirteenPSevenPathGroups

/-!
# The remaining high edge of an `R` vertex

For a twin group, each `R` exterior vertex is bare to the two isolates of its
group (two high bare contacts).  This module shows that its third, remaining
high bare contact must lie in the two outside highs that belong to neither twin
pair.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable {a b v : Fin 67}

open Classical in
/-- If `x` is an `R` exterior vertex of the twin group `{u, j}`, and its own
pair is `{x, y}`, then every high bare neighbour of `x` lies in `{u, j}`
together with the unused outside vertices. -/
theorem path_R_filter_subset_unused
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u j k l x y t m : Fin 67}
    (hS_eq : pathIsolates G H a b v = {u, j, k, l})
    (hjfilter : H.filter (Bare G j) = H.filter (Bare G u))
    (hxPair : H.filter (Bare G u) = {x, y})
    (hfilterK : H.filter (Bare G k) = {t, m})
    (hfilterL : H.filter (Bare G l) = H.filter (Bare G k))
    (hxy : x ≠ y)
    (hdisj : Disjoint ({x, y} : Finset (Fin 67)) ({t, m} : Finset (Fin 67)))
    (huj : u ≠ j) (hku : k ≠ u) (hkj : k ≠ j) (hlu : l ≠ u) (hlj : l ≠ j)
    (hkl : k ≠ l) :
    H.filter (Bare G x) ⊆ ({u, j} : Finset (Fin 67)) ∪
      ((H \ eightTenHighs G H) \ (({x, y} : Finset (Fin 67)) ∪
        ({t, m} : Finset (Fin 67)))) := by
  classical
  let S := pathIsolates G H a b v
  have hScard : S.card = 4 := pathIsolates_card C hp7
  have huS : u ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hjS : j ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hkS : k ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hlS : l ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hkP : k ∈ eightTenHighs G H := pathIsolates_subset a b v hkS
  have hlP : l ∈ eightTenHighs G H := pathIsolates_subset a b v hlS
  have hkH : k ∈ H := (mem_filter.mp hkP).1
  have hlH : l ∈ H := (mem_filter.mp hlP).1
  have hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  have hxFilterU : x ∈ H.filter (Bare G u) := by rw [hxPair]; simp
  have hyFilterU : y ∈ H.filter (Bare G u) := by rw [hxPair]; simp
  have hxH : x ∈ H := (mem_filter.mp hxFilterU).1
  have hxBareU : Bare G u x := (mem_filter.mp hxFilterU).2
  have hxNotP : x ∉ eightTenHighs G H :=
    (mem_sdiff.mp (isolated_high_neighbours_outside huP hIsoU hxFilterU)).2
  obtain ⟨Iu, Tu⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  have hvN : v ∉ Iu := by
    intro hv
    exact path_first_kind_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS Tu hv
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  obtain ⟨-, haIu, hbIu, hcardS⟩ :=
    (path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIsoU Tu).resolve_left (fun h => hvN h.1)
  have huNotI : u ∉ Iu := eightTen_hub_not_mem Tu
  have hxIu : x ∈ Iu := (mem_inter.mp (Tu.oldHighs hxFilterU)).1
  have hjNotI : j ∉ Iu := by
    intro hjI
    exact path_selected_self_disjoint huP hIsoU Tu hjI hjfilter
  have hDcard : (S \ Iu).card = 2 := by
    have hpart := card_sdiff_add_card_inter S Iu
    have hinter : S ∩ Iu = Iu ∩ S := inter_comm _ _
    rw [hinter, hcardS, hScard] at hpart
    omega
  have hpairSubD : ({u, j} : Finset (Fin 67)) ⊆ S \ Iu := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sdiff.mpr ⟨huS, huNotI⟩
    · rw [mem_singleton.mp hz]
      exact mem_sdiff.mpr ⟨hjS, hjNotI⟩
  have hSdiffEq : S \ Iu = ({u, j} : Finset (Fin 67)) :=
    (eq_of_subset_of_card_le hpairSubD
      (by rw [card_pair huj, hDcard])).symm
  have hkIu : k ∈ Iu := by
    by_contra hkNi
    have hkD : k ∈ S \ Iu := mem_sdiff.mpr ⟨hkS, hkNi⟩
    rw [hSdiffEq] at hkD
    rcases mem_insert.mp hkD with h | h
    · exact hku h
    · exact hkj (mem_singleton.mp h)
  have hlIu : l ∈ Iu := by
    by_contra hlNi
    have hlD : l ∈ S \ Iu := mem_sdiff.mpr ⟨hlS, hlNi⟩
    rw [hSdiffEq] at hlD
    rcases mem_insert.mp hlD with h | h
    · exact hlu h
    · exact hlj (mem_singleton.mp h)
  -- `t` and `m` are omitted
  have hXeq : (Iu ∩ H) \ eightTenHighs G H = H.filter (Bare G u) :=
    (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU Tu).1
  have htFilterK : t ∈ H.filter (Bare G k) := by rw [hfilterK]; simp
  have hmFilterK : m ∈ H.filter (Bare G k) := by rw [hfilterK]; simp
  have htH : t ∈ H := (mem_filter.mp htFilterK).1
  have hmH : m ∈ H := (mem_filter.mp hmFilterK).1
  have htBareK : Bare G k t := (mem_filter.mp htFilterK).2
  have hmBareK : Bare G k m := (mem_filter.mp hmFilterK).2
  have hIsoK : ∀ w ∈ eightTenHighs G H, ¬ Bare G k w := pathIsolates_iso C hkS
  have htNotP : t ∉ eightTenHighs G H :=
    (mem_sdiff.mp (isolated_high_neighbours_outside hkP hIsoK htFilterK)).2
  have hmNotP : m ∉ eightTenHighs G H :=
    (mem_sdiff.mp (isolated_high_neighbours_outside hkP hIsoK hmFilterK)).2
  have htNotPair : t ∉ ({x, y} : Finset (Fin 67)) :=
    fun h => (Finset.disjoint_left.mp hdisj) h (by simp)
  have hmNotPair : m ∉ ({x, y} : Finset (Fin 67)) :=
    fun h => (Finset.disjoint_left.mp hdisj) h (by simp)
  have htNotIu : t ∉ Iu := by
    intro htI
    have htIn : t ∈ (Iu ∩ H) \ eightTenHighs G H :=
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨htI, htH⟩, htNotP⟩
    rw [hXeq, hxPair] at htIn
    exact htNotPair htIn
  have hmNotIu : m ∉ Iu := by
    intro hmI
    have hmIn : m ∈ (Iu ∩ H) \ eightTenHighs G H :=
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨hmI, hmH⟩, hmNotP⟩
    rw [hXeq, hxPair] at hmIn
    exact hmNotPair hmIn
  have htu : t ≠ u := fun h => htNotP (h ▸ huP)
  have hmu : m ≠ u := fun h => hmNotP (h ▸ huP)
  have htcont : ((Iu ∩ H).filter (Bare G t)).card = 2 :=
    isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hIsoU Tu t (mem_erase.mpr ⟨htu, mem_sdiff.mpr ⟨htH, htNotIu⟩⟩)
  have hmcont : ((Iu ∩ H).filter (Bare G m)).card = 2 :=
    isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hIsoU Tu m (mem_erase.mpr ⟨hmu, mem_sdiff.mpr ⟨hmH, hmNotIu⟩⟩)
  -- `x` is not bare to `t` or `m`
  have hxt : ¬ Bare G x t := by
    intro hBare
    have htFilterL : t ∈ H.filter (Bare G l) := by rw [hfilterL]; exact htFilterK
    have htBareL : Bare G l t := (mem_filter.mp htFilterL).2
    have hkx : k ≠ x := fun h => hxNotP (h ▸ hkP)
    have hlx : l ≠ x := fun h => hxNotP (h ▸ hlP)
    have hsub : ({k, l, x} : Finset (Fin 67)) ⊆ (Iu ∩ H).filter (Bare G t) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hkIu, hkH⟩, bare_symm_twin htBareK⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hlIu, hlH⟩, bare_symm_twin htBareL⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxIu, hxH⟩, bare_symm_twin hBare⟩
    have hcard3 : ({k, l, x} : Finset (Fin 67)).card = 3 := by
      rw [show ({k, l, x} : Finset (Fin 67)) = insert k (insert l {x}) from rfl,
        card_insert_of_notMem (by simp [hkl, hkx]),
        card_insert_of_notMem (by simp [hlx]), card_singleton]
    have hle := card_le_card hsub
    rw [hcard3] at hle
    omega
  have hxm : ¬ Bare G x m := by
    intro hBare
    have hmFilterL : m ∈ H.filter (Bare G l) := by rw [hfilterL]; exact hmFilterK
    have hmBareL : Bare G l m := (mem_filter.mp hmFilterL).2
    have hkx : k ≠ x := fun h => hxNotP (h ▸ hkP)
    have hlx : l ≠ x := fun h => hxNotP (h ▸ hlP)
    have hsub : ({k, l, x} : Finset (Fin 67)) ⊆ (Iu ∩ H).filter (Bare G m) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hkIu, hkH⟩, bare_symm_twin hmBareK⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hlIu, hlH⟩, bare_symm_twin hmBareL⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxIu, hxH⟩, bare_symm_twin hBare⟩
    have hcard3 : ({k, l, x} : Finset (Fin 67)).card = 3 := by
      rw [show ({k, l, x} : Finset (Fin 67)) = insert k (insert l {x}) from rfl,
        card_insert_of_notMem (by simp [hkl, hkx]),
        card_insert_of_notMem (by simp [hlx]), card_singleton]
    have hle := card_le_card hsub
    rw [hcard3] at hle
    omega
  -- `x` is not bare to `v`
  have hxv : ¬ Bare G x v := by
    intro hBare
    have hav : Bare G a v := (C.edges a C.aP v C.vP).mpr (Or.inl ⟨rfl, rfl⟩)
    have hbv : Bare G b v :=
      (C.edges b C.bP v C.vP).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hvu : v ≠ u := fun h => huv h.symm
    have hvH : v ∈ H := (mem_filter.mp C.vP).1
    have hvcont : ((Iu ∩ H).filter (Bare G v)).card = 2 :=
      isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
        huP hIsoU Tu v (mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨hvH, hvN⟩⟩)
    have haH : a ∈ H := (mem_filter.mp C.aP).1
    have hbH : b ∈ H := (mem_filter.mp C.bP).1
    have hax : a ≠ x := fun h => hxNotP (h ▸ C.aP)
    have hbx : b ≠ x := fun h => hxNotP (h ▸ C.bP)
    have hsub : ({a, b, x} : Finset (Fin 67)) ⊆ (Iu ∩ H).filter (Bare G v) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨haIu, haH⟩, bare_symm_twin hav⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hbIu, hbH⟩, bare_symm_twin hbv⟩
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxIu, hxH⟩, bare_symm_twin hBare⟩
    have hcard3 : ({a, b, x} : Finset (Fin 67)).card = 3 := by
      rw [show ({a, b, x} : Finset (Fin 67)) = insert a (insert b {x}) from rfl,
        card_insert_of_notMem (by simp [C.ab, hax]),
        card_insert_of_notMem (by simp [hbx]), card_singleton]
    have hle := card_le_card hsub
    rw [hcard3] at hle
    omega
  -- `x` is not bare to the selected endpoints
  have hxa : ¬ Bare G x a := by
    intro hBare
    exact Tu.independent hxIu haIu (fun h => hxNotP (h.symm ▸ C.aP)) hBare.1
  have hxb : ¬ Bare G x b := by
    intro hBare
    exact Tu.independent hxIu hbIu (fun h => hxNotP (h.symm ▸ C.bP)) hBare.1
  -- `x` is not bare to its own twin or to the opposite pair
  have hxyBare : ¬ Bare G x y := by
    intro hBare
    have hyIu : y ∈ Iu := (mem_inter.mp (Tu.oldHighs hyFilterU)).1
    exact Tu.independent hxIu hyIu hxy hBare.1
  have hxk : ¬ Bare G x k := by
    intro hBare
    have hxIn : x ∈ H.filter (Bare G k) := mem_filter.mpr ⟨hxH, bare_symm_twin hBare⟩
    rw [hfilterK] at hxIn
    exact (Finset.disjoint_left.mp hdisj) (by simp) hxIn
  have hxl : ¬ Bare G x l := by
    intro hBare
    have hxIn : x ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hxH, bare_symm_twin hBare⟩
    rw [hfilterL, hfilterK] at hxIn
    exact (Finset.disjoint_left.mp hdisj) (by simp) hxIn
  -- assemble the subset
  intro z hz
  obtain ⟨hzH, hrz⟩ := mem_filter.mp hz
  by_cases hzP : z ∈ eightTenHighs G H
  · have hzU : z ∈ pathIsolates G H a b v ∪ {a, b, v} := by
      rw [← path_P_eq_union C]
      exact hzP
    rcases mem_union.mp hzU with hzS | hzABV
    · rw [hS_eq] at hzS
      simp only [mem_insert, mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (by simp)
      · exact mem_union_left _ (by simp)
      · exact absurd hrz hxk
      · exact absurd hrz hxl
    · rcases mem_insert.mp hzABV with rfl | hzBV
      · exact absurd hrz hxa
      · rcases mem_insert.mp hzBV with hzb | hzv
        · subst hzb
          exact absurd hrz hxb
        · rw [mem_singleton.mp hzv] at hrz
          exact absurd hrz hxv
  · have hzOut : z ∈ H \ eightTenHighs G H := mem_sdiff.mpr ⟨hzH, hzP⟩
    have hzMem : z ∈ (({x, y} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67))) ∪
        ((H \ eightTenHighs G H) \ (({x, y} : Finset (Fin 67)) ∪
          ({t, m} : Finset (Fin 67)))) := by
      by_cases h : z ∈ (({x, y} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzOut, h⟩)
    rcases mem_union.mp hzMem with hzPair | hzW
    · rcases mem_union.mp hzPair with hzXY | hzTM
      · simp only [mem_insert, mem_singleton] at hzXY
        rcases hzXY with rfl | rfl
        · exact absurd hrz (fun h => h.1.ne rfl)
        · exact absurd hrz hxyBare
      · simp only [mem_insert, mem_singleton] at hzTM
        rcases hzTM with rfl | rfl
        · exact absurd hrz hxt
        · exact absurd hrz hxm
    · exact mem_union_right _ hzW

#print axioms path_R_filter_subset_unused

end Erdos151.Order67.ThirteenHighThirteen
