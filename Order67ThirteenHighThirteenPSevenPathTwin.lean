import Order67ThirteenHighThirteenPSevenPathThree

/-!
# Twin structure of the four isolates in the path-three case

Building on the terminal dichotomy of `PSevenPathThree`, this module records the
first consequences of the dichotomy: a first-kind terminal selects all other
isolates (so their exterior pairs are disjoint from its own), while a second-kind
terminal omits exactly one other isolate, which shares its exterior pair.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable {a b v : Fin 67}

/-- The four isolates are contained in `P`. -/
theorem pathIsolates_subset (a b v : Fin 67) :
    pathIsolates G H a b v ⊆ eightTenHighs G H := by
  intro u hu
  exact (mem_sdiff.mp hu).1

/-- An isolate is distinct from the three path vertices. -/
theorem pathIsolates_not_mem {a b v : Fin 67} {u : Fin 67}
    (hu : u ∈ pathIsolates G H a b v) : u ≠ a ∧ u ≠ b ∧ u ≠ v := by
  have h := (mem_sdiff.mp hu).2
  simp only [mem_insert, mem_singleton] at h
  exact ⟨fun hua => h (Or.inl hua), fun hub => h (Or.inr (Or.inl hub)),
    fun huv => h (Or.inr (Or.inr huv))⟩

/-- An isolate has no `P`-neighbour. -/
theorem pathIsolates_iso (C : PathThreeConfig G H a b v) {u : Fin 67}
    (hu : u ∈ pathIsolates G H a b v) :
    ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := by
  classical
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) hu
  intro w hw hB
  have hmem : w ∈ (eightTenHighs G H).filter (Bare G u) := mem_filter.mpr ⟨hw, hB⟩
  rw [path_isolate_P_filter C (pathIsolates_subset a b v hu) hua huv hub] at hmem
  exact absurd hmem (by simp)

open Classical in
/-- A first-kind terminal selects all other isolates, so no other isolate can
share its exterior pair. -/
theorem path_first_kind_no_twin
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u j : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    (hjS : j ∈ pathIsolates G H a b v) (hju : j ≠ u)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hvIu : v ∈ Iu) :
    H.filter (Bare G j) ≠ H.filter (Bare G u) := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hjP : j ∈ eightTenHighs G H := pathIsolates_subset a b v hjS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  have huNotI : u ∉ Iu := eightTen_hub_not_mem T
  have hScard : (pathIsolates G H a b v).card = 4 := pathIsolates_card C hp7
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ huP hua huv hub hIso T
    with hfirst | ⟨hvN, -⟩
  · obtain ⟨-, -, -, hcardS⟩ := hfirst
    have hsub : Iu ∩ pathIsolates G H a b v ⊆ (pathIsolates G H a b v).erase u := by
      intro x hx
      obtain ⟨hxI, hxS⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun hxu => huNotI (hxu ▸ hxI), hxS⟩
    have heqS : Iu ∩ pathIsolates G H a b v = (pathIsolates G H a b v).erase u :=
      eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem huS, hScard, hcardS])
    have hjErase : j ∈ (pathIsolates G H a b v).erase u := mem_erase.mpr ⟨hju, hjS⟩
    have hjIu : j ∈ Iu := by
      have hmem : j ∈ Iu ∩ pathIsolates G H a b v := by rw [heqS]; exact hjErase
      exact (mem_inter.mp hmem).1
    have hdisj := isolated_exterior_pairs_disjoint (G := G) (H := H) huP hIso T hjIu
    intro heq
    rw [heq] at hdisj
    have hempty : H.filter (Bare G u) = ∅ :=
      (Finset.disjoint_self_iff_empty _).mp hdisj
    have hcardU : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two huP
    rw [hempty] at hcardU
    exact absurd hcardU (by simp)
  · exact absurd hvIu hvN

open Classical in
/-- A second-kind terminal omits exactly one other isolate, which shares the
exterior pair of the hub. -/
theorem path_second_kind_exists_twin
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hvN : v ∉ Iu) :
    ∃ j ∈ pathIsolates G H a b v,
      j ≠ u ∧ j ∉ Iu ∧ H.filter (Bare G j) = H.filter (Bare G u) := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  have huNotI : u ∉ Iu := eightTen_hub_not_mem T
  have hScard : (pathIsolates G H a b v).card = 4 := pathIsolates_card C hp7
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ huP hua huv hub hIso T
    with ⟨hvI, -⟩ | ⟨-, -, -, hcardS⟩
  · exact absurd hvI hvN
  · have hDcard : ((pathIsolates G H a b v) \ Iu).card = 2 := by
      have hpart := card_sdiff_add_card_inter (pathIsolates G H a b v) Iu
      have hinter : pathIsolates G H a b v ∩ Iu = Iu ∩ pathIsolates G H a b v :=
        inter_comm _ _
      rw [hinter, hcardS, hScard] at hpart
      omega
    have huD : u ∈ (pathIsolates G H a b v) \ Iu :=
      mem_sdiff.mpr ⟨huS, huNotI⟩
    have hDerase : (((pathIsolates G H a b v) \ Iu).erase u).card = 1 := by
      rw [card_erase_of_mem huD, hDcard]
    obtain ⟨j, hjEq⟩ := card_eq_one.mp hDerase
    have hjmem : j ∈ ((pathIsolates G H a b v) \ Iu).erase u := by rw [hjEq]; simp
    have hjD : j ∈ (pathIsolates G H a b v) \ Iu := (mem_erase.mp hjmem).2
    have hju : j ≠ u := (mem_erase.mp hjmem).1
    have hjS : j ∈ pathIsolates G H a b v := (mem_sdiff.mp hjD).1
    have hjNotI : j ∉ Iu := (mem_sdiff.mp hjD).2
    have hjP : j ∈ eightTenHighs G H := pathIsolates_subset a b v hjS
    obtain ⟨hja, hjb, hjv⟩ := pathIsolates_not_mem (G := G) (H := H) hjS
    have hfilter := path_second_kind_twin C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIso hjP hja hjv hjb T hjNotI hju
    exact ⟨j, hjS, hju, hjNotI, hfilter⟩

#print axioms pathIsolates_subset
#print axioms pathIsolates_not_mem
#print axioms pathIsolates_iso
#print axioms path_first_kind_no_twin
#print axioms path_second_kind_exists_twin

/- ## The endpoint exterior neighbours -/

/-- The unique exterior high neighbour of the endpoint `a`. -/
noncomputable def pathWA (C : PathThreeConfig G H a b v) : Fin 67 :=
  Classical.choose (path_endpoint_exterior (G := G) (H := H) C C.aP
    (path_endpoint_P_filter C))

theorem pathWA_mem (C : PathThreeConfig G H a b v) :
    pathWA C ∈ H \ eightTenHighs G H :=
  (Classical.choose_spec (path_endpoint_exterior (G := G) (H := H) C C.aP
    (path_endpoint_P_filter C))).1

theorem pathWA_bare (C : PathThreeConfig G H a b v) : Bare G a (pathWA C) :=
  (Classical.choose_spec (path_endpoint_exterior (G := G) (H := H) C C.aP
    (path_endpoint_P_filter C))).2.1

theorem pathWA_unique (C : PathThreeConfig G H a b v) {x : Fin 67}
    (hx : x ∈ H \ eightTenHighs G H) (hB : Bare G a x) : x = pathWA C :=
  (Classical.choose_spec (path_endpoint_exterior (G := G) (H := H) C C.aP
    (path_endpoint_P_filter C))).2.2 x hx hB

open Classical in
/-- A first-kind terminal selects the endpoint exterior neighbour `w_a` of `a`. -/
theorem path_first_kind_contains_wA
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hvIu : v ∈ Iu) :
    pathWA C ∈ H.filter (Bare G u) := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ huP hua huv hub hIso T
    with hleft | hright
  · obtain ⟨-, haNot, -, -⟩ := hleft
    have haH : a ∈ H := (mem_filter.mp C.aP).1
    have haErase : a ∈ (H \ Iu).erase u :=
      mem_erase.mpr ⟨Ne.symm hua, mem_sdiff.mpr ⟨haH, haNot⟩⟩
    have hcontA : bareContacts G (Iu ∩ H) a = 2 :=
      isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
        huP hIso T a haErase
    have hcontA' : ((Iu ∩ H).filter (Bare G a)).card = 2 := hcontA
    have hsub : (Iu ∩ H).filter (Bare G a) ⊆ ({v, pathWA C} : Finset (Fin 67)) := by
      intro x hx
      obtain ⟨hxIH, hax⟩ := mem_filter.mp hx
      have hxH : x ∈ H := (mem_inter.mp hxIH).2
      by_cases hxP : x ∈ eightTenHighs G H
      · have hxE : x ∈ (eightTenHighs G H).filter (Bare G a) := mem_filter.mpr ⟨hxP, hax⟩
        rw [path_endpoint_P_filter C] at hxE
        have hxv : x = v := mem_singleton.mp hxE
        rw [hxv]; simp
      · have hxout : x ∈ H \ eightTenHighs G H := mem_sdiff.mpr ⟨hxH, hxP⟩
        have hxu : x = pathWA C := pathWA_unique C hxout hax
        rw [hxu]; simp
    have hvw : v ≠ pathWA C := by
      intro h
      exact (mem_sdiff.mp (pathWA_mem C)).2 (h ▸ C.vP)
    have hseteq : (Iu ∩ H).filter (Bare G a) = ({v, pathWA C} : Finset (Fin 67)) := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_pair hvw, hcontA']
    have hwaIn : pathWA C ∈ Iu := by
      have hmem : pathWA C ∈ (Iu ∩ H).filter (Bare G a) := by rw [hseteq]; simp
      exact (mem_inter.mp (mem_filter.mp hmem).1).1
    have hwIH : pathWA C ∈ Iu ∩ H :=
      mem_inter.mpr ⟨hwaIn, (mem_sdiff.mp (pathWA_mem C)).1⟩
    obtain ⟨hXeq, -, -⟩ :=
      isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
    rw [← hXeq]
    exact mem_sdiff.mpr ⟨hwIH, (mem_sdiff.mp (pathWA_mem C)).2⟩
  · exact absurd hvIu hright.1

open Classical in
/-- A second-kind terminal never contains `w_a`: the endpoint `a` is selected and
is bare-adjacent to `w_a`. -/
theorem path_second_kind_avoids_wA
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hvN : v ∉ Iu) :
    pathWA C ∉ H.filter (Bare G u) := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ huP hua huv hub hIso T
    with hleft | hright
  · exact absurd hleft.1 hvN
  · obtain ⟨-, haIn, -, -⟩ := hright
    intro hw
    have hwIH : pathWA C ∈ Iu ∩ H := T.oldHighs hw
    have hwIu : pathWA C ∈ Iu := (mem_inter.mp hwIH).1
    have haNe : a ≠ pathWA C := by
      intro h
      exact (mem_sdiff.mp (pathWA_mem C)).2 (h ▸ C.aP)
    exact T.independent haIn hwIu haNe (pathWA_bare C).1

open Classical in
/-- Two distinct first-kind isolates cannot exist: their terminals select each
other, forcing disjoint exterior pairs, yet both contain `w_a`. -/
theorem path_two_first_kinds_impossible
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u w : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    (hwS : w ∈ pathIsolates G H a b v) (huw : u ≠ w)
    {Iu Iw : Finset (Fin 67)}
    (Tu : EightTenThirteenTerminal G H u Iu)
    (Tw : EightTenThirteenTerminal G H w Iw)
    (huF : v ∈ Iu) (hwF : v ∈ Iw) : False := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hIso : ∀ z ∈ eightTenHighs G H, ¬ Bare G u z := pathIsolates_iso C huS
  have huNotI : u ∉ Iu := eightTen_hub_not_mem Tu
  have hScard : (pathIsolates G H a b v).card = 4 := pathIsolates_card C hp7
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  obtain ⟨-, -, -, hcardS⟩ := (path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ
    huP hua huv hub hIso Tu).resolve_right (fun h => h.1 huF)
  have hsub : Iu ∩ pathIsolates G H a b v ⊆ (pathIsolates G H a b v).erase u := by
    intro x hx
    obtain ⟨hxI, hxS⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun hxu => huNotI (hxu ▸ hxI), hxS⟩
  have heqS : Iu ∩ pathIsolates G H a b v = (pathIsolates G H a b v).erase u :=
    eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem huS, hScard, hcardS])
  have hwIu : w ∈ Iu := by
    have hmem : w ∈ Iu ∩ pathIsolates G H a b v := by
      rw [heqS]; exact mem_erase.mpr ⟨Ne.symm huw, hwS⟩
    exact (mem_inter.mp hmem).1
  have hdisj := isolated_exterior_pairs_disjoint (G := G) (H := H) huP hIso Tu hwIu
  have hwaU : pathWA C ∈ H.filter (Bare G u) :=
    path_first_kind_contains_wA C hG hNo14 hH hLow hSpokes hAlpha hQ huS Tu huF
  have hwaW : pathWA C ∈ H.filter (Bare G w) :=
    path_first_kind_contains_wA C hG hNo14 hH hLow hSpokes hAlpha hQ hwS Tw hwF
  exact (Finset.disjoint_left.mp hdisj) hwaU hwaW

open Classical in
/-- A selected isolate whose exterior pair equals that of the hub contradicts
independence. -/
private theorem path_selected_self_disjoint
    {u z : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hzIu : z ∈ Iu) (heq : H.filter (Bare G z) = H.filter (Bare G u)) : False := by
  classical
  have hdisj := isolated_exterior_pairs_disjoint (G := G) (H := H) huP hIso T hzIu
  rw [heq] at hdisj
  have hempty : H.filter (Bare G u) = ∅ :=
    (Finset.disjoint_self_iff_empty _).mp hdisj
  have hcard : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two huP
  rw [hempty] at hcard
  exact absurd hcard (by simp)

open Classical in
/-- No isolate can have a first-kind terminal: the other three isolates would
have to pair among themselves, which is impossible on three elements. -/
theorem path_first_kind_impossible
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {f : Fin 67} (hfS : f ∈ pathIsolates G H a b v)
    {If : Finset (Fin 67)} (Tf : EightTenThirteenTerminal G H f If)
    (hfF : v ∈ If) : False := by
  classical
  let S := pathIsolates G H a b v
  have hSsub : S ⊆ eightTenHighs G H := fun u hu => pathIsolates_subset a b v hu
  have hScard : S.card = 4 := pathIsolates_card C hp7
  have hfP : f ∈ eightTenHighs G H := hSsub hfS
  have hwaF : pathWA C ∈ H.filter (Bare G f) :=
    path_first_kind_contains_wA C hG hNo14 hH hLow hSpokes hAlpha hQ hfS Tf hfF
  have hTcard : (S.erase f).card = 3 := by rw [card_erase_of_mem hfS, hScard]
  obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := card_eq_three.mp hTcard
  have hS4 : S = ({f, x, y, z} : Finset (Fin 67)) := by
    have h := insert_erase hfS
    rw [hTeq] at h
    exact h.symm
  have hxT : x ∈ S.erase f := by rw [hTeq]; simp
  have hyT : y ∈ S.erase f := by rw [hTeq]; simp
  have hzT : z ∈ S.erase f := by rw [hTeq]; simp
  have hxS : x ∈ S := (mem_erase.mp hxT).2
  have hyS : y ∈ S := (mem_erase.mp hyT).2
  have hzS : z ∈ S := (mem_erase.mp hzT).2
  have hxf : x ≠ f := (mem_erase.mp hxT).1
  have hyf : y ≠ f := (mem_erase.mp hyT).1
  have hzf : z ≠ f := (mem_erase.mp hzT).1
  have hxP : x ∈ eightTenHighs G H := hSsub hxS
  have hyP : y ∈ eightTenHighs G H := hSsub hyS
  have hzP : z ∈ eightTenHighs G H := hSsub hzS
  have hxIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G x w := pathIsolates_iso C hxS
  have hyIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G y w := pathIsolates_iso C hyS
  have hzIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G z w := pathIsolates_iso C hzS
  obtain ⟨Ix, Tx⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hxP
  obtain ⟨Iy, Ty⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hyP
  obtain ⟨Iz, Tz⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hzP
  have hxN : v ∉ Ix := by
    intro hvx
    exact path_two_first_kinds_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hfS hxS (Ne.symm hxf) Tf Tx hfF hvx
  have hyN : v ∉ Iy := by
    intro hvy
    exact path_two_first_kinds_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hfS hyS (Ne.symm hyf) Tf Ty hfF hvy
  have hzN : v ∉ Iz := by
    intro hvz
    exact path_two_first_kinds_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hfS hzS (Ne.symm hzf) Tf Tz hfF hvz
  obtain ⟨jx, hjxS, hjxne, hjxNotI, hjxeq⟩ :=
    path_second_kind_exists_twin C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hxS Tx hxN
  obtain ⟨jy, hjyS, hjyne, hjyNotI, hjyeq⟩ :=
    path_second_kind_exists_twin C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hyS Ty hyN
  obtain ⟨jz, hjzS, hjzne, hjzNotI, hjzeq⟩ :=
    path_second_kind_exists_twin C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hzS Tz hzN
  have hjxf : jx ≠ f := by
    intro h
    have hwaX : pathWA C ∉ H.filter (Bare G x) :=
      path_second_kind_avoids_wA C hG hNo14 hH hLow hSpokes hAlpha hQ hxS Tx hxN
    rw [h] at hjxeq
    exact hwaX (hjxeq ▸ hwaF)
  have hjyf : jy ≠ f := by
    intro h
    have hwaY : pathWA C ∉ H.filter (Bare G y) :=
      path_second_kind_avoids_wA C hG hNo14 hH hLow hSpokes hAlpha hQ hyS Ty hyN
    rw [h] at hjyeq
    exact hwaY (hjyeq ▸ hwaF)
  have hjzf : jz ≠ f := by
    intro h
    have hwaZ : pathWA C ∉ H.filter (Bare G z) :=
      path_second_kind_avoids_wA C hG hNo14 hH hLow hSpokes hAlpha hQ hzS Tz hzN
    rw [h] at hjzeq
    exact hwaZ (hjzeq ▸ hwaF)
  have memYZ : ∀ j : Fin 67, j ∈ S → j ≠ x → j ≠ f → (j = y ∨ j = z) := by
    intro j hjS hjx hjf
    have hmem : j ∈ ({f, x, y, z} : Finset (Fin 67)) := by rw [← hS4]; exact hjS
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h hjf
    · exact absurd h hjx
    · exact Or.inl h
    · exact Or.inr h
  have memXY : ∀ j : Fin 67, j ∈ S → j ≠ z → j ≠ f → (j = x ∨ j = y) := by
    intro j hjS hjz hjf
    have hmem : j ∈ ({f, x, y, z} : Finset (Fin 67)) := by rw [← hS4]; exact hjS
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h hjf
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hjz
  have memXZ : ∀ j : Fin 67, j ∈ S → j ≠ y → j ≠ f → (j = x ∨ j = z) := by
    intro j hjS hjy hjf
    have hmem : j ∈ ({f, x, y, z} : Finset (Fin 67)) := by rw [← hS4]; exact hjS
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact absurd h hjf
    · exact Or.inl h
    · exact absurd h hjy
    · exact Or.inr h
  have hxNotIx : x ∉ Ix := eightTen_hub_not_mem Tx
  obtain ⟨hxa, hxb, hxv⟩ := pathIsolates_not_mem (G := G) (H := H) hxS
  have hxdcard : (Ix ∩ S).card = 2 := by
    rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ hxP hxa hxv hxb hxIso Tx
      with hleft | hright
    · exact absurd hleft.1 hxN
    · exact hright.2.2.2
  have hDxcard : (S \ Ix).card = 2 := by
    have hpart := card_sdiff_add_card_inter S Ix
    have hinter : S ∩ Ix = Ix ∩ S := inter_comm _ _
    rw [hinter, hxdcard, hScard] at hpart
    omega
  have hxpair : ({x, jx} : Finset (Fin 67)) = S \ Ix := by
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_sdiff.mpr ⟨hxS, hxNotIx⟩
      · exact mem_sdiff.mpr ⟨hjxS, hjxNotI⟩
    · rw [hDxcard, card_pair (Ne.symm hjxne)]
  rcases memYZ jx hjxS hjxne hjxf with hjxy | hjxz
  · have hxpair' : ({x, y} : Finset (Fin 67)) = S \ Ix := by rw [← hjxy]; exact hxpair
    have hzNotD : z ∉ S \ Ix := by
      rw [← hxpair']
      simp only [mem_insert, mem_singleton]
      exact not_or.mpr ⟨hxz.symm, hyz.symm⟩
    have hzIx : z ∈ Ix := by
      by_contra hz
      exact hzNotD (mem_sdiff.mpr ⟨hzS, hz⟩)
    have hyx : H.filter (Bare G y) = H.filter (Bare G x) := by
      rw [← hjxy]; exact hjxeq
    have hzx : H.filter (Bare G z) = H.filter (Bare G x) := by
      rcases memXY jz hjzS hjzne hjzf with hjzx | hjzy
      · rw [hjzx] at hjzeq; exact hjzeq.symm
      · rw [hjzy] at hjzeq; exact hjzeq.symm.trans hyx
    exact path_selected_self_disjoint hxP hxIso Tx hzIx hzx
  · have hxpair' : ({x, z} : Finset (Fin 67)) = S \ Ix := by rw [← hjxz]; exact hxpair
    have hyNotD : y ∉ S \ Ix := by
      rw [← hxpair']
      simp only [mem_insert, mem_singleton]
      exact not_or.mpr ⟨Ne.symm hxy, hyz⟩
    have hyIx : y ∈ Ix := by
      by_contra hy
      exact hyNotD (mem_sdiff.mpr ⟨hyS, hy⟩)
    have hzx : H.filter (Bare G z) = H.filter (Bare G x) := by
      rw [← hjxz]; exact hjxeq
    have hyx : H.filter (Bare G y) = H.filter (Bare G x) := by
      rcases memXZ jy hjyS hjyne hjyf with hjyx | hjyz
      · rw [hjyx] at hjyeq; exact hjyeq.symm
      · rw [hjyz] at hjyeq; exact hjyeq.symm.trans hzx
    exact path_selected_self_disjoint hxP hxIso Tx hyIx hyx

open Classical in
/-- Each isolate has a unique twin inside the four-isolate set: exactly one other
isolate shares its exterior pair. -/
theorem path_isolate_twin_unique
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u : Fin 67} (huS : u ∈ pathIsolates G H a b v) :
    ∃ j : Fin 67, j ∈ pathIsolates G H a b v ∧ j ≠ u ∧
      H.filter (Bare G j) = H.filter (Bare G u) ∧
      ∀ w ∈ pathIsolates G H a b v,
        H.filter (Bare G w) = H.filter (Bare G u) → w = u ∨ w = j := by
  classical
  let S := pathIsolates G H a b v
  have hSsub : S ⊆ eightTenHighs G H := fun x hx => pathIsolates_subset a b v hx
  have hScard : S.card = 4 := pathIsolates_card C hp7
  have huP : u ∈ eightTenHighs G H := hSsub huS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨Iu, Tu⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  have hvN : v ∉ Iu := by
    intro hv
    exact path_first_kind_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS Tu hv
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  have hcardS : (Iu ∩ S).card = 2 := by
    rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIso Tu with hleft | hright
    · exact absurd hleft.1 hvN
    · exact hright.2.2.2
  have huNotI : u ∉ Iu := eightTen_hub_not_mem Tu
  have hDcard : (S \ Iu).card = 2 := by
    have hpart := card_sdiff_add_card_inter S Iu
    have hinter : S ∩ Iu = Iu ∩ S := inter_comm _ _
    rw [hinter, hcardS, hScard] at hpart
    omega
  have huD : u ∈ S \ Iu := mem_sdiff.mpr ⟨huS, huNotI⟩
  have hErase : ((S \ Iu).erase u).card = 1 := by
    rw [card_erase_of_mem huD, hDcard]
  obtain ⟨j, hjEq⟩ := card_eq_one.mp hErase
  have hjmem : j ∈ (S \ Iu).erase u := by rw [hjEq]; simp
  have hju : j ≠ u := (mem_erase.mp hjmem).1
  have hjD : j ∈ S \ Iu := (mem_erase.mp hjmem).2
  have hjS : j ∈ S := (mem_sdiff.mp hjD).1
  have hjNotI : j ∉ Iu := (mem_sdiff.mp hjD).2
  have hjP : j ∈ eightTenHighs G H := hSsub hjS
  obtain ⟨hja, hjb, hjv⟩ := pathIsolates_not_mem (G := G) (H := H) hjS
  have hjfilter : H.filter (Bare G j) = H.filter (Bare G u) :=
    path_second_kind_twin C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIso hjP hja hjv hjb Tu hjNotI hju
  refine ⟨j, hjS, hju, hjfilter, ?_⟩
  intro w hwS hgw
  by_cases hwu : w = u
  · exact Or.inl hwu
  · right
    have hwNotI : w ∉ Iu := by
      intro hwI
      exact path_selected_self_disjoint huP hIso Tu hwI hgw
    have hwD : w ∈ S \ Iu := mem_sdiff.mpr ⟨hwS, hwNotI⟩
    have hwErase : w ∈ (S \ Iu).erase u := mem_erase.mpr ⟨hwu, hwD⟩
    rw [hjEq] at hwErase
    exact mem_singleton.mp hwErase

open Classical in
/-- The fiber of the exterior-pair map over an isolate has exactly two members. -/
theorem path_isolate_fiber_card
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u : Fin 67} (huS : u ∈ pathIsolates G H a b v) :
    ((pathIsolates G H a b v).filter
      (fun w => H.filter (Bare G w) = H.filter (Bare G u))).card = 2 := by
  classical
  obtain ⟨j, hjS, hju, hjfilter, huniq⟩ :=
    path_isolate_twin_unique C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS
  have hset : (pathIsolates G H a b v).filter
      (fun w => H.filter (Bare G w) = H.filter (Bare G u)) = {u, j} := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hwS, hgw⟩
      rcases huniq w hwS hgw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨huS, rfl⟩
      · exact ⟨hjS, hjfilter⟩
  rw [hset, card_pair (Ne.symm hju)]

open Classical in
/-- Bare adjacency is symmetric. -/
private theorem bare_symm_twin {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
/-- A twin pair of isolates has an `R,R` exterior pair: a pair containing a `Z`
would have only one high bare contact, but both isolates of the twin group are
bare to it. -/
theorem path_twin_pair_RR
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (_hp7 : (eightTenHighs G H).card = 7)
    {u j : Fin 67} (huS : u ∈ pathIsolates G H a b v)
    (hjS : j ∈ pathIsolates G H a b v) (hju : j ≠ u)
    (hfilter : H.filter (Bare G j) = H.filter (Bare G u)) :
    ∃ x y : Fin 67, H.filter (Bare G u) = {x, y} ∧ x ≠ y ∧
      IsRHigh G H x ∧ IsRHigh G H y := by
  classical
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hjP : j ∈ eightTenHighs G H := pathIsolates_subset a b v hjS
  have hIso : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨Iu, Tu⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  obtain ⟨hXeq, -, -⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso Tu
  obtain ⟨⟨x, y, hXpair, hxy, hprof⟩, -⟩ :=
    isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso Tu
  have hpairEq : H.filter (Bare G u) = {x, y} := hXeq.symm.trans hXpair
  have hZcontra : ∀ z : Fin 67, IsZHigh G H z → (z = x ∨ z = y) → False := by
    intro z hz hzx
    have hzu : z ∈ H.filter (Bare G u) := by
      rw [hpairEq]
      simp only [mem_insert, mem_singleton]
      rcases hzx with rfl | rfl <;> simp
    have hzj : z ∈ H.filter (Bare G j) := by
      rw [hfilter]; exact hzu
    have hufilt : u ∈ H.filter (Bare G z) :=
      mem_filter.mpr ⟨(mem_filter.mp huP).1, bare_symm_twin (mem_filter.mp hzu).2⟩
    have hjfilt : j ∈ H.filter (Bare G z) :=
      mem_filter.mpr ⟨(mem_filter.mp hjP).1, bare_symm_twin (mem_filter.mp hzj).2⟩
    have hsub : ({u, j} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hufilt
      · rw [mem_singleton.mp hw]; exact hjfilt
    have h2 : 2 ≤ (H.filter (Bare G z)).card := by
      have hle := card_le_card hsub
      rwa [card_pair (Ne.symm hju)] at hle
    have h1 : (H.filter (Bare G z)).card = 1 := by
      obtain ⟨hbd, hsp⟩ := hz
      have hc := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) z
      unfold bareContacts at hc
      rw [hbd, hsp] at hc
      simpa using hc
    omega
  rcases hprof with hRR | hTZ | hZT
  · exact ⟨x, y, hpairEq, hxy, hRR.1, hRR.2⟩
  · exact (hZcontra y hTZ.2 (Or.inr rfl)).elim
  · exact (hZcontra x hZT.1 (Or.inl rfl)).elim

#print axioms pathWA_mem
#print axioms pathWA_bare
#print axioms pathWA_unique
#print axioms path_first_kind_contains_wA
#print axioms path_second_kind_avoids_wA
#print axioms path_two_first_kinds_impossible
#print axioms path_first_kind_impossible
#print axioms path_isolate_twin_unique
#print axioms path_isolate_fiber_card
#print axioms path_twin_pair_RR

end Erdos151.Order67.ThirteenHighThirteen
