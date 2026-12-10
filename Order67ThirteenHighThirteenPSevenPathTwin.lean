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
      j ≠ u ∧ H.filter (Bare G j) = H.filter (Bare G u) := by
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
    exact ⟨j, hjS, hju, hfilter⟩

#print axioms pathIsolates_subset
#print axioms pathIsolates_not_mem
#print axioms pathIsolates_iso
#print axioms path_first_kind_no_twin
#print axioms path_second_kind_exists_twin

end Erdos151.Order67.ThirteenHighThirteen
