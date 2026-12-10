import Order67ThirteenHighThirteenPSevenPathTwin

/-!
# The two twin groups of the four isolates

The path-three configuration has four isolates.  Building on the twin
dichotomy, this module packages them into two `2`-element twin groups whose
exterior pairs are disjoint, and records that both exterior pairs consist of
`R` vertices.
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
/-- The four isolates split into two twin groups; the two shared exterior pairs
are disjoint and consist of `R` vertices. -/
theorem path_twin_groups
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7) :
    ∃ u j k l r s t m : Fin 67,
      pathIsolates G H a b v = {u, j, k, l} ∧
      u ≠ j ∧ u ≠ k ∧ u ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      H.filter (Bare G u) = {r, s} ∧ H.filter (Bare G j) = H.filter (Bare G u) ∧
      H.filter (Bare G k) = {t, m} ∧
      H.filter (Bare G l) = H.filter (Bare G k) ∧
      r ≠ s ∧ t ≠ m ∧
      IsRHigh G H r ∧ IsRHigh G H s ∧ IsRHigh G H t ∧ IsRHigh G H m ∧
      Disjoint ({r, s} : Finset (Fin 67)) ({t, m} : Finset (Fin 67)) := by
  classical
  let S := pathIsolates G H a b v
  have hScard : S.card = 4 := pathIsolates_card C hp7
  obtain ⟨u, huS⟩ := card_pos.mp (by rw [hScard]; norm_num)
  have hSsub : S ⊆ eightTenHighs G H := fun x hx => pathIsolates_subset a b v hx
  obtain ⟨j, hjS, hju, hjfilter, huniq⟩ :=
    path_isolate_twin_unique C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS
  have huNej : u ≠ j := Ne.symm hju
  have hsubsetU : ({u, j} : Finset (Fin 67)) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact huS
    · rw [mem_singleton.mp hx]; exact hjS
  have hpairCard : ({u, j} : Finset (Fin 67)).card = 2 := card_pair huNej
  let K := S \ ({u, j} : Finset (Fin 67))
  have hKcard : K.card = 2 := by
    have h := card_sdiff_of_subset hsubsetU
    change (S \ ({u, j} : Finset (Fin 67))).card = 2
    rw [h, hScard, hpairCard]
  obtain ⟨k, l, hkl, hKeq⟩ := card_eq_two.mp hKcard
  have hkK : k ∈ K := by rw [hKeq]; simp
  have hlK : l ∈ K := by rw [hKeq]; simp
  have hkS : k ∈ S := (mem_sdiff.mp hkK).1
  have hlS : l ∈ S := (mem_sdiff.mp hlK).1
  have hkNotPair : k ∉ ({u, j} : Finset (Fin 67)) := (mem_sdiff.mp hkK).2
  have hlNotPair : l ∉ ({u, j} : Finset (Fin 67)) := (mem_sdiff.mp hlK).2
  have hku : k ≠ u := fun h => hkNotPair (h ▸ by simp)
  have hkj : k ≠ j := fun h => hkNotPair (h ▸ by simp)
  have hlu : l ≠ u := fun h => hlNotPair (h ▸ by simp)
  have hlj : l ≠ j := fun h => hlNotPair (h ▸ by simp)
  -- the fiber of `u` is exactly `{u, j}`
  have hfiberU : S.filter (fun w => H.filter (Bare G w) = H.filter (Bare G u)) = {u, j} := by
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
  -- `k` is not in the fiber of `u`
  have hkneU : H.filter (Bare G k) ≠ H.filter (Bare G u) := by
    intro heq
    have hkfiber : k ∈ S.filter (fun w => H.filter (Bare G w) = H.filter (Bare G u)) :=
      mem_filter.mpr ⟨hkS, heq⟩
    rw [hfiberU] at hkfiber
    rcases mem_insert.mp hkfiber with h | h
    · exact hku h
    · exact hkj (mem_singleton.mp h)
  -- the twin of `k` is `l`
  obtain ⟨k', hk'S, hk'ne, hk'filter, -⟩ :=
    path_isolate_twin_unique C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hkS
  have hk'NotPair : k' ∉ ({u, j} : Finset (Fin 67)) := by
    intro hk'
    rcases mem_insert.mp hk' with hku' | hj'
    · apply hkneU
      rw [hku'] at hk'filter
      exact hk'filter.symm
    · apply hkneU
      rw [mem_singleton.mp hj'] at hk'filter
      exact hk'filter.symm.trans hjfilter
  have hk'K : k' ∈ K := mem_sdiff.mpr ⟨hk'S, hk'NotPair⟩
  have hk'eq : k' = l := by
    rw [hKeq] at hk'K
    rcases mem_insert.mp hk'K with h | h
    · exact absurd h hk'ne
    · exact mem_singleton.mp h
  have hfilterL : H.filter (Bare G l) = H.filter (Bare G k) := by
    rw [← hk'eq]
    exact hk'filter
  -- `S = {u, j, k, l}`
  have hUnion : ({u, j} : Finset (Fin 67)) ∪ K = S := by
    ext x
    simp only [K, mem_union, mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hsubsetU h
      · exact h
    · intro hx
      by_cases hxp : x ∈ ({u, j} : Finset (Fin 67))
      · exact Or.inl hxp
      · exact Or.inr ⟨hx, hxp⟩
  have hS_eq : S = {u, j, k, l} := by
    rw [← hUnion, hKeq]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  -- the exterior pairs
  obtain ⟨r, s, hfilterU, hrs, hrR, hsR⟩ :=
    path_twin_pair_RR C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      huS hjS hju hjfilter
  obtain ⟨t, m, hfilterK, htm, htR, hmR⟩ :=
    path_twin_pair_RR C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hkS hlS hkl.symm hfilterL
  -- disjointness of the two exterior pairs
  have huP : u ∈ eightTenHighs G H := hSsub huS
  have hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨Iu, Tu⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
  have hvN : v ∉ Iu := by
    intro hv
    exact path_first_kind_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS Tu hv
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  have hcardS : (Iu ∩ S).card = 2 := by
    rcases path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIsoU Tu with hleft | hright
    · exact absurd hleft.1 hvN
    · exact hright.2.2.2
  have huNotI : u ∉ Iu := eightTen_hub_not_mem Tu
  have hjNotI : j ∉ Iu := by
    intro hjI
    exact path_selected_self_disjoint huP hIsoU Tu hjI hjfilter
  have hDcard : (S \ Iu).card = 2 := by
    have hpart := card_sdiff_add_card_inter S Iu
    have hinter : S ∩ Iu = Iu ∩ S := inter_comm _ _
    rw [hinter, hcardS, hScard] at hpart
    omega
  have hpairSubD : ({u, j} : Finset (Fin 67)) ⊆ S \ Iu := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨huS, huNotI⟩
    · rw [mem_singleton.mp hx]
      exact mem_sdiff.mpr ⟨hjS, hjNotI⟩
  have hSdiffEq : S \ Iu = ({u, j} : Finset (Fin 67)) :=
    (eq_of_subset_of_card_le hpairSubD (by rw [hpairCard, hDcard])).symm
  have hkIu : k ∈ Iu := by
    by_contra hkNi
    have hkD : k ∈ S \ Iu := mem_sdiff.mpr ⟨hkS, hkNi⟩
    rw [hSdiffEq] at hkD
    rcases mem_insert.mp hkD with h | h
    · exact hku h
    · exact hkj (mem_singleton.mp h)
  have hdisj := isolated_exterior_pairs_disjoint huP hIsoU Tu hkIu
  have hdisjPairs : Disjoint ({r, s} : Finset (Fin 67)) ({t, m} : Finset (Fin 67)) := by
    rw [← hfilterU, ← hfilterK]
    exact hdisj
  exact ⟨u, j, k, l, r, s, t, m, hS_eq, huNej, hku.symm, hlu.symm, hkj.symm, hlj.symm, hkl,
    hfilterU, hjfilter, hfilterK, hfilterL, hrs, htm, hrR, hsR, htR, hmR, hdisjPairs⟩

#print axioms path_twin_groups

end Erdos151.Order67.ThirteenHighThirteen
