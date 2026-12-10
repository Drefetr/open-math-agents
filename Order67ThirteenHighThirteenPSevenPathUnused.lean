import Order67ThirteenHighThirteenPSevenPathRemaining

/-!
# The two unused outside vertices of the path-three twins

Starting from the two `R,R` twin groups of the four isolates, this module
identifies the two remaining outside highs `w,z`: the complement inside
`H \ P` of the four `R` vertices.  Each of the four `R` vertices has exactly
one high bare edge into `{w,z}`, and no high bare edge to the path vertices.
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
/-- The complement in `H \ P` of the four twin-pair `R` vertices consists of
two unused outside highs `w,z`, and each `R` vertex has its high bare row
inside its own twin group together with `{w,z}`. -/
theorem path_unused_structure
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7) :
    ∃ u j k l r s t m w z : Fin 67,
      pathIsolates G H a b v = {u, j, k, l} ∧
      u ≠ j ∧ u ≠ k ∧ u ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      H.filter (Bare G u) = {r, s} ∧
      H.filter (Bare G j) = H.filter (Bare G u) ∧
      H.filter (Bare G k) = {t, m} ∧
      H.filter (Bare G l) = H.filter (Bare G k) ∧
      r ≠ s ∧ t ≠ m ∧
      IsRHigh G H r ∧ IsRHigh G H s ∧ IsRHigh G H t ∧ IsRHigh G H m ∧
      Disjoint ({r, s} : Finset (Fin 67)) ({t, m} : Finset (Fin 67)) ∧
      ((H \ eightTenHighs G H) \
        (({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))) = {w, z} ∧
      w ≠ z ∧
      H.filter (Bare G r) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}) ∧
      H.filter (Bare G s) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}) ∧
      H.filter (Bare G t) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z}) ∧
      H.filter (Bare G m) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z}) := by
  classical
  obtain ⟨u, j, k, l, r, s, t, m, hS_eq, huj, huk, hul, hjk, hjl, hkl,
    hur, hjf, hkt, hlt, hrs, htm, hrR, hsR, htR, hmR, hdisj⟩ :=
    path_twin_groups C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
  -- membership of the isolate hubs and the `R` vertices
  have huS : u ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hkS : k ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hkP : k ∈ eightTenHighs G H := pathIsolates_subset a b v hkS
  have hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  have hIsoK : ∀ w ∈ eightTenHighs G H, ¬ Bare G k w := pathIsolates_iso C hkS
  have hrFil : r ∈ H.filter (Bare G u) := by rw [hur]; simp
  have hsFil : s ∈ H.filter (Bare G u) := by rw [hur]; simp
  have htFil : t ∈ H.filter (Bare G k) := by rw [hkt]; simp
  have hmFil : m ∈ H.filter (Bare G k) := by rw [hkt]; simp
  have hrHP : r ∈ H \ eightTenHighs G H :=
    isolated_high_neighbours_outside huP hIsoU hrFil
  have hsHP : s ∈ H \ eightTenHighs G H :=
    isolated_high_neighbours_outside huP hIsoU hsFil
  have htHP : t ∈ H \ eightTenHighs G H :=
    isolated_high_neighbours_outside hkP hIsoK htFil
  have hmHP : m ∈ H \ eightTenHighs G H :=
    isolated_high_neighbours_outside hkP hIsoK hmFil
  -- the four `R` vertices lie in `H \ P`
  have hsubUnion : ((({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))) ⊆
      H \ eightTenHighs G H := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · rcases mem_insert.mp hx1 with rfl | hx1
      · exact hrHP
      · rw [mem_singleton.mp hx1]; exact hsHP
    · rcases mem_insert.mp hx2 with rfl | hx2
      · exact htHP
      · rw [mem_singleton.mp hx2]; exact hmHP
  have hHPcard : (H \ eightTenHighs G H).card = 6 := by
    have hsub : eightTenHighs G H ⊆ H := fun x hx => (mem_filter.mp hx).1
    have hinter : H ∩ eightTenHighs G H = eightTenHighs G H := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have hpart := card_sdiff_add_card_inter H (eightTenHighs G H)
    rw [hinter, hH, hp7] at hpart
    omega
  have hunioncard : ((({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))).card = 4 := by
    rw [card_union_of_disjoint hdisj, card_pair hrs, card_pair htm]
  have hUcard : ((H \ eightTenHighs G H) \
      (({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))).card = 2 := by
    rw [card_sdiff_of_subset hsubUnion, hHPcard, hunioncard]
  obtain ⟨w, z, hwz, hUeq⟩ := card_eq_two.mp hUcard
  -- the high bare rows of the four `R` vertices
  have hsubR : H.filter (Bare G r) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}) := by
    have h := path_R_filter_subset_unused C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hS_eq hjf hur hkt hlt hrs hdisj huj huk.symm hjk.symm hul.symm hjl.symm hkl
    rw [hUeq] at h
    exact h
  have hsubS : H.filter (Bare G s) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}) := by
    have hxPairS : H.filter (Bare G u) = {s, r} := by
      rw [hur, Finset.pair_comm]
    have hdisjS : Disjoint ({s, r} : Finset (Fin 67)) ({t, m} : Finset (Fin 67)) := by
      rw [Finset.pair_comm s r]; exact hdisj
    have h := path_R_filter_subset_unused C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      hS_eq hjf hxPairS hkt hlt hrs.symm hdisjS huj huk.symm hjk.symm hul.symm hjl.symm hkl
    have hunused : ((H \ eightTenHighs G H) \
        (({s, r} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))) = {w, z} := by
      rw [Finset.pair_comm s r, hUeq]
    rw [hunused] at h
    exact h
  have hS_eq' : pathIsolates G H a b v = {k, l, u, j} := by
    rw [hS_eq]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have hsubT : H.filter (Bare G t) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z}) := by
    have h := path_R_filter_subset_unused C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      (u := k) (j := l) (k := u) (l := j) (x := t) (y := m) (t := r) (m := s)
      hS_eq' hlt hkt hur hjf htm hdisj.symm hkl huk hul hjk hjl huj
    have hunused : ((H \ eightTenHighs G H) \
        (({t, m} : Finset (Fin 67)) ∪ ({r, s} : Finset (Fin 67)))) = {w, z} := by
      rw [Finset.union_comm ({t, m} : Finset (Fin 67)) ({r, s} : Finset (Fin 67)), hUeq]
    rw [hunused] at h
    exact h
  have hsubM : H.filter (Bare G m) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z}) := by
    have hxPairM : H.filter (Bare G k) = {m, t} := by
      rw [hkt, Finset.pair_comm]
    have hdisjM : Disjoint ({m, t} : Finset (Fin 67)) ({r, s} : Finset (Fin 67)) := by
      rw [Finset.pair_comm m t]
      exact hdisj.symm
    have h := path_R_filter_subset_unused C hG hNo14 hH hLow hSpokes hAlpha hQ hp7
      (u := k) (j := l) (k := u) (l := j) (x := m) (y := t) (t := r) (m := s)
      hS_eq' hlt hxPairM hur hjf htm.symm hdisjM hkl huk hul hjk hjl huj
    have hunused : ((H \ eightTenHighs G H) \
        (({m, t} : Finset (Fin 67)) ∪ ({r, s} : Finset (Fin 67)))) = {w, z} := by
      rw [Finset.pair_comm m t,
        Finset.union_comm ({t, m} : Finset (Fin 67)) ({r, s} : Finset (Fin 67)), hUeq]
    rw [hunused] at h
    exact h
  exact ⟨u, j, k, l, r, s, t, m, w, z, hS_eq, huj, huk, hul, hjk, hjl, hkl,
    hur, hjf, hkt, hlt, hrs, htm, hrR, hsR, htR, hmR, hdisj, hUeq, hwz,
    hsubR, hsubS, hsubT, hsubM⟩

#print axioms path_unused_structure

end Erdos151.Order67.ThirteenHighThirteen
