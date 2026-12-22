import Order67ThirteenHighThirteenPSix
import Order67ThirteenHighThirteenPPure

/-!
# Three low hubs at seven `(10,8)` highs

Let `P` be the set of `(10,8)` highs at thirteen highs, with `|P| = 7`.  Suppose
the ordinary graph on `P` has independence number at most five and the total
number of bare contacts inside `P` is at least five (so, since it is twice the
number of bare edges, at least six: at least three bare edges).

Write `N_P u = P.filter (Bare G u)` for the bare neighbourhood of `u` inside
`P`.  A hub `u` is *bad* when some ordinarily independent `J ⊆ P` has
`N_P u ⊆ J`, `u ∉ J` and `|J| ≥ 5`.  We prove that at most four hubs are bad.
Since `|P| = 7`, three good hubs remain, and those are the three low hubs of
`P_seven_three_low`.

## Reduction

For a bad `u`, independence gives `|J| = 5`, hence `P \ J = {u, w}` for a
unique partner `w`, and `w` is not a bare neighbour of `u`.  Thus every bare
edge of `P` meets `{u, w}`; the complement `P \ {u, w}` is bare independent.
Conversely such a pair produces the bad set `P \ {u, w}`.

## Counting the bad hubs

* If some vertex `m` of `P` has three bare neighbours, every bad pair contains
  `m`, so the bad hubs lie in `P \ N_P m` together with `m`, a set of size
  `7 - d m ≤ 4`.
* Otherwise every vertex has at most two bare neighbours.  For a bad pair
  `(u, w)` the bare-degree sum satisfies `Σ d = 2 (d u + d w)`, so the number
  `e = d u + d w` of bare edges is three or four.
  - If `e = 4`, every bad hub has bare degree two, and at most four vertices of
    a max-degree-two graph with four edges have degree two.
  - If `e = 3`, one member of the bad pair has degree two and the other degree
    one.  All bad hubs lie in `{a, b} ∪ N_P a ∪ N_P b`, which has at most five
    elements.  If the two neighbourhoods meet, it has at most four.  Otherwise
    a leaf of the degree-two hub is not bad, and the set of bad hubs has at most
    four elements.

The `e ≤ 2` case is already handled by `P_seven_F_ge_38_of_internal_le_four`,
so the final `P_seven_F_ge_38` splits on the internal contact sum being at most
four or at least five.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

section GraphCore

variable {P : Finset (Fin 67)}

/-- A hub is bad when an independent set of `P` avoiding it contains its bare
neighbourhood and has at least five elements. -/
private def Bad (G : SimpleGraph (Fin 67)) (P : Finset (Fin 67)) (u : Fin 67) : Prop :=
  ∃ J : Finset (Fin 67), J ⊆ P ∧ G.IsIndepSet (J : Set (Fin 67)) ∧
    (∀ x, x ∈ P → Bare G u x → x ∈ J) ∧ u ∉ J ∧ 5 ≤ J.card

private theorem bare_symm {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨x, hxw, hxu⟩ => h.2 ⟨x, hxu, hxw⟩⟩

private theorem bare_irrefl (u : Fin 67) : ¬ Bare G u u :=
  fun h => G.irrefl h.1

/-- The structure of a bad hub: an omitted partner that is not a bare neighbour
and such that every bare edge meets the pair. -/
private theorem bad_cover_data
    (hP : P.card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ P → J.card ≤ 5)
    {u : Fin 67} (huP : u ∈ P) (hu : Bad G P u) :
    ∃ w : Fin 67, w ∈ P ∧ w ≠ u ∧ ¬ Bare G u w ∧
      (∀ x ∈ P, ∀ y ∈ P, Bare G x y → x = u ∨ x = w ∨ y = u ∨ y = w) := by
  classical
  obtain ⟨J, hJP, hJind, hNJ, huJ, hJ5⟩ := hu
  have hJcard : J.card = 5 := le_antisymm (hindep5 J hJind hJP) hJ5
  have hPsdiff : (P \ J).card = 2 := by
    rw [Finset.card_sdiff_of_subset hJP, hP, hJcard]
  have huPJ : u ∈ P \ J := mem_sdiff.mpr ⟨huP, huJ⟩
  obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hPsdiff
  have hcover : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → x = a ∨ x = b ∨ y = a ∨ y = b := by
    intro x hxP y hyP hxy
    have hnotboth : x ∉ J ∨ y ∉ J := by
      by_contra h
      push_neg at h
      exact hJind h.1 h.2 hxy.1.ne hxy.1
    rcases hnotboth with hxJ | hyJ
    · have hxPJ : x ∈ P \ J := mem_sdiff.mpr ⟨hxP, hxJ⟩
      rw [hEq] at hxPJ
      rcases mem_insert.mp hxPJ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa using h))
    · have hyPJ : y ∈ P \ J := mem_sdiff.mpr ⟨hyP, hyJ⟩
      rw [hEq] at hyPJ
      rcases mem_insert.mp hyPJ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
  have hmemPJ : ∀ z : Fin 67, z ∈ ({a, b} : Finset (Fin 67)) → z ∈ P := by
    intro z hz
    have : z ∈ P \ J := by rw [hEq]; exact hz
    exact (mem_sdiff.mp this).1
  have hnotJ : ∀ z : Fin 67, z ∈ ({a, b} : Finset (Fin 67)) → z ∉ J := by
    intro z hz
    have : z ∈ P \ J := by rw [hEq]; exact hz
    exact (mem_sdiff.mp this).2
  have hu_ab : u ∈ ({a, b} : Finset (Fin 67)) := by rw [← hEq]; exact huPJ
  have ha_mem : a ∈ ({a, b} : Finset (Fin 67)) := by simp
  have hb_mem : b ∈ ({a, b} : Finset (Fin 67)) := by simp
  rcases mem_insert.mp hu_ab with hua | hub
  · subst hua
    refine ⟨b, hmemPJ b hb_mem, ?_, ?_, ?_⟩
    · exact fun h => hab h.symm
    · intro hB
      exact hnotJ b hb_mem (hNJ b (hmemPJ b hb_mem) hB)
    · intro x hxP y hyP hxy
      rcases hcover x hxP y hyP hxy with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · have hub' : u = b := by simpa using hub
    subst hub'
    refine ⟨a, hmemPJ a ha_mem, ?_, ?_, ?_⟩
    · exact hab
    · intro hB
      exact hnotJ a ha_mem (hNJ a (hmemPJ a ha_mem) hB)
    · intro x hxP y hyP hxy
      rcases hcover x hxP y hyP hxy with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))

/-- For a bad pair, the bare-degree sum is twice the sum of the two degrees. -/
private theorem degree_sum_of_cover
    {u w : Fin 67} (huP : u ∈ P) (hwP : w ∈ P) (hwu : w ≠ u)
    (hnot : ¬ Bare G u w)
    (hcover : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → x = u ∨ x = w ∨ y = u ∨ y = w) :
    (∑ z ∈ P, bareContacts G P z) =
      2 * (bareContacts G P u + bareContacts G P w) := by
  classical
  let R := P \ {u, w}
  have hUWsub : ({u, w} : Finset (Fin 67)) ⊆ P := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact huP
    · rw [mem_singleton.mp hx']; exact hwP
  have hRsubP : R ⊆ P := sdiff_subset
  have hneigh (x : Fin 67) (hx : x ∈ R) :
      P.filter (Bare G x) = ({u, w} : Finset (Fin 67)).filter (Bare G x) := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨hyP, hxy⟩ := mem_filter.mp hy
      have hxP : x ∈ P := hRsubP hx
      have hmU : u ∈ ({u, w} : Finset (Fin 67)) := by simp
      have hmW : w ∈ ({u, w} : Finset (Fin 67)) := by simp
      have hxu : x ≠ u := by
        intro h
        exact (mem_sdiff.mp hx).2 (by rw [h]; exact hmU)
      have hxw : x ≠ w := by
        intro h
        exact (mem_sdiff.mp hx).2 (by rw [h]; exact hmW)
      rcases hcover x hxP y hyP hxy with h | h | h | h
      · exact absurd h hxu
      · exact absurd h hxw
      · exact mem_filter.mpr ⟨by rw [h]; exact hmU, hxy⟩
      · exact mem_filter.mpr ⟨by rw [h]; exact hmW, hxy⟩
    · intro y hy
      obtain ⟨hyUW, hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hUWsub hyUW, hxy⟩
  have hcontactU : bareContacts G R u = bareContacts G P u := by
    have hfil : P.filter (Bare G u) = R.filter (Bare G u) := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨hyP, huy⟩ := mem_filter.mp hy
        have hyu : y ≠ u := fun h => bare_irrefl u (h ▸ huy)
        have hyw : y ≠ w := fun h => hnot (h ▸ huy)
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyP, ?_⟩, huy⟩
        intro hyUW
        rcases mem_insert.mp hyUW with h | h
        · exact hyu h
        · exact hyw (mem_singleton.mp h)
      · intro y hy
        exact mem_filter.mpr ⟨hRsubP (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    change (R.filter (Bare G u)).card = (P.filter (Bare G u)).card
    rw [hfil]
  have hcontactW : bareContacts G R w = bareContacts G P w := by
    have hfil : P.filter (Bare G w) = R.filter (Bare G w) := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨hyP, hwy⟩ := mem_filter.mp hy
        have hyw : y ≠ w := fun h => bare_irrefl w (h ▸ hwy)
        have hyu : y ≠ u := fun h => hnot (bare_symm (h ▸ hwy))
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyP, ?_⟩, hwy⟩
        intro hyUW
        rcases mem_insert.mp hyUW with h | h
        · exact hyu h
        · exact hyw (mem_singleton.mp h)
      · intro y hy
        exact mem_filter.mpr ⟨hRsubP (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    change (R.filter (Bare G w)).card = (P.filter (Bare G w)).card
    rw [hfil]
  have hsplit : (∑ z ∈ P, bareContacts G P z) =
      (∑ z ∈ R, bareContacts G P z) +
        ∑ z ∈ ({u, w} : Finset (Fin 67)), bareContacts G P z := by
    simpa only [R] using (Finset.sum_sdiff (s₁ := ({u, w} : Finset (Fin 67)))
      (s₂ := P) (f := fun z => bareContacts G P z) hUWsub).symm
  have hsumR : (∑ z ∈ R, bareContacts G P z) =
      ∑ z ∈ R, bareContacts G ({u, w} : Finset (Fin 67)) z := by
    apply Finset.sum_congr rfl
    intro z hz
    exact congrArg Finset.card (hneigh z hz)
  have hcomm : (∑ z ∈ R, bareContacts G ({u, w} : Finset (Fin 67)) z) =
      ∑ y ∈ ({u, w} : Finset (Fin 67)), bareContacts G R y :=
    sum_bareContacts_comm (G := G) R {u, w}
  have huw : u ≠ w := fun h => hwu h.symm
  have hpair : (∑ y ∈ ({u, w} : Finset (Fin 67)), bareContacts G R y) =
      bareContacts G R u + bareContacts G R w := by
    rw [Finset.sum_pair huw]
  have hUsum : (∑ z ∈ ({u, w} : Finset (Fin 67)), bareContacts G P z) =
      bareContacts G P u + bareContacts G P w := by
    rw [Finset.sum_pair huw]
  calc
    (∑ z ∈ P, bareContacts G P z)
        = (∑ z ∈ R, bareContacts G P z) +
            (bareContacts G P u + bareContacts G P w) := by rw [hsplit, hUsum]
    _ = (∑ y ∈ ({u, w} : Finset (Fin 67)), bareContacts G R y) +
            (bareContacts G P u + bareContacts G P w) := by rw [hsumR, hcomm]
    _ = (bareContacts G R u + bareContacts G R w) +
            (bareContacts G P u + bareContacts G P w) := by rw [hpair]
    _ = (bareContacts G P u + bareContacts G P w) +
            (bareContacts G P u + bareContacts G P w) := by rw [hcontactU, hcontactW]
    _ = 2 * (bareContacts G P u + bareContacts G P w) := by ring

end GraphCore

open Classical in
/-- At seven `(10,8)` highs with independence number at most five and at least
three internal bare edges, at most four hubs are bad. -/
private theorem bad_card_le_four
    (hP : P.card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ P → J.card ≤ 5)
    (hsum : 5 ≤ ∑ u ∈ P, bareContacts G P u) :
    (P.filter (fun u => Bad G P u)).card ≤ 4 := by
  classical
  by_cases hlow : ∀ u ∈ P, bareContacts G P u ≤ 2
  · by_cases hne : (P.filter (fun u => Bad G P u)).Nonempty
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨huP, huBad⟩ := mem_filter.mp hu
      obtain ⟨w, hwP, hwu, hnot, hcover⟩ := bad_cover_data hP hindep5 huP huBad
      have hEeq := degree_sum_of_cover huP hwP hwu hnot hcover
      have hdu : bareContacts G P u ≤ 2 := hlow u huP
      have hdw : bareContacts G P w ≤ 2 := hlow w hwP
      have he3 : 3 ≤ bareContacts G P u + bareContacts G P w := by omega
      by_cases h4 : bareContacts G P u + bareContacts G P w = 4
      · have hsub : P.filter (fun q => Bad G P q) ⊆
            P.filter (fun q => bareContacts G P q = 2) := by
          intro q hq
          obtain ⟨hqP, hqBad⟩ := mem_filter.mp hq
          obtain ⟨w', hw'P, hw'u, hnot', hcover'⟩ := bad_cover_data hP hindep5 hqP hqBad
          have hEeq' := degree_sum_of_cover hqP hw'P hw'u hnot' hcover'
          have hdw' : bareContacts G P w' ≤ 2 := hlow w' hw'P
          have hmul : 2 * (bareContacts G P q + bareContacts G P w') =
              2 * (bareContacts G P u + bareContacts G P w) := by
            rw [← hEeq', hEeq]
          have hsumEq : bareContacts G P q + bareContacts G P w' =
              bareContacts G P u + bareContacts G P w :=
            Nat.mul_left_cancel (by decide : 0 < 2) hmul
          have hdq_le : bareContacts G P q ≤ 2 := hlow q hqP
          have hq2 : bareContacts G P q = 2 := by omega
          exact mem_filter.mpr ⟨hqP, hq2⟩
        have hfilt : (P.filter (fun q => bareContacts G P q = 2)).card ≤ 4 := by
          have hconst : (∑ q ∈ P.filter (fun q => bareContacts G P q = 2),
              bareContacts G P q) =
              2 * (P.filter (fun q => bareContacts G P q = 2)).card := by
            rw [Finset.sum_congr rfl (fun q hq => (mem_filter.mp hq).2)]
            simp [Finset.sum_const, Nat.mul_comm]
          have hle : (∑ q ∈ P.filter (fun q => bareContacts G P q = 2),
              bareContacts G P q) ≤ ∑ q ∈ P, bareContacts G P q :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
          omega
        exact (card_le_card hsub).trans hfilt
      · have heq3 : bareContacts G P u + bareContacts G P w = 3 := by omega
        have hcases : bareContacts G P u = 2 ∧ bareContacts G P w = 1 ∨
            bareContacts G P u = 1 ∧ bareContacts G P w = 2 := by omega
        obtain ⟨a, b, haP, hbP, hab, hda, hdb, hnotab, hcoverab⟩ :
            ∃ a b : Fin 67, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧
              bareContacts G P a = 2 ∧ bareContacts G P b = 1 ∧ ¬ Bare G a b ∧
              (∀ x ∈ P, ∀ y ∈ P, Bare G x y →
                x = a ∨ x = b ∨ y = a ∨ y = b) := by
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨u, w, huP, hwP, fun h => hwu h.symm, h1, h2, hnot, hcover⟩
          · refine ⟨w, u, hwP, huP, hwu, h2, h1, ?_, ?_⟩
            · intro hB; exact hnot (bare_symm hB)
            · intro x hx y hy hxy
              rcases hcover x hx y hy hxy with h | h | h | h <;> tauto
        let Na := P.filter (Bare G a)
        let Nb := P.filter (Bare G b)
        let S : Finset (Fin 67) := ({a, b} : Finset (Fin 67)) ∪ (Na ∪ Nb)
        have hNa : Na.card = 2 := hda
        have hNb : Nb.card = 1 := hdb
        have ha_mem : a ∈ ({a, b} : Finset (Fin 67)) := by simp
        have hb_mem : b ∈ ({a, b} : Finset (Fin 67)) := by simp
        have hBadSubS : P.filter (fun q => Bad G P q) ⊆ S := by
          intro q hq
          obtain ⟨hqP, hqBad⟩ := mem_filter.mp hq
          by_contra hqS
          have hqab : q ∉ ({a, b} : Finset (Fin 67)) :=
            fun h => hqS (mem_union_left _ h)
          have hqNaNb : q ∉ Na ∪ Nb := fun h => hqS (mem_union_right _ h)
          have hqa : q ≠ a := by
            intro h; exact hqab (by rw [h]; exact ha_mem)
          have hqb : q ≠ b := by
            intro h; exact hqab (by rw [h]; exact hb_mem)
          have hna : ¬ Bare G a q := fun hB =>
            hqNaNb (mem_union_left _ (mem_filter.mpr ⟨hqP, hB⟩))
          have hnb : ¬ Bare G b q := fun hB =>
            hqNaNb (mem_union_right _ (mem_filter.mpr ⟨hqP, hB⟩))
          have hdq : bareContacts G P q = 0 := by
            apply card_eq_zero.mpr
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            obtain ⟨hyP, hqy⟩ := mem_filter.mp hy
            rcases hcoverab q hqP y hyP hqy with h | h | h | h
            · exact hqa h
            · exact hqb h
            · exact hna (bare_symm (h ▸ hqy))
            · exact hnb (bare_symm (h ▸ hqy))
          obtain ⟨w', hw'P, hw'u, hnot', hcover'⟩ := bad_cover_data hP hindep5 hqP hqBad
          have hEeq' := degree_sum_of_cover hqP hw'P hw'u hnot' hcover'
          have hdw' : bareContacts G P w' ≤ 2 := hlow w' hw'P
          rw [hdq] at hEeq'
          omega
        have hS5 : S.card ≤ 5 := by
          have h1 : ({a, b} : Finset (Fin 67)).card = 2 := card_pair hab
          have h2 : (Na ∪ Nb).card ≤ Na.card + Nb.card := card_union_le _ _
          have h3 : S.card ≤ ({a, b} : Finset (Fin 67)).card + (Na ∪ Nb).card :=
            card_union_le _ _
          omega
        by_cases hInter : (Na ∩ Nb).Nonempty
        · have hS4 : S.card ≤ 4 := by
            have hinter : 1 ≤ (Na ∩ Nb).card := card_pos.mpr hInter
            have hunion := card_union_add_card_inter Na Nb
            have h2 : (Na ∪ Nb).card ≤ 2 := by omega
            have h3 : S.card ≤ ({a, b} : Finset (Fin 67)).card + (Na ∪ Nb).card :=
              card_union_le _ _
            have h1 : ({a, b} : Finset (Fin 67)).card = 2 := card_pair hab
            omega
          exact (card_le_card hBadSubS).trans hS4
        · -- the two bare neighbourhoods are disjoint
          have hxmem : Na.Nonempty := by
            rw [← card_pos, hNa]; decide
          obtain ⟨x, hxNa⟩ := hxmem
          have hxP : x ∈ P := (mem_filter.mp hxNa).1
          have hax : Bare G a x := (mem_filter.mp hxNa).2
          have hxS : x ∈ S := mem_union_right _ (mem_union_left _ hxNa)
          have hxNotNb : x ∉ Nb := fun hxNb =>
            hInter ⟨x, mem_inter.mpr ⟨hxNa, hxNb⟩⟩
          have hsubsing : ({x} : Finset (Fin 67)) ⊆ Na := by
            intro z hz
            rw [mem_singleton.mp hz]
            exact hxNa
          have hpos : 0 < (Na \ {x}).card := by
            rw [Finset.card_sdiff_of_subset hsubsing, hNa]
            simp
          obtain ⟨y, hyNa, hyx⟩ : ∃ y, y ∈ Na ∧ y ≠ x := by
            have hne : (Na \ {x}).Nonempty := Finset.card_pos.mp hpos
            obtain ⟨y, hy⟩ := hne
            exact ⟨y, (mem_sdiff.mp hy).1, by simpa using (mem_sdiff.mp hy).2⟩
          have hyP : y ∈ P := (mem_filter.mp hyNa).1
          have hay : Bare G a y := (mem_filter.mp hyNa).2
          obtain ⟨z, hzNb⟩ := Finset.card_eq_one.mp hNb
          have hzmem : z ∈ Nb := by rw [hzNb]; exact mem_singleton_self z
          have hzP : z ∈ P := (mem_filter.mp hzmem).1
          have hbz : Bare G b z := (mem_filter.mp hzmem).2
          have hxNotBad : ¬ Bad G P x := by
            intro hxBad
            obtain ⟨w', hw'P, hw'u, hnotx, hcoverx⟩ := bad_cover_data hP hindep5 hxP hxBad
            have e1 := hcoverx a haP y hyP hay
            have e2 := hcoverx b hbP z hzP hbz
            have haxne : a ≠ x := hax.1.ne
            have hxy : x ≠ y := fun h => hyx h.symm
            have hbx : b ≠ x := by
              intro h
              have : Bare G a b := by rw [h]; exact hax
              exact hnotab this
            have hzx : z ≠ x := by
              intro h
              have hxNb : x ∈ Nb := by rw [← h]; exact hzmem
              exact hxNotNb hxNb
            have haz : a ≠ z := by
              intro h
              have : Bare G a b := by rw [h]; exact bare_symm hbz
              exact hnotab this
            have hyb : y ≠ b := by
              intro h
              have : Bare G a b := by rw [← h]; exact hay
              exact hnotab this
            have hyz : y ≠ z := by
              intro h
              have hyNb : y ∈ Nb := by rw [h]; exact hzmem
              exact hInter ⟨y, mem_inter.mpr ⟨hyNa, hyNb⟩⟩
            rcases e1 with h | h | h | h
            · exact haxne h
            · rcases e2 with h2 | h2 | h2 | h2
              · exact hbx h2
              · exact hab (h.trans h2.symm)
              · exact hzx h2
              · exact haz (h.trans h2.symm)
            · exact hxy h.symm
            · rcases e2 with h2 | h2 | h2 | h2
              · exact hbx h2
              · exact hyb (h.trans h2.symm)
              · exact hzx h2
              · exact hyz (h.trans h2.symm)
          have hsubErase : P.filter (fun q => Bad G P q) ⊆ S.erase x := by
            intro q hq
            refine mem_erase.mpr ⟨?_, hBadSubS hq⟩
            intro hqx
            exact hxNotBad (hqx ▸ (mem_filter.mp hq).2)
          calc (P.filter (fun q => Bad G P q)).card
              ≤ (S.erase x).card := card_le_card hsubErase
            _ = S.card - 1 := card_erase_of_mem hxS
            _ ≤ 4 := by omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · push_neg at hlow
    obtain ⟨m, hmP, hm3⟩ := hlow
    have hsub : P.filter (fun u => Bad G P u) ⊆ P.filter (fun x => ¬ Bare G m x) := by
      intro u hu
      obtain ⟨huP, huBad⟩ := mem_filter.mp hu
      obtain ⟨w, hwP, hwu, hnot, hcover⟩ := bad_cover_data hP hindep5 huP huBad
      have hm_eq : m = u ∨ m = w := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨hmu, hmw⟩ := hcon
        have hmU : u ∈ ({u, w} : Finset (Fin 67)) := by simp
        have hmW : w ∈ ({u, w} : Finset (Fin 67)) := by simp
        have hNsub : P.filter (Bare G m) ⊆ ({u, w} : Finset (Fin 67)) := by
          intro y hy
          obtain ⟨hyP, hmy⟩ := mem_filter.mp hy
          rcases hcover m hmP y hyP hmy with h | h | h | h
          · exact absurd h hmu
          · exact absurd h hmw
          · rw [h]; exact hmU
          · rw [h]; exact hmW
        have hcard := card_le_card hNsub
        have hpair : ({u, w} : Finset (Fin 67)).card = 2 := card_pair (fun h => hwu h.symm)
        have hdm : bareContacts G P m = (P.filter (Bare G m)).card := rfl
        omega
      rcases hm_eq with h | h
      · refine mem_filter.mpr ⟨huP, ?_⟩
        rw [h]
        exact bare_irrefl u
      · refine mem_filter.mpr ⟨huP, ?_⟩
        rw [h]
        exact fun hB => hnot (bare_symm hB)
    have hc4 : (P.filter (fun x => ¬ Bare G m x)).card ≤ 4 := by
      have hpart := card_filter_add_card_filter_not (s := P) (p := fun x => Bare G m x)
      have hpart' : (P.filter (fun x => Bare G m x)).card +
          (P.filter (fun x => ¬ Bare G m x)).card = P.card := by
        simpa using hpart
      have hdm : bareContacts G P m = (P.filter (fun x => Bare G m x)).card := rfl
      have hd3 : 3 ≤ bareContacts G P m := by omega
      have hp : P.card = 7 := hP
      omega
    exact (card_le_card hsub).trans hc4

open Classical in
/-- The three-low graph statement at seven `(10,8)` highs. -/
theorem P_seven_three_low_direct
    (hP : (eightTenHighs G H).card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ eightTenHighs G H → J.card ≤ 5)
    (hsum : 5 ≤ ∑ u ∈ eightTenHighs G H,
      bareContacts G (eightTenHighs G H) u) :
    ∃ T : Finset (Fin 67), T ⊆ eightTenHighs G H ∧ T.card = 3 ∧
      ∀ u ∈ T, ∀ J : Finset (Fin 67), J ⊆ eightTenHighs G H →
        G.IsIndepSet (J : Set (Fin 67)) →
        (eightTenHighs G H).filter (Bare G u) ⊆ J → u ∉ J → J.card ≤ 4 := by
  classical
  let P := eightTenHighs G H
  have hbad : (P.filter (fun u => Bad G P u)).card ≤ 4 :=
    bad_card_le_four (P := P) hP hindep5 hsum
  have hgood3 : 3 ≤ (P.filter (fun u => ¬ Bad G P u)).card := by
    have hpart := card_filter_add_card_filter_not (s := P) (p := fun u => Bad G P u)
    have hp : P.card = 7 := hP
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgood3
  refine ⟨T, hTsub.trans (filter_subset _ _), hTcard, ?_⟩
  intro u huT J hJP hJind hNJ huJ
  have hnotbad : ¬ Bad G P u := (mem_filter.mp (hTsub huT)).2
  by_contra hcon
  exact hnotbad ⟨J, hJP, hJind, fun x hxP hxB => hNJ (mem_filter.mpr ⟨hxP, hxB⟩),
    huJ, by omega⟩

open Classical in
/-- At seven `(10,8)` highs, the exclusive lows number at least `38`. -/
theorem P_seven_F_ge_38_direct
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP : (eightTenHighs G H).card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ eightTenHighs G H → J.card ≤ 5) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  by_cases hInt : (∑ u ∈ P, bareContacts G P u) ≤ 4
  · exact P_seven_F_ge_38_of_internal_le_four hG hNo14 hH hLow hSpokes hAlpha hQ hP hInt
  · have hsum : 5 ≤ ∑ u ∈ P, bareContacts G P u := by omega
    obtain ⟨T, hTsub, hTcard, hTgood⟩ :=
      P_seven_three_low_direct hP hindep5 hsum
    let b : Fin 67 → ℕ := fun u => if u ∈ T then 4 else 5
    apply P_seven_F_ge_38_of_three_low hG hNo14 hH hLow hSpokes hAlpha hQ hP b
    · intro u huP Iu TU
      have hsubP : (Iu ∩ P).card ≤ 5 := by
        apply hindep5 (Iu ∩ P)
        · intro x hx y hy hxy hadj
          exact TU.independent (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy hadj
        · exact inter_subset_right
      have hNsub : P.filter (Bare G u) ⊆ Iu ∩ P := by
        intro x hx
        obtain ⟨hxP, hxB⟩ := mem_filter.mp hx
        have hxH : x ∈ H := (mem_filter.mp hxP).1
        have hxold : x ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hxH, hxB⟩
        exact mem_inter.mpr ⟨(mem_inter.mp (TU.oldHighs hxold)).1, hxP⟩
      by_cases huT : u ∈ T
      · have h4 : (Iu ∩ P).card ≤ 4 :=
          hTgood u huT (Iu ∩ P) inter_subset_right
            (fun x hx y hy hxy hadj =>
              TU.independent (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy hadj)
            hNsub (fun h => eightTen_hub_not_mem TU (mem_inter.mp h).1)
        have hb4 : b u = 4 := by simp [b, huT]
        rw [hb4]; exact h4
      · have hb5 : b u = 5 := by simp [b, huT]
        rw [hb5]; exact hsubP
    · intro u _
      show (if u ∈ T then 4 else 5) ≤ 5
      split <;> omega
    · exact ⟨T, hTsub, hTcard, fun u hu => by
        have : b u = 4 := by simp [b, hu]
        rw [this]⟩

open Classical in
theorem P_seven_three_low
    (_hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    (hP : (eightTenHighs G H).card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ eightTenHighs G H → J.card ≤ 5)
    (hsum : 5 ≤ ∑ u ∈ eightTenHighs G H,
      bareContacts G (eightTenHighs G H) u) :
    ∃ T : Finset (Fin 67), T ⊆ eightTenHighs G H ∧ T.card = 3 ∧
      ∀ u ∈ T, ∀ J : Finset (Fin 67), J ⊆ eightTenHighs G H →
        G.IsIndepSet (J : Set (Fin 67)) →
        (eightTenHighs G H).filter (Bare G u) ⊆ J → u ∉ J → J.card ≤ 4 :=
  P_seven_three_low_direct hP hindep5 hsum

open Classical in
theorem P_seven_F_ge_38
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (_hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    (hP : (eightTenHighs G H).card = 7)
    (hindep5 : ∀ J : Finset (Fin 67), G.IsIndepSet (J : Set (Fin 67)) →
      J ⊆ eightTenHighs G H → J.card ≤ 5) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card :=
  P_seven_F_ge_38_direct hG hNo14 hH hLow hSpokes hAlpha hQ hP hindep5

#print axioms P_seven_three_low_direct
#print axioms P_seven_F_ge_38_direct
#print axioms P_seven_F_ge_38

end Erdos151.Order67.ThirteenHighThirteen
