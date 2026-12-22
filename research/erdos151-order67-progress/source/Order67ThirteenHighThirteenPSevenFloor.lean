import Order67ThirteenHighThirteenPSevenThree

/-!
# The unconditional `p = 7` exclusive-low floor

At `|P| = 7` the exclusive lows of `P` number at least `38`, with no assumption
on the independence number of `G[P]`.

If `G[P]` has an independent six-set `J`, every bare edge inside `P` meets the
single vertex `P \ J`.  That vertex has at most two `P`-neighbours, so there are
at most two internal edges and at most four internal bare contacts.  The
internal-contact floor then gives `F >= 4 * 7 + (14 - 4) = 38`.

Otherwise every independent subset of `P` has at most five vertices, and the
three-low graph lemma of `PSevenThree` gives `F >= 38`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_floor {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
private theorem bareContacts_singleton (x u : Fin 67) :
    bareContacts G ({u} : Finset (Fin 67)) x = if Bare G x u then 1 else 0 := by
  classical
  change (({u} : Finset (Fin 67)).filter (Bare G x)).card = if Bare G x u then 1 else 0
  by_cases h : Bare G x u
  · rw [if_pos h]
    have hfil : ({u} : Finset (Fin 67)).filter (Bare G x) = {u} := by
      apply Finset.filter_eq_self.mpr
      intro y hy
      rw [mem_singleton.mp hy]
      exact h
    rw [hfil]; simp
  · rw [if_neg h]
    apply card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyu, hyB⟩ := mem_filter.mp hy
    exact h (mem_singleton.mp hyu ▸ hyB)

open Classical in
/-- Six independent vertices inside a seven-set leave a single further vertex;
all internal edges are incident to it, so there are at most four internal
contacts. -/
theorem internal_contacts_le_four_of_indep_six
    {P J : Finset (Fin 67)}
    (hP : P.card = 7) (hJP : J ⊆ P)
    (hJind : G.IsIndepSet (J : Set (Fin 67))) (hJ6 : J.card = 6)
    (hContact : ∀ u ∈ P, bareContacts G P u ≤ 2) :
    (∑ u ∈ P, bareContacts G P u) ≤ 4 := by
  classical
  have hPJ : (P \ J).card = 1 := by
    rw [card_sdiff_of_subset hJP, hP, hJ6]
  obtain ⟨u, huPJ⟩ := Finset.card_eq_one.mp hPJ
  have huP : u ∈ P := by
    have : u ∈ P \ J := by rw [huPJ]; simp
    exact (mem_sdiff.mp this).1
  have huNotJ : u ∉ J := by
    have : u ∈ P \ J := by rw [huPJ]; simp
    exact (mem_sdiff.mp this).2
  have hPdisj : Disjoint J (P \ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 hx
  have hPunion : J ∪ (P \ J) = P := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, -⟩)
      · exact hJP hx
      · exact hx
    · intro hx
      by_cases hxJ : x ∈ J
      · exact Or.inl hxJ
      · exact Or.inr ⟨hx, hxJ⟩
  have hJzero : ∀ x ∈ J, bareContacts G J x = 0 := by
    intro x hx
    apply card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyJ, hyB⟩ := mem_filter.mp hy
    exact hJind hx hyJ hyB.1.ne hyB.1
  have hsplit (x : Fin 67) :
      bareContacts G P x = bareContacts G J x + bareContacts G (P \ J) x := by
    have h := bareContacts_union_disjoint (G := G) hPdisj x
    rw [hPunion] at h
    exact h
  have hJsum : (∑ x ∈ J, bareContacts G P x) = bareContacts G P u := by
    have hpoint : ∀ x ∈ J, bareContacts G P x =
        (if Bare G x u then 1 else 0) := by
      intro x hx
      rw [hsplit, hJzero x hx, Nat.zero_add, huPJ, bareContacts_singleton]
    rw [sum_congr rfl hpoint]
    -- the sum of the indicators counts the neighbours of `u` inside `J`
    have hindic : (∑ x ∈ J, (if Bare G x u then 1 else 0)) =
        (J.filter (Bare G u)).card := by
      rw [sum_boole]
      apply congrArg Finset.card
      ext x
      simp only [mem_filter]
      exact ⟨fun hx => ⟨hx.1, bare_symm_floor hx.2⟩,
        fun hx => ⟨hx.1, bare_symm_floor hx.2⟩⟩
    rw [hindic]
    -- and `bareContacts G P u` is the same set of neighbours
    have hfil : P.filter (Bare G u) = J.filter (Bare G u) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxP, hux⟩ := mem_filter.mp hx
        have hxNotU : x ≠ u := hux.1.ne'
        have hxJ : x ∈ J := by
          by_contra hxNotJ
          have hxPJ : x ∈ P \ J := mem_sdiff.mpr ⟨hxP, hxNotJ⟩
          rw [huPJ] at hxPJ
          exact hxNotU (mem_singleton.mp hxPJ)
        exact mem_filter.mpr ⟨hxJ, hux⟩
      · intro hx
        exact mem_filter.mpr ⟨hJP (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    rw [show bareContacts G P u = (P.filter (Bare G u)).card from rfl, hfil]
  have hPsum : (∑ x ∈ P, bareContacts G P x) =
      (∑ x ∈ J, bareContacts G P x) + bareContacts G P u := by
    have h := Finset.sum_union hPdisj (f := fun x => bareContacts G P x)
    rw [hPunion] at h
    have hsingle : (∑ x ∈ P \ J, bareContacts G P x) = bareContacts G P u := by
      rw [huPJ, sum_singleton]
    rw [hsingle] at h
    exact h
  rw [hPsum, hJsum]
  have hcu := hContact u huP
  omega

open Classical in
/-- At seven `(10,8)` highs the exclusive lows number at least `38`. -/
theorem P_seven_F_ge_38_unconditional_direct
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  by_cases h6 : ∃ J : Finset (Fin 67),
      G.IsIndepSet (J : Set (Fin 67)) ∧ J ⊆ P ∧ J.card = 6
  · obtain ⟨J, hJind, hJsub, hJ6⟩ := h6
    have hContact : ∀ u ∈ P, bareContacts G P u ≤ 2 := by
      intro u hu
      have hle : bareContacts G P u ≤ bareContacts G H u := by
        apply card_le_card
        intro x hx
        exact mem_filter.mpr ⟨hPsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      have h2 := P_high_contacts_eq_two (G := G) (H := H) hu
      omega
    have hInt := internal_contacts_le_four_of_indep_six
      (G := G) (P := P) (J := J) (by simpa [P] using hp7) hJsub hJind hJ6 hContact
    exact P_seven_F_ge_38_of_internal_le_four hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hInt
  · have hindep5 : ∀ J : Finset (Fin 67),
        G.IsIndepSet (J : Set (Fin 67)) → J ⊆ eightTenHighs G H → J.card ≤ 5 := by
      intro J hJind hJsub
      by_contra hbig
      have h6le : 6 ≤ J.card := by omega
      obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq h6le
      have hKind : G.IsIndepSet (K : Set (Fin 67)) := by
        intro x hx y hy hxy hadj
        exact hJind (hKsub hx) (hKsub hy) hxy hadj
      exact h6 ⟨K, hKind, hKsub.trans hJsub, hKcard⟩
    exact P_seven_F_ge_38_direct hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hindep5

#print axioms internal_contacts_le_four_of_indep_six
open Classical in
theorem P_seven_F_ge_38_unconditional
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (_hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    (hp7 : (eightTenHighs G H).card = 7) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card :=
  P_seven_F_ge_38_unconditional_direct hG hNo14 hH hLow hSpokes hAlpha hQ hp7

#print axioms P_seven_F_ge_38_unconditional

end Erdos151.Order67.ThirteenHighThirteen
