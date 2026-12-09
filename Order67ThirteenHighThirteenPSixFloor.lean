import Order67ThirteenHighThirteenPPure
import Order67ThirteenHighThirteenPSixTwo

/-!
# The unconditional floor `F >= 34` at six `(10,8)` highs

Let `P = (10,8)` with `|P| = 6`.  On `P` the bare graph is triangle-free with
maximum degree at most two.  If there is no independent five-set, then every
terminal selects at most four members of `P`, and `F >= 36`.  If an independent
five-set `J` exists, all `P`-edges are incident with the single omitted vertex
`q`: if `q` has at most one `P`-neighbour the internal contact count is at most
two, and if it has two then `J` and `q` feed the two-edge refinement.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- With an independent five-set `J` of `P`, every internal `P`-contact is
incident with the single vertex of `P \ J`; hence the internal contact sum is
twice the contact count of that vertex. -/
theorem P_six_internal_eq_two_mul_leftover
    (hP6 : (eightTenHighs G H).card = 6)
    {J : Finset (Fin 67)} (hJind : G.IsIndepSet J)
    (hJsub : J ⊆ eightTenHighs G H) (hJ5 : J.card = 5) :
    (∑ u ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) u) =
      2 * ∑ u ∈ eightTenHighs G H \ J, bareContacts G (eightTenHighs G H) u := by
  classical
  let P := eightTenHighs G H
  let O := P \ J
  have hP6' : P.card = 6 := hP6
  have hJ5' : J.card = 5 := hJ5
  have hJsubP : J ⊆ P := hJsub
  have hOcard : O.card = 1 := by
    have h := card_sdiff_of_subset hJsubP
    have h' : O.card = P.card - J.card := h
    omega
  obtain ⟨q, hqO⟩ := Finset.card_eq_one.mp hOcard
  have hdisj : Disjoint J O := by
    apply Finset.disjoint_left.mpr
    intro x hxJ hxO
    exact (mem_sdiff.mp hxO).2 hxJ
  have hunion : J ∪ O = P := by
    ext x
    simp only [O, mem_union, mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, -⟩)
      · exact hJsubP hx
      · exact hx
    · intro hxP
      by_cases hxJ : x ∈ J
      · exact Or.inl hxJ
      · exact Or.inr ⟨hxP, hxJ⟩
  -- contacts inside `J` vanish by independence
  have hzeroJ : ∀ u ∈ J, bareContacts G J u = 0 := by
    intro u hu
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvJ, hB⟩ := mem_filter.mp hv
    exact hJind hu hvJ hB.1.ne hB.1
  -- contacts inside `O` vanish since `O` is a singleton
  have hzeroO : ∀ u ∈ O, bareContacts G O u = 0 := by
    intro u hu
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvO, hB⟩ := mem_filter.mp hv
    have hvq : v = q := by
      rw [hqO] at hvO
      exact mem_singleton.mp hvO
    have huq : u = q := by
      rw [hqO] at hu
      exact mem_singleton.mp hu
    rw [huq, hvq] at hB
    exact hB.1.ne rfl
  have hcontactJ : ∀ u ∈ J, bareContacts G P u = bareContacts G O u := by
    intro u hu
    have h := bareContacts_union_disjoint (G := G) hdisj u
    rw [hunion] at h
    have hz := hzeroJ u hu
    omega
  have hcontactO : ∀ u ∈ O, bareContacts G P u = bareContacts G J u := by
    intro u hu
    have h := bareContacts_union_disjoint (G := G) hdisj u
    rw [hunion] at h
    have hz := hzeroO u hu
    omega
  have hsplit := Finset.sum_sdiff (f := fun u => bareContacts G P u) hJsubP
  -- `sum_sdiff` gives `sum_P = sum_O + sum_J`
  calc
    (∑ u ∈ P, bareContacts G P u)
        = (∑ u ∈ O, bareContacts G P u) + ∑ u ∈ J, bareContacts G P u := hsplit.symm
    _ = (∑ u ∈ O, bareContacts G J u) + ∑ u ∈ J, bareContacts G O u := by
          rw [sum_congr rfl hcontactO, sum_congr rfl hcontactJ]
    _ = (∑ u ∈ O, bareContacts G J u) + ∑ u ∈ O, bareContacts G J u := by
          rw [sum_bareContacts_comm (G := G) J O]
    _ = 2 * ∑ u ∈ O, bareContacts G P u := by
          rw [sum_congr rfl hcontactO]
          ring

open Classical in
/-- At six `(10,8)` highs the exclusive-low set has at least thirty-four
members. -/
theorem P_six_F_ge_34
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp6 : (eightTenHighs G H).card = 6) :
    34 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hp6' : P.card = 6 := hp6
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  -- internal contact sum is at most twice any single-vertex contact count
  have hIntNonempty :
      ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ P → J.card = 5 →
        (∑ u ∈ P, bareContacts G P u) ≤ 2 * ∑ u ∈ P \ J, bareContacts G P u := by
    intro J hJind hJsub hJ5
    have h := P_six_internal_eq_two_mul_leftover (G := G) (H := H) (J := J) hp6' hJind hJsub hJ5
    have h' : (∑ u ∈ P, bareContacts G P u) =
        2 * ∑ u ∈ P \ J, bareContacts G P u := by
      simpa only [P] using h
    exact le_of_eq h'
  by_cases hInd6 : ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J ⊆ P ∧ J.card = 6
  · -- `P` itself is independent, so there is no internal edge
    obtain ⟨J, hJind, hJsub, hJcard⟩ := hInd6
    have hJE : J = P := by
      apply eq_of_subset_of_card_le hJsub
      omega
    have hInt0 : (∑ u ∈ P, bareContacts G P u) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvP, hB⟩ := mem_filter.mp hv
      have hvJ : v ∈ J := hJE ▸ hvP
      have huJ : u ∈ J := hJE ▸ hu
      exact hJind huJ hvJ hB.1.ne hB.1
    have hInt : (∑ u ∈ P, bareContacts G P u) ≤ 2 := by omega
    exact P_six_F_ge_34_of_internal_le_two hG hNo14 hH hLow hSpokes hAlpha hQ hp6 hInt
  · by_cases hInd5 : ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J ⊆ P ∧ J.card = 5
    · obtain ⟨J, hJind, hJsub, hJ5⟩ := hInd5
      have hOcard : (P \ J).card = 1 := by
        rw [card_sdiff_of_subset hJsub]
        omega
      obtain ⟨q, hqO⟩ := Finset.card_eq_one.mp hOcard
      have hqP' : q ∈ P := by
        have : q ∈ P \ J := by rw [hqO]; simp
        exact (mem_sdiff.mp this).1
      have hPle2 : bareContacts G P q ≤ 2 := by
        have hle : bareContacts G P q ≤ bareContacts G H q := by
          apply card_le_card
          intro x hx
          exact mem_filter.mpr ⟨hPsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
        have h2 := P_high_contacts_eq_two (G := G) (H := H) (u := q) hqP'
        omega
      by_cases hq2 : bareContacts G P q = 2
      · exact P_six_F_ge_34_of_two_edges hG hNo14 hH hLow hSpokes hAlpha hQ hp6
          ⟨J, hJind, hJsub, hJ5⟩ ⟨q, hqP', hq2⟩
      · have hqle1 : bareContacts G P q ≤ 1 := by omega
        have hInt : (∑ u ∈ P, bareContacts G P u) ≤ 2 := by
          have h := hIntNonempty J hJind hJsub hJ5
          have hsum : (∑ u ∈ P \ J, bareContacts G P u) = bareContacts G P q := by
            rw [hqO, sum_singleton]
          rw [hsum] at h
          omega
        exact P_six_F_ge_34_of_internal_le_two hG hNo14 hH hLow hSpokes hAlpha hQ hp6 hInt
    · -- no independent five-set exists
      have hIndep4 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ P → J.card ≤ 4 := by
        intro J hJind hJsub
        by_contra hbig
        have h5 : 5 ≤ J.card := by omega
        obtain ⟨J', hJ'sub, hJ'card⟩ := exists_subset_card_eq h5
        have hJ'ind : G.IsIndepSet J' := by
          intro a ha b hb hne
          exact hJind (hJ'sub ha) (hJ'sub hb) hne
        exact hInd5 ⟨J', hJ'ind, Subset.trans hJ'sub hJsub, hJ'card⟩
      have h := F_ge_of_indep_le hG hNo14 hH hLow hSpokes hAlpha hQ (k := 4) (by norm_num) hIndep4
      have hp6' : (eightTenHighs G H).card = 6 := hp6
      omega

#print axioms P_six_internal_eq_two_mul_leftover
#print axioms P_six_F_ge_34

open Classical in
/-- Every maximum thirteen-set at six `(10,8)` highs has at most seven high
anchors. -/
theorem P_six_width_le_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp6 : (eightTenHighs G H).card = 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (I ∩ H).card ≤ 7 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFge : 34 ≤ (exclusiveLowSet G H P).card :=
    P_six_F_ge_34 hG hNo14 hH hLow hSpokes hAlpha hQ hp6
  have hFbound := exclusive_low_card_le (H := H) (X := P) hNo14 hLow hPsubH hI hI13
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI hI13
  have ht6 : 6 ≤ (I ∩ H).card := hprof.2.1
  have ht13 : (I ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  have hXinter : (P ∩ I).card ≤ (I ∩ H).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hPsubH (mem_inter.mp hv).1⟩
  change (exclusiveLowSet G H P).card ≤
    5 * (13 - (I ∩ H).card) + (P ∩ I).card at hFbound
  omega

open Classical in
/-- Every maximum thirteen-set at six `(10,8)` highs has six or seven high
anchors. -/
theorem P_six_width_eq_six_or_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp6 : (eightTenHighs G H).card = 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (I ∩ H).card = 6 ∨ (I ∩ H).card = 7 := by
  have hle := P_six_width_le_seven hG hNo14 hH hLow hSpokes hAlpha hQ hp6 hI hI13
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI hI13
  have hge : 6 ≤ (I ∩ H).card := hprof.2.1
  omega

#print axioms P_six_width_le_seven
#print axioms P_six_width_eq_six_or_seven

end Erdos151.Order67.ThirteenHighThirteen
