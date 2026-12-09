import Order67ThirteenHighThirteenPIndep

/-!
# The `p = 6` two-edge refinement

If `α(G[P]) = 5` with `|P| = 6`, an independent five-set leaves one outside
vertex `q`, and all internal edges are incident to `q`.  In the two-edge case
`q` has neighbours `s,t`.  A terminal at `s` keeps `q` but must exclude `t`, so
it selects at most four members of `P`; likewise at `t`.  The per-vertex max
bound then gives `Σ max(d_out, 6-b) ≥ 10` and `F ≥ 4·6 + 10 = 34`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_six2 {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
theorem P_six_F_ge_34_of_two_edges
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp6 : (eightTenHighs G H).card = 6)
    (hFive : ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ J ⊆ eightTenHighs G H ∧ J.card = 5)
    (hQtwo : ∃ q ∈ eightTenHighs G H,
      bareContacts G (eightTenHighs G H) q = 2) :
    34 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hp6' : P.card = 6 := hp6
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  obtain ⟨J, hJind, hJsub, hJcard⟩ := hFive
  have hPJ : (P \ J).card = 1 := by
    rw [card_sdiff_of_subset hJsub, hp6', hJcard]
  obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hPJ
  obtain ⟨q, hqP, hqq⟩ := hQtwo
  have hqNotJ : q ∉ J := by
    intro hqJ
    have hsub : (P.filter (Bare G q)) ⊆ P \ J := by
      intro z hz
      obtain ⟨hzP, hzB⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨hzP, ?_⟩
      intro hzJ
      exact (hJind hqJ hzJ hzB.1.ne hzB.1).elim
    have hle : bareContacts G P q ≤ (P \ J).card := card_le_card hsub
    rw [hPJ, hqq] at hle
    omega
  have hq_eq : q = q0 := by
    have : q ∈ P \ J := mem_sdiff.mpr ⟨hqP, hqNotJ⟩
    rw [hq0] at this
    exact mem_singleton.mp this
  have hPJq : P \ J = {q} := by rw [hq0, hq_eq]
  have hJout : ∀ z ∈ P, z ∉ J → z = q := by
    intro z hzP hzNotJ
    have : z ∈ P \ J := mem_sdiff.mpr ⟨hzP, hzNotJ⟩
    rw [hPJq] at this
    exact mem_singleton.mp this
  have hqq' : (P.filter (Bare G q)).card = 2 := hqq
  obtain ⟨s, t, hst, hfilt⟩ := Finset.card_eq_two.mp hqq'
  have hsFil : s ∈ P.filter (Bare G q) := by rw [hfilt]; simp
  have htFil : t ∈ P.filter (Bare G q) := by rw [hfilt]; simp
  have hsP : s ∈ P := (mem_filter.mp hsFil).1
  have htP : t ∈ P := (mem_filter.mp htFil).1
  have hsB : Bare G q s := (mem_filter.mp hsFil).2
  have htB : Bare G q t := (mem_filter.mp htFil).2
  have hsq : s ≠ q := hsB.1.ne'
  have htq : t ≠ q := htB.1.ne'
  have hsJ : s ∈ J := by
    by_contra h; exact hsq (hJout s hsP h)
  have htJ : t ∈ J := by
    by_contra h; exact htq (hJout t htP h)
  -- internal degree of `s` and `t` is one
  have hdeg_s : bareContacts G P s = 1 := by
    have hfilter : P.filter (Bare G s) = {q} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzP, hzB⟩ := mem_filter.mp hz
        by_cases hzJ : z ∈ J
        · exact (hJind hsJ hzJ hzB.1.ne hzB.1).elim
        · exact mem_singleton.mpr (hJout z hzP hzJ)
      · intro hz
        rw [mem_singleton] at hz
        subst hz
        exact mem_filter.mpr ⟨hqP, bare_symm_six2 hsB⟩
    change (P.filter (Bare G s)).card = 1
    rw [hfilter]; simp
  have hdeg_t : bareContacts G P t = 1 := by
    have hfilter : P.filter (Bare G t) = {q} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzP, hzB⟩ := mem_filter.mp hz
        by_cases hzJ : z ∈ J
        · exact (hJind htJ hzJ hzB.1.ne hzB.1).elim
        · exact mem_singleton.mpr (hJout z hzP hzJ)
      · intro hz
        rw [mem_singleton] at hz
        subst hz
        exact mem_filter.mpr ⟨hqP, bare_symm_six2 htB⟩
    change (P.filter (Bare G t)).card = 1
    rw [hfilter]; simp
  have hdeg_iso : ∀ z ∈ P, z ≠ q → z ≠ s → z ≠ t → bareContacts G P z = 0 := by
    intro z hzP hzq hzs hzt
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxP, hxB⟩ := mem_filter.mp hx
    have hzJ : z ∈ J := by
      by_contra h; exact hzq (hJout z hzP h)
    by_cases hxJ : x ∈ J
    · exact (hJind hzJ hxJ hxB.1.ne hxB.1).elim
    · have hxq : x = q := hJout x hxP hxJ
      subst x
      have hmem : z ∈ P.filter (Bare G q) := mem_filter.mpr ⟨hzP, bare_symm_six2 hxB⟩
      rw [hfilt] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact hzs h
      · exact hzt h
  let bf : Fin 67 → ℕ := fun u => if u = s then 4 else if u = t then 4 else 6
  have hb : ∀ (u : Fin 67) (hu : u ∈ P) (Iu : Finset (Fin 67)),
      EightTenThirteenTerminal G H u Iu → (Iu ∩ P).card ≤ bf u := by
    intro u hu Iu T
    by_cases hus : u = s
    · subst u
      have hsub : Iu ∩ P ⊆ (P.erase s).erase t := by
        intro z hz
        obtain ⟨hzI, hzP⟩ := mem_inter.mp hz
        have hzs : z ≠ s := fun h => eightTen_hub_not_mem T (h ▸ hzI)
        have hzt : z ≠ t := by
          intro h
          subst h
          have hqI : q ∈ Iu := by
            have hqIH : q ∈ Iu ∩ H :=
              T.oldHighs (mem_filter.mpr ⟨hPsubH hqP, bare_symm_six2 hsB⟩)
            exact (mem_inter.mp hqIH).1
          exact T.independent hqI hzI htB.1.ne htB.1
        exact mem_erase.mpr ⟨hzt, mem_erase.mpr ⟨hzs, hzP⟩⟩
      have hcard := card_le_card hsub
      have htErase : t ∈ P.erase s := mem_erase.mpr ⟨hst.symm, htP⟩
      have hc4 : ((P.erase s).erase t).card = 4 := by
        rw [card_erase_of_mem htErase, card_erase_of_mem hsP, hp6']
      rw [hc4] at hcard
      have hbf_s : bf s = 4 := by simp [bf]
      rw [hbf_s]; omega
    · by_cases hut : u = t
      · subst u
        have hsub : Iu ∩ P ⊆ (P.erase t).erase s := by
          intro z hz
          obtain ⟨hzI, hzP⟩ := mem_inter.mp hz
          have hzt : z ≠ t := fun h => eightTen_hub_not_mem T (h ▸ hzI)
          have hzs : z ≠ s := by
            intro h
            subst h
            have hqI : q ∈ Iu := by
              have hqIH : q ∈ Iu ∩ H :=
                T.oldHighs (mem_filter.mpr ⟨hPsubH hqP, bare_symm_six2 htB⟩)
              exact (mem_inter.mp hqIH).1
            exact T.independent hqI hzI hsB.1.ne hsB.1
          exact mem_erase.mpr ⟨hzs, mem_erase.mpr ⟨hzt, hzP⟩⟩
        have hcard := card_le_card hsub
        have hsErase : s ∈ P.erase t := mem_erase.mpr ⟨hst, hsP⟩
        have hc4 : ((P.erase t).erase s).card = 4 := by
          rw [card_erase_of_mem hsErase, card_erase_of_mem htP, hp6']
        rw [hc4] at hcard
        have hbf_t : bf t = 4 := by simp [bf, hst.symm]
        rw [hbf_t]; omega
      · have hle : (Iu ∩ P).card ≤ 6 := by
          have := card_le_card (inter_subset_right : Iu ∩ P ⊆ P)
          omega
        have hbf_u : bf u = 6 := by simp [bf, hus, hut]
        rw [hbf_u]; omega
  have hmax := F_ge_four_p_add_sum_max hG hNo14 hH hLow hSpokes hAlpha hQ bf hb
  have hsub3 : ({s, t, q} : Finset (Fin 67)) ⊆ P := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hsP
    · exact htP
    · exact hqP
  have hsplit := Finset.sum_sdiff
    (f := fun u => max (bareContacts G (H \ P) u) (6 - bf u)) hsub3
  have hsumdec : (∑ u ∈ P, max (bareContacts G (H \ P) u) (6 - bf u)) =
      (∑ u ∈ ({s, t, q} : Finset (Fin 67)),
        max (bareContacts G (H \ P) u) (6 - bf u)) +
      ∑ u ∈ P \ {s, t, q}, max (bareContacts G (H \ P) u) (6 - bf u) := by
    omega
  have htriple : (∑ u ∈ ({s, t, q} : Finset (Fin 67)),
      max (bareContacts G (H \ P) u) (6 - bf u)) = 4 := by
    have hsnot : s ∉ ({t, q} : Finset (Fin 67)) := by simp [hst, hsq]
    have htnot : t ∉ ({q} : Finset (Fin 67)) := by simp [htq]
    rw [show ({s, t, q} : Finset (Fin 67)) = insert s (insert t {q}) from rfl,
      Finset.sum_insert hsnot, Finset.sum_insert htnot, Finset.sum_singleton]
    have hv_s : max (bareContacts G (H \ P) s) (6 - bf s) = 2 := by
      have hdout : bareContacts G (H \ P) s = 2 - bareContacts G P s :=
        P_out_eq_two_sub (G := G) (H := H) hsP
      have hbf_s : bf s = 4 := by simp [bf]
      rw [hdout, hdeg_s, hbf_s]; omega
    have hv_t : max (bareContacts G (H \ P) t) (6 - bf t) = 2 := by
      have hdout : bareContacts G (H \ P) t = 2 - bareContacts G P t :=
        P_out_eq_two_sub (G := G) (H := H) htP
      have hbf_t : bf t = 4 := by simp [bf, hst.symm]
      rw [hdout, hdeg_t, hbf_t]; omega
    have hv_q : max (bareContacts G (H \ P) q) (6 - bf q) = 0 := by
      have hdout : bareContacts G (H \ P) q = 2 - bareContacts G P q :=
        P_out_eq_two_sub (G := G) (H := H) hqP
      have hbf_q : bf q = 6 := by simp [bf, Ne.symm hsq, Ne.symm htq]
      rw [hdout, hqq, hbf_q]; omega
    rw [hv_s, hv_t, hv_q]; norm_num
  have hrest : 6 ≤ ∑ u ∈ P \ {s, t, q}, max (bareContacts G (H \ P) u) (6 - bf u) := by
    have hEach : ∀ u ∈ P \ {s, t, q}, 2 ≤ max (bareContacts G (H \ P) u) (6 - bf u) := by
      intro u hu
      obtain ⟨huP, huNot⟩ := mem_sdiff.mp hu
      have huq : u ≠ q := by
        intro h; exact huNot (h ▸ (by simp : q ∈ ({s, t, q} : Finset (Fin 67))))
      have hus : u ≠ s := by
        intro h; exact huNot (h ▸ (by simp : s ∈ ({s, t, q} : Finset (Fin 67))))
      have hut : u ≠ t := by
        intro h; exact huNot (h ▸ (by simp : t ∈ ({s, t, q} : Finset (Fin 67))))
      have hdout : bareContacts G (H \ P) u = 2 - bareContacts G P u :=
        P_out_eq_two_sub (G := G) (H := H) huP
      have hzero := hdeg_iso u huP huq hus hut
      have hbf_u : bf u = 6 := by simp [bf, hus, hut]
      rw [hdout, hzero, hbf_u]; omega
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    have hcard : (P \ {s, t, q}).card = 3 := by
      rw [card_sdiff_of_subset hsub3]
      have hcard3 : ({s, t, q} : Finset (Fin 67)).card = 3 := by
        rw [show ({s, t, q} : Finset (Fin 67)) = insert s (insert t {q}) from rfl,
          card_insert_of_notMem (by simp [hst, hsq]),
          card_insert_of_notMem (by simp [htq]), card_singleton]
      omega
    omega
  have hsum10 : 10 ≤ ∑ u ∈ P, max (bareContacts G (H \ P) u) (6 - bf u) := by
    rw [hsumdec, htriple]; omega
  have hbound : 4 * P.card +
      (∑ u ∈ P, max (bareContacts G (H \ P) u) (6 - bf u)) ≤
      (exclusiveLowSet G H P).card := hmax
  change 34 ≤ (exclusiveLowSet G H P).card
  omega

#print axioms P_six_F_ge_34_of_two_edges

end Erdos151.Order67.ThirteenHighThirteen
