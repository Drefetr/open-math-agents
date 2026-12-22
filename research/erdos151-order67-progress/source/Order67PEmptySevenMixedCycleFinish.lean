import Order67PEmptySevenMixedCycle

/-! The low contact obstruction for the five grade-ten centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

private theorem bare_cycle_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

open Classical in
theorem noP_seven_mixed_grade_ten_seven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let A := H.filter fun x => bareDegree G x = 10 ∧ spokes G H x = 7
  let F := U.filter fun x => 0 < bareContacts G A x
  let X := (H \ U) \ A
  obtain ⟨hADeg,hUDeg,hA5⟩ := noP_seven_mixed_ten_seven_graph hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hv hv8 hw hw8 hvw hu hu7 hb
  change A.card = 5 at hA5
  have hU7 : U.card = 7 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := filter_subset _ _
  have hAU (a : Fin 67) (ha : a ∈ A) : a ∉ U := by
    intro hh
    have := (mem_filter.mp ha).2.2
    have := (mem_filter.mp hh).2
    omega
  have hX1 : X.card = 1 := by
    have hs : A ⊆ H \ U := fun a ha => mem_sdiff.mpr ⟨hAH ha,hAU a ha⟩
    change ((H \ U) \ A).card = 1
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset hUH,hH,hU7,hA5]
  have hF5 : F.card = 5 := by
    have hS : (∑ a ∈ A, bareContacts G U a) = 5 := by
      calc
        _ = ∑ a ∈ A, (1 : ℕ) := sum_congr rfl (fun a ha => (hADeg a ha).1)
        _ = 5 := by simp [hA5]
    rw [sum_bareContacts_comm] at hS
    have hEach (a : Fin 67) (ha : a ∈ U) :
        bareContacts G A a = if 0 < bareContacts G A a then 1 else 0 := by
      have hle : bareContacts G A a ≤ bareContacts G H a :=
        card_le_card (filter_subset_filter _ hAH)
      have he := (hUDeg a ha).1
      split <;> omega
    rw [sum_congr rfl hEach, ← sum_filter, sum_const, smul_eq_mul,mul_one] at hS
    exact hS
  have hMate (a : Fin 67) (ha : a ∈ U) (haF : a ∉ F) :
      ∃ b ∈ X, Bare G a b := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < bareContacts G H a by rw [(hUDeg a ha).1]; decide)
    obtain ⟨hbH,hab⟩ := mem_filter.mp hb
    have hbA : b ∉ A := fun h => haF (mem_filter.mpr ⟨ha,card_pos.mpr ⟨b,mem_filter.mpr ⟨h,hab⟩⟩⟩)
    exact ⟨b,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbH,fun h => (hUDeg a ha).2 b h hab⟩,hbA⟩,hab⟩
  have hAvoid (a : Fin 67) (ha : a ∈ A) :
      ∃ J : Finset (Fin 67), (∀ b ∉ H, bareContacts G J b ≤ 2) ∧
        ∀ t ∈ U, t ∉ J → ∃ p ∈ A.filter (Bare G a), Bare G p t := by
    obtain ⟨J,_,hJ,_,_,hW,hK,_,_,_,hRet,_,_,_,hE⟩ :=
      noP_seven_mixed_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hv hv8 hw hw8 hvw (hAH ha) (mem_filter.mp ha).2.2 (mem_filter.mp ha).2.1
    let N := A.filter (Bare G a)
    have hN2 : N.card = 2 := (hADeg a ha).2
    have hN : N ⊆ J := fun b hb =>
      hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,hAH (mem_filter.mp hb).1⟩)
    obtain ⟨p,q,hpq,hPQ⟩ := card_eq_two.mp hN2
    have hp : p ∈ N := by rw [hPQ]; simp
    have hq : q ∈ N := by rw [hPQ]; simp
    let L (b : Fin 67) := U.filter (Bare G b)
    have hP1 : (L p).card = 1 := (hADeg p (mem_filter.mp hp).1).1
    have hQ1 : (L q).card = 1 := (hADeg q (mem_filter.mp hq).1).1
    have hSub (b : Fin 67) (hb : b ∈ N) : L b ⊆ U \ J := fun t ht =>
      mem_sdiff.mpr ⟨(mem_filter.mp ht).1,fun htJ =>
        hJ (hN hb) htJ (mem_filter.mp ht).2.1.ne (mem_filter.mp ht).2.1⟩
    have hDis : Disjoint (L p) (L q) := Finset.disjoint_left.mpr fun t ht ht' => by
      have hs : ({p,q} : Finset (Fin 67)) ⊆ H.filter (Bare G t) :=
        insert_subset (mem_filter.mpr ⟨hAH (mem_filter.mp hp).1,bare_cycle_symm (mem_filter.mp ht).2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hAH (mem_filter.mp hq).1,bare_cycle_symm (mem_filter.mp ht').2⟩))
      have hc := card_le_card hs
      rw [card_pair hpq] at hc
      change 2 ≤ bareContacts G H t at hc
      have := (hUDeg t (mem_filter.mp ht).1).1
      omega
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hK,hU7] at hPart
    have he : L p ∪ L q = U \ J := eq_of_subset_of_card_le
      (union_subset (hSub p hp) (hSub q hq)) (by rw [card_union_of_disjoint hDis,hP1,hQ1]; omega)
    refine ⟨J,?_,?_⟩
    · intro b hb
      by_cases hbJ : b ∈ J
      · have hn : J.filter (Bare G b) = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
          hJ hbJ (mem_filter.mp ht).1 (mem_filter.mp ht).2.1.ne (mem_filter.mp ht).2.1
        change (J.filter (Bare G b)).card ≤ 2
        rw [hn]
        decide
      · exact hE b hbJ (fun he => hb (he ▸ hAH ha))
    · intro t ht htJ
      have hh : t ∈ L p ∪ L q := by rw [he]; exact mem_sdiff.mpr ⟨ht,htJ⟩
      exact (mem_union.mp hh).elim (fun h => ⟨p,hp,(mem_filter.mp h).2⟩)
        (fun h => ⟨q,hq,(mem_filter.mp h).2⟩)
  have hLowCap (t : Fin 67) (ht : t ∈ U \ F) (b : Fin 67) (hb : b ∉ H)
      (hbt : Bare G b t) : bareContacts G F b ≤ 1 := by
    by_contra! hn
    obtain ⟨P,hPF,hP2⟩ := exists_subset_card_eq (show 2 ≤ bareContacts G F b by omega)
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hP2
    obtain ⟨hpF,hbp⟩ := mem_filter.mp (hPF (show p ∈ ({p,q} : Finset _) by simp))
    obtain ⟨hqF,hbq⟩ := mem_filter.mp (hPF (show q ∈ ({p,q} : Finset _) by simp))
    obtain ⟨c,hc⟩ := card_pos.mp (mem_filter.mp hpF).2
    obtain ⟨d,hd⟩ := card_pos.mp (mem_filter.mp hqF).2
    obtain ⟨hcA,hpc⟩ := mem_filter.mp hc
    obtain ⟨hdA,hqd⟩ := mem_filter.mp hd
    let N := A.filter (Bare G c) ∪ A.filter (Bare G d)
    have hN4 : N.card ≤ 4 := by
      have hn := card_union_le (A.filter (Bare G c)) (A.filter (Bare G d))
      change N.card ≤ bareContacts G A c + bareContacts G A d at hn
      rw [(hADeg c hcA).2,(hADeg d hdA).2] at hn
      exact hn
    have hNA : N ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
    obtain ⟨a,ha⟩ := card_pos.mp (by rw [card_sdiff_of_subset hNA,hA5]; omega : 0 < (A \ N).card)
    obtain ⟨haA,haN⟩ := mem_sdiff.mp ha
    obtain ⟨J,hCap,hOmit⟩ := hAvoid a haA
    have hUnique (r i j : Fin 67) (hr : r ∈ U) (hi : i ∈ H) (hj : j ∈ H)
        (hri : Bare G r i) (hrj : Bare G r j) : i = j := by
      by_contra! hne
      have hs : ({i,j} : Finset (Fin 67)) ⊆ H.filter (Bare G r) :=
        insert_subset (mem_filter.mpr ⟨hi,hri⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,hrj⟩))
      have hh := card_le_card hs
      rw [card_pair hne] at hh
      change 2 ≤ bareContacts G H r at hh
      have := (hUDeg r hr).1
      omega
    have hIn (r i : Fin 67) (hr : r ∈ U) (hi : i ∈ A) (hri : Bare G r i)
        (hNo : ¬ Bare G i a) : r ∈ J := by
      by_contra hn
      obtain ⟨j,hj,hjr⟩ := hOmit r hr hn
      have he := hUnique r i j hr (hAH hi) (hAH (mem_filter.mp hj).1) hri (bare_cycle_symm hjr)
      exact hNo (he ▸ bare_cycle_symm (mem_filter.mp hj).2)
    have hpJ := hIn p c (mem_filter.mp hpF).1 hcA hpc
      (fun h => haN (mem_union_left _ (mem_filter.mpr ⟨haA,h⟩)))
    have hqJ := hIn q d (mem_filter.mp hqF).1 hdA hqd
      (fun h => haN (mem_union_right _ (mem_filter.mpr ⟨haA,h⟩)))
    have htJ : t ∈ J := by
      by_contra hn
      obtain ⟨j,hj,hjt⟩ := hOmit t (mem_sdiff.mp ht).1 hn
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,
        card_pos.mpr ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,bare_cycle_symm hjt⟩⟩⟩)
    have htp : t ≠ p := fun e => (mem_sdiff.mp ht).2 (e ▸ hpF)
    have htq : t ≠ q := fun e => (mem_sdiff.mp ht).2 (e ▸ hqF)
    have hs : ({t,p,q} : Finset (Fin 67)) ⊆ J.filter (Bare G b) :=
      insert_subset (mem_filter.mpr ⟨htJ,hbt⟩) (insert_subset (mem_filter.mpr ⟨hpJ,hbp⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hqJ,hbq⟩)))
    have hh := card_le_card hs
    have ht3 : ({t,p,q} : Finset (Fin 67)).card = 3 := by simp [htp,htq,hpq]
    rw [ht3] at hh
    change 3 ≤ bareContacts G J b at hh
    have := hCap b hb
    omega
  have hRem : (U \ F).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _),hU7,hF5]
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (U \ F).card)
  obtain ⟨z,hz,htz⟩ := hMate t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  have hzH := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
  have htH := hUH (mem_sdiff.mp ht).1
  have ht8 := (mem_filter.mp (mem_sdiff.mp ht).1).2
  let C := (lows H).filter (Bare G t)
  have hMiss (b : Fin 67) (hb : b ∈ C) : ¬ G.Adj z b :=
    fun h => htz.2 ⟨b,(mem_filter.mp hb).2.1.symm,h.symm⟩
  obtain ⟨J,hJ,_,hzJ,htOut,_,_,hr,hBudget⟩ :=
    noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount.ge (by omega) htH ht8 hzH hMiss
  change _ + _ + _ + U.card + 2 ≤ 2 * (J ∩ U).card at hBudget
  have hJF : J ∩ U ⊆ F := by
    intro a ha
    obtain ⟨haJ,haU⟩ := mem_inter.mp ha
    by_contra hn
    obtain ⟨b,hb,hab⟩ := hMate a haU hn
    have he : b = z := by
      by_contra hne
      have hs : ({b,z} : Finset (Fin 67)) ⊆ X := insert_subset hb (singleton_subset_iff.mpr hz)
      have hh := card_le_card hs
      rw [card_pair hne,hX1] at hh
      omega
    subst b
    exact hJ haJ hzJ hab.1.ne hab.1
  have hEq : J ∩ U = F := eq_of_subset_of_card_le hJF (by omega)
  let D := C \ J
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G t) := by
      ext b
      simp only [C,lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [he] at hh
    change D.card + bareContacts G (J \ H) t = C.card at hh
    have hC8 : C.card = 8 := ht8
    omega
  have hEach (a : Fin 67) (ha : a ∈ F) : 1 ≤ bareContacts G D a := by
    have haJ := (mem_inter.mp (show a ∈ J ∩ U by rw [hEq]; exact ha)).1
    have haU := (mem_filter.mp ha).1
    have hne : a ≠ z := fun he => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (he ▸ haU)
    obtain ⟨b,hb,hab⟩ : ∃ b ∈ C, G.Adj a b := by
      by_contra! hn
      have hClique := noP_highs_missing_eight_low_spokes_form_clique
        hG hNo14 hH hLow hSpokes hAlpha hP htH ht8
      exact hJ haJ hzJ hne (hClique a (mem_filter.mpr ⟨hUH haU,
        fun e => htOut (e ▸ haJ),hn⟩) z (mem_filter.mpr ⟨hzH,htz.1.ne.symm,hMiss⟩) hne)
    have hbH := (mem_sdiff.mp (mem_filter.mp hb).1).2
    have hbD : b ∈ D := mem_sdiff.mpr ⟨hb,fun he => hJ haJ he hab.ne hab⟩
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hbD,noP_eight_spoke_low_purity hG hNo14 hH hLow
      hSpokes hAlpha hP a (hUH haU) (mem_filter.mp haU).2 b hbH hab⟩⟩
  have hSum := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm,hF5] at hSum
  have hUpper := sum_le_sum (s := D) (g := fun _ => 1) (fun b hb =>
    hLowCap t ht b (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hb).1).1).2
      (bare_cycle_symm (mem_filter.mp (mem_sdiff.mp hb).1).2))
  rw [sum_const,smul_eq_mul,mul_one,hD3] at hUpper
  omega

#print axioms noP_seven_mixed_grade_ten_seven_impossible

end Erdos151.Order67.ThirteenHighThirteen
