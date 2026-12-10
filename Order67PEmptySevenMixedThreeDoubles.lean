import Order67PEmptySevenMixedStarTerminal

/-! Three double centers and one single center cannot coexist. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_no_222100
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (X.filter fun x => bareContacts G U x = 2).card = 3 →
    (X.filter fun x => bareContacts G U x = 1).Nonempty → False := by
  intro U X hA3 hSingle
  let A := X.filter fun x => bareContacts G U x = 2
  let F := U.filter fun x => 0 < bareContacts G A x
  have hU7 : U.card = 7 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hXSp (x : Fin 67) (hx : x ∈ X) : spokes G H x ≠ 8 :=
    fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  have hA3' : A.card = 3 := hA3
  have hF6 : F.card = 6 := by
    have hSum : (∑ x ∈ A, bareContacts G U x) = 6 := by
      calc
        _ = ∑ x ∈ A, (2 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = 6 := by simp [hA3']
    rw [sum_bareContacts_comm] at hSum
    have hEach (x : Fin 67) (hx : x ∈ U) :
        bareContacts G A x = if 0 < bareContacts G A x then 1 else 0 := by
      have hMon : bareContacts G A x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hAH)
      have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
        hAlpha hP (hUH hx) (mem_filter.mp hx).2
      split <;> omega
    rw [sum_congr rfl hEach,← sum_filter,sum_const,smul_eq_mul,mul_one] at hSum
    exact hSum
  have hRev {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hUnique (x y z : Fin 67) (hx : x ∈ U) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : Bare G x y) (hxz : Bare G x z) : z = y :=
    noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hx) (mem_filter.mp hx).2 hy hxy z hz hxz.1
  obtain ⟨v,hv⟩ := hSingle
  obtain ⟨hvX,hv1⟩ := mem_filter.mp hv
  have hvH := (mem_sdiff.mp hvX).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U v by rw [hv1]; decide)
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  have huv := hRev hvu
  have huH := hUH huU
  have hu8 := (mem_filter.mp huU).2
  have hvA : v ∉ A := by
    intro h
    have h2 : bareContacts G U v = 2 := (mem_filter.mp h).2
    omega
  have hOwner (x : Fin 67) (hxF : x ∈ F) : ∃ a ∈ A, Bare G x a := by
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp hxF).2
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have huF : u ∉ F := fun h => by
    obtain ⟨a,ha,hua⟩ := hOwner u h
    exact hvA ((hUnique u v a huU hvH (hAH ha) huv hua) ▸ ha)
  have hLowCap (b : Fin 67) (hbH : b ∉ H) (hbu : Bare G b u) :
      bareContacts G F b ≤ 1 := by
    by_contra! hn
    obtain ⟨T,hT,hT2⟩ := exists_subset_card_eq (show 2 ≤ bareContacts G F b by omega)
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hT2
    obtain ⟨hxF,hbx⟩ := mem_filter.mp (hT (show x ∈ ({x,y} : Finset _) by simp))
    obtain ⟨hyF,hby⟩ := mem_filter.mp (hT (show y ∈ ({x,y} : Finset _) by simp))
    obtain ⟨a,ha,hxa⟩ := hOwner x hxF
    obtain ⟨c,hc,hyc⟩ := hOwner y hyF
    have hCard := card_union_le ({a} : Finset (Fin 67)) {c}
    have hSub : ({a,c} : Finset (Fin 67)) ⊆ A := insert_subset ha (singleton_subset_iff.mpr hc)
    have h2 : ({a,c} : Finset (Fin 67)).card ≤ 2 := by
      have he : ({a,c} : Finset (Fin 67)) = {a} ∪ {c} := by ext z; simp
      rw [he]
      simpa using hCard
    obtain ⟨d,hd⟩ := card_pos.mp (by rw [card_sdiff_of_subset hSub,hA3']; omega :
      0 < (A \ {a,c}).card)
    obtain ⟨hdA,hdOut⟩ := mem_sdiff.mp hd
    obtain ⟨hdX,hd2⟩ := mem_filter.mp hdA
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < bareContacts G U d by rw [hd2]; decide)
    obtain ⟨hrU,hdr⟩ := mem_filter.mp hr
    obtain ⟨J,_,_,_,_,hO,hCap⟩ := noP_seven_mixed_double_terminal_omits_just_its_leaves
      hG hNo14 hH hLow hSpokes hAlpha hP hCount (hUH hrU) (mem_filter.mp hrU).2
      (hAH hdA) (hXSp d hdX) (hRev hdr) hd2
    have hIn (s o : Fin 67) (hs : s ∈ U) (ho : o ∈ H) (hso : Bare G s o) (hdo : d ≠ o) :
        s ∈ J := by
      by_contra hsJ
      have h := mem_sdiff.mpr ⟨hs,hsJ⟩
      rw [hO] at h
      exact hdo (hUnique s o d hs ho (hAH hdA) hso (hRev (mem_filter.mp h).2))
    have huJ := hIn u v huU hvH huv (fun he => hvA (he ▸ hdA))
    have hxJ := hIn x a (mem_filter.mp hxF).1 (hAH ha) hxa (fun he => hdOut (by simp [he]))
    have hyJ := hIn y c (mem_filter.mp hyF).1 (hAH hc) hyc (fun he => hdOut (by simp [he]))
    have hux : u ≠ x := fun he => huF (he ▸ hxF)
    have huy : u ≠ y := fun he => huF (he ▸ hyF)
    have hs : ({u,x,y} : Finset (Fin 67)) ⊆ J.filter (Bare G b) :=
      insert_subset (mem_filter.mpr ⟨huJ,hbu⟩) (insert_subset (mem_filter.mpr ⟨hxJ,hbx⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyJ,hby⟩)))
    have hh := card_le_card hs
    have h3 : ({u,x,y} : Finset (Fin 67)).card = 3 := by simp [hux,huy,hxy]
    rw [h3] at hh
    change 3 ≤ bareContacts G J b at hh
    have := hCap b hbH
    omega
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,hr,_,_,_,hk,_,_,_,_⟩ :=
    noP_seven_mixed_star_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hvH (hXSp v hvX) huv
  let C := (lows H).filter (Bare G u)
  let D := C \ J
  let R := J ∩ F
  have hR4 : 4 ≤ R.card := by
    have hp := card_sdiff_add_card_inter U F
    have he : U ∩ F = F := inter_eq_right.mpr (filter_subset _ _)
    rw [he,hU7,hF6] at hp
    have hJp := card_sdiff_add_card_inter (J ∩ U) F
    have hEq : J ∩ U ∩ F = R := by
      ext x
      simp only [R,U,F,mem_inter,mem_filter]
      tauto
    rw [hEq] at hJp
    have hh := card_le_card (show (J ∩ U) \ F ⊆ U \ F from
      fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,(mem_sdiff.mp hx).2⟩)
    change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
    omega
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [he] at hh
    change D.card + bareContacts G (J \ H) u = C.card at hh
    have hC8 : C.card = 8 := hu8
    omega
  have hvMiss (b : Fin 67) (hb : b ∈ C) : ¬ G.Adj v b :=
    fun h => huv.2 ⟨b,(mem_filter.mp hb).2.1.symm,h.symm⟩
  have hDemand (a : Fin 67) (ha : a ∈ R) : 1 ≤ bareContacts G D a := by
    obtain ⟨haJ,haF⟩ := mem_inter.mp ha
    have haU := (mem_filter.mp haF).1
    have hav : a ≠ v := fun he => (mem_sdiff.mp hvX).2 (he ▸ haU)
    obtain ⟨b,hb,hab⟩ : ∃ b ∈ C, G.Adj a b := by
      by_contra! hn
      have hClique := noP_highs_missing_eight_low_spokes_form_clique
        hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
      exact hJ haJ hvJ hav (hClique a (mem_filter.mpr ⟨hUH haU,
        fun he => huJ (he ▸ haJ),hn⟩) v (mem_filter.mpr ⟨hvH,huv.1.ne.symm,hvMiss⟩) hav)
    have hbH := (mem_sdiff.mp (mem_filter.mp hb).1).2
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun he => hJ haJ he hab.ne hab⟩,
      noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
        a (hUH haU) (mem_filter.mp haU).2 b hbH hab⟩⟩
  have hDCap (b : Fin 67) (hb : b ∈ D) : bareContacts G R b ≤ 1 := by
    obtain ⟨hbL,hub⟩ := mem_filter.mp (mem_sdiff.mp hb).1
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (hLowCap b (mem_sdiff.mp hbL).2 (hRev hub))
  have hDsum := sum_le_sum hDemand
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hDsum
  have hCsum := sum_le_sum hDCap
  rw [sum_const,smul_eq_mul,mul_one,hD3] at hCsum
  omega

#print axioms noP_seven_mixed_no_222100

open Classical in
theorem noP_seven_mixed_isolate_free_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let n (i : ℕ) := (X.filter fun x => bareContacts G U x = i).card
    (U.filter fun x => bareContacts G H x = 0).card = 0 →
    n 0 = 1 ∧ n 1 = 3 ∧ n 2 = 2 := by
  intro U X n hZ
  have h := noP_seven_mixed_exact_leaf_profiles hG hNo14 hH hLow hSpokes
    hAlpha hP hCount
  change ((U.filter fun x => bareContacts G H x = 0).card = 0 ∧ _) ∨
    ((U.filter fun x => bareContacts G H x = 0).card = 1 ∧ _) at h
  rcases h with ⟨_,h⟩ | ⟨h,_⟩
  · change (n 0 = 0 ∧ n 1 = 5 ∧ n 2 = 1) ∨ (n 0 = 1 ∧ n 1 = 3 ∧ n 2 = 2) ∨
      (n 0 = 2 ∧ n 1 = 1 ∧ n 2 = 3) at h
    rcases h with ⟨h0,_,h2⟩ | h | ⟨_,h1,h2⟩
    · have hPos : (X.filter fun x => bareContacts G U x = 2).Nonempty :=
        card_pos.mp (by change 0 < n 2; omega)
      have hNeg := noP_seven_mixed_no_211111 hG hNo14 hH hLow hSpokes hAlpha hP hCount hPos
      have hh := card_pos.mpr hNeg
      change 0 < n 0 at hh
      omega
    · exact h
    · exact False.elim (noP_seven_mixed_no_222100 hG hNo14 hH hLow hSpokes hAlpha hP hCount
        h2 (card_pos.mp (by change 0 < n 1; omega)))
  · omega

#print axioms noP_seven_mixed_isolate_free_profile

end Erdos151.Order67.ThirteenHighThirteen
