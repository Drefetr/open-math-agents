import Order67PEmptySevenMixedSingletonWitnesses

/-! Zero-low-excess singleton terminals omit two singleton leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_zero_excess_singleton_omissions
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0)
    (hCap : ∀ x ∉ H, bareContacts G J x ≤ 2) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let B := X.filter fun x => bareContacts G U x = 1
    let S := U.filter fun x => 0 < bareContacts G B x
    (U \ J).card ≤ 2 → (S \ J).Nonempty →
      (U \ J).card = 2 ∧ U \ J ⊆ S := by
  intro U X B S hO2 hSingleton
  let A := X.filter fun x => bareContacts G U x = 2
  let L (a : Fin 67) := U.filter (Bare G a)
  let D := U.filter fun x => 0 < bareContacts G A x
  let O := U \ J
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hBH : B ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hZ : (U.filter fun x => bareContacts G H x = 0).card = 0 := by
    have he : U.filter (fun x => bareContacts G H x = 0) =
        H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,and_assoc]
    rw [he,hNoIso]
  have hA2 : A.card = 2 := (noP_seven_mixed_isolate_free_profile hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ).2.2
  have hRev {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hUnique (x y z : Fin 67) (hx : x ∈ U) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : Bare G x y) (hxz : Bare G x z) : z = y :=
    noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hx) (mem_filter.mp hx).2 hy hxy z hz hxz.1
  have hDS : Disjoint D S := Finset.disjoint_left.mpr fun x hx hs => by
    obtain ⟨hxU,hPos⟩ := mem_filter.mp hx
    obtain ⟨a,ha⟩ := card_pos.mp hPos
    obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hs).2
    obtain ⟨haA,hxa⟩ := mem_filter.mp ha
    obtain ⟨hbB,hxb⟩ := mem_filter.mp hb
    have he := hUnique x a b hxU (hAH haA) (hBH hbB) hxa hxb
    subst b
    have ha2 : bareContacts G U a = 2 := (mem_filter.mp haA).2
    have ha1 : bareContacts G U a = 1 := (mem_filter.mp hbB).2
    omega
  have hLD (a : Fin 67) (ha : a ∈ A) : L a ⊆ D := by
    intro x hx
    obtain ⟨hxU,hax⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxU,card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hRev hax⟩⟩⟩
  have hLL {a b : Fin 67} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
      Disjoint (L a) (L b) := Finset.disjoint_left.mpr fun x hx hy =>
    hab (hUnique x a b (mem_filter.mp hx).1 (hAH ha) (hAH hb)
      (hRev (mem_filter.mp hx).2) (hRev (mem_filter.mp hy).2)).symm
  obtain ⟨s0,hs0⟩ := hSingleton
  obtain ⟨hsS,hsJ⟩ := mem_sdiff.mp hs0
  have hsO : s0 ∈ O := mem_sdiff.mpr ⟨(mem_filter.mp hsS).1,hsJ⟩
  have hSmall : (D \ J).card ≤ 1 := by
    have hsD : s0 ∉ D \ J := fun h => (Finset.disjoint_left.mp hDS) (mem_sdiff.mp h).1 hsS
    have hSub : insert s0 (D \ J) ⊆ O := insert_subset hsO fun a ha =>
      mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ha).1).1,(mem_sdiff.mp ha).2⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem hsD] at hh
    change O.card ≤ 2 at hO2
    omega
  obtain ⟨p,hp,hOmit⟩ : ∃ p ∈ A, D \ J ⊆ L p := by
    by_cases hEmpty : (D \ J).Nonempty
    · obtain ⟨r,hr⟩ := hEmpty
      obtain ⟨hrU,hrA⟩ := mem_filter.mp (mem_sdiff.mp hr).1
      obtain ⟨p,hp⟩ := card_pos.mp hrA
      obtain ⟨hpA,hrp⟩ := mem_filter.mp hp
      have hp1 : D \ J = {r} := by
        have hh : ({r} : Finset (Fin 67)) ⊆ D \ J := singleton_subset_iff.mpr hr
        exact (eq_of_subset_of_card_le hh (by simpa using hSmall)).symm
      refine ⟨p,hpA,?_⟩
      rw [hp1]
      exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hrU,hRev hrp⟩)
    · have hE : D \ J = ∅ := not_nonempty_iff_eq_empty.mp hEmpty
      obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < A.card)
      exact ⟨p,hp,by rw [hE]; exact empty_subset _⟩
  obtain ⟨q,hq⟩ := card_pos.mp (by rw [card_erase_of_mem hp,hA2]; decide :
    0 < (A.erase p).card)
  obtain ⟨hqp,hqA⟩ := mem_erase.mp hq
  have hQJ : L q ⊆ J := by
    intro a ha
    by_contra hn
    exact (Finset.disjoint_left.mp (hLL hqA hp hqp)) ha
      (hOmit (mem_sdiff.mpr ⟨hLD q hqA ha,hn⟩))
  have hp2 : (L p).card = 2 := (mem_filter.mp hp).2
  have hq2 : (L q).card = 2 := (mem_filter.mp hqA).2
  have hPJ : (L p ∩ J).Nonempty := by
    have hPart := card_sdiff_add_card_inter (L p) J
    have hSub := card_le_card (show L p \ J ⊆ D \ J from sdiff_subset_sdiff_left J (hLD p hp))
    exact card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hPJ
  obtain ⟨huL,huJ⟩ := mem_inter.mp hu
  obtain ⟨huU,hpu⟩ := mem_filter.mp huL
  obtain ⟨x,y,hxy,hLq⟩ := card_eq_two.mp hq2
  have hxL : x ∈ L q := by rw [hLq]; simp
  have hyL : y ∈ L q := by rw [hLq]; simp
  obtain ⟨hxU,hqx⟩ := mem_filter.mp hxL
  obtain ⟨hyU,hqy⟩ := mem_filter.mp hyL
  have hux : u ≠ x := fun he =>
    (Finset.disjoint_left.mp (hLL hp hqA hqp.symm)) (he ▸ huL) hxL
  have huy : u ≠ y := fun he =>
    (Finset.disjoint_left.mp (hLL hp hqA hqp.symm)) (he ▸ huL) hyL
  obtain ⟨s,hs,t,ht,hst,⟨a,haH,hau,hax,has⟩,⟨b,hbH,hbu,hby,hbt⟩⟩ :=
    noP_seven_mixed_double_leaf_distinct_singletons hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hNoIso p hp q hqA hqp.symm u huU (hRev hpu)
      x hxU (hRev hqx) y hyU (hRev hqy) hxy
  have hMiss (z w b : Fin 67) (hz : z ∈ S) (hw : w ∈ D) (hwJ : w ∈ J)
      (huw : u ≠ w) (hbH : b ∉ H) (hbu : Bare G b u) (hbw : Bare G b w)
      (hbz : Bare G b z) : z ∉ J := by
    intro hzJ
    have huz : u ≠ z := fun he =>
      (Finset.disjoint_left.mp hDS) (he ▸ hLD p hp huL) hz
    have hwz : w ≠ z := fun he => (Finset.disjoint_left.mp hDS) (he ▸ hw) hz
    have hSub : ({u,w,z} : Finset (Fin 67)) ⊆ J.filter (Bare G b) :=
      insert_subset (mem_filter.mpr ⟨huJ,hbu⟩) (insert_subset (mem_filter.mpr ⟨hwJ,hbw⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hzJ,hbz⟩)))
    have hh := card_le_card hSub
    have h3 : ({u,w,z} : Finset (Fin 67)).card = 3 := by simp [huw,huz,hwz]
    rw [h3] at hh
    change 3 ≤ bareContacts G J b at hh
    have := hCap b hbH
    omega
  have hsJ : s ∉ J := hMiss s x a hs (hLD q hqA hxL) (hQJ hxL) hux haH hau hax has
  have htJ : t ∉ J := hMiss t y b ht (hLD q hqA hyL) (hQJ hyL) huy hbH hbu hby hbt
  have hSub : ({s,t} : Finset (Fin 67)) ⊆ O :=
    insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp hs).1,hsJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_filter.mp ht).1,htJ⟩))
  have hEq : ({s,t} : Finset (Fin 67)) = O :=
    eq_of_subset_of_card_le hSub (by rw [card_pair hst]; exact hO2)
  change O.card = 2 ∧ O ⊆ S
  rw [← hEq,card_pair hst]
  exact ⟨rfl,insert_subset hs (singleton_subset_iff.mpr ht)⟩

#print axioms noP_seven_mixed_zero_excess_singleton_omissions

open Classical in
theorem noP_seven_mixed_zero_excess_common_singleton_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let B := X.filter fun x => bareContacts G U x = 1
    let S := U.filter fun x => 0 < bareContacts G B x
    ∃ T ⊆ S, T.card = 2 ∧
      ∀ J : Finset (Fin 67), (∀ x ∉ H, bareContacts G J x ≤ 2) →
        (U \ J).card ≤ 2 → (S \ J).Nonempty → U \ J = T := by
  intro U X B S
  let A := X.filter fun x => bareContacts G U x = 2
  let L (a : Fin 67) := U.filter (Bare G a)
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hBH : B ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hZ : (U.filter fun x => bareContacts G H x = 0).card = 0 := by
    have he : U.filter (fun x => bareContacts G H x = 0) =
        H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,and_assoc]
    rw [he,hNoIso]
  have hA2 : A.card = 2 := (noP_seven_mixed_isolate_free_profile hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ).2.2
  have hRev {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hUnique (x y z : Fin 67) (hx : x ∈ U) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : Bare G x y) (hxz : Bare G x z) : z = y :=
    noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hx) (mem_filter.mp hx).2 hy hxy z hz hxz.1
  have hNotS (a : Fin 67) (ha : a ∈ A) (x : Fin 67) (hx : x ∈ L a) : x ∉ S := by
    intro hs
    obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hs).2
    obtain ⟨hbB,hxb⟩ := mem_filter.mp hb
    obtain ⟨hxU,hax⟩ := mem_filter.mp hx
    have he := hUnique x a b hxU (hAH ha) (hBH hbB) (hRev hax) hxb
    subst b
    have ha2 : bareContacts G U a = 2 := (mem_filter.mp ha).2
    have ha1 : bareContacts G U a = 1 := (mem_filter.mp hbB).2
    omega
  obtain ⟨p,q,hpq,hA⟩ := card_eq_two.mp hA2
  have hp : p ∈ A := by rw [hA]; simp
  have hq : q ∈ A := by rw [hA]; simp
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (L p).card by rw [show (L p).card = 2 from (mem_filter.mp hp).2]; decide)
  obtain ⟨x,y,hxy,hLq⟩ := card_eq_two.mp (show (L q).card = 2 from (mem_filter.mp hq).2)
  have hx : x ∈ L q := by rw [hLq]; simp
  have hy : y ∈ L q := by rw [hLq]; simp
  obtain ⟨s,hs,t,ht,hst,⟨a,haH,hau,hax,has⟩,⟨b,hbH,hbu,hby,hbt⟩⟩ :=
    noP_seven_mixed_double_leaf_distinct_singletons hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hNoIso p hp q hq hpq u (mem_filter.mp hu).1 (hRev (mem_filter.mp hu).2)
      x (mem_filter.mp hx).1 (hRev (mem_filter.mp hx).2)
      y (mem_filter.mp hy).1 (hRev (mem_filter.mp hy).2) hxy
  have hST : ({s,t} : Finset (Fin 67)) ⊆ S := insert_subset hs (singleton_subset_iff.mpr ht)
  refine ⟨{s,t},hST,card_pair hst,?_⟩
  intro J hCap hO hSingle
  obtain ⟨hO2,hOS⟩ := noP_seven_mixed_zero_excess_singleton_omissions hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hNoIso hCap hO hSingle
  have hSelect (c : Fin 67) (hc : c ∈ A) (w : Fin 67) (hw : w ∈ L c) : w ∈ J :=
    by_contra fun hn => hNotS c hc w hw (hOS (mem_sdiff.mpr ⟨(mem_filter.mp hw).1,hn⟩))
  have hMiss (w z d : Fin 67) (hw : w ∈ L q) (hz : z ∈ S) (hd : d ∉ H)
      (hdu : Bare G d u) (hdw : Bare G d w) (hdz : Bare G d z) : z ∉ J := by
    intro hzJ
    have huw : u ≠ w := by
      intro he
      subst w
      exact hpq (hUnique u q p (mem_filter.mp hw).1 (hAH hq) (hAH hp)
        (hRev (mem_filter.mp hw).2) (hRev (mem_filter.mp hu).2))
    have huz : u ≠ z := fun he => hNotS p hp u hu (he ▸ hz)
    have hwz : w ≠ z := fun he => hNotS q hq w hw (he ▸ hz)
    have hh : ({u,w,z} : Finset (Fin 67)) ⊆ J.filter (Bare G d) :=
      insert_subset (mem_filter.mpr ⟨hSelect p hp u hu,hdu⟩)
        (insert_subset (mem_filter.mpr ⟨hSelect q hq w hw,hdw⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hzJ,hdz⟩)))
    have hCard := card_le_card hh
    have h3 : ({u,w,z} : Finset (Fin 67)).card = 3 := by simp [huw,huz,hwz]
    rw [h3] at hCard
    change 3 ≤ bareContacts G J d at hCard
    have := hCap d hd
    omega
  have hSub : ({s,t} : Finset (Fin 67)) ⊆ U \ J :=
    insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp hs).1,hMiss x s a hx hs haH hau hax has⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr
        ⟨(mem_filter.mp ht).1,hMiss y t b hy ht hbH hbu hby hbt⟩))
  exact (eq_of_subset_of_card_le hSub (by rw [card_pair hst]; exact hO2.le)).symm

#print axioms noP_seven_mixed_zero_excess_common_singleton_pair

end Erdos151.Order67.ThirteenHighThirteen
