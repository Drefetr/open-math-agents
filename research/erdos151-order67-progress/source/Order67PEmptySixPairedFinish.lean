import Order67PEmptySixPairedActive
import Order67PEmptySixPairedArithmetic

/-! The paired-hub configuration contradicts the inactive mate capacities. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_hubs_high_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {a b : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b = 8) (hab : G.Adj a b) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let V := U \ {a,b}
  let A := X.filter fun x => 0 < bareContacts G U x
  let D := X \ A
  obtain ⟨hA4,hD3,hOwner⟩ := noP_six_paired_active_count hG hNo14 hH hLow hSpokes hAlpha
    hP hCount ha ha8 hb hb8 hab
  change A.card = 4 at hA4
  change D.card = 3 at hD3
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hXH : X ⊆ H := sdiff_subset
  have hAX : A ⊆ X := filter_subset _ _
  have hAH : A ⊆ H := hAX.trans hXH
  have hDX : D ⊆ X := sdiff_subset
  have hNoU (x : Fin 67) (hx : x ∈ D) : U.filter (Bare G x) = ∅ := by
    apply card_eq_zero.mp
    by_contra hn
    have hh : 0 < bareContacts G U x := by
      change 0 < (U.filter (Bare G x)).card
      omega
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hDX hx,hh⟩)
  have hOwner' (p : Fin 67) (hp : p ∈ A) :
      ∃ x ∈ V, Bare G x p ∧ U.filter (Bare G p) = {x} ∧
        bareDegree G p = 9 ∧ spokes G H p = 7 := hOwner p hp
  have hDegX (p : Fin 67) (hp : p ∈ A) : (X.filter (Bare G p)).card = 1 := by
    obtain ⟨x,hx,hxp,hpU,h9,h7⟩ := hOwner' p hp
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    have hh : bareContacts G H p = 2 := by omega
    have hUcut := card_sdiff_add_card_inter (H.filter (Bare G p)) U
    have hDiff : (H.filter (Bare G p)) \ U = X.filter (Bare G p) := by ext x; simp [X]; tauto
    have hInter : (H.filter (Bare G p)) ∩ U = U.filter (Bare G p) := by
      ext x
      simp only [U,mem_inter,mem_filter]
      tauto
    rw [hDiff,hInter,hpU,card_singleton] at hUcut
    change _ = bareContacts G H p at hUcut
    omega
  have hRows (p : Fin 67) (hp : p ∈ A) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧
        (∀ r ∈ A, r ≠ p → r ∉ J ∧ 1 ≤ bareContacts G (J ∩ U) r) ∧
        (∀ q ∈ J ∩ X, bareDegree G q = 9 ∧ spokes G H q = 7) ∧
        (∀ q ∈ X, q ∉ J → 2 ≤ bareContacts G (J ∩ H) q) := by
    obtain ⟨u,huV,hup,hpU,_,_⟩ := hOwner' p hp
    obtain ⟨huU,huPair⟩ := mem_sdiff.mp huV
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp (hAX hp)).2 (mem_filter.mpr ⟨hAH hp,he⟩)
    obtain ⟨J,hJ,hpJ,_,ht,hKeep,hGrade,hQuota⟩ :=
      noP_six_paired_mixed_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        ha ha8 hb hb8 hab huH hu8 (hAH hp) hp8 hup
    refine ⟨J,hJ,hpJ,ht,?_,hGrade,hQuota⟩
    intro r hr hrp
    obtain ⟨v,hvV,hvr,_,_,_⟩ := hOwner' r hr
    obtain ⟨hvU,hvPair⟩ := mem_sdiff.mp hvV
    have hvu : v ≠ u := by
      intro he
      exact hrp (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        huH hu8 (hAH hp) hup r (hAH hr) (he ▸ hvr.1))
    have hvJ := hKeep v hvU (fun he => hvPair (mem_insert.mpr (Or.inl he)))
      (fun he => hvPair (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))) hvu
    exact ⟨fun hrJ => hJ hvJ hrJ hvr.1.ne hvr.1,
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvU⟩,hSymm hvr⟩⟩⟩
  have hNoAA (p q : Fin 67) (hp : p ∈ A) (hq : q ∈ A) (hpq : Bare G p q) : False := by
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ A := insert_subset hp (singleton_subset_iff.mpr hq)
    have hR : 0 < (A \ {p,q}).card := by rw [card_sdiff_of_subset hPair,hA4,card_pair hpq.1.ne]; decide
    obtain ⟨r,hr⟩ := card_pos.mp hR
    obtain ⟨hrA,hrOut⟩ := mem_sdiff.mp hr
    have hpr : p ≠ r := fun he => hrOut (mem_insert.mpr (Or.inl he.symm))
    have hqr : q ≠ r := fun he => hrOut (mem_insert.mpr (Or.inr (mem_singleton.mpr he.symm)))
    obtain ⟨J,_,_,_,hNo,_,hQuota⟩ := hRows r hrA
    have hpJ := (hNo p hp hpr).1
    have hqJ := (hNo q hq hqr).1
    have hXrow : X.filter (Bare G p) = {q} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hAX hq,hpq⟩)
      · rw [hDegX p hp,card_singleton]
    obtain ⟨x,_,_,hpU,_,_⟩ := hOwner' p hp
    have hSub : (J ∩ H).filter (Bare G p) ⊆ {x} := by
      intro y hy
      obtain ⟨⟨hyJ,hyH⟩,hpy⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
      by_cases hyU : y ∈ U
      · have hh : y ∈ U.filter (Bare G p) := mem_filter.mpr ⟨hyU,hpy⟩
        rwa [hpU] at hh
      · have hh : y ∈ X.filter (Bare G p) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,hyU⟩,hpy⟩
        rw [hXrow] at hh
        exact (hqJ (mem_singleton.mp hh ▸ hyJ)).elim
    have hc := (hQuota p (hAX hp) hpJ).trans (card_le_card hSub)
    simp at hc
  have hMate (p : Fin 67) (hp : p ∈ A) : ∃ d ∈ D, X.filter (Bare G p) = {d} := by
    obtain ⟨d,hd⟩ := card_eq_one.mp (hDegX p hp)
    have hh : d ∈ X.filter (Bare G p) := hd.symm ▸ mem_singleton_self d
    obtain ⟨hdX,hpd⟩ := mem_filter.mp hh
    exact ⟨d,mem_sdiff.mpr ⟨hdX,fun hdA => hNoAA p d hp hdA hpd⟩,hd⟩
  let f : Fin 67 → Fin 67 := fun p => if hp : p ∈ A then (hMate p hp).choose else a
  have hf (p : Fin 67) (hp : p ∈ A) : f p ∈ D ∧ X.filter (Bare G p) = {f p} := by
    simpa only [f,dif_pos hp] using (hMate p hp).choose_spec
  apply six_one_hub_pair_mate_capacity hA4 hD3 (fun p hp => (hf p hp).1)
  intro p hp
  obtain ⟨J,hJ,hpT,ht,hOther,hGrade,hQuota⟩ := hRows p hp
  have hpJ := (mem_inter.mp hpT).1
  have hpD : p ∉ D := fun h => (mem_sdiff.mp h).2 hp
  have hSel : J ∩ X = insert p (J ∩ D) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdJ,hdX⟩ := mem_inter.mp hd
      by_cases he : d = p
      · exact mem_insert.mpr (Or.inl he)
      · have hdA : d ∉ A := fun hdA => (hOther d hdA he).1 hdJ
        exact mem_insert_of_mem (mem_inter.mpr ⟨hdJ,mem_sdiff.mpr ⟨hdX,hdA⟩⟩)
    · intro hd
      rcases mem_insert.mp hd with rfl | hd
      · exact hpT
      · exact mem_inter.mpr ⟨(mem_inter.mp hd).1,hDX (mem_inter.mp hd).2⟩
  have hPnot : p ∉ J ∩ D := fun h => hpD (mem_inter.mp h).2
  have hDJ2 : (J ∩ D).card = 2 := by
    rw [hSel,card_insert_of_notMem hPnot] at ht
    omega
  have hOut1 : (D \ J).card = 1 := by
    have hC := card_sdiff_add_card_inter D J
    rw [inter_comm D J,hDJ2,hD3] at hC
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hOut1
  have hzO : z ∈ D \ J := hz.symm ▸ mem_singleton_self z
  obtain ⟨hzD,hzJ⟩ := mem_sdiff.mp hzO
  have hDsel (d : Fin 67) (hd : d ∈ D.erase z) : d ∈ J ∩ D := by
    obtain ⟨hdz,hdD⟩ := mem_erase.mp hd
    refine mem_inter.mpr ⟨?_,hdD⟩
    by_contra hdJ
    have hh : d ∈ D \ J := mem_sdiff.mpr ⟨hdD,hdJ⟩
    rw [hz] at hh
    exact hdz (mem_singleton.mp hh)
  refine ⟨z,hzD,?_,?_⟩
  · intro r hr hrp he
    have hrJ := (hOther r hr hrp).1
    obtain ⟨x,_,_,hrU,_,_⟩ := hOwner' r hr
    have hSub : (J ∩ H).filter (Bare G r) ⊆ {x} := by
      intro y hy
      obtain ⟨⟨hyJ,hyH⟩,hry⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
      by_cases hyU : y ∈ U
      · have hh : y ∈ U.filter (Bare G r) := mem_filter.mpr ⟨hyU,hry⟩
        rwa [hrU] at hh
      · have hh : y ∈ X.filter (Bare G r) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,hyU⟩,hry⟩
        rw [(hf r hr).2,he] at hh
        exact (hzJ (mem_singleton.mp hh ▸ hyJ)).elim
    have hc := (hQuota r (hAX hr) hrJ).trans (card_le_card hSub)
    simp at hc
  · intro hfp d hd
    have hdT := hDsel d hd
    have hdX := hDX (mem_inter.mp hdT).2
    have hzBare : Bare G z d := by
      by_contra hn
      have hCrossSub : (J ∩ H).filter (Bare G z) ⊆ (J ∩ D).erase d := by
        intro y hy
        obtain ⟨⟨hyJ,hyH⟩,hzy⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
        have hyU : y ∉ U := fun h => by
          have hh : y ∈ U.filter (Bare G z) := mem_filter.mpr ⟨h,hzy⟩
          simp [hNoU z hzD] at hh
        have hyT : y ∈ J ∩ X := mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
        rw [hSel] at hyT
        rcases mem_insert.mp hyT with hyp | hyD
        · subst y
          have hh : z ∈ X.filter (Bare G p) := mem_filter.mpr ⟨hDX hzD,hSymm hzy⟩
          rw [(hf p hp).2] at hh
          exact (hfp (mem_singleton.mp hh).symm).elim
        · exact mem_erase.mpr ⟨fun h => hn (h ▸ hzy),hyD⟩
      have hh := (hQuota z (hDX hzD) hzJ).trans (card_le_card hCrossSub)
      rw [card_erase_of_mem hdT,hDJ2] at hh
      omega
    have hSub : insert z (A.filter (fun q => f q = d)) ⊆ H.filter (Bare G d) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hXH (hDX hzD),hSymm hzBare⟩
      · obtain ⟨hxA,hxf⟩ := mem_filter.mp hx
        have hh : d ∈ X.filter (Bare G x) := (hf x hxA).2.symm ▸ mem_singleton.mpr hxf.symm
        exact mem_filter.mpr ⟨hAH hxA,hSymm (mem_filter.mp hh).2⟩
    have hzA : z ∉ A.filter (fun q => f q = d) := fun hzA => (mem_sdiff.mp hzD).2 (mem_filter.mp hzA).1
    have hDegD : (H.filter (Bare G d)).card = 2 := by
      obtain ⟨hd9,hd7⟩ := hGrade d (mem_inter.mpr ⟨(mem_inter.mp hdT).1,hdX⟩)
      obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) d
      change bareContacts G H d = 2
      omega
    have hh := card_le_card hSub
    rw [card_insert_of_notMem hzA,hDegD] at hh
    omega

#print axioms noP_six_hubs_high_independent
end Erdos151.Order67.ThirteenHighThirteen
