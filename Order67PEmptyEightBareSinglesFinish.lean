import Order67PEmptyEightBareSinglesGraphCover
import Order67PEmptyEightBareSinglesSingleRetention
import Order67PEmptyEightBareSinglesSingleWitnesses

/-! Exclusion of the adjacent singleton-centre profile. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_zero_pair_bare_singles_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) → False := by
  intro U X hOne hNo ha hb hab ha1 hb1 hD
  let K := (X.erase a).erase b
  let F := fun p => U.filter (Bare G p)
  have hUH : U ⊆ H := filter_subset _ _
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hXH : X ⊆ H := sdiff_subset
  have hFU (p : Fin 67) : F p ⊆ U := filter_subset _ _
  have hBare (p y : Fin 67) (hy : y ∈ F p) : Bare G p y := (mem_filter.mp hy).2
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (F a).card by change 0 < bareContacts G U a; omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (F b).card by change 0 < bareContacts G U b; omega)
  obtain ⟨A,q,hqX,hqa,hqb,haA,hqA,heA,hAKeep,hACap⟩ :=
    zero_pair_bare_singles_single_retention hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo ha hb hab ha1 hb1 hD hd
  obtain ⟨B,t,htX,htb,hta,hbB,htB,hdB,hBKeep,hBCap⟩ :=
    zero_pair_bare_singles_single_retention hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo hb ha (hSym hab) hb1 ha1 (fun s hs hsb hsa => hD s hs hsa hsb) he
  have hK (s : Fin 67) : s ∈ K ↔ s ∈ X ∧ s ≠ a ∧ s ≠ b := by
    simp only [K,mem_erase]
    tauto
  have hXcard : X.card = 5 := by rw [card_sdiff_of_subset hUH,hH,hCount]
  have hKcard : K.card = 3 := by
    rw [show K = (X.erase a).erase b from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hab.1.ne.symm,hb⟩),card_erase_of_mem ha,hXcard]
  have hqK := (hK q).2 ⟨hqX,hqa,hqb⟩
  have hRest : (K.erase q).card = 2 := by rw [card_erase_of_mem hqK,hKcard]
  obtain ⟨p,r,hpr,hPair⟩ := card_eq_two.mp hRest
  have hp' : p ∈ K.erase q := hPair.symm ▸ by simp
  have hr' : r ∈ K.erase q := hPair.symm ▸ by simp
  obtain ⟨hpq,hpK⟩ := mem_erase.mp hp'
  obtain ⟨hrq,hrK⟩ := mem_erase.mp hr'
  obtain ⟨hpX,hpa,hpb⟩ := (hK p).1 hpK
  obtain ⟨hrX,hra,hrb⟩ := (hK r).1 hrK
  have hF (s : Fin 67) (hs : s ∈ K) : (F s).card = 2 := by
    obtain ⟨hsX,hsa,hsb⟩ := (hK s).1 hs
    exact hD s hsX hsa hsb
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (F p).card by rw [hF p hpK]; decide)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (F q).card by rw [hF q hqK]; decide)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F r).card by rw [hF r hrK]; decide)
  obtain ⟨hPure,_,hDoubleRow⟩ := noP_eight_bare_singles_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hOne hNo ha hb hab ha1 hb1 hD
  have hType := noP_eight_bare_singles_centre_grades hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hOne hNo ha hb hab ha1 hb1 hD
  have hGrade (s : Fin 67) (hs : s ∈ H) : bareDegree G s ≤ 9 := by
    by_cases hsU : s ∈ U
    · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hs (mem_filter.mp hsU).2
    · exact (hType s (mem_sdiff.mpr ⟨hs,hsU⟩)).1.le
  have hDisj (s z : Fin 67) (hs : s ∈ X) (hz : z ∈ X) (hsz : s ≠ z) :
      Disjoint (F s) (F z) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyH,hy8⟩ := mem_filter.mp (hFU s hy)
    have heq := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hyH hy8 (hXH hs) (hSym (hBare s y hy)) z (hXH hz) (hBare z y hy').1.symm
    exact hsz heq.symm
  have hDiff {s z i j : Fin 67} (hs : s ∈ X) (hz : z ∈ X) (hsz : s ≠ z)
      (hi : i ∈ F s) (hj : j ∈ F z) : i ≠ j :=
    fun h => Finset.disjoint_left.mp (hDisj s z hs hz hsz) hi (h.symm ▸ hj)
  have hXU {s y : Fin 67} (hs : s ∈ X) (hy : y ∈ U) : s ≠ y :=
    fun h => (mem_sdiff.mp hs).2 (h.symm ▸ hy)
  let hDTerm := fun {p u : Fin 67} => zero_pair_bare_singles_double_terminal (p := p) (u := u) hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hGrade hOne hNo ha hb hab hD
  obtain ⟨J,hJ,hpJ,hRet,hCap,hKeep,hSelect⟩ := hDTerm hu hpX hpa hpb
  obtain ⟨JL,_,hrJL,_,hJLCap,hJLKeep,_⟩ := hDTerm hw hrX hra hrb
  obtain ⟨JM,_,hqJM,_,hJMCap,hJMKeep,_⟩ := hDTerm hv hqX hqa hqb
  have huU := hFU p hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hpH := hXH hpX
  have hup := hSym (hBare p u hu)
  have hNotP {z : Fin 67} (hzH : z ∈ H) (hz : z ∉ F p) : ¬G.Adj p z := by
    intro h
    have hm : z ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hzH,hPure p hpH z h⟩
    rw [hDoubleRow p hpX hpa hpb] at hm
    exact hz hm
  have hTarget (z : Fin 67) (hzH : z ∈ H) (hzp : z ≠ p) (hz : z ∉ F p) :
      z ∈ H ∧ z ≠ u ∧ z ≠ p ∧ ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y) :=
    ⟨hzH,fun heq => hz (heq.symm ▸ hu),hzp,hNotP hzH hz,hPure z hzH⟩
  have hQTarget := hTarget q (hXH hqX) hpq.symm (fun hz => hXU hqX (hFU p hz) rfl)
  have hRTarget := hTarget r (hXH hrX) hpr.symm (fun hz => hXU hrX (hFU p hz) rfl)
  have hFtarget (s : Fin 67) (hsX : s ∈ X) (hsp : s ≠ p) (z : Fin 67) (hz : z ∈ F s) :
      z ∈ H ∧ z ≠ u ∧ z ≠ p ∧ ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y) :=
    hTarget z (hUH (hFU s hz)) (fun hh => hXU hpX (hFU s hz) hh.symm)
      (fun hh => hDiff hsX hpX hsp hz hh rfl)
  have hTargetD (z : Fin 67) (hz : z ∈ insert q (insert r (F q ∪ F r))) :
      z ∈ H ∧ z ≠ u ∧ z ≠ p ∧ ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y) := by
    simp only [mem_insert,mem_union] at hz
    rcases hz with rfl | rfl | hz | hz
    · exact hQTarget
    · exact hRTarget
    · exact hFtarget q hqX hpq.symm z hz
    · exact hFtarget r hrX hpr.symm z hz
  let C := ((lows H).filter (Bare G u)) \ J
  obtain ⟨x,hxC,hxq,hxr,hRoute⟩ := double_centre_discarded_cover hG hNo14 hH hLow hSpokes hAlpha hP
    huH hu8 hpH hup hJ hRet (hF q hqK) (hF r hrK) (hDisj q r hqX hrX hrq.symm)
    (hBare q) (hBare r) (fun hz => hXU hqX (hFU r hz) rfl) (fun hz => hXU hrX (hFU q hz) rfl)
    (fun hz => hDiff hpX hqX hpq hu hz rfl) (fun hz => hDiff hpX hrX hpr hu hz rfl)
    hrq.symm (fun he => hXU hqX huU he.symm) (fun he => hXU hrX huU he.symm)
    (union_subset (hKeep q hqX hpq.symm hqa hqb) (hKeep r hrX hpr.symm hra hrb))
    hTargetD hCap (hJLKeep p hpX hpr hpa hpb hu) (hJMKeep p hpX hpq hpa hpb hu)
    hqJM hrJL (hJLKeep q hqX hrq.symm hqa hqb) (hJMKeep r hrX hrq hra hrb)
    (fun z hz => hJLCap z (fun h => hz (h ▸ hUH (hFU r hw))))
    (fun z hz => hJMCap z (fun h => hz (h ▸ hUH (hFU q hv))))
  have hRootLow (y : Fin 67) (hy : y ∈ C) : y ∉ H ∧ Bare G y u := by
    obtain ⟨hyL,huy⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact ⟨(mem_sdiff.mp hyL).2,hSym huy⟩
  have hMiss (y : Fin 67) (hy : y ∈ C) (i : Fin 67) (hi : i ∈ F q) (j : Fin 67) (hj : j ∈ F r)
      (hyi : Bare G y i) (hyj : Bare G y j) (z : Fin 67) (hz : z ∈ ({a,b,d,e} : Finset (Fin 67))) :
      ¬Bare G y z := by
    have hUq := hDiff hpX hqX hpq hu hi
    have hUr := hDiff hpX hrX hpr hu hj
    have hQr := hDiff hqX hrX hrq.symm hi hj
    have hY (J' : Finset (Fin 67)) (s : Fin 67) (hzJ : z ∈ J')
        (hK' : ∀ k ∈ X, k ≠ a → k ≠ b → k ≠ s → F k ⊆ J')
        (hCap' : ∀ x ∉ H, bareContacts G J' x ≤ 2)
        (huz : u ≠ z) (hiz : i ≠ z) (hjz : j ≠ z) : ¬Bare G y z :=
      triple_contacts_exclude_single_selected hpq hpr hrq.symm hUq hUr hQr huz hiz hjz
        (fun h => hK' p hpX hpa hpb h hu) (fun h => hK' q hqX hqa hqb h hi)
        (fun h => hK' r hrX hra hrb h hj) hzJ (hRootLow y hy).2 hyi hyj (hCap' y (hRootLow y hy).1)
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hY A q haA hAKeep hACap
        (fun h => hXU ha huU h.symm) (fun h => hXU ha (hFU q hi) h.symm)
        (fun h => hXU ha (hFU r hj) h.symm)
    · exact hY B t hbB (fun k hk hka hkb => hBKeep k hk hkb hka) hBCap
        (fun h => hXU hb huU h.symm) (fun h => hXU hb (hFU q hi) h.symm)
        (fun h => hXU hb (hFU r hj) h.symm)
    · exact hY B t (hdB hd) (fun k hk hka hkb => hBKeep k hk hkb hka) hBCap
        (hDiff hpX ha hpa hu hd) (hDiff hqX ha hqa hi hd) (hDiff hrX ha hra hj hd)
    · exact hY A q (heA he) hAKeep hACap
        (hDiff hpX hb hpb hu he) (hDiff hqX hb hqb hi he) (hDiff hrX hb hrb hj he)
  have hSingleTarget (z : Fin 67) (hz : z ∈ ({a,b,d,e} : Finset (Fin 67))) :
      z ∈ H ∧ z ≠ u ∧ z ≠ p ∧ ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y) := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h | h | h | h
    · subst z
      exact hTarget a (hXH ha) (fun h => hpa h.symm) (fun hz => hXU ha (hFU p hz) rfl)
    · subst z
      exact hTarget b (hXH hb) (fun h => hpb h.symm) (fun hz => hXU hb (hFU p hz) rfl)
    · subst z
      exact hFtarget a ha (fun h => hpa h.symm) d hd
    · subst z
      exact hFtarget b hb (fun h => hpb h.symm) e he
  have hSelections : (a ∈ J ∧ e ∈ J) ∨ (b ∈ J ∧ d ∈ J) ∨ (d ∈ J ∧ e ∈ J) := by
    rcases hSelect with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1,h2 he⟩
    · exact Or.inr (Or.inl ⟨h1,h2 hd⟩)
    · exact Or.inr (Or.inr ⟨h1 hd,h2 he⟩)
  obtain ⟨_,hxe⟩ := centre_covering_discard_sees_single_leaves hG hNo14 hH hLow hSpokes hAlpha hP
    huH hu8 hpH hup hab (hBare a d hd) (hBare b e he) (hXU ha (hFU b he)) (hXU hb (hFU a hd))
    hJ hCap hSelections hSingleTarget hRoute hMiss
  obtain ⟨hxLow,hxu⟩ := hRootLow x hxC
  have huA := hAKeep p hpX hpa hpb hpq hu
  exact two_retained_contacts_exclude_third huA hqA (heA he)
    (fun h => hXU hqX huU h.symm) (hDiff hpX hb hpb hu he) (hXU hqX (hFU b he))
    hxu hxq (hACap x hxLow) hxe

#print axioms noP_eight_zero_pair_bare_singles_impossible
end Erdos151.Order67.ThirteenHighThirteen
