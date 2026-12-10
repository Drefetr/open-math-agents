import Order67PEmptyEightMixedZeroPair

/-! At least one endpoint of each high bare pair is omitted by independence. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem noP_eight_paired_omissions
    {G : SimpleGraph (Fin 67)} {U H J : Finset (Fin 67)}
    (hUH : U ⊆ H) (hOne : ∀ u ∈ U, bareContacts G H u = 1) (hJ : G.IsIndepSet J) :
    let P := U.filter fun u => bareContacts G U u = 1
    P.card ≤ 2 * (P \ J).card := by
  intro P
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hRow (a : Fin 67) (ha : a ∈ P) : ∃ b ∈ P, Bare G a b ∧ U.filter (Bare G a) = {b} := by
    obtain ⟨haU,ha1⟩ := mem_filter.mp ha
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (U.filter (Bare G a)).card = 1 from ha1)
    obtain ⟨hbU,hab⟩ := mem_filter.mp
      (show b ∈ U.filter (Bare G a) from hb.symm ▸ mem_singleton_self _)
    have hHi : bareContacts G U b ≤ bareContacts G H b :=
      card_le_card (filter_subset_filter _ hUH)
    have hPos : 0 < bareContacts G U b := card_pos.mpr ⟨a,mem_filter.mpr ⟨haU,hSym hab⟩⟩
    have h1 := hOne b hbU
    exact ⟨b,mem_filter.mpr ⟨hbU,by omega⟩,hab,hb⟩
  let f (a : Fin 67) := if ha : a ∈ P then Classical.choose (hRow a ha) else a
  have hf (a : Fin 67) (ha : a ∈ P) :
      f a ∈ P ∧ Bare G a (f a) ∧ U.filter (Bare G a) = {f a} := by
    simpa only [f,dif_pos ha] using Classical.choose_spec (hRow a ha)
  have hInj : Set.InjOn f (↑(P ∩ J) : Set (Fin 67)) := by
    intro a ha b hb he
    obtain ⟨haP,_⟩ := mem_inter.mp (show a ∈ P ∩ J from ha)
    obtain ⟨hbP,_⟩ := mem_inter.mp (show b ∈ P ∩ J from hb)
    have hAR := (hf (f a) (hf a haP).1).2.2
    have haMem : a ∈ U.filter (Bare G (f a)) :=
      mem_filter.mpr ⟨(mem_filter.mp haP).1,hSym (hf a haP).2.1⟩
    have hbMem : b ∈ U.filter (Bare G (f a)) :=
      mem_filter.mpr ⟨(mem_filter.mp hbP).1,he.symm ▸ hSym (hf b hbP).2.1⟩
    rw [hAR] at haMem hbMem
    exact (mem_singleton.mp haMem).trans (mem_singleton.mp hbMem).symm
  have hSub : (P ∩ J).image f ⊆ P \ J := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨haP,haJ⟩ := mem_inter.mp ha
    obtain ⟨hp,hb,_⟩ := hf a haP
    exact mem_sdiff.mpr ⟨hp,fun h => hJ haJ h hb.1.ne hb.1⟩
  have hh := card_le_card hSub
  rw [card_image_of_injOn hInj] at hh
  have hPart := card_sdiff_add_card_inter P J
  omega

#print axioms noP_eight_paired_omissions

open Classical in
theorem noP_eight_selected_centres_omission_bound
    {G : SimpleGraph (Fin 67)} {U H J A : Finset (Fin 67)}
    (hUH : U ⊆ H) (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hJ : G.IsIndepSet J) (hAJ : A ⊆ J) (hAX : A ⊆ H \ U) :
    let P := U.filter fun u => bareContacts G U u = 1
    (P \ J).card + (∑ x ∈ A, bareContacts G U x) ≤ (U \ J).card := by
  intro P
  let R := (U \ J) \ P
  have hRU : R ⊆ U := sdiff_subset.trans sdiff_subset
  have hZero (u : Fin 67) (hu : u ∈ U \ R) : bareContacts G A u = 0 := by
    obtain ⟨huU,huR⟩ := mem_sdiff.mp hu
    by_cases huJ : u ∈ J
    · have he : A.filter (Bare G u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxA,hux⟩ := mem_filter.mp hx
        exact hJ huJ (hAJ hxA) hux.1.ne hux.1
      simp [bareContacts,he]
    · have huP : u ∈ P := by
        by_contra h
        exact huR (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨huU,huJ⟩,h⟩)
      have hh := bareContacts_partition (G := G) (I := H) (H := U) u
      rw [inter_eq_right.mpr hUH,hOne u huU] at hh
      have hP1 := (mem_filter.mp huP).2
      have hLe : bareContacts G A u ≤ bareContacts G (H \ U) u :=
        card_le_card (filter_subset_filter _ hAX)
      omega
  have hCap (u : Fin 67) (hu : u ∈ R) : bareContacts G A u ≤ 1 := by
    have hLe : bareContacts G A u ≤ bareContacts G H u :=
      card_le_card (filter_subset_filter _ (hAX.trans sdiff_subset))
    exact hLe.trans_eq (hOne u (hRU hu))
  have hSum := sum_sdiff (f := fun x => bareContacts G A x) hRU
  have hZ : (∑ x ∈ U \ R, bareContacts G A x) = 0 := sum_eq_zero hZero
  rw [hZ,zero_add,←sum_bareContacts_comm A U] at hSum
  have hUpper := sum_le_sum hCap
  rw [sum_const,smul_eq_mul,mul_one] at hUpper
  have hPart := card_sdiff_add_card_inter (U \ J) P
  have he : (U \ J) ∩ P = P \ J := by
    ext x
    have hPU : x ∈ P → x ∈ U := fun h => (mem_filter.mp h).1
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [he] at hPart
  change R.card + (P \ J).card = (U \ J).card at hPart
  omega

#print axioms noP_eight_selected_centres_omission_bound

open Classical in
theorem noP_eight_tight_hub_omissions_include_other_leaves
    {G : SimpleGraph (Fin 67)} {U H J : Finset (Fin 67)} {p : Fin 67} {m : ℕ}
    (hUH : U ⊆ H) (hOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hJ : G.IsIndepSet J) (hpJ : p ∈ J)
    (hpX : p ∈ H \ U) :
    let P := U.filter fun u => bareContacts G U u = 1
    P.card = 2 * m →
    (U \ J).card = m + bareContacts G U p →
    ∀ w ∈ U, ∀ q ∈ H \ U, q ≠ p → Bare G w q → w ∈ J := by
  intro P hPm hNum w hw q hq hqp hwq
  let L := U.filter (Bare G p)
  have hPair := noP_eight_paired_omissions hUH hOne hJ
  change P.card ≤ 2 * (P \ J).card at hPair
  have hOutside (x : Fin 67) (hx : x ∈ U) (y : Fin 67) (hy : y ∈ H \ U) (hxy : Bare G x y) :
      x ∉ P := by
    intro hxP
    have ht := bareContacts_partition (G := G) (I := H) (H := U) x
    rw [inter_eq_right.mpr hUH,hOne x hx] at ht
    have hu := (mem_filter.mp hxP).2
    have hp : 0 < bareContacts G (H \ U) x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
    omega
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hSub : (P \ J) ∪ L ⊆ U \ J := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
    · obtain ⟨hxU,hpx⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
  have hDis : Disjoint (P \ J) L := disjoint_left.mpr (by
    intro x hxP hxL
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hxL
    exact hOutside x hxU p hpX (hSym hpx) (mem_sdiff.mp hxP).1)
  have hEq : (P \ J) ∪ L = U \ J := by
    apply eq_of_subset_of_card_le hSub
    rw [card_union_of_disjoint hDis,hNum]
    change m + L.card ≤ (P \ J).card + L.card
    omega
  by_contra hwJ
  have hMem : w ∈ (P \ J) ∪ L := hEq.symm ▸ mem_sdiff.mpr ⟨hw,hwJ⟩
  rcases mem_union.mp hMem with he | he
  · exact hOutside w hw q hq hwq (mem_sdiff.mp he).1
  · have hwp := hSym (mem_filter.mp he).2
    have hLe : ({p,q} : Finset (Fin 67)) ⊆ H.filter (Bare G w) :=
      insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hpX).1,hwp⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hwq⟩))
    have hh := card_le_card hLe
    rw [card_pair hqp.symm] at hh
    change 2 ≤ bareContacts G H w at hh
    have h := hOne w hw
    omega

#print axioms noP_eight_tight_hub_omissions_include_other_leaves
end Erdos151.Order67.ThirteenHighThirteen
