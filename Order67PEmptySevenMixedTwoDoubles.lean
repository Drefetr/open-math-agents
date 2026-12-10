import Order67PEmptySevenMixedThreeDoubles

/-! Low contact bounds for the remaining isolate-free seven-hub star profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_two_double_low_contact_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let B := X.filter fun x => bareContacts G U x = 1
    let D := U.filter fun x => 0 < bareContacts G A x
    let S := U.filter fun x => 0 < bareContacts G B x
    D.card = 4 ∧ S.card = 3 ∧
      ∀ x ∉ H, bareContacts G D x + 2 * bareContacts G S x ≤ 4 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let A := X.filter fun x => bareContacts G U x = 2
  let B := X.filter fun x => bareContacts G U x = 1
  let D := U.filter fun x => 0 < bareContacts G A x
  let S := U.filter fun x => 0 < bareContacts G B x
  have hZ : (U.filter fun x => bareContacts G H x = 0).card = 0 := by
    have he : U.filter (fun x => bareContacts G H x = 0) =
        H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,and_assoc]
    rw [he,hNoIso]
  obtain ⟨_,hB3,hA2⟩ := noP_seven_mixed_isolate_free_profile hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ
  change B.card = 3 at hB3
  change A.card = 2 at hA2
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hBH : B ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hRev {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hUnique (x y z : Fin 67) (hx : x ∈ U) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : Bare G x y) (hxz : Bare G x z) : z = y :=
    noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hx) (mem_filter.mp hx).2 hy hxy z hz hxz.1
  have hCountLeaves (T : Finset (Fin 67)) (hTH : T ⊆ H) :
      (U.filter fun x => 0 < bareContacts G T x).card = ∑ x ∈ T, bareContacts G U x := by
    rw [sum_bareContacts_comm]
    have he (x : Fin 67) (hx : x ∈ U) :
        bareContacts G T x = if 0 < bareContacts G T x then 1 else 0 := by
      have hm : bareContacts G T x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hTH)
      have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
        (hUH hx) (mem_filter.mp hx).2
      split <;> omega
    rw [sum_congr rfl he,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hD4 : D.card = 4 := calc
    _ = ∑ x ∈ A, bareContacts G U x := hCountLeaves A hAH
    _ = ∑ _x ∈ A, (2 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
    _ = 4 := by simp [hA2]
  have hS3 : S.card = 3 := calc
    _ = ∑ x ∈ B, bareContacts G U x := hCountLeaves B hBH
    _ = ∑ _x ∈ B, (1 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
    _ = 3 := by simp [hB3]
  have hDS : Disjoint D S := Finset.disjoint_left.mpr fun x hx hy => by
    obtain ⟨hxU,hx⟩ := mem_filter.mp hx
    obtain ⟨a,ha⟩ := card_pos.mp hx
    obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hy).2
    obtain ⟨haA,hxa⟩ := mem_filter.mp ha
    obtain ⟨hbB,hxb⟩ := mem_filter.mp hb
    have he := hUnique x a b hxU (hAH haA) (hBH hbB) hxa hxb
    subst b
    have ha2 : bareContacts G U a = 2 := (mem_filter.mp haA).2
    have ha1 : bareContacts G U a = 1 := (mem_filter.mp hbB).2
    omega
  obtain ⟨a,c,hac,hA⟩ := card_eq_two.mp hA2
  have haA : a ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  let L (x : Fin 67) := U.filter (Bare G x)
  have hDEq : D = L a ∪ L c := by
    ext x
    change x ∈ U.filter (fun t => 0 < bareContacts G A t) ↔
      x ∈ U.filter (Bare G a) ∪ U.filter (Bare G c)
    constructor
    · intro hx
      obtain ⟨hxU,hPos⟩ := mem_filter.mp hx
      obtain ⟨y,hy⟩ := card_pos.mp hPos
      obtain ⟨hyA,hxy⟩ := mem_filter.mp hy
      rw [hA] at hyA
      rcases mem_insert.mp hyA with he | he
      · subst y
        exact mem_union_left _ (mem_filter.mpr ⟨hxU,hRev hxy⟩)
      · have heq := mem_singleton.mp he
        subst y
        exact mem_union_right _ (mem_filter.mpr ⟨hxU,hRev hxy⟩)
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hxU,hax⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxU,card_pos.mpr ⟨a,mem_filter.mpr ⟨haA,hRev hax⟩⟩⟩
      · obtain ⟨hxU,hcx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxU,card_pos.mpr ⟨c,mem_filter.mpr ⟨hcA,hRev hcx⟩⟩⟩
  have hLL : Disjoint (L a) (L c) := Finset.disjoint_left.mpr fun x hx hy =>
    hac (hUnique x a c (mem_filter.mp hx).1 (hAH haA) (hAH hcA)
      (hRev (mem_filter.mp hx).2) (hRev (mem_filter.mp hy).2)).symm
  have hTerm (x : Fin 67) (hx : x ∈ A) :
      ∃ J : Finset (Fin 67), U \ J = L x ∧ ∀ b ∉ H, bareContacts G J b ≤ 2 := by
    obtain ⟨hxX,hx2⟩ := mem_filter.mp hx
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U x by rw [hx2]; decide)
    obtain ⟨huU,hxu⟩ := mem_filter.mp hu
    have hxs : spokes G H x ≠ 8 := fun he =>
      (mem_sdiff.mp hxX).2 (mem_filter.mpr ⟨hAH hx,he⟩)
    obtain ⟨J,_,_,_,_,hO,hCap⟩ := noP_seven_mixed_double_terminal_omits_just_its_leaves
      hG hNo14 hH hLow hSpokes hAlpha hP hCount (hUH huU) (mem_filter.mp huU).2
      (hAH hx) hxs (hRev hxu) hx2
    exact ⟨J,hO,hCap⟩
  have hSide (x y : Fin 67) (hx : x ∈ A) (hy : L y ⊆ D)
      (hd : Disjoint (L y) (L x)) (b : Fin 67) (hb : b ∉ H) :
      bareContacts G (L y) b + bareContacts G S b ≤ 2 := by
    obtain ⟨J,hO,hCap⟩ := hTerm x hx
    have hxD : L x ⊆ D := by
      intro t ht
      obtain ⟨htU,hxt⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨htU,card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hRev hxt⟩⟩⟩
    have hYU : L y ∪ S ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
    have hYJ : L y ∪ S ⊆ J := by
      intro t ht
      by_contra htJ
      have he : t ∈ U \ J := mem_sdiff.mpr ⟨hYU ht,htJ⟩
      rw [hO] at he
      exact (mem_union.mp ht).elim (fun h => (Finset.disjoint_left.mp hd) h he)
        (fun h => (Finset.disjoint_left.mp hDS) (hxD he) h)
    have hDis : Disjoint (L y) S := Finset.disjoint_left.mpr fun t ht hs =>
      (Finset.disjoint_left.mp hDS) (hy ht) hs
    have he : (L y ∪ S).filter (Bare G b) =
        (L y).filter (Bare G b) ∪ S.filter (Bare G b) := by
      ext t
      simp only [mem_filter,mem_union]
      tauto
    have hle := card_le_card (filter_subset_filter (Bare G b) hYJ)
    rw [he,card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at hle
    exact hle.trans (hCap b hb)
  refine ⟨hD4,hS3,?_⟩
  intro b hb
  have hLeft := hSide c a hcA (hDEq ▸ subset_union_left) hLL b hb
  have hRight := hSide a c haA (hDEq ▸ subset_union_right) hLL.symm b hb
  have hEq : D.filter (Bare G b) = (L a).filter (Bare G b) ∪ (L c).filter (Bare G b) := by
    rw [hDEq]
    ext t
    simp only [mem_filter,mem_union]
    tauto
  have hSum : bareContacts G D b = bareContacts G (L a) b + bareContacts G (L c) b := by
    change (D.filter (Bare G b)).card = _
    rw [hEq,card_union_of_disjoint (hLL.mono (filter_subset _ _) (filter_subset _ _))]
    rfl
  change bareContacts G D b + 2 * bareContacts G S b ≤ 4
  omega

#print axioms noP_seven_mixed_two_double_low_contact_bound

end Erdos151.Order67.ThirteenHighThirteen
