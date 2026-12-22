import Order67BarePacking

/-! The exact eight-vertex incidence ledger in the second eleven-anchor profile. -/
namespace Erdos151.Order67

open Finset

private theorem partner_in_pair {V : Type*} [DecidableEq V] {S : Finset V} {x : V}
    (hS : S.card = 2) (hx : x ∈ S) : ∃! y, y ∈ S ∧ y ≠ x := by
  have h : (S.erase x).card = 1 := by rw [card_erase_of_mem hx, hS]
  obtain ⟨y, hy⟩ := card_eq_one.mp h
  have hMem : y ∈ S.erase x := by simp [hy]
  refine ⟨y, ⟨(mem_erase.mp hMem).2, (mem_erase.mp hMem).1⟩, ?_⟩
  intro z hz
  have hz' : z ∈ S.erase x := mem_erase.mpr ⟨hz.2, hz.1⟩
  simpa only [hy, mem_singleton] using hz'

/-- The exclusive part of a five-link and the part in neither five-link
would both pair up. Their combined size is three. -/
theorem eleven_two_fives_exact_pair_ledger_impossible {V A : Type*} [DecidableEq V] [DecidableEq A]
    (T left right : Finset V) (pairs : Finset A) (link : A → Finset V)
    (hT : T.card = 8) (hl : left ⊆ T) (hr : right ⊆ T) (hLeft : left.card = 5) (hRight : right.card = 5)
    (hRows : ∀ a ∈ pairs, link a ⊆ T ∧ (link a).card = 2)
    (hContacts : ∀ x ∈ T,
      (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (pairs.filter fun a => x ∈ link a).card = 2)
    (hRepeat : ∀ a ∈ pairs, ∀ x ∈ link a, ∀ y ∈ link a, x ≠ y →
      (x ∈ left ∧ y ∈ left) ∨ (x ∈ right ∧ y ∈ right) ∨
        ∃ b ∈ pairs.erase a, x ∈ link b ∧ y ∈ link b) : False := by
  classical
  let E := left \ right
  let N := T \ (left ∪ right)
  let rowsAt := fun x => pairs.filter fun a => x ∈ link a
  let partner := fun x y => x ≠ y ∧ ∃ a ∈ pairs, x ∈ link a ∧ y ∈ link a
  have hSym : ∀ x y, partner x y → partner y x := by
    rintro x y ⟨hne, a, ha, hx, hy⟩
    exact ⟨hne.symm, a, ha, hy, hx⟩
  have hOne (x : V) (hx : x ∈ E) : (rowsAt x).card = 1 := by
    obtain ⟨hxL, hxR⟩ := mem_sdiff.mp hx
    have h := hContacts x (hl hxL)
    change (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (rowsAt x).card = 2 at h
    simp [hxL, hxR] at h
    omega
  have hTwo (x : V) (hx : x ∈ N) : (rowsAt x).card = 2 := by
    obtain ⟨hxT, hxU⟩ := mem_sdiff.mp hx
    have hxL : x ∉ left := fun h => hxU (mem_union_left _ h)
    have hxR : x ∉ right := fun h => hxU (mem_union_right _ h)
    have h := hContacts x hxT
    change (if x ∈ left then 1 else 0) + (if x ∈ right then 1 else 0) + (rowsAt x).card = 2 at h
    simpa [hxL, hxR] using h
  have hPairRows (x : V) {a b : A} (ha : a ∈ rowsAt x) (hb : b ∈ rowsAt x) (hne : a ≠ b) :
      2 ≤ (rowsAt x).card := by
    have h := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
    simpa [hne] using h
  have hEvenE : Even E.card := by
    suffices hEven : Even (Fintype.card E) by simpa using hEven
    apply even_card_of_unique_symmetric_partner (V := E)
      (fun x y => partner x.val y.val) ⟨fun x y h => hSym x.val y.val h⟩ ⟨fun _ h => h.1 rfl⟩
    intro x
    obtain ⟨a, haAt⟩ := card_pos.mp (by rw [hOne x.val x.property]; decide : 0 < (rowsAt x.val).card)
    obtain ⟨ha, hxA⟩ := mem_filter.mp haAt
    obtain ⟨y, hy, hOnly⟩ := partner_in_pair (hRows a ha).2 hxA
    have hyE : y ∈ E := by
      have hxR := (mem_sdiff.mp x.property).2
      rcases hRepeat a ha x.val hxA y hy.1 hy.2.symm with ⟨_, hyL⟩ | ⟨hxr, _⟩ | ⟨b, hb, hxb, _⟩
      · refine mem_sdiff.mpr ⟨hyL, fun hyR => ?_⟩
        have hc := hContacts y (hl hyL)
        have hPos : 0 < (rowsAt y).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hy.1⟩⟩
        change (if y ∈ left then 1 else 0) + (if y ∈ right then 1 else 0) + (rowsAt y).card = 2 at hc
        simp only [if_pos hyL, if_pos hyR] at hc
        omega
      · exact (hxR hxr).elim
      · have hc := hPairRows x.val haAt (mem_filter.mpr ⟨mem_of_mem_erase hb, hxb⟩) (mem_erase.mp hb).1.symm
        rw [hOne x.val x.property] at hc
        omega
    refine ⟨⟨y, hyE⟩, ⟨hy.2.symm, a, ha, hxA, hy.1⟩, ?_⟩
    rintro z ⟨hn, b, hb, hxb, hzb⟩
    have hbAt : b ∈ rowsAt x.val := mem_filter.mpr ⟨hb, hxb⟩
    have he : b = a := by
      by_contra hab
      have h := hPairRows x.val hbAt haAt hab
      rw [hOne x.val x.property] at h
      omega
    subst b
    exact Subtype.ext (hOnly z.val ⟨hzb, hn.symm⟩)
  have hEvenN : Even N.card := by
    suffices hEven : Even (Fintype.card N) by simpa using hEven
    apply even_card_of_unique_symmetric_partner (V := N)
      (fun x y => partner x.val y.val) ⟨fun x y h => hSym x.val y.val h⟩ ⟨fun _ h => h.1 rfl⟩
    intro x
    obtain ⟨a, haAt⟩ := card_pos.mp (by rw [hTwo x.val x.property]; decide : 0 < (rowsAt x.val).card)
    obtain ⟨ha, hxA⟩ := mem_filter.mp haAt
    obtain ⟨y, hy, hOnly⟩ := partner_in_pair (hRows a ha).2 hxA
    have hxNeither := (mem_sdiff.mp x.property).2
    have hSecond : ∃ b ∈ pairs.erase a, x.val ∈ link b ∧ y ∈ link b :=
      ((hRepeat a ha x.val hxA y hy.1 hy.2.symm).resolve_left
        (fun h => hxNeither (mem_union_left _ h.1))).resolve_left (fun h => hxNeither (mem_union_right _ h.1))
    obtain ⟨b, hb, hxb, hyb⟩ := hSecond
    have hbAt : b ∈ rowsAt x.val := mem_filter.mpr ⟨mem_of_mem_erase hb, hxb⟩
    have hne : a ≠ b := (mem_erase.mp hb).1.symm
    have hYTwo := hPairRows y (mem_filter.mpr ⟨ha, hy.1⟩)
      (mem_filter.mpr ⟨mem_of_mem_erase hb, hyb⟩) hne
    have hyT : y ∈ T := (hRows a ha).1 hy.1
    have hyN : y ∈ N := by
      refine mem_sdiff.mpr ⟨hyT, ?_⟩
      have hc := hContacts y hyT
      change (if y ∈ left then 1 else 0) + (if y ∈ right then 1 else 0) + (rowsAt y).card = 2 at hc
      rintro h
      rcases mem_union.mp h with hl | hr
      · simp [hl] at hc; omega
      · simp [hr] at hc; omega
    have hRowsX : ({a, b} : Finset A) = rowsAt x.val := eq_of_subset_of_card_le
      (insert_subset haAt (singleton_subset_iff.mpr hbAt)) (by simp [hTwo x.val x.property, hne])
    obtain ⟨_, _, hBOnly⟩ := partner_in_pair (hRows b (mem_of_mem_erase hb)).2 hxb
    refine ⟨⟨y, hyN⟩, ⟨hy.2.symm, a, ha, hxA, hy.1⟩, ?_⟩
    rintro z ⟨hn, c, hc, hxc, hzc⟩
    have hcz : c ∈ ({a, b} : Finset A) := hRowsX.symm ▸ mem_filter.mpr ⟨hc, hxc⟩
    simp only [mem_insert, mem_singleton] at hcz
    rcases hcz with rfl | rfl
    · exact Subtype.ext (hOnly z.val ⟨hzc, hn.symm⟩)
    · exact Subtype.ext ((hBOnly z.val ⟨hzc, hn.symm⟩).trans (hBOnly y ⟨hyb, hy.2⟩).symm)
  have hE := card_inter_add_card_sdiff left right
  have hUnion := card_union_add_card_inter left right
  have hN := card_sdiff_add_card_eq_card (union_subset hl hr)
  change (left ∩ right).card + E.card = left.card at hE
  change N.card + (left ∪ right).card = T.card at hN
  obtain ⟨e, he⟩ := hEvenE
  obtain ⟨n, hn⟩ := hEvenN
  omega

end Erdos151.Order67
