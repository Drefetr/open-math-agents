import Order67PEmptyFiveMixedEZeroRows

/-! Edgeless inactive highs cannot support all five leaf terminals. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_ezero_inactive_edgeless_impossible
    {G : SimpleGraph (Fin 67)} {H U X F : Finset (Fin 67)} {f : Fin 67 → Fin 67}
    (hU5 : U.card = 5) (hF3 : F.card = 3) (hX : X = H \ U)
    (hCover : H = U ∪ U.image f ∪ F) (hFX : F ⊆ X)
    (hFQ : Disjoint F (U.image f))
    (hSpokes : ∀ x ∈ X, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ X, spokes G H x = 7 → bareDegree G x ≤ 9)
    (hLeaf : ∀ u ∈ U, Bare G u (f u) ∧ H.filter (G.Adj u) = {f u})
    (hEmpty : ∀ x ∈ F, ∀ y ∈ F, ¬ Bare G x y)
    (hRows : ∀ u ∈ U, ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      J ∩ U = U.erase u ∧ f u ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧ (J ∩ F).card = 2 ∧
      27 ≤ (∑ x ∈ J ∩ X, bareDegree G x) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ U then 1 else 0))) ≤ 1) : False := by
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hUH : U ⊆ H := by rw [hCover]; exact subset_union_left.trans subset_union_left
  have hXH : X ⊆ H := hX.symm ▸ sdiff_subset
  have hXU (x : Fin 67) (hx : x ∈ X) : x ∉ U :=
    (mem_sdiff.mp (hX ▸ hx)).2
  have hRow (u : Fin 67) (hu : u ∈ U) :
      ∃ w ∈ F, H.filter (Bare G (f u)) = {u,w} ∧
        ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J ∩ U = U.erase u ∧
          f u ∈ J ∩ X ∧ w ∉ J ∧
          ∀ x ∈ (H \ J).erase u, x ≠ w → x ∉ U → 2 ≤ bareContacts G (J ∩ H) x := by
    obtain ⟨J,hJ,hJU,hpJX,hJX3,hJF2,hRaw,hBudget⟩ := hRows u hu
    have hpJ := (mem_inter.mp hpJX).1
    have hpH := hXH (mem_inter.mp hpJX).2
    have hSubJF : J ∩ F ⊆ J ∩ X := inter_subset_inter Subset.rfl hFX
    have hJX : J ∩ X = insert (f u) (J ∩ F) := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hpJX hSubJF)
      rw [card_insert_of_notMem (fun h => disjoint_left.mp hFQ (mem_inter.mp h).2
        (mem_image.mpr ⟨u,hu,rfl⟩)),hJF2,hJX3]
    have hh := card_sdiff_add_card_inter F J
    rw [inter_comm F J,hJF2,hF3] at hh
    obtain ⟨w,hwEq⟩ := card_eq_one.mp (show (F \ J).card = 1 by omega)
    obtain ⟨hwF,hwJ⟩ := mem_sdiff.mp (show w ∈ F \ J from hwEq.symm ▸ mem_singleton_self _)
    have hwU := hXU w (hFX hwF)
    have hwY : w ∈ (H \ J).erase u := mem_erase.mpr
      ⟨fun h => hwU (h.symm ▸ hu),mem_sdiff.mpr ⟨hXH (hFX hwF),hwJ⟩⟩
    have hwSub : (J ∩ H).filter (Bare G w) ⊆ {f u} := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hwx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      by_cases hxU : x ∈ U
      · have he : w ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hXH (hFX hwF),hwx.1.symm⟩
        rw [(hLeaf x hxU).2] at he
        have hwQ : w ∈ U.image f := mem_image.mpr ⟨x,hxU,(mem_singleton.mp he).symm⟩
        exact (disjoint_left.mp hFQ hwF hwQ).elim
      · have he : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,hX.symm ▸ mem_sdiff.mpr ⟨hxH,hxU⟩⟩
        rw [hJX] at he
        rcases mem_insert.mp he with he | he
        · exact mem_singleton.mpr he
        · exact (hEmpty w hwF x (mem_inter.mp he).2 hwx).elim
    let d := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    let Y := (H \ J).erase u
    let g := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
    change d + (∑ y ∈ Y, g y) ≤ 1 at hBudget
    have hwLo := single_le_sum (s := Y) (f := g) (fun _ _ => Nat.zero_le _) hwY
    have hwHi := card_le_card hwSub
    rw [card_singleton] at hwHi
    change bareContacts G (J ∩ H) w ≤ 1 at hwHi
    have hwDef : g w = 2 - bareContacts G (J ∩ H) w := by simp [g,hwU]
    have hd0 : d = 0 := by omega
    have hwContacts : 0 < bareContacts G (J ∩ H) w := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G w)).card from hwContacts)
    have hxp := mem_singleton.mp (hwSub hx)
    have hpw : Bare G (f u) w := hSym (hxp ▸ (mem_filter.mp hx).2)
    have hP7 (x : Fin 67) (hx : x ∈ J ∩ X) : spokes G H x = 7 := by
      have h := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨(mem_inter.mp hx).1,hXH (mem_inter.mp hx).2⟩)
      change 7 - spokes G H x ≤ d at h
      have h7 := hSpokes x (mem_inter.mp hx).2
      omega
    have hp9 : bareDegree G (f u) = 9 := by
      have hCap (x : Fin 67) (hx : x ∈ J ∩ X) : bareDegree G x ≤ 9 :=
        hNoA x (mem_inter.mp hx).2 (hP7 x hx)
      have hSum := sum_le_sum (s := (J ∩ X).erase (f u)) (g := fun _ => 9)
        (fun x hx => hCap x (mem_of_mem_erase hx))
      simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hpJX,hJX3] at hSum
      have he := sum_erase_add (s := J ∩ X) (bareDegree G) hpJX
      have hh := hCap (f u) hpJX
      omega
    have hPRow : H.filter (Bare G (f u)) = {u,w} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mpr ⟨hUH hu,hSym (hLeaf u hu).1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hXH (hFX hwF),hpw⟩))
      · obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) (f u)
        rw [he'] at he
        have h7 := hP7 (f u) hpJX
        have huw : u ≠ w := fun h => hwU (h ▸ hu)
        rw [card_pair huw]
        change bareContacts G H (f u) ≤ 2
        omega
    refine ⟨w,hwF,hPRow,J,hJ,hJU,hpJX,hwJ,?_⟩
    intro z hz hzw hzU
    have hSub : ({w,z} : Finset (Fin 67)) ⊆ Y :=
      insert_subset hwY (singleton_subset_iff.mpr hz)
    have hSum := sum_le_sum_of_subset_of_nonneg (f := g) hSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hzw.symm,hwDef] at hSum
    have hzDef : g z = 2 - bareContacts G (J ∩ H) z := by simp [g,hzU]
    rw [hzDef] at hSum
    omega
  let w (u : Fin 67) := if hu : u ∈ U then Classical.choose (hRow u hu) else u
  have hw (u : Fin 67) (hu : u ∈ U) :
      w u ∈ F ∧ H.filter (Bare G (f u)) = {u,w u} ∧
        ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J ∩ U = U.erase u ∧
          f u ∈ J ∩ X ∧ w u ∉ J ∧
          ∀ x ∈ (H \ J).erase u, x ≠ w u → x ∉ U → 2 ≤ bareContacts G (J ∩ H) x := by
    simpa only [w,dif_pos hu] using Classical.choose_spec (hRow u hu)
  have hwInj : Set.InjOn w (↑U : Set (Fin 67)) := by
    intro u hu v hv he
    show u = v
    by_contra huv
    obtain ⟨_,_,J,hJ,hJU,_,hwJ,hCut⟩ := hw u hu
    obtain ⟨_,hVRow,K,_,_,hvK,_,_⟩ := hw v hv
    have hvJ := (mem_inter.mp
      (show v ∈ J ∩ U from hJU.symm ▸ mem_erase.mpr ⟨fun h => huv h.symm,hv⟩)).1
    have hVJ : f v ∉ J := fun h => hJ hvJ h (hLeaf v hv).1.1.ne (hLeaf v hv).1.1
    have hvX := (mem_inter.mp hvK).2
    have hVu : f v ≠ u := fun h => hXU (f v) hvX (h.symm ▸ hu)
    have hvw : f v ≠ w u := fun h => disjoint_left.mp hFQ (hw u hu).1
      (h ▸ mem_image.mpr ⟨v,hv,rfl⟩)
    have hLo := hCut (f v) (mem_erase.mpr ⟨hVu,mem_sdiff.mpr ⟨hXH hvX,hVJ⟩⟩) hvw (hXU _ hvX)
    have hSub : (J ∩ H).filter (Bare G (f v)) ⊆ {v} := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hBare⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      have h : x ∈ H.filter (Bare G (f v)) := mem_filter.mpr ⟨hxH,hBare⟩
      rw [hVRow] at h
      rcases mem_insert.mp h with hxv | hxw
      · exact mem_singleton.mpr hxv
      · exact (hwJ ((mem_singleton.mp hxw).trans he.symm ▸ hxJ)).elim
    have hHi := card_le_card hSub
    rw [card_singleton] at hHi
    change bareContacts G (J ∩ H) (f v) ≤ 1 at hHi
    omega
  have hi : U.image w ⊆ F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact (hw u hu).1
  have h := card_le_card hi
  rw [card_image_of_injOn hwInj,hU5,hF3] at h
  omega

#print axioms noP_five_ezero_inactive_edgeless_impossible
end Erdos151.Order67.ThirteenHighThirteen
