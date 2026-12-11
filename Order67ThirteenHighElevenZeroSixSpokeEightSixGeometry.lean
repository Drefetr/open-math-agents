import Order67ThirteenHighElevenZeroSixSpokeNearNine
import Order67NormalForm

/-! Pure type-(8,6) centers dominate and have clique low private fibers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_eight_six_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv6 : spokes G H v = 6) :
    let A := bareRow G v
    PureAt G v ∧ (∀ x ∉ A, ∃ a ∈ A, G.Adj x a) ∧
      (∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
        x ∉ H → y ∉ H → x ≠ y → G.Adj x y) ∧
      (∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
        (∀ x ∈ T, OrdinaryPrivateAt G A a x) → G.IsIndepSet T → False) := by
  intro A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent v
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card v).trans hv8
  have hHi : (A ∩ H).card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at h
    omega
  have hLo : (A \ H).card = 6 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hRet {C I : Finset (Fin 67)} (hCA : C ⊆ A) (hCI : C ⊆ I) :
      C.card ≤ bareContacts G I v :=
    card_le_card (fun x hx => mem_filter.mpr ⟨hCI hx,(mem_filter.mp (hCA hx)).2⟩)
  have hRetL {C I : Finset (Fin 67)} (hCA : C ⊆ A \ H) (hCI : C ⊆ I) :
      C.card ≤ bareContacts G (I \ H) v := card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCI hx,(mem_sdiff.mp (hCA hx)).2⟩,
      (mem_filter.mp (mem_sdiff.mp (hCA hx)).1).2⟩)
  have hAppend (x : Fin 67) (hx : x ∉ A) (hm : ∀ a ∈ A, ¬ G.Adj x a) : False := by
    let I := insert x A
    have hI : G.IsIndepSet I := indep_insert_of_misses hA hm
    have hI9 : I.card = 9 := by rw [card_insert_of_notMem hx,hA8]
    have hSub : I ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyI,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyI with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA,hyH⟩)
    have hW := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
    have hr := hRet (I := I) Subset.rfl (subset_insert x A)
    have hrL := hRetL (I := I) Subset.rfl (sdiff_subset.trans (subset_insert x A))
    exact rank_eleven_six_spoke_no_nine_six_near_nine_impossible
      c hH hAlpha hSp hGrade hNo hv hI hI9 (Or.inl ⟨by omega,by omega,by omega⟩)
  have hSwap (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67))
      (hT : ∀ x ∈ T, OrdinaryPrivateAt G A a x) (hTI : G.IsIndepSet T) :
      let I := A.erase a ∪ T
      G.IsIndepSet I ∧ I.card = 7 + T.card ∧ (I ∩ H).card ≤ 2 + (T ∩ H).card ∧
        7 ≤ bareContacts G I v ∧ 5 ≤ bareContacts G (I \ H) v := by
    intro I
    have hDis : Disjoint (A.erase a) T := disjoint_left.mpr fun x hx hy =>
      (hT x hy).1 (mem_of_mem_erase hx)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => (hT y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) h.symm
      · exact (hT x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
      · exact hTI hx hy hne
    have hIC : I.card = 7 + T.card := by
      change (A.erase a ∪ T).card = _
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hA8]
    have hSub : I ∩ H ⊆ (A ∩ H) ∪ (T ∩ H) := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxI).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase h,hxH⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hxH⟩))
    have hW := (card_le_card hSub).trans (card_union_le _ _)
    have hr := hRet (I := I) (erase_subset a A) subset_union_left
    rw [card_erase_of_mem ha,hA8] at hr
    let L := (A \ H).erase a
    have hLL : L ⊆ A \ H := erase_subset _ _
    have hLI : L ⊆ I := fun x hx =>
      mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_erase hx,(mem_sdiff.mp (mem_of_mem_erase hx)).1⟩)
    have hL : 5 ≤ L.card := by
      by_cases haL : a ∈ A \ H
      · change 5 ≤ ((A \ H).erase a).card
        rw [card_erase_of_mem haL,hLo]
      · change 5 ≤ ((A \ H).erase a).card
        rw [erase_eq_of_notMem haL,hLo]
        decide
    exact ⟨hI,hIC,by omega,by omega,hL.trans (hRetL hLL hLI)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hAdj
    by_contra hn
    exact hAppend x (fun hx => hn (mem_filter.mp hx).2)
      (fun a ha hxa => (mem_filter.mp ha).2.2 ⟨x,hAdj.symm,hxa⟩)
  · intro x hx
    by_contra! hn
    exact hAppend x hx hn
  · intro a ha x y hx hy hxH hyH hxy
    by_contra hn
    let T : Finset (Fin 67) := {x,y}
    have hT2 : T.card = 2 := card_pair hxy
    have hT : ∀ z ∈ T, OrdinaryPrivateAt G A a z := by
      intro z hz
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hTI : G.IsIndepSet T :=
      indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
    have hT0 : (T ∩ H).card = 0 := by
      apply card_eq_zero.mpr
      ext z
      simp only [T,mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl | rfl,hz⟩ <;> contradiction
    obtain ⟨hI,hIC,hW,hR,hL⟩ := hSwap a ha T hT hTI
    exact rank_eleven_six_spoke_no_nine_six_near_nine_impossible c hH hAlpha hSp hGrade hNo hv hI
      (by omega) (Or.inr ⟨by omega,hR,hL⟩)
  · intro a ha T hT3 hPriv hTI
    obtain ⟨hI,hIC,hW,hR,hL⟩ := hSwap a ha T hPriv hTI
    have ht := card_le_card (inter_subset_left : T ∩ H ⊆ T)
    exact rank_eleven_six_spoke_no_nine_six_near_five_ten_impossible
      c hH hAlpha hSp hGrade hNo hv hI (by omega) (by omega) hL hR

#print axioms rank_eleven_six_spoke_no_nine_six_eight_six_geometry
end Erdos151.Order67
