import Order67PEmptyFiveMixedEOneStructure
import Order67PEmptyFiveMixedEOneMate
import Order67PEmptyFiveMixedEOneParity
import Order67PEmptyFiveMixedEOneExcess
import Order67PEmptyFiveMixedEOneIncidence

/-! The type-A terminal profiles exclude a single exceptional hub. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_mixed_eone_with_A_impossible_of_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z : Fin 67} {f : Fin 67 → Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L := U.erase z
    let Q := L.image f
    let F := X \ Q
    (∃ u ∈ U, ∃ p ∈ X, Bare G u p) → (U.filter (fun x => bareDegree G x = 8)).card = 1 →
    z ∈ U → bareDegree G z = 8 → bareContacts G H z = 0 →
    Q ⊆ X → Set.InjOn f (↑L : Set (Fin 67)) →
    (∀ u ∈ L, Bare G u (f u) ∧ H.filter (G.Adj u) = {f u}) →
    (∃ a ∈ H, bareDegree G a = 10 ∧ spokes G H a = 7) →
    (∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ Q).card = 1 ∧ (J ∩ F).card = 2 ∧
        (∀ x ∈ J ∩ (Q ∪ F), bareDegree G x = 10 ∧ spokes G H x = 7) ∧
        H.filter (Bare G a) ⊆ J ∧
        ∀ x ∈ H, x ∉ J → x ≠ a → bareContacts G J x ≤ 2) → False := by
  intro U X L Q F hMixed he hzU hz8 hz0 hQX hInj hLeaf hA hARows
  have hU5 : U.card = 5 := hCount
  have hX8 : X.card = 8 := by rw [card_sdiff_of_subset (filter_subset _ _),hH,hCount]
  have hQ4 : Q.card = 4 := by rw [card_image_of_injOn hInj,card_erase_of_mem hzU,hU5]
  have hF4 : F.card = 4 := by rw [card_sdiff_of_subset hQX,hX8,hQ4]
  have hFQ : Disjoint F Q := disjoint_left.mpr (fun _ hf hq => (mem_sdiff.mp hf).2 hq)
  have hUL : insert z L = U := insert_erase hzU
  have hCover : H = (insert z L ∪ Q) ∪ F := by
    rw [hUL]
    ext x
    have hh := fun hx : x ∈ Q => hQX hx
    have hUH : x ∈ U → x ∈ H := fun hx => (mem_filter.mp hx).1
    simp only [F,X,mem_union,mem_sdiff] at *
    tauto
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 :=
    noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
  have hU9 (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 9 :=
    noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP (mem_filter.mp hx).1 (mem_filter.mp hx).2
  obtain ⟨hFType,g,_,hgEq,hg⟩ := noP_five_eone_structure_from_A_terminals
    hCover hF4 hQ4 hFQ (fun u hu => ⟨mem_image.mpr ⟨u,hu,rfl⟩,(hLeaf u hu).2⟩) hz0 hA hARows
  have hTwo (d : Fin 67) (hd : d ∈ F) : bareContacts G F d = 2 := (hFType d hd).2.2
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨a,ha₁,ha₂⟩ => h.2 ⟨a,ha₂,ha₁⟩⟩
  refine noP_five_mixed_one_exceptional_low_caps_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hMixed he ?_
  intro u hu p hp hup
  have hpH := (mem_sdiff.mp hp).1
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have huz : u ≠ z := by
    intro h
    have hpz : Bare G z p := h ▸ hup
    have hh : 0 < bareContacts G H z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hpz⟩⟩
    omega
  have huL : u ∈ L := mem_erase.mpr ⟨huz,hu⟩
  have hpEq : p = f u := by
    have hh : p ∈ H.filter (G.Adj u) := mem_filter.mpr ⟨hpH,hup.1⟩
    rw [(hLeaf u huL).2] at hh
    exact mem_singleton.mp hh
  have hpQ : p ∈ Q := mem_image.mpr ⟨u,huL,hpEq.symm⟩
  obtain ⟨d,hd,hdp⟩ := mem_image.mp (show p ∈ F.image g from hgEq.symm ▸ hpQ)
  obtain ⟨_,hp10,hp7,hpFrow⟩ := hg d hd
  rw [hdp] at hp10 hp7 hpFrow
  have hpd : Bare G p d := (mem_filter.mp (show d ∈ F.filter (Bare G p) from
    hpFrow.symm ▸ mem_singleton_self _)).2
  obtain ⟨q,hqQ,hpq⟩ := noP_five_eone_active_has_mate hCover (fun u hu => (hLeaf u hu).2)
    hInj hz0 huL (hpEq ▸ hpQ) (hpEq ▸ hp10) (hpEq ▸ hp7) (hpEq ▸ hpFrow)
  have hpq' : Bare G p q := hpEq.symm ▸ hpq
  obtain ⟨e,heF,heq⟩ := mem_image.mp (show q ∈ F.image g from hgEq.symm ▸ hqQ)
  have hqFrow := (hg e heF).2.2.2
  rw [heq] at hqFrow
  have hqe : Bare G q e := (mem_filter.mp
    (show e ∈ F.filter (Bare G q) from hqFrow.symm ▸ mem_singleton_self _)).2
  obtain ⟨v,hvL,hvq⟩ := mem_image.mp hqQ
  have huv : u ≠ v := fun h => hpq'.1.ne (hpEq.trans ((congrArg f h).trans hvq))
  have hvU := (mem_erase.mp hvL).2
  have hqv : Bare G q v := hSym (hvq ▸ (hLeaf v hvL).1)
  obtain ⟨K,hK,_,hKF,_,hKeep,_⟩ := hARows p hpH hp10 hp7
  have hdK := hKeep (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hd).1).1,hpd⟩)
  have hqH := (mem_sdiff.mp (hQX hqQ)).1
  have hqK := hKeep (mem_filter.mpr ⟨hqH,hpq'⟩)
  let C := K ∩ F
  have hCI : G.IsIndepSet C := fun x hx y hy hxy => hK (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have hCMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj q x := fun h =>
    hK hqK (mem_inter.mp hx).1 h.ne h
  have hpNot8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨J,hJ,hLoc,hpJ,huJ,hJ12,hS7,hRet,hJ4,_⟩ :=
    noP_five_bare_mixed_edge_twelve_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hpH hpNot8 hup
  change (J ∩ U).card = 4 at hJ4
  have hJU : J ∩ U = U.erase u := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    · rw [card_erase_of_mem hu,hU5,hJ4]
  have hzJU : z ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨huz.symm,hzU⟩
  have hvJ := (mem_inter.mp (show v ∈ J ∩ U from hJU.symm ▸ mem_erase.mpr ⟨huv.symm,hvU⟩)).1
  have hJX3 : (J ∩ X).card = 3 := by
    have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
    have hh := card_sdiff_add_card_eq_card hSub
    have hSplit : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X,U]; tauto
    rw [hSplit,hS7,hJ4] at hh
    omega
  have hJQ : (J ∩ X) ∩ Q = {p} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJX,hxQ⟩ := mem_inter.mp hx
      obtain ⟨w,hw,hwe⟩ := mem_image.mp hxQ
      have hwu : w = u := by
        by_contra h
        have hwJ := (mem_inter.mp (show w ∈ J ∩ U from hJU.symm ▸
          mem_erase.mpr ⟨h,(mem_erase.mp hw).2⟩)).1
        have hh : Bare G w x := hwe ▸ (hLeaf w hw).1
        exact hJ hwJ (mem_inter.mp hxJX).1 hh.1.ne hh.1
      exact mem_singleton.mpr (hwe.symm.trans ((congrArg f hwu).trans hpEq.symm))
    · intro hx
      rw [mem_singleton.mp hx]
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hpJ,hp⟩,hpQ⟩
  have hJF : (J ∩ F).card = 2 := by
    have hh := card_sdiff_add_card_inter (J ∩ X) Q
    have hSplit : (J ∩ X) \ Q = J ∩ F := by ext x; simp [F,and_assoc]
    rw [hSplit,hJQ,card_singleton,hJX3] at hh
    omega
  have hpF : p ∉ F := fun h => disjoint_left.mp hFQ h hpQ
  have hvF : v ∉ F := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hvU
  have hpv : p ≠ v := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ hvU)
  obtain ⟨hdJ,hqJ,hd3,hq3⟩ := noP_five_eone_leaf_two_high_excesses
    hF4 hTwo hd heF hpF hvF hpv hpd hpq' hqe hqv
    (show C ⊆ F from inter_subset_right) hKF (mem_inter.mpr ⟨hdK,hd⟩) hCI hCMiss hJ hpJ hvJ hJF
  have hu6 : 6 ≤ bareContacts G J u := by
    let R := (J \ H).filter (Bare G u)
    have hpR : p ∉ R := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hpH
    have hSub : insert p R ⊆ J.filter (Bare G u) := insert_subset
      (mem_filter.mpr ⟨hpJ,hup⟩) (filter_subset_filter _ sdiff_subset)
    have hh := card_le_card hSub
    rw [card_insert_of_notMem hpR,show R.card = 5 from hRet] at hh
    exact hh
  have hdH := (mem_sdiff.mp (mem_sdiff.mp hd).1).1
  have hud : u ≠ d := fun h => (mem_sdiff.mp (mem_sdiff.mp hd).1).2 (h ▸ hu)
  have huq : u ≠ q := fun h => (mem_sdiff.mp (hQX hqQ)).2 (h ▸ hu)
  have hdq : d ≠ q := fun h => disjoint_left.mp hFQ hd (h.symm ▸ hqQ)
  refine ⟨J,hJ,hpJ,huJ,hJ4,hRet,?_⟩
  exact noP_five_eone_two_high_excess_forces_low_cap hG hNo14 hJ hLoc hJ12 hS7 hJ4
    (filter_subset _ _) hLow hGrade hU9 hzJU hz8
    (mem_sdiff.mpr ⟨huH,huJ⟩) (mem_sdiff.mpr ⟨hdH,hdJ⟩) (mem_sdiff.mpr ⟨hqH,hqJ⟩)
    hud huq hdq hu6 hd3 hq3

#print axioms noP_five_mixed_eone_with_A_impossible_of_rows
end Erdos151.Order67.ThirteenHighThirteen
