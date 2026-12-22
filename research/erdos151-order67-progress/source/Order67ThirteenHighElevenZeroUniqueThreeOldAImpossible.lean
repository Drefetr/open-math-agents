import Order67ThirteenHighElevenZeroUniqueThreeExteriorATerminal
import Order67ThirteenHighElevenZeroUniqueThreeOldA

/-! The three-spoke grade-eleven hub cannot have an old nine-seven spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

private theorem reverseBareThree {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (ha : a ∈ H.filter (Bare G p)) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hOld : ∀ s ∈ S, bareDegree G s ≤ 9 := by
    intro s hs
    obtain ⟨hsH,hps⟩ := mem_filter.mp hs
    have hc := hUnique s hsH hps.1.ne.symm
    by_contra! h
    exact rank_eleven_zero_unique_three_old_A_no_old_ten
      c hH hAlpha hZero hpH hp11 hp3 hUnique ha ha9 ha7 hs (by omega)
  obtain ⟨U,hSub,hIndU,hU3,q,hq,hq10,_,hqSp,hU9,x,hx,hx7⟩ :=
    rank_eleven_zero_unique_three_old_A_exterior_profile
      c hH hAlpha hZero hpH hp11 hp3 hUnique ha ha9 ha7
  change U ⊆ W at hSub
  have hxU := mem_of_mem_erase hx
  have hxq := ne_of_mem_erase hx
  have hx9 := hU9 x hx
  have hS8 : S.card = 8 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW4 : W.card = 4 := by
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS8,hH]
  have hV1 : ((U.erase q).erase x).card = 1 := by
    rw [card_erase_of_mem hx,card_erase_of_mem hq,hU3]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((U.erase q).erase x).card by omega)
  obtain ⟨hyx,hyUq⟩ := mem_erase.mp hy
  have hyU := mem_of_mem_erase hyUq
  have hyq := ne_of_mem_erase hyUq
  have hRest : (W \ U).card = 1 := by rw [card_sdiff_of_subset hSub,hW4,hU3]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (W \ U).card by omega)
  obtain ⟨hwW,hwU⟩ := mem_sdiff.mp hw
  have hwq : w ≠ q := fun he => hwU (he ▸ hq)
  have hwx : w ≠ x := fun he => hwU (he ▸ hxU)
  have hwy : w ≠ y := fun he => hwU (he ▸ hyU)
  have hxW := hSub hxU
  have hyW := hSub hyU
  have hqW := hSub hq
  obtain ⟨Jx,hJx,_,hKeepx,hJxW,_,hTypex,hq5⟩ :=
    rank_eleven_zero_unique_three_exterior_A_terminal c hH hAlpha hZero hpH hp11 hp3
      hUnique hOld hIndU hU3 hSub hq hq10 hqSp (fun v hv => Nat.le_of_eq (hU9 v hv)) hx hx9 hx7
  change Jx ∩ W = W.erase x at hJxW
  have hWkeep (J : Finset (Fin 67)) (v : Fin 67) (he : J ∩ W = W.erase v)
      (u : Fin 67) (hu : u ∈ W) (huv : u ≠ v) : u ∈ J := by
    have h : u ∈ W.erase v := mem_erase.mpr ⟨huv,hu⟩
    rw [←he] at h
    exact (mem_inter.mp h).1
  have hyJx := hWkeep Jx x hJxW y hyW hyx
  have hwJx := hWkeep Jx x hJxW w hwW hwx
  have yh := hTypex y (mem_inter.mpr ⟨hyJx,(mem_sdiff.mp hyW).1⟩) hyq
  have wh := hTypex w (mem_inter.mpr ⟨hwJx,(mem_sdiff.mp hwW).1⟩) hwq
  obtain ⟨Jy,hJy,_,hKeepy,hJyW,_,hTypey,_⟩ :=
    rank_eleven_zero_unique_three_exterior_A_terminal c hH hAlpha hZero hpH hp11 hp3
      hUnique hOld hIndU hU3 hSub hq hq10 hqSp (fun v hv => Nat.le_of_eq (hU9 v hv)) hyUq yh.1 yh.2
  change Jy ∩ W = W.erase y at hJyW
  let V : Finset (Fin 67) := {q,y,w}
  have hVJ : V ⊆ Jx :=
    insert_subset (hWkeep Jx x hJxW q hqW hxq.symm)
      (insert_subset hyJx (singleton_subset_iff.mpr hwJx))
  have hVInd : G.IsIndepSet V := fun u hu v hv => hJx (hVJ hu) (hVJ hv)
  have hV3 : V.card = 3 := by
    change ({q,y,w} : Finset (Fin 67)).card = 3
    rw [card_insert_of_notMem (by simp [hyq.symm,hwq.symm]),card_pair hwy.symm]
  have hVSub : V ⊆ W := insert_subset hqW (insert_subset hyW (singleton_subset_iff.mpr hwW))
  have hVq : q ∈ V := mem_insert_self _ _
  have hVw : w ∈ V.erase q := mem_erase.mpr ⟨hwq,by simp [V]⟩
  have hV9 : ∀ v ∈ V.erase q, bareDegree G v ≤ 9 := by
    intro v hv
    have hn := ne_of_mem_erase hv
    have hm := mem_of_mem_erase hv
    simp only [V,mem_insert,mem_singleton] at hm
    rcases hm with h | h | h
    · exact (hn h).elim
    · simp [h,yh.1]
    · simp [h,wh.1]
  obtain ⟨Jw,hJw,_,hKeepw,hJwW,_,hTypew,_⟩ :=
    rank_eleven_zero_unique_three_exterior_A_terminal c hH hAlpha hZero hpH hp11 hp3
      hUnique hOld hVInd hV3 hVSub hVq hq10 hqSp hV9 hVw wh.1 wh.2
  change Jw ∩ W = W.erase w at hJwW
  have hWInd : G.IsIndepSet W := by
    intro u hu v hv huv
    have hUse (J : Finset (Fin 67)) (t : Fin 67) (hJ : G.IsIndepSet J)
        (hEq : J ∩ W = W.erase t) (hut : u ≠ t) (hvt : v ≠ t) : ¬ G.Adj u v :=
      hJ (hWkeep J t hEq u hu hut) (hWkeep J t hEq v hv hvt) huv
    by_cases hX : u ≠ x ∧ v ≠ x
    · exact hUse Jx x hJx hJxW hX.1 hX.2
    by_cases hY : u ≠ y ∧ v ≠ y
    · exact hUse Jy y hJy hJyW hY.1 hY.2
    have hW' : u ≠ w ∧ v ≠ w := by
      push Not at hX hY
      grind
    exact hUse Jw w hJw hJwW hW'.1 hW'.2
  let N := fun u => S.filter (Bare G u)
  have hNeighbors (u : Fin 67) (hu : u ∈ W) : H.filter (Bare G u) = N u := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvH,huv⟩ := mem_filter.mp hv
      have hvS : v ∈ S := by
        by_contra hn
        have hvp : v ≠ p := fun he => (mem_sdiff.mp hu).2
          (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,reverseBareThree (he ▸ huv)⟩))
        have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hn⟩
        exact hWInd hu hvW huv.1.ne huv.1
      exact mem_filter.mpr ⟨hvS,huv⟩
    · intro hv
      obtain ⟨hvS,huv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp hvS).1,huv⟩
  have hNcount (u : Fin 67) (hu : u ∈ W) :
      (N u).card + spokes G H u = bareDegree G u := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) u
    rw [hr] at h
    change (H.filter (Bare G u)).card + spokes G H u = _ at h
    rwa [hNeighbors u hu] at h
  have hX2 : (N x).card = 2 := by have := hNcount x hxW; omega
  have hY2 : (N y).card = 2 := by have := hNcount y hyW; omega
  have hW2 : (N w).card = 2 := by have := hNcount w hwW; omega
  have hQ5 : (N q).card = 5 := by have := hNcount q hqW; omega
  have hAnchor (u : Fin 67) (huq : q ≠ u) (J : Finset (Fin 67))
      (hJ : G.IsIndepSet J) (hJW : J ∩ W = W.erase u)
      (hKeep : H.filter (Bare G u) ⊆ J)
      (hType : ∀ v ∈ J ∩ H, v ≠ q → bareDegree G v = 9 ∧ spokes G H v = 7) :
      ∀ v ∈ N u, (bareDegree G v = 9 ∧ spokes G H v = 7) ∧ v ∉ N q := by
    intro v hv
    obtain ⟨hvS,huv⟩ := mem_filter.mp hv
    have hvH := (mem_filter.mp hvS).1
    have hvJ := hKeep (mem_filter.mpr ⟨hvH,huv⟩)
    have hvq : v ≠ q := fun he => (mem_sdiff.mp hqW).2 (mem_insert_of_mem (he ▸ hvS))
    refine ⟨hType v (mem_inter.mpr ⟨hvJ,hvH⟩) hvq,?_⟩
    intro hn
    have hqv := (mem_filter.mp hn).2
    exact hJ (hWkeep J u hJW q hqW huq) hvJ hqv.1.ne hqv.1
  have hXAnchor := hAnchor x hxq.symm Jx hJx hJxW hKeepx hTypex
  have hYAnchor := hAnchor y hyq.symm Jy hJy hJyW hKeepy hTypey
  have hWAnchor := hAnchor w hwq.symm Jw hJw hJwW hKeepw hTypew
  have hDisj (u v : Fin 67) (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v)
      (ht : ∀ t ∈ N u, bareDegree G t = 9 ∧ spokes G H t = 7) :
      Disjoint (N u) (N v) := by
    apply Finset.disjoint_left.mpr
    intro t htu htv
    obtain ⟨htS,hut⟩ := mem_filter.mp htu
    have hvt := (mem_filter.mp htv).2
    have hpt := (mem_filter.mp htS).2
    have hup : u ≠ p := fun h => (mem_sdiff.mp hu).2 (h ▸ mem_insert_self _ _)
    have hvp : v ≠ p := fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_self _ _)
    have hSub : ({p,u,v} : Finset (Fin 67)) ⊆ H.filter (Bare G t) :=
      insert_subset (mem_filter.mpr ⟨hpH,reverseBareThree hpt⟩)
        (insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,reverseBareThree hut⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,reverseBareThree hvt⟩)))
    have hThree := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hup.symm,hvp.symm]),card_pair huv] at hThree
    obtain ⟨hc,hr⟩ := bare_row_cut (G := G) (H := H) t
    rw [hr] at hc
    change (H.filter (Bare G t)).card + spokes G H t = bareDegree G t at hc
    have hType := ht t htu
    omega
  have hXY := hDisj x y hxW hyW hyx.symm (fun _ ht => (hXAnchor _ ht).1)
  have hXW := hDisj x w hxW hwW hwx.symm (fun _ ht => (hXAnchor _ ht).1)
  have hYW := hDisj y w hyW hwW hwy.symm (fun _ ht => (hYAnchor _ ht).1)
  have hAll : Disjoint (N x ∪ N y) (N w) :=
    Finset.disjoint_left.mpr fun v hv ht => (mem_union.mp hv).elim
      (fun hx => Finset.disjoint_left.mp hXW hx ht)
      (fun hy => Finset.disjoint_left.mp hYW hy ht)
  have hQDisj : Disjoint (N x ∪ N y ∪ N w) (N q) := by
    apply Finset.disjoint_left.mpr
    intro v hv hq'
    rcases mem_union.mp hv with h | h
    · rcases mem_union.mp h with h | h
      · exact (hXAnchor v h).2 hq'
      · exact (hYAnchor v h).2 hq'
    · exact (hWAnchor v h).2 hq'
  have hLimit := card_le_card (show N x ∪ N y ∪ N w ∪ N q ⊆ S from
    union_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _)) (filter_subset _ _))
  rw [card_union_of_disjoint hQDisj,card_union_of_disjoint hAll,
    card_union_of_disjoint hXY,hX2,hY2,hW2,hQ5,hS8] at hLimit
  omega

#print axioms rank_eleven_zero_unique_three_no_old_A
end Erdos151.Order67
