import Order67PEmptyEightBareSinglesDoubleTriples
import Order67PEmptyEightBareSinglesSingleWidth

/-! A single-centre bare leaf has a five-hub terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_bare_singles_root_width_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b u : Fin 67}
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
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    u ∈ U → Bare G u a →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ a ∈ J ∧ u ∉ J ∧ J.card = 12 ∧
      (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card ∧ (∀ x ∉ H, bareContacts G J x ≤ 2) ∧ 88 ≤ ∑ x ∈ J, bareDegree G x := by
  intro U X hOne hNo ha hb hab ha1 hb1 hDouble hu hua
  obtain ⟨J,hJ,haJ,huJ,hn,ht,hRet,hk,hBudget,hCap,hRaw⟩ :=
    noP_eight_bare_singles_leaf_low_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo ha hb hab ha1 hb1 hDouble u hu a ha hua
  refine ⟨J,hJ,haJ,huJ,hn,ht,hRet,?_,hBudget,hCap,hRaw⟩
  rcases hk with h5 | h6
  · exact h5
  exfalso
  let K := (X.erase a).erase b
  let F := fun p => U.filter (Bare G p)
  let D := K.biUnion F
  have hUH : U ⊆ H := filter_subset _ _
  have hXcard : X.card = 5 := by rw [card_sdiff_of_subset hUH,hH,hCount]
  have hb' : b ∈ X.erase a := mem_erase.mpr ⟨hab.1.ne.symm,hb⟩
  have hKcard : K.card = 3 := by rw [card_erase_of_mem hb',card_erase_of_mem ha,hXcard]
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hK (p : Fin 67) (hp : p ∈ K) : p ∈ X ∧ p ≠ a ∧ p ≠ b := by
    obtain ⟨hpb,hp'⟩ := mem_erase.mp hp
    obtain ⟨hpa,hpX⟩ := mem_erase.mp hp'
    exact ⟨hpX,hpa,hpb⟩
  have hF (p : Fin 67) (hp : p ∈ K) : (F p).card = 2 := by
    obtain ⟨hpX,hpa,hpb⟩ := hK p hp
    exact hDouble p hpX hpa hpb
  have hParent (p : Fin 67) (hp : p ∈ X) (z : Fin 67) (hz : z ∈ F p) :
      ∀ q ∈ H, Bare G z q → q = p := by
    obtain ⟨hzU,hpz⟩ := mem_filter.mp hz
    obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
    intro q hq hzq
    exact noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hzH hz8 (mem_sdiff.mp hp).1 (hSym hpz) q hq hzq.1
  have hDsub : D ⊆ U := by
    intro w hw
    obtain ⟨p,_,hwF⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hwF).1
  have hDne : D.Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < K.card by rw [hKcard]; decide)
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F p).card by rw [hF p hp]; decide)
    exact ⟨w,mem_biUnion.mpr ⟨p,hp,hw⟩⟩
  have huD : u ∉ D := by
    intro h
    obtain ⟨p,hp,huF⟩ := mem_biUnion.mp h
    exact (hK p hp).2.1 (hParent p (hK p hp).1 u huF a (mem_sdiff.mp ha).1 hua).symm
  have hO := card_sdiff_add_card_inter U J
  rw [inter_comm U J,h6,show U.card = 8 from hCount] at hO
  refine double_leaf_triples_exclude_single_omission hDsub hDne (mem_sdiff.mpr ⟨hu,huJ⟩)
    huD (by omega) ?_ hCap
  intro w hw
  obtain ⟨p,hp,hwF⟩ := mem_biUnion.mp hw
  have hRest : (K.erase p).card = 2 := by rw [card_erase_of_mem hp,hKcard]
  obtain ⟨q,t,hqt,hPair⟩ := card_eq_two.mp hRest
  have hq' : q ∈ K.erase p := hPair.symm ▸ by simp
  have ht' : t ∈ K.erase p := hPair.symm ▸ by simp
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq'
  obtain ⟨htp,htK⟩ := mem_erase.mp ht'
  have hRestLeaf : ((F p).erase w).card = 1 := by rw [card_erase_of_mem hwF,hF p hp]
  obtain ⟨r,hrEq⟩ := card_eq_one.mp hRestLeaf
  have hr' : r ∈ (F p).erase w := hrEq.symm ▸ mem_singleton_self _
  obtain ⟨hrw,hrF⟩ := mem_erase.mp hr'
  obtain ⟨x,hx,hxr,v,hvF,hxv,z,hzF,hxz⟩ := zero_pair_bare_singles_double_triples
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hOne hNo ha hb hab ha1 hb1 hDouble
    p hp r hrF q hq t htK hqp.symm htp.symm hqt
  have hDistinct (s j : Fin 67) (hs : s ∈ K) (hj : j ∈ K) (hsj : s ≠ j)
      (i k : Fin 67) (hi : i ∈ F s) (hk : k ∈ F j) : i ≠ k := by
    intro he
    subst k
    exact hsj (hParent j (hK j hj).1 i hk s (mem_sdiff.mp (hK s hs).1).1
      (hSym (mem_filter.mp hi).2))
  exact ⟨r,mem_biUnion.mpr ⟨p,hp,hrF⟩,hrw,x,hx,hxr,
    v,mem_biUnion.mpr ⟨q,hq,hvF⟩,hDistinct q p hq hp hqp v r hvF hrF,
    hDistinct q p hq hp hqp v w hvF hwF,hxv,
    z,mem_biUnion.mpr ⟨t,htK,hzF⟩,hDistinct t p htK hp htp z r hzF hrF,
    hDistinct t p htK hp htp z w hzF hwF,hDistinct t q htK hq hqt.symm z v hzF hvF,hxz⟩

#print axioms zero_pair_bare_singles_root_width_five
end Erdos151.Order67.ThirteenHighThirteen
