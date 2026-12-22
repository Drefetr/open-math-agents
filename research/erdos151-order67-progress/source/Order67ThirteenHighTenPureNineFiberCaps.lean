import Order67ThirteenHighTenPureNinePrivatePair
import Order67TwelveHighTwelveNoEightMixedWeights
import Order67NormalForm

/-! Local private-fibre caps over the actual bare row of a (9,6) high. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent private_fiber_pure_and_nonpure_bounds)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem nine_six_private_fibre_caps (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hPure : ∀ y ∈ H, bareDegree G y = 9 → PureAt G y)
    (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6) {a : Fin 67} (ha : a ∈ bareRow G x) :
    let A := bareRow G x
    let F := fiber G A (univ \ A) a
    (a ∈ H → F.card ≤ 2 ∧ (bareDegree G a = 9 → F.card ≤ 1)) ∧
    (a ∉ H → 3 * F.card ≤ 6 + (F ∩ H).card) ∧
    ((∃ y ∈ A ∩ H, bareDegree G y ≤ 8) → F.card ≤ 2) := by
  intro A F
  let S := A ∩ H
  let P := H.filter (fun y => bareDegree G y = 9)
  have hA9 : A.card = 9 := (bare_row_card x).trans hx9
  have hAI : G.IsIndepSet A := bare_row_independent x
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change S.card + spokes G H x = bareDegree G x at hCut
  have hS3 : S.card = 3 := by omega
  have hPriv (y : Fin 67) (hy : y ∈ F) : OrdinaryPrivateAt G A a y :=
    fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
  have hNoTriple (a' : Fin 67) (ha' : a' ∈ A) (T : Finset (Fin 67)) (hT : T.card = 3)
      (hPr : ∀ y ∈ T, OrdinaryPrivateAt G A a' y) : ¬ G.IsIndepSet T :=
    no_private_independent_triple hAlpha hAI hA9 ha' hT hPr
  have hMixed (a' : Fin 67) (ha' : a' ∈ A) (u v : Fin 67)
      (hu : OrdinaryPrivateAt G A a' u) (hv : OrdinaryPrivateAt G A a' v) (huH : u ∉ H) (hne : u ≠ v) : G.Adj u v := by
    by_contra hNo
    exact huH (nine_six_private_pair_geometry ctx hAlpha hTop hx9 hx6 ha' hu hv hne hNo).2.1
  have hIso (u v : Fin 67) (hu : u ∈ F) (hv : v ∈ F) (hp : PureAt G u) : ¬ G.Adj u v := fun h =>
    (hp a (hPriv u hu).2.1).2 ⟨v,h.symm,(hPriv v hv).2.1⟩
  have hOld27 : (∑ y ∈ S, bareDegree G y) ≤ 27 := by
    have ht := sum_le_sum (s := S) (fun y hy => hTop y (mem_inter.mp hy).2)
    rw [sum_const,smul_eq_mul,hS3] at ht
    exact ht
  have hPair (u v : Fin 67) (hu : u ∈ F) (hv : v ∈ F) (hne : u ≠ v) (hNo : ¬ G.Adj u v) :
      (u ∈ H ∧ v ∈ H) ∧ 44 ≤ (∑ y ∈ S, bareDegree G y) + bareDegree G u + bareDegree G v := by
    obtain ⟨_,huH,hvH,hRaw⟩ := nine_six_private_pair_geometry ctx hAlpha hTop hx9 hx6 ha (hPriv u hu) (hPriv v hv) hne hNo
    exact ⟨⟨huH,hvH⟩,hRaw⟩
  have hFind (hf : 2 < F.card) : ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hn
    exact (not_le.mpr hf) (AtMostFiveHigh.fiber_card_le_two ctx.fourFree hn)
  refine ⟨?_,?_,?_⟩
  · intro haH
    have hCl (u : Fin 67) (hu : u ∈ F) (v : Fin 67) (hv : v ∈ F) (hne : u ≠ v) : G.Adj u v := by
      by_contra hNo
      exact (nine_six_private_pair_geometry ctx hAlpha hTop hx9 hx6 ha (hPriv u hu) (hPriv v hv) hne hNo).1 haH
    refine ⟨AtMostFiveHigh.fiber_card_le_two ctx.fourFree hCl,?_⟩
    intro ha9
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact (hPure a haH ha9 u (hPriv u hu).2.1.symm).2 ⟨v,(hPriv v hv).2.1,(hCl u hu v hv hne).symm⟩
  · intro _
    by_cases hf : F.card ≤ 2
    · omega
    obtain ⟨u,hu,v,hv,hne,hNo⟩ := hFind (by omega)
    obtain ⟨⟨huH,hvH⟩,hRaw⟩ := hPair u v hu hv hne hNo
    have hu9 := hTop u huH
    have hv9 := hTop v hvH
    obtain ⟨p,hp,hpH,hp9⟩ : ∃ p ∈ F, p ∈ H ∧ bareDegree G p = 9 := by
      by_cases he : bareDegree G u = 9
      · exact ⟨u,hu,huH,he⟩
      · exact ⟨v,hv,hvH,by omega⟩
    have hpP : p ∈ P := mem_filter.mpr ⟨hpH,hp9⟩
    have hF3 := (private_fiber_pure_and_nonpure_bounds (P := P) ctx.fourFree (filter_subset _ _)
      (fun y hy => hPure y (mem_filter.mp hy).1 (mem_filter.mp hy).2) hMixed hNoTriple ha).2
      ⟨p,mem_inter.mpr ⟨hp,hpP⟩⟩
    have hAllH : F ⊆ H := by
      intro y hy
      by_contra hyH
      have hyne : y ≠ p := fun he => hyH (he.symm ▸ hpH)
      exact hIso p y hp hy (hPure p hpH hp9) (hMixed a ha y p (hPriv y hy) (hPriv p hp) hyH hyne).symm
    change F.card ≤ 3 at hF3
    rw [inter_eq_left.mpr hAllH]
    omega
  · intro hOld
    by_contra! hf
    obtain ⟨y,hy,hy8⟩ := hOld
    have hSRest : (S.erase y).card = 2 := by rw [card_erase_of_mem hy,hS3]
    have hRest := sum_le_sum (s := S.erase y) (fun z hz => hTop z (mem_inter.mp (mem_erase.mp hz).2).2)
    rw [sum_const,smul_eq_mul,hSRest] at hRest
    have hPart := sum_erase_add S (bareDegree G) hy
    obtain ⟨u,hu,v,hv,hne,hNo⟩ := hFind hf
    obtain ⟨⟨huH,hvH⟩,hRaw⟩ := hPair u v hu hv hne hNo
    have hu9 := hTop u huH
    have hv9 := hTop v hvH
    have hpu : PureAt G u := hPure u huH (by omega)
    have hpv : PureAt G v := hPure v hvH (by omega)
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F \ {u,v}).card by
      rw [card_sdiff_of_subset (insert_subset hu (singleton_subset_iff.mpr hv))]
      simp [hne]
      omega)
    obtain ⟨hwF,hwNo⟩ := mem_sdiff.mp hw
    have hwu : w ≠ u := fun h => hwNo (mem_insert.mpr (Or.inl h))
    have hwv : w ≠ v := fun h => hwNo (mem_insert_of_mem (mem_singleton.mpr h))
    let T : Finset (Fin 67) := {u,v,w}
    have hT3 : T.card = 3 := by simp [T,hne,hwu.symm,hwv.symm]
    have hTF : T ⊆ F := insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hwF))
    have hT : G.IsIndepSet T := by
      apply indep_insert_of_misses
      · exact independent_two_vertices (hIso v w hv hwF hpv)
      · intro z hz
        rcases mem_insert.mp hz with he | he
        · exact he.symm ▸ hNo
        · exact (mem_singleton.mp he).symm ▸ hIso u w hu hwF hpu
    exact hNoTriple a ha T hT3 (fun z hz => hPriv z (hTF hz)) hT

#print axioms nine_six_private_fibre_caps
end Erdos151.Order67.RankTenJoint
