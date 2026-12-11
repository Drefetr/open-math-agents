import Order67ThirteenHighElevenZeroSixSpokeNarrow
import Order67TenHighNineLowDegree
import Order67ThirteenHighNineGradeSevenExtras

/-! Nonbare ordinary low neighbors of a five- or six-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)

open Classical in
theorem rank_eleven_six_spoke_nonbare_low_independence
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u : Fin 67} {k : ℕ}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu5 : 5 ≤ spokes G H u)
    (hk9 : 9 ≤ bareDegree G u + k)
    (hkWidth : bareDegree G u - spokes G H u + 17 ≤ 2 * (bareDegree G u + k))
    (hkRet : 15 ≤ 2 * bareDegree G u + k)
    (hTL : T ⊆ lows H) (hExtra : ∀ x ∈ T, G.Adj u x ∧ ¬ Bare G u x)
    (hT : G.IsIndepSet T) : T.card < k := by
  by_contra! hn
  obtain ⟨X,hXT,hXk⟩ := exists_subset_card_eq hn
  let A := bareRow G u
  let I := A ∪ X
  have hDis : Disjoint A X := disjoint_left.mpr fun x hx hy => (hExtra x (hXT hy)).2 (mem_filter.mp hx).2
  have hA := TwelveHighUpper.bare_row_card (G := G) u
  change A.card = bareDegree G u at hA
  have hIC : I.card = bareDegree G u + k := by
    change (A ∪ X).card = _
    rw [card_union_of_disjoint hDis,hA,hXk]
  have hI : G.IsIndepSet I := TenHighThirteen.bare_neighborhood_union_extra_independent
    (fun x hx => hExtra x (hXT hx)) (hT.mono (coe_subset.mpr hXT))
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hSub : I ∩ H ⊆ A ∩ H := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_union.mp hxI).resolve_right (fun h => (mem_sdiff.mp (hTL (hXT h))).2 hxH),hxH⟩
  have hWidth := card_le_card hSub
  have hR : bareDegree G u ≤ bareContacts G I u := hA ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_union_left _ hx,(mem_filter.mp hx).2⟩)
  have hAL : (A \ H).card = spokes G H u := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hL : spokes G H u ≤ bareContacts G (I \ H) u := hAL ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩)
  exact rank_eleven_six_spoke_narrow_retained_start_impossible c hH hAlpha hSp hGrade hDef hu hI
    (by omega) (by omega) (by omega) (by omega)

open Classical in
theorem rank_eleven_six_spoke_low_degree_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu5 : 5 ≤ spokes G H u) :
    (bareDegree G u = 6 ∨ bareDegree G u = 7) → ordinaryContacts G (lows H) u ≤ spokes G H u + 5 := by
  intro hb
  let E := (lows H).filter (fun x => G.Adj u x ∧ ¬ Bare G u x)
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact c.fourFree _ (hTC.insert (a := u) fun x hx => (mem_filter.mp (hTE hx)).2.1)
  have hEC := triangleFree_independentTwo_card_le_five hTri (fun T hTE hTI => by
    have h := rank_eleven_six_spoke_nonbare_low_independence (k := 3) c hH hAlpha hSp hGrade hDef hu hu5
      (by omega) (by omega) (by omega) (hTE.trans (filter_subset _ _))
      (fun x hx => (mem_filter.mp (hTE hx)).2) hTI
    omega)
  let O := (lows H).filter (G.Adj u)
  have hB : O.filter (Bare G u) = (lows H).filter (Bare G u) := by
    ext x
    simp only [O,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hE : O.filter (fun x => ¬ Bare G u x) = E := by ext x; simp [O,E,and_assoc]
  have h := card_filter_add_card_filter_not (s := O) (Bare G u)
  rw [hB,hE] at h
  change spokes G H u + E.card = ordinaryContacts G (lows H) u at h
  omega

#print axioms rank_eleven_six_spoke_nonbare_low_independence
#print axioms rank_eleven_six_spoke_low_degree_bounds

open Classical in
theorem rank_eleven_six_spoke_low_degree_clique_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H)
    (hProfile : (spokes G H u = 5 ∧ 8 ≤ bareDegree G u) ∨
      (spokes G H u = 6 ∧ 7 ≤ bareDegree G u)) :
    ordinaryContacts G (lows H) u ≤ spokes G H u + 2 := by
  let E := (lows H).filter (fun x => G.Adj u x ∧ ¬ Bare G u x)
  have hSmall : E.card ≤ 2 := by
    have hClique : G.IsClique (E : Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hn
      have hT : G.IsIndepSet ({x,y} : Finset (Fin 67)) :=
        indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
      have hTE : ({x,y} : Finset (Fin 67)) ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
      have h := rank_eleven_six_spoke_nonbare_low_independence (k := 2) c hH hAlpha hSp hGrade hDef
        hu (by omega) (by omega) (by omega) (by omega) (hTE.trans (filter_subset _ _))
        (fun z hz => (mem_filter.mp (hTE hz)).2) hT
      rw [card_pair hxy] at h
      omega
    by_contra! hBig
    obtain ⟨T,hTE,hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    exact c.fourFree _ ((show G.IsNClique 3 T from ⟨hClique.subset (coe_subset.mpr hTE),hT3⟩).insert
      (a := u) fun x hx => (mem_filter.mp (hTE hx)).2.1)
  have h := ElevenHighThirteen.ordinary_low_eq_spokes_add_low_extras (G := G) (H := H) u
  change ordinaryContacts G (lows H) u = spokes G H u + E.card at h
  omega

#print axioms rank_eleven_six_spoke_low_degree_clique_bound
end Erdos151.Order67
