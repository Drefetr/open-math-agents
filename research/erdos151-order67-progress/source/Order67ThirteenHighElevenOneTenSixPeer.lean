import Order67ThirteenHighElevenOneTenSixRows

/-! A (10,6) bare row cannot contain a grade-eleven peer with at most four spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_ten_six_no_eleven_peer
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ H) (hu10 : bareDegree G u = 10)
    (hu6 : spokes G H u = 6) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p ≤ 4) (hup : Bare G u p) : False := by
  let I := bareRow G u
  let S := I ∩ H
  let U := isolates G H
  let d := fun v => 7 - spokes G H v
  let δ := sevenDeficit G H I
  have hpI : p ∈ I := mem_filter.mpr ⟨mem_univ p,hup⟩
  have hpS : p ∈ S := mem_inter.mpr ⟨hpI,hp⟩
  have hI := TwelveHighUpper.bare_row_independent (G := G) u
  have h10 := (TwelveHighUpper.bare_row_card (G := G) u).trans hu10
  change I.card = 10 at h10
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have huI : u ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hIU : I ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hIso x (mem_inter.mp hx).2 u hu (mem_filter.mp (mem_inter.mp hx).1).2.1.symm
  have hLoc : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    obtain ⟨_,_,_,hKeep,_,hNo11⟩ :=
      rank_eleven_one_eight_ten_six_successor_rows c hH hAlpha hOne hu hu10 hu6 hJ hChain
    have hpJ := hKeep (mem_filter.mpr ⟨hp,hup⟩)
    have hh := hNo11 p (mem_inter.mpr ⟨hpJ,hp⟩)
    omega
  have hEff : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc h10
  change 63 ≤ effective G I at hEff
  have hr : bareContacts G (I \ H) u = 6 := by
    rw [←hu6]
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [I,bareRow,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hI (mem_sdiff.mpr ⟨hu,huI⟩)
  rw [hOne,h10,show I ∩ isolates G H = ∅ from hIU,card_empty,if_neg huU,hr] at hMark
  have hδ : δ ≤ 5 := by
    change effective G I + 6 + δ + 2 * 1 ≤ _ at hMark
    omega
  have hSp := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hSp
  have hS4 : S.card = 4 := by omega
  have hDef := sum_erase_add (f := d) S hpS
  change (∑ x ∈ S.erase p, d x) + d p = δ at hDef
  have hDp : 3 ≤ d p := by change 3 ≤ 7 - spokes G H p; omega
  have hHi := sum_le_sum (s := S.erase p) (fun x hx =>
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp (mem_erase.mp hx).2).2)
  change (∑ x ∈ S.erase p, bareDegree G x) ≤ ∑ x ∈ S.erase p, (9 + d x) at hHi
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hpS,hS4] at hHi
  have hHS := sum_erase_add (f := bareDegree G) S hpS
  have hLo := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  have hCenter : bareContacts G I u = 10 := by
    unfold bareContacts
    have he : I.filter (Bare G u) = I := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    rw [he,h10]
  omega

#print axioms rank_eleven_one_eight_ten_six_no_eleven_peer
end Erdos151.Order67
