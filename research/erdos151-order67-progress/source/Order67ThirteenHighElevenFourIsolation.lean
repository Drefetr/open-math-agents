import Order67ThirteenHighElevenFourMixed
import Order67ThirteenHighElevenIsolatedBudget

/-! Four eight-spoke highs are ordinarily isolated among highs at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_eleven_four_eights_high_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) :
    ∀ u ∈ isolates G H, ∀ a ∈ H, ¬ G.Adj u a := by
  let U := isolates G H
  intro u hu a ha hua
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  by_cases ha8 : spokes G H a = 8
  swap
  · exact rank_eleven_four_eights_no_mixed_ordinary c hH hAlpha hMany huH hu8 ha ha8 hua
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj a x :=
    fun h => (mem_filter.mp hx).2.2 ⟨a,hua.symm,h⟩
  obtain ⟨J,hJ,hn,_,hWidth,hRet⟩ :=
    rank_eleven_four_eights_missed_high_terminal c hH hAlpha hMany.ge huH hu8 ha hua.ne.symm hMiss
  obtain ⟨hJU,_,_,_,h48,_,_⟩ := rank_eleven_four_eights_terminal_profile
    c hH hAlpha hMany huH hu8 hJ hn hWidth hRet
  change J ∩ U = U.erase u at hJU
  let S := J ∩ H
  let V := J ∩ U
  let T := S \ V
  let A := V.filter (fun x => Bare G x u)
  have hV3 : V.card = 3 := by
    change (J ∩ U).card = 3
    rw [hJU,card_erase_of_mem hu,show U.card = 4 from hMany]
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl isolates_subset
  have hT2 : T.card = 2 := by
    have h := card_sdiff_add_card_eq_card hVS
    change T.card + V.card = S.card at h
    rw [hV3,show S.card = 5 from hWidth] at h
    omega
  have hVGrade (x : Fin 67) (hx : x ∈ V) : bareDegree G x = 8 + if x ∈ A then 1 else 0 := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hRow : H.filter (Bare G x) ⊆ {u} := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyU : y ∈ U
      · by_cases he : y = u
        · exact mem_singleton.mpr he
        · have hyJ :=
            (mem_inter.mp (show y ∈ J ∩ U from hJU.symm ▸ mem_erase.mpr ⟨he,hyU⟩)).1
          exact (hJ hxJ hyJ hxy.1.ne hxy.1).elim
      · have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
        exact (rank_eleven_four_eights_no_mixed_ordinary c hH hAlpha hMany hxH hx8 hyH hy8 hxy.1).elim
    have hh := card_le_card hRow
    rw [card_singleton] at hh
    change bareContacts G H x ≤ 1 at hh
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he'] at he
    by_cases hxu : Bare G x u
    · have hp : 0 < bareContacts G H x := card_pos.mpr ⟨u,mem_filter.mpr ⟨huH,hxu⟩⟩
      rw [if_pos (mem_filter.mpr ⟨hx,hxu⟩ : x ∈ A)]
      omega
    · rw [if_neg (fun h : x ∈ A => hxu (mem_filter.mp h).2)]
      have hz : H.filter (Bare G x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hxu ((mem_singleton.mp (hRow hy)) ▸ (mem_filter.mp hy).2)
      have hz' : bareContacts G H x = 0 := by simp [bareContacts,hz]
      omega
  have hA1 : A.card ≤ 1 := by
    have hSub : A ⊆ H.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxV,hxu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hxV).2).1,
        ⟨hxu.1.symm,fun ⟨z,hz₁,hz₂⟩ => hxu.2 ⟨z,hz₂,hz₁⟩⟩⟩
    exact (card_le_card hSub).trans (rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha huH hu8)
  have hVSum : (∑ x ∈ V, bareDegree G x) = 24 + A.card := by
    calc
      _ = ∑ x ∈ V, (8 + if x ∈ A then 1 else 0) := sum_congr rfl hVGrade
      _ = _ := by
        have hAF : V.filter (fun x => x ∈ A) = A := by ext x; simp [A]
        rw [sum_add_distrib,sum_const,smul_eq_mul,hV3,←sum_filter,hAF,sum_const,smul_eq_mul,mul_one]
  have hTSum := sum_le_sum (s := T) (g := fun _ => 11)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  rw [sum_const,smul_eq_mul,hT2] at hTSum
  have hSum := sum_sdiff (f := bareDegree G) hVS
  change (∑ x ∈ T, bareDegree G x) + (∑ x ∈ V, bareDegree G x) = (∑ x ∈ S, bareDegree G x) at hSum
  change 48 ≤ ∑ x ∈ S, bareDegree G x at h48
  omega

#print axioms rank_eleven_four_eights_high_isolation
end Erdos151.Order67
