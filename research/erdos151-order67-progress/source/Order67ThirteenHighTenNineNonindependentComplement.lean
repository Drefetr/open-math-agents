import Order67ThirteenHighTenNinePivotWidth
import Order67ThirteenHighTenNineNeighbourWeight

/-! An ordinary edge outside the nine high neighbours leaves at most one two-contact row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_nine_neighbours_nonindependent_complement {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      let P := H.filter (Bare G x)
      ¬ G.IsIndepSet ((H \ P : Finset (Fin 67)) : Set (Fin 67)) →
      (∀ y ∈ P, bareContacts G H y ≤ 3) ∧
      (P.filter (fun y => bareContacts G H y = 2)).card ≤ 1 ∧
      ∀ q ∈ H \ insert x P, bareContacts G P q ≤ 2 := by
  intro H x hx10 hx9 P hRest
  let J := bareRow G x
  let E := bareHighExcess G H J
  let a := bareContacts G H
  let s (y : Fin 67) := 13 - (if a y = 2 then 1 else 0)
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have h5 (v : Fin 67) (hv : v ∈ H) := (by decide : 5 ≤ 6).trans (hHigh v hv)
  obtain ⟨hxH,hPc,_,hPJ,_,hI,_,_,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = J ∩ H at hPJ
  change P.card = 9 at hPc
  have hPH : P ⊆ H := filter_subset _ _
  have hInd : G.IsIndepSet P := hI.mono (by intro y hy; exact (mem_inter.mp (hPJ ▸ hy)).1)
  have h3 (y : Fin 67) (hy : y ∈ P) : a y ≤ 3 := by
    let A := H.filter (Bare G y)
    have hSub : A ⊆ H \ P := by
      intro j hj
      have hb := (mem_filter.mp hj).2
      exact mem_sdiff.mpr ⟨(mem_filter.mp hj).1,fun hjP => hInd hy hjP hb.1.ne hb.1⟩
    have hLt : A.card < (H \ P).card := by
      apply card_lt_card (ssubset_of_subset_of_ne hSub ?_)
      intro he
      apply hRest
      rw [← he]
      exact (TwelveHighUpper.bare_row_independent (G := G) y).mono
        (by intro j hj; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
    rw [card_sdiff_of_subset hPH,hH,hPc] at hLt
    exact Nat.le_of_lt_succ hLt
  have hScore (y : Fin 67) (hy : y ∈ P) :
      2*(bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ s y + purity G y := by
    have hb := (mem_filter.mp hy).2
    have hPivot : Bare G y x := ⟨hb.1.symm,fun ⟨w,h₁,h₂⟩ => hb.2 ⟨w,h₂,h₁⟩⟩
    have hPos : 1 ≤ a y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,hPivot⟩⟩
    have hThree := h3 y hy
    by_cases h2 : a y ≤ 2
    · have hSc := (nine_pivot_nonedgeless_low_score ctx ha (hPH hy) (hHigh y (hPH hy)) hH hxH hPivot hx9 hRest h2).1
      change _ ≤ 14-a y+purity G y at hSc
      dsimp only [s]
      split <;> omega
    · have hSc := thin_high_low_score ctx ha (hHigh y (hPH hy)) (hRows y hy).2.2.2.2 hThree
        (fun hg => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha h5 hg hThree)
      change _ ≤ 16-a y+purity G y at hSc
      dsimp only [s]
      split <;> omega
  obtain ⟨hE,hW⟩ := nine_high_neighbourhood_weight_two ctx hH ha hHigh hx10 hx9 s hScore
  change 7 ≤ E at hE
  change 2*(14+E)+74 ≤ ∑ y ∈ P,s y at hW
  have hEach (y : Fin 67) (_ : y ∈ P) : s y + (if a y = 2 then 1 else 0) = 13 := by
    by_cases he : a y = 2 <;> simp [s,he]
  have hTotal := sum_congr rfl hEach
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hPc] at hTotal
  refine ⟨h3,by change (P.filter (fun y => a y = 2)).card ≤ 1; omega,?_⟩
  intro q hq
  have hxOut : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hx => (mem_filter.mp hx).2.1.ne rfl⟩
  have hxP : bareContacts G P x = 9 := by
    change (P.filter (Bare G x)).card = 9
    rw [filter_eq_self.mpr (fun j hj => (mem_filter.mp hj).2),hPc]
  have hqH := (mem_sdiff.mp hq).1
  have hqx : q ≠ x := fun hh => (mem_sdiff.mp hq).2 (hh ▸ mem_insert_self _ _)
  have hqJ : q ∉ J := fun hh => (mem_sdiff.mp hq).2 (mem_insert_of_mem (hPJ.symm ▸ mem_inter.mpr ⟨hh,hqH⟩))
  let c (j : Fin 67) := bareContacts G P j-2
  have hPart : (∑ j ∈ (H \ J).erase x,c j) + 7 = E := by
    rw [show 7 = c x by simp [c,hxP],sum_erase_add (H \ J) c hxOut]
    simp only [E,bareHighExcess,← hPJ,c]
  have hb := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hqx,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩)
  change bareContacts G P q-2 ≤ ∑ j ∈ (H \ J).erase x,c j at hb
  omega

#print axioms rank_ten_original_nine_neighbours_nonindependent_complement
end Erdos151.Order67.RankTenJoint
