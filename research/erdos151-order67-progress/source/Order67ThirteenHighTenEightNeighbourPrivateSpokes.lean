import Order67ThirteenHighTenEightNeighbourExactColumns
import Order67ThirteenHighTenEightNeighbourEvenRows

/-! At the top neighbour score both grade-five lows of the pivot have that pivot as their sole bare high contact. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_top_score_private_spokes {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let J := bareRow G x
      let P := H.filter (Bare G x)
      bareHighExcess G H J=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))=61 →
      (∀ y ∈ H \ J, 2≤bareContacts G P y) ∧ (J \ H).card=2 ∧
      ∀ l ∈ J \ H, bareDegree G l=5 ∧ H.filter (Bare G l)={x} := by
  intro H x hx10 hx8 J P hE hL
  have hH : H.card=13 := hc
  have hPc : P.card=8 := hx8
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have he : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  let A := H \ J
  have hAc : A.card=5 := by
    have hs := card_sdiff_add_card_inter H J
    rw [inter_comm,he,hPc,hH] at hs
    change (H \ J).card=5
    omega
  have hRow (y : Fin 67) (hy : y ∈ P) : bareContacts G A y=bareContacts G H y := by
    have hyJ := (mem_inter.mp (he.symm ▸ hy)).1
    have h0 : bareContacts G (H ∩ J) y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi hyJ (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    simpa only [h0,add_zero] using bareContacts_partition (G := G) (I := H) (H := J) y
  have hT := (rank_ten_original_eight_neighbours_top_low_score hG hc hn ha x hx10 hx8 hE hL).1
  have hSum : (∑ y ∈ A,bareContacts G P y)=22 := by rw [sum_bareContacts_comm,sum_congr rfl hRow]; exact hT
  change (∑ y ∈ A,(bareContacts G (J ∩ H) y-2))=12 at hE
  have hSp := hE
  rw [he] at hSp
  have hLe (y : Fin 67) (_ : y ∈ A) : bareContacts G P y ≤ 2+(bareContacts G P y-2) := by omega
  have hSumEq : (∑ y ∈ A,bareContacts G P y) = ∑ y ∈ A,(2+(bareContacts G P y-2)) := by
    rw [hSum,sum_add_distrib,sum_const,smul_eq_mul,hAc,hSp]
  have hAll (y : Fin 67) (hy : y ∈ A) : 2≤bareContacts G P y := by
    have hh := (sum_eq_sum_iff_of_le hLe).mp hSumEq y hy
    omega
  have hExact := (rank_ten_original_eight_neighbours_exact_row hG hc hn ha x hx10 hx8 hE).2.2.2
  have hCol := (rank_ten_original_eight_neighbours_exact_columns hG hc hn ha x hx10 hx8 hE).2
  refine ⟨hAll,hExact.1,?_⟩
  intro l hl
  refine ⟨hExact.2 l hl,?_⟩
  have hlJ := (mem_sdiff.mp hl).1
  have hxl : Bare G x l := (mem_filter.mp hlJ).2
  ext y
  constructor
  · intro hy
    obtain ⟨hyH,hB⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra hne
    have hyJ : y ∉ J := fun hh => hi hlJ hh hB.1.ne hB.1
    have hyA : y ∈ A := mem_sdiff.mpr ⟨hyH,hyJ⟩
    have h2 : 2≤bareContacts G (J ∩ H) y := he ▸ hAll y hyA
    have hEq := hCol y (mem_erase.mpr ⟨hne,hyA⟩) h2
    change bareContacts G J y=bareContacts G (J ∩ H) y at hEq
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) y
    have hp : 0<bareContacts G (J \ H) y :=
      card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,RankTwelveCrossing.flipBare hB⟩⟩
    omega
  · intro hy
    obtain rfl := mem_singleton.mp hy
    exact mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hxl⟩

#print axioms rank_ten_original_top_score_private_spokes
end Erdos151.Order67.RankTenJoint
