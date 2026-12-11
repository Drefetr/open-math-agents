import Order67AtMostFiveHighCommon
import Order67ThirteenHighElevenZeroSixSpokeTenDeficit
import Order67PrivateGroups

/-! Capped bare columns and adjusted ordinary low degrees at a local grade-ten row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open AtMostFiveHigh (ordinaryContacts oneContact)

open Classical in
theorem rank_eleven_six_spoke_ten_cut_bare_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    2 * spokes G H u + 1 + (∑ x ∈ S, (6 - spokes G H x)) ≤
      ∑ w ∈ W, min (bareContacts G S w) 2 := by
  intro S W
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have huY : u ∈ H \ A := mem_sdiff.mpr ⟨hu,huA⟩
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hLow : (A \ H).card = spokes G H u := by
    have h := card_sdiff_add_card_inter A H
    change _ + S.card = A.card at h
    omega
  have hBare : bareContacts G (A \ H) u = spokes G H u := by
    change ((A \ H).filter (Bare G u)).card = _
    rw [(filter_eq_self (s := A \ H)).mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2),hLow]
  have hLoc := (rank_eleven_six_spoke_ten_row_local_pure c hH hAlpha hSp hu hu10).1
  have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
  have hd := rank_eleven_six_spoke_deficit (I := A) hSp
  have hCap := c.marked_budget hA huY
  change spokeDeficit G H A = 2 * S.card + _ at hd
  change effective G A + bareContacts G (A \ H) u + spokeDeficit G H A + markedShortage G H A u
    ≤ 5 * A.card + 2 * H.card + S.card at hCap
  have hY := card_sdiff_add_card_inter H A
  rw [inter_comm H A] at hY
  change (H \ A).card + S.card = H.card at hY
  have hW := card_erase_add_one huY
  change W.card + 1 = (H \ A).card at hW
  have hBalance : (∑ w ∈ W, min (bareContacts G S w) 2) + markedShortage G H A u = W.card * 2 := by
    unfold markedShortage
    change (∑ w ∈ W, min (bareContacts G S w) 2) + (∑ w ∈ W, (2 - bareContacts G S w)) = _
    rw [←sum_add_distrib]
    calc
      _ = ∑ _w ∈ W, (2 : ℕ) := sum_congr rfl fun w _ => by omega
      _ = _ := by rw [sum_const,smul_eq_mul]
  change spokeDeficit G H A = 2 * S.card + ∑ x ∈ S, (6 - spokes G H x) at hd
  omega

#print axioms rank_eleven_six_spoke_ten_cut_bare_budget

open Classical in
theorem rank_eleven_six_spoke_ten_cut_ordinary_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) :
    let S := bareRow G u ∩ H
    let P := S.filter (PureAt G)
    14 * S.card + P.card ≤ 52 + ∑ x ∈ S, ordinaryContacts G (lows H) x := by
  intro S P
  let A := bareRow G u
  let T := univ \ A
  let L := A \ H
  let W := (H \ A).erase u
  let Ex := ∑ x ∈ T.erase u, (ordinaryContacts G A x - 2)
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hLoc := (rank_eleven_six_spoke_ten_row_local_pure c hH hAlpha hSp hu hu10).1
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have huT : u ∈ T := mem_sdiff.mpr ⟨mem_univ _,huA⟩
  have huY : u ∈ H \ A := mem_sdiff.mpr ⟨hu,huA⟩
  have hPart := card_sdiff_add_card_inter A H
  change L.card + S.card = A.card at hPart
  have hY := card_sdiff_add_card_inter H A
  rw [inter_comm H A] at hY
  change (H \ A).card + S.card = H.card at hY
  have hW := card_erase_add_one huY
  change W.card + 1 = (H \ A).card at hW
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hLow := sum_le_sum (s := L) (g := fun _ => (13 : ℕ))
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  rw [sum_const,smul_eq_mul] at hLow
  have hPriv := ordinary_private_budget_of_local (P := P) c.fourFree hLoc
    ((filter_subset _ _).trans (inter_subset_left : S ⊆ A))
    (fun x hx => (mem_filter.mp hx).2)
  change (oneContact G A T).card + P.card ≤ 2 * A.card at hPriv
  have hLedger := ordinary_private_card_add_degree_sum hA hLoc.1
  change (∑ x ∈ A, G.degree x) + (oneContact G A T).card = 2 * (67 - A.card) +
    ∑ x ∈ T, (ordinaryContacts G A x - 2) at hLedger
  have hU : ordinaryContacts G A u = A.card := by
    change (A.filter (G.Adj u)).card = A.card
    rw [(filter_eq_self (s := A)).mpr (fun x hx => (mem_filter.mp hx).2.1)]
  have hEx := sum_erase_add T (fun x => ordinaryContacts G A x - 2) huT
  change Ex + (ordinaryContacts G A u - 2) = _ at hEx
  have hPartDeg := sum_sdiff (f := fun x => G.degree x) (inter_subset_left : S ⊆ A)
  change (∑ x ∈ A \ (A ∩ H), G.degree x) + (∑ x ∈ S, G.degree x) = _ at hPartDeg
  rw [sdiff_inter_self_left] at hPartDeg
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ S, G.degree x) = ∑ x ∈ A, G.degree x at hPartDeg
  have hDeg : (∑ x ∈ S, ordinaryContacts G (lows H) x) +
      (∑ x ∈ S, ordinaryContacts G H x) = ∑ x ∈ S, G.degree x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => ordinary_degree_high_low_partition G H x
  have hSwap : (∑ x ∈ S, ordinaryContacts G H x) = ∑ x ∈ H, ordinaryContacts G S x := by
    calc
      _ = ∑ x ∈ S, (H.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts,bipartiteAbove]
      _ = ∑ x ∈ H, (S.bipartiteBelow G.Adj x).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro x _
        change (S.bipartiteBelow G.Adj x).card = (S.filter (G.Adj x)).card
        congr 1
        ext y
        simp [G.adj_comm x y]
  have hSub : S ⊆ A := inter_subset_left
  have hHS : ∑ x ∈ H, ordinaryContacts G S x = ∑ x ∈ H \ A, ordinaryContacts G S x := by
    have h0 : ∀ x ∈ S, ordinaryContacts G S x = 0 := by
      intro x hx
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro y hy hadj
      exact hA (hSub hx) (hSub hy) hadj.ne hadj
    have hh := sum_sdiff (f := ordinaryContacts G S) (inter_subset_right : S ⊆ H)
    change (∑ x ∈ H \ (A ∩ H), ordinaryContacts G S x) + _ = _ at hh
    have he : H \ (A ∩ H) = H \ A := by ext x; simp
    rw [he,sum_eq_zero h0,add_zero] at hh
    exact hh.symm
  rw [hSwap,hHS] at hDeg
  have hPS := sum_erase_add (H \ A) (ordinaryContacts G S) huY
  change (∑ x ∈ W, ordinaryContacts G S x) + ordinaryContacts G S u = _ at hPS
  have hUS : ordinaryContacts G S u ≤ S.card := card_le_card (filter_subset _ _)
  have hCompare (x : Fin 67) : ordinaryContacts G S x ≤ ordinaryContacts G A x :=
    card_le_card (filter_subset_filter _ hSub)
  have hCross := sum_le_sum (s := W) (f := ordinaryContacts G S) (g := fun x => 2 + (ordinaryContacts G A x - 2))
    (fun x _ => by have := hCompare x; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hCross
  have hWT : W ⊆ T.erase u := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩⟩
  have hWEx := sum_le_sum_of_subset_of_nonneg hWT
    (f := fun x => ordinaryContacts G A x - 2) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ Ex at hWEx
  omega

#print axioms rank_eleven_six_spoke_ten_cut_ordinary_budget
end Erdos151.Order67
