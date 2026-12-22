import Order67ThirteenHighTwelveElevenZeroPrivate
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon

/-! Private-holder obstruction for a rank-twelve eleven-zero hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open AtMostFiveHigh (swap_two fiber_card_le_two)

open Classical in
/-- Removing one possible exception from every private fiber leaves at most two
holders per anchor if the remainder of each fiber is a clique. -/
theorem private_holders_le_two_per_anchor_plus_one
    {G : SimpleGraph (Fin 67)} {A : Finset (Fin 67)} {w : Fin 67}
    (hK4 : G.CliqueFree 4)
    (hPair : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ≠ w → y ≠ w → x ≠ y → G.Adj x y) :
    ((univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1).card ≤ 2 * A.card + 1 := by
  let F := (univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1
  let R := OrdinaryPrivateAt G A
  let F' := F.erase w
  let slot (a : Fin 67) := F'.bipartiteAbove R a
  have hOne (x : Fin 67) (hx : x ∈ F') : (A.bipartiteBelow R x).card = 1 := by
    have hxF : x ∈ F := mem_of_mem_erase hx
    have hxout := (mem_sdiff.mp (mem_filter.mp hxF).1).2
    obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hxF).2
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext v
    simp only [mem_bipartiteBelow, mem_singleton]
    constructor
    · intro ⟨hv, _, hAdj, _⟩
      have hm : v ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hv, hAdj⟩
      rw [ha] at hm
      exact mem_singleton.mp hm
    · intro hv
      subst v
      have ha' : a ∈ A.filter (G.Adj x) := by rw [ha]; simp
      refine ⟨(mem_filter.mp ha').1, hxout, (mem_filter.mp ha').2, ?_⟩
      intro y hy hne hAdj
      have hm : y ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hy, hAdj⟩
      rw [ha] at hm
      exact hne (mem_singleton.mp hm)
  have hCount : (∑ a ∈ A, (slot a).card) = F'.card := by
    change (∑ a ∈ A, (F'.bipartiteAbove R a).card) = F'.card
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
      sum_congr rfl hOne, sum_const, smul_eq_mul, mul_one]
  have hCap (a : Fin 67) (ha : a ∈ A) : (slot a).card ≤ 2 := by
    have hClique : G.IsClique (slot a : Set (Fin 67)) := by
      intro x hx y hy hxy
      have hx' := (mem_bipartiteAbove R).mp hx
      have hy' := (mem_bipartiteAbove R).mp hy
      exact hPair a ha x y hx'.2 hy'.2 (ne_of_mem_erase hx'.1) (ne_of_mem_erase hy'.1) hxy
    by_contra! h
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ (slot a).card by omega)
    have hTriangle : G.IsNClique 3 T := ⟨fun x hx y hy hne => hClique (hT hx) (hT hy) hne, hc⟩
    exact hK4 _ (hTriangle.insert (a := a) (fun x hx => ((mem_bipartiteAbove R).mp (hT hx)).2.2.1.symm))
  have hSum := sum_le_sum (s := A) hCap
  rw [hCount, sum_const, smul_eq_mul] at hSum
  have hErase := pred_card_le_card_erase (s := F) (a := w)
  change F.card - 1 ≤ F'.card at hErase
  change F.card ≤ 2 * A.card + 1
  omega

open Classical in
/-- A rank-twelve high cannot have bare grade eleven and zero low spokes. -/
theorem rank_twelve_no_grade_eleven_zero_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0) : False := by
  obtain ⟨v, hvH, huv, hv8, hv7⟩ :=
    rank_twelve_eleven_zero_has_eight_seven_neighbor c hH hAlpha hSpokes huH hu11 hu0
  obtain ⟨w, hwH, hwu, hwNot, hLeaf⟩ :=
    rank_twelve_eleven_zero_unique_exceptional_high hH huH hu11 hu0
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := hv8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have hAH : A ∩ H = {u} := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hCut
    have hCard : (A ∩ H).card = 1 := by omega
    exact (card_eq_one.mp hCard).choose_spec.trans (by
      have hm : u ∈ A ∩ H := mem_inter.mpr ⟨huA, huH⟩
      rw [(card_eq_one.mp hCard).choose_spec] at hm
      simpa using congrArg (fun x => ({x} : Finset (Fin 67))) (mem_singleton.mp hm).symm)
  have hRet (J : Finset (Fin 67)) (a : Fin 67) (hKeep : A.erase a ⊆ J) :
      7 ≤ bareContacts G J v := by
    have hSub : A.erase a ⊆ J.filter (Bare G v) := by
      intro x hx
      exact mem_filter.mpr ⟨hKeep hx, (mem_filter.mp (mem_of_mem_erase hx)).2⟩
    have h := card_le_card hSub
    have he := pred_card_le_card_erase (s := A) (a := a)
    change (A.erase a).card ≤ bareContacts G J v at h
    omega
  have hCenterOut (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
      (hRetJ : 0 < bareContacts G J v) : v ∉ J := by
    exact TwelveHighUpper.omitted_of_positive_low_contacts (H := ∅) hJ (by simpa using hRetJ)
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
    have hJ9 : J.card = 9 := by simp [J, hx, hA8]
    have hWidth : (J ∩ H).card ≤ 2 := by
      have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzA
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA, hzH⟩)
      have h := card_le_card hSub
      have hi := card_insert_le x (A ∩ H)
      rw [hAH] at h hi
      simp only [card_singleton] at hi
      omega
    have hRet8 : 8 ≤ bareContacts G J v := by
      have hSub : A ⊆ J.filter (Bare G v) := by
        intro z hz
        exact mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp hz).2⟩
      have h := card_le_card hSub
      change A.card ≤ bareContacts G J v at h
      omega
    exact rank_twelve_eleven_zero_no_nine_width_two_retaining_eight c hH hAlpha hSpokes
      huH hu11 hu0 hJ hJ9 hWidth (hCenterOut J hJ (by omega)) hRet8
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
    have hJ9 : J.card = 9 := by change J.card = A.card + 1 at hSize; omega
    have hKeep : A.erase a ⊆ J := fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)
    have hRetJ := hRet J a hKeep
    have hvJ := hCenterOut J hJ (by omega)
    by_cases hau : a = u
    · subst a
      have huJ : u ∉ J := by
        simp only [J, mem_insert, mem_erase, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro e; exact hx.1 (e ▸ huA)
        · intro e; exact hy.1 (e ▸ huA)
        · simp
      have hSub : J ∩ H ⊆ {x, y} := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · simp
        rcases mem_insert.mp hzJ with rfl | hzJ
        · simp
        · have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
          rw [hAH] at hzAH
          exact (ne_of_mem_erase hzJ (mem_singleton.mp hzAH)).elim
      have hCard := card_le_card hSub
      have hPairCard := card_insert_le x ({y} : Finset (Fin 67))
      have hWidth : (J ∩ H).card ≤ 2 := by simp only [card_singleton] at hPairCard; omega
      exact rank_twelve_eleven_zero_no_nine_retaining_seven (I := J) c hH hAlpha hSpokes
        huH hu11 hu0 hJ hJ9 hWidth (Or.inl huJ) hvJ hRetJ
    · have hxL : x ∉ H := by
        intro hxH
        have hxu : x ≠ u := fun e => hx.1 (e ▸ huA)
        have hEdge := (hLeaf x hxH hxu hxw).1
        exact hx.2.2 u huA (Ne.symm hau) hEdge.symm
      have hyL : y ∉ H := by
        intro hyH
        have hyu : y ≠ u := fun e => hy.1 (e ▸ huA)
        have hEdge := (hLeaf y hyH hyu hyw).1
        exact hy.2.2 u huA (Ne.symm hau) hEdge.symm
      have hSub : J ∩ H ⊆ {u} := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact (hxL hzH).elim
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact (hyL hzH).elim
        · have hzAH : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
          simpa [hAH] using hzAH
      have hCard := card_le_card hSub
      have hOne : (J ∩ H).card ≤ 1 := by simpa using hCard
      exact rank_twelve_eleven_zero_no_nine_retaining_seven (I := J) c hH hAlpha hSpokes
        huH hu11 hu0 hJ hJ9 (by omega) (Or.inr hOne) hvJ hRetJ
  have hUpper := private_holders_le_two_per_anchor_plus_one c.fourFree hPair
  have hDegree (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using c.no14 (G.neighborFinset z)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree z)
  have hCenter : ∀ a ∈ A, G.Adj v a := fun a ha => (mem_filter.mp ha).2.1
  have hLower := dominating_eight_private_holders hA8 hA hvA hDom hCenter (fun a _ => hDegree a)
  omega

#print axioms rank_twelve_no_grade_eleven_zero_spokes
#print axioms private_holders_le_two_per_anchor_plus_one
end Erdos151.Order67
