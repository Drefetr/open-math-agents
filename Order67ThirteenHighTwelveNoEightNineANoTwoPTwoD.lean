import Order67ThirteenHighTwelveNoEightTwoPTwoDExteriorRows
import Order67ThirteenHighTwelveNoEightNineATwoPTwoDNotAdjacent
import Order67ThirteenHighTwelveNoEightNineATwoDCommonTerminal

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
set_option maxHeartbeats 1000000
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_no_two_p_two_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpqNe : p ≠ q := by intro he; subst q; omega
  have hpsNe : p ≠ s := by intro he; subst s; omega
  have hrqNe : r ≠ q := by intro he; subst q; omega
  have hrsNe : r ≠ s := by intro he; subst s; omega
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hqA : q ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hsA : s ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,q,s} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrA⟩
    . exact mem_sdiff.mpr ⟨hqH, hqA⟩
    . exact mem_sdiff.mpr ⟨hsH, hsA⟩
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by
    simp [hpr, hpqNe, hpsNe, hrqNe, hrsNe, hqs]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hqsNot : ¬ Bare G q s := fun he =>
    rank_twelve_no_eight_nine_a_two_p_two_d_not_adjacent c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs he
  let B := A \ (Np ∪ Nr)
  let Nq := A.filter (Bare G q)
  let Ns := A.filter (Bare G s)
  let f : ℕ := if Bare G p r then 1 else 0
  let pq : ℕ := if Bare G p q then 1 else 0
  let ps : ℕ := if Bare G p s then 1 else 0
  let rq : ℕ := if Bare G r q then 1 else 0
  let rs : ℕ := if Bare G r s then 1 else 0
  have hSymIff (x y : Fin 67) : Bare G x y ↔ Bare G y x := ⟨hSym x y, hSym y x⟩
  have hf : f ≤ 1 := by dsimp [f]; split <;> omega
  have hpq : pq ≤ 1 := by dsimp [pq]; split <;> omega
  have hps : ps ≤ 1 := by dsimp [ps]; split <;> omega
  have hrq : rq ≤ 1 := by dsimp [rq]; split <;> omega
  have hrs : rs ≤ 1 := by dsimp [rs]; split <;> omega
  have hRows0 := two_p_two_d_exterior_rows (G := G) hpr hpqNe hpsNe hrqNe hrsNe hqs hqsNot
  have hRows : bareContacts G (H \ A) p = f + pq + ps ∧
      bareContacts G (H \ A) r = f + rq + rs ∧
      bareContacts G (H \ A) q = pq + rq ∧ bareContacts G (H \ A) s = ps + rs := by
    rw [hOut]
    exact hRows0
  have hPdisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  have hNqSub : Nq ⊆ B := by
    intro x hx
    have hxA := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2
    have ht := (mem_filter.mp hxA).2
    apply mem_sdiff.mpr
    refine ⟨hxA, ?_⟩
    intro hxP
    rcases mem_union.mp hxP with hxp | hxr
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hpqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym q x hqx)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hqH (by omega) hrqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxr).2) (hSym q x hqx)
  have hNsSub : Ns ⊆ B := by
    intro x hx
    have hxA := (mem_filter.mp hx).1
    have hsx := (mem_filter.mp hx).2
    have ht := (mem_filter.mp hxA).2
    apply mem_sdiff.mpr
    refine ⟨hxA, ?_⟩
    intro hxP
    rcases mem_union.mp hxP with hxp | hxr
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hsH (by omega) hpsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym s x hsx)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hsH (by omega) hrsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxr).2) (hSym s x hsx)
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hvType.1 hvType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hvType.1 hvType.2).2
  have hHigh (x : Fin 67) : bareContacts G H x + spokes G H x = bareDegree G x := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hPart (x : Fin 67) : bareContacts G (H \ A) x + bareContacts G A x = bareContacts G H x := by
    have hp := bareContacts_partition (G := G) (I := H) (H := A) x
    rw [inter_eq_right.mpr hAsub] at hp
    exact hp
  have hpCount : Np.card + f + pq + ps = 5 := by
    have hh := hHigh p
    have ht := hPart p
    have he : bareContacts G A p = Np.card := rfl
    omega
  have hrCount : Nr.card + f + rq + rs = 5 := by
    have hh := hHigh r
    have ht := hPart r
    have he : bareContacts G A r = Nr.card := rfl
    omega
  have hQcount : Nq.card + pq + rq = 3 := by
    have hh := hHigh q
    have ht := hPart q
    have he : bareContacts G A q = Nq.card := rfl
    omega
  have hScount : Ns.card + ps + rs = 3 := by
    have hh := hHigh s
    have ht := hPart s
    have he : bareContacts G A s = Ns.card := rfl
    omega
  have hBcard : B.card + (Np.card + Nr.card) = 9 := by
    have hSub : Np ∪ Nr ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
    have hc := card_sdiff_add_card_inter A (Np ∪ Nr)
    rw [inter_eq_right.mpr hSub, card_union_of_disjoint hPdisj] at hc
    change B.card + (Np.card + Nr.card) = A.card at hc
    omega
  have hBcount : B.card + 1 = pq + ps + rq + rs + 2*f := by omega
  have hTriangleQ : f = 1 → pq + rq ≤ 1 := by
    intro hf1
    have hprBare : Bare G p r := by
      by_contra hn
      simp [f, hn] at hf1
    by_cases hpqBare : Bare G p q
    . by_cases hrqBare : Bare G r q
      . exact False.elim (hprBare.2 ⟨q, hpqBare.1.symm, hrqBare.1.symm⟩)
      . simp [pq, rq, hpqBare, hrqBare]
    . have h0 : pq = 0 := by simp [pq, hpqBare]
      omega
  have hTriangleS : f = 1 → ps + rs ≤ 1 := by
    intro hf1
    have hprBare : Bare G p r := by
      by_contra hn
      simp [f, hn] at hf1
    by_cases hpsBare : Bare G p s
    . by_cases hrsBare : Bare G r s
      . exact False.elim (hprBare.2 ⟨s, hpsBare.1.symm, hrsBare.1.symm⟩)
      . simp [ps, rs, hpsBare, hrsBare]
    . have h0 : ps = 0 := by simp [ps, hpsBare]
      omega
  have hNotSquare : pq + ps + rq + rs ≤ 3 := by
    by_contra hn
    have hFlags : pq = 1 ∧ ps = 1 ∧ rq = 1 ∧ rs = 1 := by
      clear * - hpq hps hrq hrs hn
      omega
    have hpqBare : Bare G p q := by
      by_contra he
      simp [pq, he] at hFlags
    have hpsBare : Bare G p s := by
      by_contra he
      simp [ps, he] at hFlags
    have hrqBare : Bare G r q := by
      by_contra he
      simp [rq, he] at hFlags
    have hrsBare : Bare G r s := by
      by_contra he
      simp [rs, he] at hFlags
    exact rank_twelve_no_eight_nine_a_two_p_two_d_square_impossible c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs hpqBare hpsBare hrqBare hrsBare
  have hCensus := two_p_two_d_saturated_neighborhoods B Nq Ns pq ps rq rs f hpq hps hrq hrs hf
    hTriangleQ hTriangleS hBcount hQcount hScount hNqSub hNsSub hNotSquare
  obtain ⟨hEdgeCount, ⟨a, haNq, haNs⟩, hCover⟩ := hCensus
  have haA := (mem_filter.mp haNq).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have haq := hSym q a (mem_filter.mp haNq).2
  have has := hSym s a (mem_filter.mp haNs).2
  have hEdges : 2 ≤ bareContacts G {q,s} p + bareContacts G {q,s} r := by
    by_cases hpqBare : Bare G p q <;> by_cases hpsBare : Bare G p s <;>
      by_cases hrqBare : Bare G r q <;> by_cases hrsBare : Bare G r s <;>
      simp [bareContacts, filter_insert, filter_singleton, hqs, pq, ps, rq, rs,
        hpqBare, hpsBare, hrqBare, hrsBare] at hEdgeCount ⊢ <;> omega
  have hRestEq : (B.filter (fun x => ¬ Bare G q x ∧ ¬ Bare G s x)) = B \ (Nq ∪ Ns) := by
    ext x
    simp only [Nq, Ns, B, mem_filter, mem_sdiff, mem_union]
    tauto
  have hRest : (B.filter (fun x => ¬ Bare G q x ∧ ¬ Bare G s x)).card ≤ 1 := by
    rw [hRestEq]
    exact hCover
  exact rank_twelve_no_eight_nine_a_two_d_common_terminal_impossible c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs haH haType.1 haType.2 haq has hEdges hRest

#print axioms rank_twelve_no_eight_nine_a_no_two_p_two_d
end Erdos151.Order67
