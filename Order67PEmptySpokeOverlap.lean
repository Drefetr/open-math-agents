import Order67ThirteenHighThirteenPEmptyCounting

/-! Finite allocation behind the discarded-spoke overlap inequality. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset

/-- Assign each common high to a discarded spoke. If that spoke has capacity
one plus its excess, the common highs and retained spokes fit in the original
spoke set plus the total excess. -/
theorem discarded_spoke_allocation_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (common : Finset A) (spokes retained : Finset B) (witness : A → B)
    (excess : B → ℕ) (hRetained : retained ⊆ spokes)
    (hWitness : ∀ x ∈ common, witness x ∈ spokes \ retained)
    (hCapacity : ∀ y ∈ spokes \ retained,
      (common.filter fun x => witness x = y).card ≤ 1 + excess y) :
    common.card + retained.card ≤ spokes.card + ∑ y ∈ spokes, excess y := by
  classical
  let lost := spokes \ retained
  have hCount : common.card = ∑ y ∈ lost, (common.filter fun x => witness x = y).card :=
    card_eq_sum_card_fiberwise hWitness
  have hCap : common.card ≤ lost.card + ∑ y ∈ lost, excess y := by
    rw [hCount]
    have h := sum_le_sum hCapacity
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa using h
  have hPart := card_sdiff_add_card_inter spokes retained
  rw [inter_eq_right.mpr hRetained] at hPart
  change lost.card + retained.card = spokes.card at hPart
  have hExcess : (∑ y ∈ lost, excess y) ≤ ∑ y ∈ spokes, excess y :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  omega

open Classical in
/-- A source contact reserves one place in each discarded spoke's bare row;
all assigned common highs consume the remaining places. -/
theorem discarded_spoke_fibre_capacity {n : ℕ} {G : SimpleGraph (Fin n)}
    {I common C retained : Finset (Fin n)} {u : Fin n} (witness : Fin n → Fin n)
    (huI : u ∈ I) (hCommon : common ⊆ I.erase u)
    (hCentre : ∀ y ∈ C, Bare G y u)
    (hContact : ∀ x ∈ common, Bare G (witness x) x) :
    ∀ y ∈ C \ retained,
      (common.filter fun x => witness x = y).card ≤ 1 + (bareContacts G I y - 2) := by
  intro y hy
  let N := I.filter (Bare G y)
  have huN : u ∈ N := mem_filter.mpr ⟨huI, hCentre y (mem_sdiff.mp hy).1⟩
  have hSub : (common.filter fun x => witness x = y) ⊆ N.erase u := by
    intro x hx
    have hxCommon := (mem_filter.mp hx).1
    have hxu := hCommon hxCommon
    have hbare := hContact x hxCommon
    rw [(mem_filter.mp hx).2] at hbare
    exact mem_erase.mpr ⟨(mem_erase.mp hxu).1,
      mem_filter.mpr ⟨(mem_erase.mp hxu).2, hbare⟩⟩
  have hc := card_le_card hSub
  rw [card_erase_of_mem huN] at hc
  change (common.filter fun x => witness x = y).card ≤ 1 + (N.card - 2)
  have hpos : 1 ≤ N.card := card_pos.mpr ⟨u, huN⟩
  omega

open Classical in
/-- The overlap inequality after constructing a bare-contact witness for each
common selected high other than the centre. -/
theorem discarded_spoke_overlap_of_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    {I J U C : Finset (Fin n)} {u : Fin n} (witness : Fin n → Fin n)
    (huI : u ∈ I) (huU : u ∈ U) (huJ : u ∉ J)
    (hCentre : ∀ y ∈ C, Bare G y u)
    (hWitness : ∀ x ∈ (I ∩ U) ∩ (J ∩ U), witness x ∈ C \ (C ∩ J))
    (hContact : ∀ x ∈ (I ∩ U) ∩ (J ∩ U), Bare G (witness x) x) :
    (I ∩ U).card + (J ∩ U).card + (C ∩ J).card ≤
      U.card + C.card + ∑ y ∈ C, (bareContacts G I y - 2) := by
  let common := (I ∩ U) ∩ (J ∩ U)
  have hCommon : common ⊆ I.erase u := by
    intro x hx
    have hxI := (mem_inter.mp (mem_inter.mp hx).1).1
    have hxJ := (mem_inter.mp (mem_inter.mp hx).2).1
    exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ), hxI⟩
  have hCap := discarded_spoke_fibre_capacity (retained := C ∩ J) witness huI hCommon hCentre hContact
  have hAlloc := discarded_spoke_allocation_bound common C (C ∩ J) witness
    (fun y => bareContacts G I y - 2) inter_subset_left hWitness hCap
  have hUnion : (I ∩ U) ∪ (J ∩ U) ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_inter.mp hx).2
    · exact (mem_inter.mp hx).2
  have hUnionCard := card_le_card hUnion
  have hCard := card_union_add_card_inter (I ∩ U) (J ∩ U)
  change ((I ∩ U) ∪ (J ∩ U)).card + common.card =
    (I ∩ U).card + (J ∩ U).card at hCard
  omega

open Classical in
/-- The empty-P overlap inequality, conditional only on low purity of U. -/
theorem noP_overlap_of_low_purity
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ w ∉ H, bareDegree G w ≤ 5)
    (hSpokes : ∀ w ∈ H, Erdos151.Order67.ElevenHighThirteen.spokes G H w ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : Erdos151.Order67.TwelveHighUpper.eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hJ : G.IsIndepSet J)
    (huH : u ∈ H) (hu8 : Erdos151.Order67.ElevenHighThirteen.spokes G H u = 8)
    (huI : u ∈ I) (huJ : u ∉ J) (hvH : v ∈ H) (hvJ : v ∈ J)
    (huv : Bare G u v)
    (hPure : ∀ x ∈ H, Erdos151.Order67.ElevenHighThirteen.spokes G H x = 8 →
      ∀ y ∉ H, G.Adj x y → Bare G x y) :
    let U := H.filter fun x => Erdos151.Order67.ElevenHighThirteen.spokes G H x = 8
    let C := (Erdos151.Order67.ElevenHighThirteen.lows H).filter (Bare G u)
    (I ∩ U).card + (J ∩ U).card + (C ∩ J).card ≤
      U.card + 8 + ∑ y ∈ C, (bareContacts G I y - 2) := by
  classical
  let U := H.filter fun x => Erdos151.Order67.ElevenHighThirteen.spokes G H x = 8
  let C := (Erdos151.Order67.ElevenHighThirteen.lows H).filter (Bare G u)
  let K := (I ∩ U) ∩ (J ∩ U)
  have hCcard : C.card = 8 := by
    simpa [C, Erdos151.Order67.ElevenHighThirteen.spokes,
      Erdos151.Order67.ElevenHighThirteen.lows, bareContacts] using hu8
  have hCentre : ∀ y ∈ C, Bare G y u := by
    intro y hy
    have h := (mem_filter.mp hy).2
    exact ⟨h.1.symm, fun ⟨z, hyz, huz⟩ => h.2 ⟨z, huz, hyz⟩⟩
  have hvMiss : ∀ y ∈ C, ¬ G.Adj v y := by
    intro y hy hvy
    exact (mem_filter.mp hy).2.2 ⟨v, huv.1.symm, hvy⟩
  have hFind : ∀ x ∈ K, ∃ y ∈ C \ (C ∩ J), Bare G y x := by
    intro x hx
    have hxI := (mem_inter.mp (mem_inter.mp hx).1).1
    have hxU := (mem_inter.mp (mem_inter.mp hx).1).2
    have hxJ := (mem_inter.mp (mem_inter.mp hx).2).1
    have hxH := (mem_filter.mp hxU).1
    have hx8 := (mem_filter.mp hxU).2
    have hxv : x ≠ v := by
      intro e
      subst x
      exact hI huI hxI huv.1.ne huv.1
    have hxu : x ≠ u := by
      intro e
      exact huJ (e ▸ hxJ)
    have hHit : ∃ y ∈ C, G.Adj x y := by
      by_contra hMiss
      have hMiss' : ∀ y ∈ C, ¬ G.Adj x y := by simpa using hMiss
      have hClique := noP_highs_missing_eight_low_spokes_form_clique
        hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
      have hxM : x ∈ H.filter (fun z => z ≠ u ∧ ∀ y ∈ C, ¬ G.Adj z y) :=
        mem_filter.mpr ⟨hxH, hxu, hMiss'⟩
      have hvM : v ∈ H.filter (fun z => z ≠ u ∧ ∀ y ∈ C, ¬ G.Adj z y) :=
        mem_filter.mpr ⟨hvH, huv.1.ne.symm, hvMiss⟩
      exact hJ hxJ hvJ hxv (hClique x hxM v hvM hxv)
    obtain ⟨y, hyC, hxy⟩ := hHit
    have hyH : y ∉ H := (mem_sdiff.mp (mem_filter.mp hyC).1).2
    have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.ne hxy
    have hb := hPure x hxH hx8 y hyH hxy
    exact ⟨y, mem_sdiff.mpr ⟨hyC, fun h => hyJ (mem_inter.mp h).2⟩,
      ⟨hb.1.symm, fun ⟨z, hyz, hxz⟩ => hb.2 ⟨z, hxz, hyz⟩⟩⟩
  let witness (x : Fin 67) := if hx : x ∈ K then Classical.choose (hFind x hx) else 0
  have hw (x : Fin 67) (hx : x ∈ K) := Classical.choose_spec (hFind x hx)
  have hW : ∀ x ∈ K, witness x ∈ C \ (C ∩ J) := by
    intro x hx
    simpa [witness, hx] using (hw x hx).1
  have hContact : ∀ x ∈ K, Bare G (witness x) x := by
    intro x hx
    simpa [witness, hx] using (hw x hx).2
  have hBound := discarded_spoke_overlap_of_witness witness huI
    (mem_filter.mpr ⟨huH, hu8⟩ : u ∈ U) huJ hCentre hW hContact
  rw [hCcard] at hBound
  exact hBound

open Classical in
/-- An eight-spoke high has low purity when low independent sets have size at most eight. -/
theorem eight_spoke_low_purity_of_low_independence
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hLowInd : ∀ S : Finset (Fin 67), S ⊆ Erdos151.Order67.ElevenHighThirteen.lows H →
      G.IsIndepSet S → S.card ≤ 8)
    {x y : Fin 67} (hx8 : Erdos151.Order67.ElevenHighThirteen.spokes G H x = 8)
    (hyH : y ∉ H) (hxy : G.Adj x y) : Bare G x y := by
  classical
  by_contra hNot
  let C := (Erdos151.Order67.ElevenHighThirteen.lows H).filter (Bare G x)
  have hCcard : C.card = 8 := by
    simpa [C, Erdos151.Order67.ElevenHighThirteen.spokes,
      Erdos151.Order67.ElevenHighThirteen.lows, bareContacts] using hx8
  have hyC : y ∉ C := fun hy => hNot (mem_filter.mp hy).2
  have hCind : G.IsIndepSet C := by
    simpa [C] using bareNeighbors_independent G (Erdos151.Order67.ElevenHighThirteen.lows H) x
  have hyMiss : ∀ z ∈ C, ¬ G.Adj y z := by
    intro z hz hyz
    exact (mem_filter.mp hz).2.2 ⟨y, hxy.symm, hyz⟩
  have hInd : G.IsIndepSet (insert y C : Finset (Fin 67)) := indep_insert_of_misses hCind hyMiss
  have hSub : insert y C ⊆ Erdos151.Order67.ElevenHighThirteen.lows H := by
    apply insert_subset
    · exact mem_sdiff.mpr ⟨mem_univ _, hyH⟩
    · exact filter_subset _ _
  have hCard : (insert y C).card = 9 := by rw [card_insert_of_notMem hyC, hCcard]
  have h := hLowInd _ hSub hInd
  omega

#print axioms eight_spoke_low_purity_of_low_independence
#print axioms noP_overlap_of_low_purity
#print axioms discarded_spoke_overlap_of_witness
#print axioms discarded_spoke_fibre_capacity
#print axioms discarded_spoke_allocation_bound
end Erdos151.Order67.ThirteenHighThirteen
