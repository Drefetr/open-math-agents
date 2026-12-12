import Order67ThirteenHighTenJointCounts
import Order67ThirteenHighTwelveElevenTwoLeaves
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! A bare eight-row cannot be ordinary-local in an order-67 graph without a safe fourteen. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open RankTenJoint (ordinaryExcess purity ordinary_local_degree_sum)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem bare_grade_eight_row_not_ordinary_local
    (hG : G.CliqueFree 4) (hNo14 : ∀ I, Safe G I → I.card ≤ 13)
    (p : Fin 67) (hp8 : bareDegree G p = 8) :
    ¬ OrdinaryLocal G (bareRow G p) := by
  intro hLocal
  let A := bareRow G p
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hAcard : A.card = 8 := by change (bareRow G p).card = 8; rw [TwelveHighUpper.bare_row_card,hp8]
  have hpA : p ∉ A := fun hpA => (mem_filter.mp hpA).2.1.ne rfl
  have hpBare : bareContacts G A p = 8 := by
    change (A.filter (Bare G p)).card = 8
    have hh : A.filter (Bare G p) = A := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [hh,hAcard]
  have hpOrd : 8 ≤ ordinaryContacts G A p := by
    have hh : bareContacts G A p ≤ ordinaryContacts G A p :=
      card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
    omega
  have hpOut : p ∈ (univ : Finset (Fin 67)) \ A := mem_sdiff.mpr ⟨mem_univ _,hpA⟩
  have hEx := single_le_sum (s := (univ : Finset (Fin 67)) \ A)
    (f := fun z => ordinaryContacts G A z - 2) (fun _ _ => Nat.zero_le _) hpOut
  change ordinaryContacts G A p - 2 ≤ ordinaryExcess G A at hEx
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hS,hSafe⟩ => by have hh := hNo14 S hSafe; omega
  have hDegree (z : Fin 67) (_ : z ∈ A) : G.degree z ≤ 13 :=
    degree_le_thirteen_of_no_safe_fourteen hG hNoSafe z
  have hSum := sum_le_sum hDegree
  have hConst : (∑ _z ∈ A, (13 : ℕ)) = 104 := by simp [hAcard]
  rw [hConst] at hSum
  have hLedger := ordinary_local_degree_sum hG hAind hLocal
  omega

#print axioms bare_grade_eight_row_not_ordinary_local
end Erdos151.Order67.AfterIsolation

/- The (8,7) leaf probe is forced to a saturated local nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open LocalEndpoint (Endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x p : Fin 67}

theorem three_marks_eleven_two_leaf_probe_local_nine
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hxH : x ∈ H) (hx11 : bareDegree G x = 11) (hx2 : spokes G H x = 2)
    (hp : p ∈ bareRow G x ∩ H) (hp8 : bareDegree G p = 8) (hp7 : spokes G H p = 7)
    (e : Endpoint G H (bareRow G p)) :
    x ∈ e.J ∧ e.J.card = 9 ∧ e.width = 3 ∧ e.markCount = 2 ∧
      e.totalContacts p = 7 ∧ e.raw = 57 ∧ e.lowExcess = 0 ∧
      e.J ∩ H = insert x (e.J ∩ e.marks) := by
  have hGeom := three_marks_eleven_two_high_geometry ctx hH h hm hxH hx11 hx2
  have hxJ := three_marks_eleven_two_leaf_probe_retains_eleven ctx hH hAlpha h hm hxH hx11 hx2 hp hp8 hp7 e
  have hpH := (mem_inter.mp hp).2
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hpO : p ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow p
    omega)
  have hN9 : 9 ≤ e.J.card := by
    by_contra hN
    have hStep : e.steps = 0 := by omega
    have hKeep : bareRow G p ⊆ e.J := by
      have hh := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
      have hz : (bareRow G p \ e.J).card = 0 := by omega
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    have hAcard : (bareRow G p).card = 8 := by rw [TwelveHighUpper.bare_row_card,hp8]
    have hEq : bareRow G p = e.J := eq_of_subset_of_card_le hKeep (by omega)
    have hLocal : OrdinaryLocal G (bareRow G p) := by
      rw [hEq]
      exact e.isLocal
    exact bare_grade_eight_row_not_ordinary_local ctx.fourFree ctx.no14 p hp8 hLocal
  have hMarks0 : (bareRow G p ∩ e.marks).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyRow := (mem_inter.mp hy).1
    have hyM := (mem_inter.mp hy).2
    have hpy := (mem_filter.mp hyRow).2
    exact (h.1 y (mem_filter.mp hyM).1 (mem_filter.mp hyM).2).1 p hpH hpy.1.symm
  have hMarkGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  change e.markCount + ((bareRow G p ∩ e.marks) \ e.J).card ≤
    (bareRow G p ∩ e.marks).card + 2 * e.steps at hMarkGrowth
  have hMarks : e.marks.card = 3 := hm
  have hMarkCap : e.markCount ≤ 3 := by
    have hh := card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)
    change e.markCount ≤ e.marks.card at hh
    omega
  have hxM : x ∉ e.marks := by
    intro hxM
    have hh := (mem_filter.mp hxM).2
    omega
  have hS : e.J ∩ H = insert x (e.J ∩ e.marks) := by
    ext y
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨hyJ,hyH⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · have hy8 : spokes G H y = 8 := by
          by_contra hy8
          have hyM : y ∉ H.filter (fun z => spokes G H z = 8) := by simp [hy8]
          have hyU : y ∈ (H \ (H.filter fun z => spokes G H z = 8)).erase x :=
            mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyM⟩⟩
          have hyOld : y ∈ bareRow G x ∩ H := hGeom.1.symm ▸ hyU
          have hxy := (mem_filter.mp (mem_inter.mp hyOld).1).2
          exact e.independent hxJ hyJ hxy.1.ne hxy.1
        exact Or.inr ⟨hyJ,mem_filter.mpr ⟨hyH,hy8⟩⟩
    · rintro (rfl | ⟨hyJ,hyM⟩)
      · exact ⟨hxJ,hxH⟩
      · exact ⟨hyJ,(mem_filter.mp hyM).1⟩
  have hxNotSelMarks : x ∉ e.J ∩ e.marks := fun hxM' => hxM (mem_inter.mp hxM').2
  have hMarkSum : (∑ y ∈ e.J ∩ e.marks, bareDegree G y) = 8 * e.markCount := by
    calc
      _ = ∑ _y ∈ e.J ∩ e.marks, (8 : ℕ) :=
        sum_congr rfl (by intro y hy; exact marked_grade h y (mem_filter.mp (mem_inter.mp hy).2).1 (mem_filter.mp (mem_inter.mp hy).2).2)
      _ = 8 * e.markCount := by simp [Endpoint.markCount,Nat.mul_comm]
  have hHighSum : (∑ y ∈ e.J ∩ H, bareDegree G y) = 11 + 8 * e.markCount := by
    rw [hS,sum_insert hxNotSelMarks,hx11,hMarkSum]
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hW : e.width = 1 + e.markCount := by
    change (e.J ∩ H).card = 1 + e.markCount
    rw [hS,card_insert_of_notMem hxNotSelMarks]
    change e.markCount + 1 = 1 + e.markCount
    omega
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5 * (e.J \ H).card + ∑ y ∈ e.J ∩ H, bareDegree G y at hRaw
  rw [hHighSum] at hRaw
  have hRoot := e.raw_root_floor ctx hpH hpO
  have hFloor := e.floor_cases hN9 hAlpha
  have hSat : e.J.card = 9 ∧ e.width = 3 ∧ e.markCount = 2 ∧
      e.totalContacts p = 7 ∧ e.raw = 57 ∧ e.lowExcess = 0 := by
    rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  exact ⟨hxJ,hSat.1,hSat.2.1,hSat.2.2.1,hSat.2.2.2.1,hSat.2.2.2.2.1,hSat.2.2.2.2.2,hS⟩

#print axioms three_marks_eleven_two_leaf_probe_local_nine
end Erdos151.Order67.AfterIsolation

/- A local nine with three low-degree pure anchors and a seven-contact outsider is impossible. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open RankTenJoint (ordinaryExcess purity ordinary_local_degree_sum)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem local_nine_three_pure_anchors_seven_contact_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ I, Safe G I → I.card ≤ 13)
    (J M : Finset (Fin 67)) (x p : Fin 67)
    (hInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ : J.card = 9)
    (hxJ : x ∈ J) (hpJ : p ∉ J) (hMsub : M ⊆ J) (hxM : x ∉ M) (hM : M.card = 2)
    (hxPure : PureAt G x) (hxDegree : G.degree x = 11)
    (hMPure : ∀ z ∈ M, PureAt G z) (hMDegree : ∀ z ∈ M, G.degree z = 8)
    (hpBare : 7 ≤ bareContacts G J p) : False := by
  let P := insert x M
  have hPsub : P ⊆ J := insert_subset hxJ hMsub
  have hPcard : P.card = 3 := by
    change (insert x M).card = 3
    rw [card_insert_of_notMem hxM,hM]
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hS,hSafe⟩ => by have hh := hNo14 S hSafe; omega
  have hPsum : (∑ z ∈ P, G.degree z) = 27 := by
    change (∑ z ∈ insert x M, G.degree z) = 27
    rw [sum_insert hxM,hxDegree]
    have hh : (∑ z ∈ M, G.degree z) = 16 := by
      calc
        _ = ∑ _z ∈ M, (8 : ℕ) := sum_congr rfl hMDegree
        _ = 16 := by simp [hM]
    omega
  have hRestCard : (J \ P).card = 6 := by rw [card_sdiff_of_subset hPsub,hJ,hPcard]
  have hRest := sum_le_sum (s := J \ P) (fun z _ =>
    degree_le_thirteen_of_no_safe_fourteen hG hNoSafe z)
  have hRestConst : (∑ _z ∈ J \ P, (13 : ℕ)) = 78 := by simp [hRestCard]
  rw [hRestConst] at hRest
  have hPart := sum_sdiff (f := fun z => G.degree z) hPsub
  have hDegree : (∑ z ∈ J, G.degree z) ≤ 105 := by omega
  have hPureEach (z : Fin 67) (hz : z ∈ P) : PureAt G z := by
    rcases mem_insert.mp hz with rfl | hzM
    · exact hxPure
    · exact hMPure z hzM
  have hPureP : (∑ z ∈ P, purity G z) = 3 := by
    calc
      _ = ∑ _z ∈ P, (1 : ℕ) := sum_congr rfl (by intro z hz; simp [purity,hPureEach z hz])
      _ = 3 := by simp [hPcard]
  have hPureLe := sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.zero_le _)
    (f := purity G)
  have hPure : 3 ≤ ∑ z ∈ J, purity G z := by omega
  have hpOrd : 7 ≤ ordinaryContacts G J p := by
    have hh : bareContacts G J p ≤ ordinaryContacts G J p :=
      card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
    omega
  have hpOut : p ∈ (univ : Finset (Fin 67)) \ J := mem_sdiff.mpr ⟨mem_univ _,hpJ⟩
  have hEx := single_le_sum (s := (univ : Finset (Fin 67)) \ J)
    (f := fun z => ordinaryContacts G J z - 2) (fun _ _ => Nat.zero_le _) hpOut
  change ordinaryContacts G J p - 2 ≤ ordinaryExcess G J at hEx
  have hLedger := ordinary_local_degree_sum hG hInd hLocal
  omega

#print axioms local_nine_three_pure_anchors_seven_contact_impossible
end Erdos151.Order67.AfterIsolation

/- Three isolated marks exclude an (11,2) high. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (exists_endpoint)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_no_eleven_two
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hxH : x ∈ H) (hx11 : bareDegree G x = 11) (hx2 : spokes G H x = 2) : False := by
  obtain ⟨p,hp,hp8,hp7⟩ := three_marks_eleven_two_has_eight_seven_leaf ctx hH hAlpha h hm hxH hx11 hx2
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent p)
  have hSat := three_marks_eleven_two_leaf_probe_local_nine ctx hH hAlpha h hm hxH hx11 hx2 hp hp8 hp7 e
  obtain ⟨hxJ,hn,_,hk,hContact,_,_,_⟩ := hSat
  let M := e.J ∩ e.marks
  have hMsub : M ⊆ e.J := inter_subset_left
  have hMcard : M.card = 2 := hk
  have hxM : x ∉ M := by
    intro hxM
    have hx8 := (mem_filter.mp (mem_inter.mp hxM).2).2
    omega
  have hmLower : 2 < 2 * (H.filter (fun z => spokes G H z = 8)).card + spokes G H x := by omega
  have hxPure : PureAt G x :=
    (grade_eleven_spokes_and_purity ctx hH hAlpha h hxH hx11).2 hmLower
  have hPureDegree (z : Fin 67) (hzPure : PureAt G z) : G.degree z = bareDegree G z := by
    have he : G.neighborFinset z = bareRow G z := by
      ext v
      simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
      exact ⟨hzPure v,fun hv => hv.1⟩
    rw [← G.card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card]
  have hxDegree : G.degree x = 11 := by
    rw [hPureDegree x hxPure,hx11]
  have hMPure (z : Fin 67) (hzM : z ∈ M) : PureAt G z := by
    have hzM' := (mem_inter.mp hzM).2
    have hzH := (mem_filter.mp hzM').1
    have hz8 := (mem_filter.mp hzM').2
    intro v hzv
    by_cases hvH : v ∈ H
    · exact ((h.1 z hzH hz8).1 v hvH hzv).elim
    · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hz8 hvH hzv
  have hMDegree (z : Fin 67) (hzM : z ∈ M) : G.degree z = 8 := by
    have hzM' := (mem_inter.mp hzM).2
    have hz8 := marked_grade h z (mem_filter.mp hzM').1 (mem_filter.mp hzM').2
    rw [hPureDegree z (hMPure z hzM),hz8]
  have hpJ : p ∉ e.J := by
    intro hpJ
    have hxp := (mem_filter.mp (mem_inter.mp hp).1).2
    exact e.independent hxJ hpJ hxp.1.ne hxp.1
  have hpBare : 7 ≤ bareContacts G e.J p := by
    change 7 ≤ e.totalContacts p
    omega
  exact local_nine_three_pure_anchors_seven_contact_impossible ctx.fourFree ctx.no14
    e.J M x p e.independent e.isLocal hn hxJ hpJ hMsub hxM hMcard
    hxPure hxDegree hMPure hMDegree hpBare

#print axioms three_marks_no_eleven_two
end Erdos151.Order67.AfterIsolation
