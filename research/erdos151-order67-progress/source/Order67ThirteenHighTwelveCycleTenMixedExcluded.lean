import Order67ThirteenHighTwelveCycleTenPairedSupports
import Order67ThirteenHighTwelveCycleTenSingleEight
import Order67ThirteenHighTwelveMarkedPrivateFloor

/-! Exclude the spanning ten-cycle on the physical unmarked highs, including mixed grades. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_two_regular_cycle_ten_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    let M := H.filter fun j => spokes G H j = 8
    M.card = 3 → (∀ j ∈ H, spokes G H j ≠ 8 → bareContacts G H j = 2) →
    ∀ f : Fin 10 ↪ Fin 67, univ.image f = H \ M →
    (∀ i j, cycle10Adj i j → G.Adj (f i) (f j)) → False := by
  intro H M hm hTwo f hImage hEdges
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  obtain ⟨hGrade,⟨z,hzH,hz6,hz8⟩⟩ := rank_twelve_original_two_regular_grades_eight_nine hG hc hn ha hm hTwo
  have hzOff : z ∉ M := by
    intro hj
    have h8 := (mem_filter.mp hj).2
    rw [hz6] at h8
    exact (by decide : (6 : Nat) ≠ 8) h8
  have hzU : z ∈ H \ M := mem_sdiff.mpr ⟨hzH,hzOff⟩
  by_cases hSingle : ∀ j ∈ H \ M, j ≠ z → bareDegree G j = 9
  · exact rank_twelve_original_cycle_ten_not_single_eight hG hc hn ha hm hTwo f hImage hEdges z hzU hz8 hSingle
  push_neg at hSingle
  obtain ⟨z',hz'U,hzz,hz'not⟩ := hSingle
  obtain ⟨hz'H,hz'Off⟩ := mem_sdiff.mp hz'U
  have hz'6 : spokes G H z' = 6 := by
    have hg := hGrade z' hz'H
    have h2 := hTwo z' hz'H (fun h8 => hz'Off (mem_filter.mpr ⟨hz'H,h8⟩))
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z'
    omega
  have hCap (j : Fin 67) (hj : j ∈ H) := (hGrade j hj).2
  have hGet (j : Fin 67) (hj : j ∈ H) (hb : bareDegree G j = 9) : Nonempty (RegularCycleSupport G H M j) :=
    exists_regular_cycle_support ctx hH ha h hm hCap hTwo hj hb
  have hOff (j : Fin 67) (hb : bareDegree G j = 9) : j ∉ M := fun hj =>
    (by omega : bareDegree G j ≠ 8) (marked_grade h j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hCover : H ⊆ M ∪ univ.image f := by
    rw [hImage]
    intro j hj
    by_cases hmj : j ∈ M
    · exact mem_union_left _ hmj
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hmj⟩)
  have hDis : Disjoint M (univ.image f) := by rw [hImage]; exact disjoint_sdiff
  have hUnique {a b : Fin 67} (A : RegularCycleSupport G H M a) (B : RegularCycleSupport G H M b)
      (j : Fin 67) (hj : j ∈ H \ M) (hA : j ∉ A.S) (hB : j ∉ B.S) : A.S = B.S :=
    cycle_ten_actual_high_support_missing_vertex_unique G f f.injective hEdges M A.S B.S hm hDis A.marks B.marks
      (A.sub.trans hCover) (B.sub.trans hCover) A.card B.card A.indep B.indep j (hImage ▸ hj) hA hB
  obtain ⟨x,hxH,_,_,_,_,hxGrade,_⟩ := original_positive_marks_independent_large_pair hG hc hn ha (show 1 ≤ M.card by omega)
  obtain ⟨A⟩ := hGet x hxH ((hCap x hxH).antisymm hxGrade)
  obtain ⟨y,hy⟩ := card_pos.mp ((by decide : 0 < 4).trans_le A.nines)
  obtain ⟨hyA,hy9⟩ := mem_filter.mp hy
  obtain ⟨B⟩ := hGet y (A.sub hyA) hy9
  have hDifferent : A.S ≠ B.S := fun he => B.omits (he ▸ hyA)
  have hUnion : A.S ∪ B.S = H := by
    apply Subset.antisymm (union_subset A.sub B.sub)
    intro j hj
    by_cases hA : j ∈ A.S
    · exact mem_union_left _ hA
    have hjU : j ∈ H \ M := mem_sdiff.mpr ⟨hj,fun hmj => hA (A.marks hmj)⟩
    exact mem_union_right _ (by by_contra hB; exact hDifferent (hUnique A B j hjU hA hB))
  have hInter : A.S ∩ B.S = M := by
    have hSubset : M ⊆ A.S ∩ B.S := by
      intro j hj
      exact mem_inter.mpr ⟨A.marks hj,B.marks hj⟩
    apply (eq_of_subset_of_card_le hSubset ?_).symm
    have he := card_union_add_card_inter A.S B.S
    rw [hUnion,hH,A.card,B.card] at he
    omega
  have hBoth {a b : Fin 67} (P : RegularCycleSupport G H M a) (Q : RegularCycleSupport G H M b)
      (hU : P.S ∪ Q.S = H) : ∃ j ∈ P.S, spokes G H j = 6 := by
    by_contra! hNo
    have hmem (j : Fin 67) (hj : j ∈ H) (hc6 : spokes G H j = 6) : j ∈ Q.S :=
      (mem_union.mp (hU.symm ▸ hj)).resolve_left (fun hh => hNo j hh hc6)
    have hp : ({z',z} : Finset (Fin 67)) ⊆ Q.S.filter (fun j => spokes G H j = 6) :=
      insert_subset (mem_filter.mpr ⟨hmem z' hz'H hz'6,hz'6⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hmem z hzH hz6,hz6⟩))
    have hPair := card_le_card hp
    simp [hzz] at hPair
    have := Q.sixCount
    omega
  have hA6 := hBoth A B hUnion
  have hB6 := hBoth B A ((union_comm _ _).trans hUnion)
  let p (j : Fin 67) := (highBarePrivateFiber G H j).card
  have hFour (j : Fin 67) (hj : j ∈ H) (hb : bareDegree G j = 9) : 4 ≤ p j := by
    obtain ⟨C⟩ := hGet j hj hb
    have hu := mem_sdiff.mpr ⟨hj,hOff j hb⟩
    by_cases hjA : j ∈ A.S
    · have hjB : j ∉ B.S := fun hjB => hOff j hb (hInter ▸ mem_inter.mpr ⟨hjA,hjB⟩)
      have eq := hUnique B C j hu hjB C.omits
      exact (C.charge (eq ▸ hB6)).1
    · have eq := hUnique A C j hu hjA C.omits
      exact (C.charge (eq ▸ hA6)).1
  let N := A.S.filter fun j => bareDegree G j = 9
  let O := B.S.filter fun j => bareDegree G j = 9
  have hNdis : Disjoint M N := disjoint_left.mpr (fun j hj hN => hOff j (mem_filter.mp hN).2 hj)
  have hN : M ∪ N ⊆ A.S := union_subset A.marks (filter_subset _ _)
  have hO : O ⊆ H \ A.S := by
    intro j hj
    obtain ⟨hjB,hb⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨B.sub hjB,fun hjA => hOff j hb (hInter ▸ mem_inter.mpr ⟨hjA,hjB⟩)⟩
  have hSumM := sum_le_sum (s := M) (fun j hj => few_marks_grade_nine_private_low ctx hH ha h hCap hm.le
    (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hSumN := sum_le_sum (s := N) (fun j hj => hFour j (A.sub (mem_filter.mp hj).1) (mem_filter.mp hj).2)
  have hSumO := sum_le_sum (s := O) (fun j hj => hFour j (B.sub (mem_filter.mp hj).1) (mem_filter.mp hj).2)
  simp only [sum_const,smul_eq_mul,mul_one] at hSumM hSumN hSumO
  have hInside := sum_le_sum_of_subset_of_nonneg (f := p) hN (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hNdis] at hInside
  have hOutside := sum_le_sum_of_subset_of_nonneg (f := p) hO (fun _ _ _ => Nat.zero_le _)
  have hBound := (A.charge hA6).2
  change (∑ j ∈ A.S,p j) + 2*(∑ j ∈ H \ A.S,p j) ≤ 50 at hBound
  change M.card ≤ ∑ j ∈ M,p j at hSumM
  have hNc : 4 ≤ N.card := A.nines
  have hOc : 4 ≤ O.card := B.nines
  omega

#print axioms rank_twelve_original_two_regular_cycle_ten_impossible
end Erdos151.Order67.AfterIsolation
