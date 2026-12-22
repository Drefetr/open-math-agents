import Order67ThirteenHighTwelveThreeMarkRootedGradeReplay
import Order67ThirteenHighTwelveHighMaximumMask
import Order67ThirteenHighTwelveUnmarkedWidthBudget

/-! A high with at least four bare high neighbours forces a surviving nine-core presentation of maximum degree four through seven. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem high_maximum_eligible_of_physical {outside : Array Nat} {m : Fin 512}
    (hd : 4≤pop13 m ∧ pop13 m≤7)
    (hc : ∀ i : Fin 13, pop13 (row (nineDirectRows outside m) i)≤pop13 m)
    (ht : ∀ i j : Fin 13, m.val.testBit i=true → m.val.testBit j=true →
      (row (nineDirectRows outside m) i).testBit j=false) :
    highMaximumEligible outside m = true := by
  have hno : anyBelow (fun i =>
      let r := row outside i
      let k := if m.val.testBit i then r ||| 4096 else r
      decide (pop13 m<pop13 k) || (m.val.testBit i && decide (r &&& m ≠ 0))) 9 = false := by
    apply anyBelow_eq_false 9
    intro i hi
    let v : Fin 13 := ⟨i,by omega⟩
    have hrow : row (nineDirectRows outside m) i = row outside i ||| (if m.val.testBit i then 4096 else 0) := by
      rw [nineDirectRows,row_ofFn _ v]
      simp [v,hi]
    have hdeg := hc v
    change pop13 (row (nineDirectRows outside m) i)≤pop13 m at hdeg
    rw [hrow] at hdeg
    by_cases hiM : m.val.testBit i = true
    · have hdis : row outside i &&& m.val = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        by_cases hj : j<9
        · by_cases hjM : m.val.testBit j = true
          · have h := ht v ⟨j,by omega⟩ hiM hjM
            change (row (nineDirectRows outside m) i).testBit j=false at h
            rw [hrow,if_pos hiM,Nat.testBit_or] at h
            have hz : (row outside i).testBit j=false := (Bool.or_eq_false_iff.mp h).1
            simp [hz]
          · simp [Bool.eq_false_iff.mpr hjM]
        · have hbit := Nat.testBit_lt_two_pow (m.isLt.trans_le
              (Nat.pow_le_pow_right (by decide : 0<2) (show 9≤j by omega)))
          simp [hbit]
      simp only [hiM,if_true] at hdeg ⊢
      simp [hdis,Nat.not_lt.mpr hdeg]
    · have hbit := Bool.eq_false_iff.mpr hiM
      simp [hbit] at hdeg ⊢
      exact hdeg
  unfold highMaximumEligible
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd,by rw [hno]; rfl⟩

theorem rank_twelve_original_four_or_more_neighbours_need_survivor {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 → (∃ y ∈ H, 4≤bareContacts G H y) →
    ∃ (k : Fin 1897) (m : Fin 512), highMaximumEligible (nineExpectedRows k) m = true ∧
      ∀ p, maxRootMarkReplay (nineExpectedRows k) m p=false := by
  intro H M h3 hv
  obtain ⟨k,m,e,hImg,hM,_,hD,hTri,hCase,hWindow⟩ := rank_twelve_original_three_mark_rooted_grade_replay hG hc hn ha h3
  let a := nineDirectRows (nineCoreRows k) m
  let d (i : Fin 13) := pop13 (row a i)
  change ∀ i : Fin 13, d i=bareContacts G H (e i) at hD
  change univ.map e = H at hImg
  obtain ⟨y,hy,hy7⟩ := hv
  obtain ⟨j,_,hj⟩ := mem_map.mp (hImg.symm ▸ hy)
  have hd7 : 4≤d j := by rw [hD,hj]; exact hy7
  have hm : 1≤M.card := by omega
  have hMax := (AfterIsolation.rank_twelve_original_unmarked_width_budget hG hc hn ha hm).2
  have hMem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hCap (i : Fin 13) : d i≤7 := by
    have hh := hMax (e i) (hMem i)
    have he := hD i
    change bareContacts G H (e i)+M.card≤10 at hh
    omega
  have hMaxRoot : 4≤d 12 ∧ ∀ i, d i≤d 12 := by
    rcases hCase with ⟨hs,_⟩ | ⟨hr,ht⟩
    · have hh : d j≤3 := hs j
      omega
    · exact ⟨hr,ht⟩
  have hRoot : row a 12=m.val := (congrArg (fun r => row r 12)
    (nine_direct_correct _ (nine_core_rows_bounded k) m.isLt)).trans (nine_cone_root_row _ m.isLt)
  have hB : (3584 : Nat).testBit (9 : Fin 13).val = true := by decide
  rw [hM] at hB
  have hM9 := (mem_filter.mp ((setWord_test _ (9 : Fin 13)).mp hB)).2
  have hI := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  have hG9 := AfterIsolation.marked_grade hI (e 9) (hMem 9) (mem_filter.mp hM9).2
  refine ⟨k,m,?_,?_⟩
  · have hval : pop13 m.val=d 12 := by change _=pop13 (row a 12); rw [hRoot]
    apply high_maximum_eligible_of_physical
    · exact ⟨hval.symm ▸ hMaxRoot.1,hval.symm ▸ hCap 12⟩
    · intro i
      rw [hval]
      exact hMaxRoot.2 i
    · exact hTri
  · intro p
    have hh := (hWindow (packedSteps 10 p) 9).2
    rw [hG9] at hh
    exact decide_eq_false (Nat.not_lt.mpr hh)

theorem rank_twelve_original_three_marks_subcubic_of_maximum_interval
    (hAll : highMaximumInterval 0 1897) {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 → ∀ y ∈ H, bareContacts G H y≤3 := by
  intro H M hm y hy
  by_contra! hbig
  obtain ⟨k,m,hel,hs⟩ := rank_twelve_original_four_or_more_neighbours_need_survivor hG hc hn ha hm ⟨y,hy,hbig⟩
  obtain ⟨p,hp⟩ := hAll k (Nat.zero_le _) k.isLt m hel
  have h := hs p
  simp [hp] at h

#print axioms high_maximum_eligible_of_physical
#print axioms rank_twelve_original_four_or_more_neighbours_need_survivor
#print axioms rank_twelve_original_three_marks_subcubic_of_maximum_interval
end Erdos151.Order67.RankTwelveSupport
