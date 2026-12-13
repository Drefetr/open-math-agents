import Order67Generalisation13RankTwelveExcluded

/-! Near equality forces saturation of the independent extension and a large repair set. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem physical_anchor_degree_budget (G : Graph) (A R S C : Finset (Fin 67))
    (hRS : Disjoint R S) (hRC : Disjoint R C) (hSC : Disjoint S C)
    (hMeet : ∀ x ∈ C, ∃ a ∈ A, G.Adj a x) :
    (∑ a ∈ A,(R.filter (G.Adj a)).card)+(∑ a ∈ A,(S.filter (G.Adj a)).card)+C.card≤∑ a∈A,G.degree a := by
  classical
  have hEach (a : Fin 67) (ha : a∈A) :
      (R.filter (G.Adj a)).card + (S.filter (G.Adj a)).card + (C.filter (G.Adj a)).card ≤ G.degree a := by
    have h₁ : Disjoint (R.filter (G.Adj a)) (S.filter (G.Adj a)) :=
      hRS.mono (filter_subset _ _) (filter_subset _ _)
    have h₂ : Disjoint (R.filter (G.Adj a) ∪ S.filter (G.Adj a)) (C.filter (G.Adj a)) :=
      disjoint_union_left.mpr ⟨hRC.mono (filter_subset _ _) (filter_subset _ _),
        hSC.mono (filter_subset _ _) (filter_subset _ _)⟩
    rw [←card_union_of_disjoint h₁,←card_union_of_disjoint h₂]
    apply le_trans (card_le_card (t := G.neighborFinset a) ?_)
    · exact (G.card_neighborFinset_eq_degree a).le
    · intro x hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have hCross : (∑ a ∈ A,(C.filter (G.Adj a)).card) = ∑ x ∈ C,(A.filter fun a => G.Adj a x).card := by
    simp only [card_filter]; exact sum_comm
  have hPay := sum_le_sum (s:=C) (f:=fun _ => 1) (g:=fun x => (A.filter fun a => G.Adj a x).card)
    (fun x hx => by
      obtain ⟨a,ha,hax⟩ := hMeet x hx
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hax⟩⟩)
  simp only [sum_const,smul_eq_mul,mul_one] at hPay
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,hCross] at hSum
  omega


theorem near_equality_accounts {d a r meet miss u o D b c e : Nat}
    (hd : 8≤d) (hd13 : d≤13) (ha : a+d≤13) (har : a≤r)
    (pool : 2*(r-a)≤D+u) (pay : D+o+meet≤b) (bd : b≤13*a)
    (priv : u ≤ o + (if a+d=13 then 0 else a))
    (groups : miss≤d*(14-d-a)) (defects : 2*(66-d)≤c+2*r+meet+miss)
    (tight : c+63≤12*d+e) (eps : e≤2) :
    a+d=13 ∧ d ≤ miss+e ∧ 13*a+d+o≤b+miss+u+e := by
  by_cases hs : a+d=13
  · rw [if_pos hs] at priv
    have eq : 14-d-a=1 := by omega
    rw [eq,mul_one] at groups
    omega
  · rw [if_neg hs] at priv
    interval_cases d <;> omega

theorem near_equality_private_pool (G : Graph) (v : Fin 67) (hG : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card≤13) (hd : 8≤G.degree v)
    (A : Finset (Fin 67)) (hAR : A⊆addableOutside G v) (ind : G.IsIndepSet A)
    (dom : ∀ x∈addableOutside G v \ A, ∃ a∈A, G.Adj a x)
    (priv : (∑ a∈A,((addableOutside G v \ A).filter fun x =>
      G.Adj a x ∧ (A.filter fun z => G.Adj z x).card=1).card) ≤
      (∑ a∈A,((G.neighborFinset v).filter (G.Adj a)).card) +
        (if A.card+(G.neighborFinset v).card=13 then 0 else A.card))

    {e : Nat} (tight : contacts G v+63≤12*G.degree v+e) (eps : e≤2) :
    let S := G.neighborFinset v
    let R := addableOutside G v
    let M := ((outside G v \ R).filter fun x => eligibleCount G v x=1).filter fun x => ∀ a∈A, ¬G.Adj a x
    A.card+G.degree v=13 ∧ G.degree v≤M.card+e ∧
    13*A.card≤(∑ a∈A,G.degree a)+e ∧ Safe G (S∪A) ∧
    (∀ x∈M, ∃ y∈S, Bare G y x ∧ Safe G (insert x (S.erase y))) := by
  classical
  let S := G.neighborFinset v
  let X := outside G v
  let R := addableOutside G v
  let C := (X \ R).filter fun x => eligibleCount G v x=1
  let M := C.filter fun x => ∀ a∈A, ¬G.Adj a x
  let K := C \ M
  have sD : S.card=G.degree v := G.card_neighborFinset_eq_degree v
  have xD : X.card=66-G.degree v := outside_card G v
  have safe : Safe G S := Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v
  have RS : R⊆X := filter_subset _ _
  have CS : C⊆X \ R := filter_subset _ _
  have MS : M⊆C := filter_subset _ _
  have KS : K⊆C := sdiff_subset
  have dSX : Disjoint S X := by
    refine disjoint_left.mpr (fun x hs hx => ?_)
    exact (mem_filter.mp hx).2.2 ((G.mem_neighborFinset _ _).mp hs)
  have Csub : C⊆X := CS.trans sdiff_subset
  have dRC : Disjoint R C := disjoint_left.mpr (fun x hr hc => (mem_sdiff.mp (CS hc)).2 hr)
  have add (a : Fin 67) (ha : a∈A) : Safe G (insert a S) := (mem_filter.mp (hAR ha)).2
  have dSA := dSX.mono_right (hAR.trans RS)
  have hUnion := cap _ (independent_addable_union safe ind add)
  rw [card_union_of_disjoint dSA] at hUnion
  have meet (x : Fin 67) (hx : x∈K) : ∃ a∈A, G.Adj a x := by
    by_contra! none
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨KS hx,none⟩)
  have miss (x : Fin 67) (hx : x∈M) (a : Fin 67) (ha : a∈A) : ¬G.Adj x a :=
    fun edge => (mem_filter.mp hx).2 a ha edge.symm
  have repair (x : Fin 67) (hx : x∈M) : ∃ y∈S, Bare G y x ∧ Safe G (insert x (S.erase y)) := by
    have hC := MS hx
    have xx := Csub hC
    apply single_eligible_contact_repairable_of_not_addable safe _ xx rfl (mem_filter.mp hC).2
    exact fun h => (mem_sdiff.mp (CS hC)).2 (mem_filter.mpr ⟨xx,h⟩)
  have groups := missed_group_count G S A M cap safe ind add dSA (dSX.mono_right (MS.trans Csub))
    (dRC.mono hAR MS) miss repair
  have hdeg (a : Fin 67) (_ : a∈A) : G.degree a≤13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG a)
  have pay := physical_anchor_degree_budget G A R S K ((dSX.mono_right RS).symm) (dRC.mono_right KS)
    (dSX.mono_right (KS.trans Csub)) meet
  have pool := pool_degree_defects G hAR ind dom
  have hOne (x : Fin 67) (hx : x∈C) : 1≤eligibleCount G v x := ((mem_filter.mp hx).2 : eligibleCount G v x=1).ge
  have two (x : Fin 67) (xx : x∈X) (nr : x∉R) (nc : x∉C) : 2≤eligibleCount G v x := by
    have n0 : eligibleCount G v x≠0 := fun h => nr (mem_filter.mpr ⟨xx,addable_of_zero_eligible safe xx h⟩)
    have n1 : eligibleCount G v x≠1 := fun h => nc (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,nr⟩,h⟩)
    omega
  have defect := contact_deficit_partition G v R C hOne two
  have cms := card_sdiff_add_card_eq_card MS
  change K.card+M.card=C.card at cms
  change 2*X.card≤contacts G v+2*R.card+C.card at defect
  rw [xD,←cms] at defect
  rw [sD] at hUnion priv groups

  have bd := sum_le_sum hdeg
  rw [sum_const,smul_eq_mul,mul_comm] at bd
  have h := near_equality_accounts hd (by have := cap S safe; omega) (by omega : A.card+G.degree v≤13)
    (card_le_card hAR) pool pay bd priv groups (by simpa only [R,Nat.add_assoc] using defect :
    2*(66-G.degree v)≤contacts G v+2*R.card+K.card+M.card) tight eps
  dsimp only [S,R] at h
  rw [if_pos h.1] at priv
  have hm : 14-G.degree v-A.card=1 := by omega
  rw [hm,mul_one] at groups
  refine ⟨h.1,h.2.1,?_,independent_addable_union safe ind add,repair⟩
  omega

#print axioms physical_anchor_degree_budget
#print axioms near_equality_accounts
#print axioms near_equality_private_pool
end Erdos151.Order67.G13
