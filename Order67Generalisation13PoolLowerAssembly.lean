import Order67Generalisation13MissedGroup
import Order67Generalisation13PoolCapacity
import Order67Generalisation13DegreeThirteenExclusion

/-! Partition the actual exterior pool, charge the one-contact outsiders and close the contact census. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem addable_of_zero_eligible
    {G : Graph} {v x : Fin 67} (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ outside G v) (hCount : eligibleCount G v x = 0) :
    Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) := by
  have hxProps : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have hxN : x ∉ G.neighborFinset v := by
    intro h
    exact hxProps.2 ((G.mem_neighborFinset v x).mp h)
  have hNoBare : ∀ y ∈ G.neighborFinset v, ¬ Bare G x y := by
    intro y hy hBare
    have hyMem : y ∈ (G.neighborFinset v).filter (fun z => Eligible G v z x) :=
      Finset.mem_filter.mpr ⟨hy, bare_contact_eligible hBare⟩
    have : 1 ≤ eligibleCount G v x := by
      unfold eligibleCount
      exact Finset.card_pos.mpr ⟨y, hyMem⟩
    omega
  have hNoTri : ∀ y ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset v,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := by
    intro y hy z hz hTri
    have hyz : y ≠ z := by
      intro heq
      subst z
      exact G.irrefl hTri.2.2
    have hTwo := triangle_forces_two_eligible hy hz hyz hTri
    omega
  exact safe_insert_compatible hS hxN hNoBare hNoTri


noncomputable def addableOutside (G : Graph) (v : Fin 67) : Finset (Fin 67) :=
  (outside G v).filter fun x => Safe G (insert x (G.neighborFinset v))

theorem contacts_lower_of_private_pool (G : Graph) (v : Fin 67) (hG : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card≤13) (hd : 8≤G.degree v)
    (A : Finset (Fin 67)) (hAR : A⊆addableOutside G v) (ind : G.IsIndepSet A)
    (dom : ∀ x∈addableOutside G v \ A, ∃ a∈A, G.Adj a x)
    (priv : (∑ a∈A,((addableOutside G v \ A).filter fun x =>
      G.Adj a x ∧ (A.filter fun z => G.Adj z x).card=1).card) ≤
      (∑ a∈A,((G.neighborFinset v).filter (G.Adj a)).card) +
        (if A.card+(G.neighborFinset v).card=13 then 0 else A.card)) :
    12*G.degree v≤contacts G v+63 := by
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
  have pay := capacity_of_meeting_pool G A R S K ((dSX.mono_right RS).symm) (dRC.mono_right KS)
    (dSX.mono_right (KS.trans Csub)) hdeg meet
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
  apply lower_of_defect_accounts hd (by have := cap S safe; omega) (by omega) (card_le_card hAR) pool pay priv groups
  simpa only [R,Nat.add_assoc] using defect

#print axioms addable_of_zero_eligible
#print axioms contacts_lower_of_private_pool
end Erdos151.Order67.G13
