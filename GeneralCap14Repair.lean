import GeneralCap14Pool

/-!
Repair columns at an arbitrary root and safe-set cap. The closed
formula at cap fourteen is a specialization of the same envelope.
A marked anchor already has two neighbours outside its repair group.
Count its isolated bare repairs before invoking the independence bound.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}


def markedColumnAt (C j : Nat) : Nat :=
  (range (j+1)).sup fun z => min (C-2+z) (2*z + privateCap (j-z))

def repairEnvelopeAt (C d b : Nat) : Nat :=
  (range (C-d+1)).sup fun a =>
    let j := C+1-d-a
    2*(C+2 + if a+d=C then 0 else 1)*a + 2*j*b + markedColumnAt C j*(d-b)

/-- Only the degree triangle of a proposed fast formula has to be checked. -/
def Covers (C : Nat) (cost : Nat → Nat → Nat) : Prop :=
  ∀ d b, d ≤ C → b ≤ d → repairEnvelopeAt C d b ≤ cost d b

def markedColumn (j : Nat) : Nat := markedColumnAt 14 j

def repairEnvelope (d b : Nat) : Nat := repairEnvelopeAt 14 d b

set_option maxRecDepth 10000 in
theorem repairBill_eq {d b : Nat} (d14 : d ≤ 14) (bd : b ≤ d) :
    repairBill d b = repairEnvelope d b := by
  have test : ((List.range 15).all fun i => (List.range (i+1)).all fun j =>
      decide (repairBill i j = repairEnvelope i j)) = true := by decide +kernel
  have row := List.all_eq_true.mp test d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem covers14 : Covers 14 repairBill :=
  fun _ _ h e => le_of_eq (repairBill_eq h e).symm

variable {C : Nat} {cost : Nat → Nat → Nat}

/-- The bare repairs form an isolated subset. Every independent set on
the remaining positions extends by all of them simultaneously. -/
private theorem repair_partition (h4 : G.CliqueFree 4)
    {I : Finset (Fin n)} (near : ∀ x ∈ I, G.Adj x y)
    {j : Nat} (limited : ∀ T ⊆ I, G.IsIndepSet T → T.card ≤ j) :
    let B := I.filter (fun x => Bare G x y)
    B.card ≤ j ∧ (I \ B).card ≤ privateCap (j-B.card) := by
  intro B
  let K := I \ B
  have iso (x) (hx : x ∈ B) (z) (hz : z ∈ I) : ¬G.Adj x z :=
    fun e => (mem_filter.mp hx).2.2 ⟨z,e.symm,near z hz⟩
  have left : B ⊆ I := filter_subset _ _
  refine ⟨limited _ left (fun x hx z hz _ => iso x hx z (left hz)),?_⟩
  let F := G.induce (K : Set (Fin n))
  have tri : F.CliqueFree 3 := by
    intro T ht
    apply cliqueFreeOn_neighborSet G y h4 _ ((isNClique_induce_iff _ T 3).mp ht)
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_map.mp hz
    exact (near w (mem_sdiff.mp w.property).1).symm
  have small : F.indepNum ≤ j-B.card := by
    obtain ⟨T,hT⟩ := F.exists_isNIndepSet_indepNum
    let U := T.map ⟨Subtype.val,Subtype.val_injective⟩
    have ind : G.IsNIndepSet F.indepNum U := by
      apply (G.isNIndepSet_induce (F := (K : Set (Fin n))) (s := T)).mp
      rw [← induce_eq_coe_induce_top]
      exact hT
    have sub : U ⊆ K := by
      intro z hz
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      exact w.property
    have total := union_subset left (sub.trans (show K ⊆ I from sdiff_subset))
    have size := limited _ total (by
      intro x hx z hz ne e
      rcases mem_union.mp hx with a|a
      · exact iso x a z (total hz) e
      rcases mem_union.mp hz with b|b
      · exact iso z b x (mem_sdiff.mp (sub a)).1 e.symm
      exact ind.isIndepSet a b ne e)
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hx hu => (mem_sdiff.mp (sub hu)).2 hx)),ind.card_eq] at size
    omega
  change K.card ≤ privateCap (j-B.card)
  simpa using triangle_free_card_le_privateCap _ F tri small

theorem marked_column_le_at (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {A : Finset (Fin n)} (sub : A ⊆ addableSet G v) (ind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v) (hm : ¬Bare G v y) :
    groupCharge2 G v A y ≤ markedColumnAt C (C+1-G.degree v-A.card) := by
  let I := missingA G v A y
  let B := I.filter (fun x => Bare G x y)
  have safe : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have near (x) (hx : x ∈ I) : G.Adj x y :=
    meets_of_mem_repairGroup G v y x safe hy (mem_filter.mp hx).1
  have out (x) (hx : x ∈ I) := mem_coverOutsiders.mp (mem_repairGroup.mp (mem_filter.mp hx).1).1
  have fit : I.card + 2 ≤ C := by
    have vy := (G.mem_neighborFinset _ _).mp hy
    obtain ⟨w,wv,wy⟩ : ∃ w, G.Adj w v ∧ G.Adj w y := by
      by_contra h
      exact hm ⟨vy,h⟩
    have inc : insert v (insert w I) ⊆ G.neighborFinset y := by
      intro z hz
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hz with rfl|h
      · exact vy.symm
      rcases mem_insert.mp h with rfl|h
      · exact wy.symm
      exact (near z h).symm
    have vw : v ∉ insert w I := fun h => (mem_insert.mp h).elim
      (fun e => wv.ne e.symm) (fun he => (out v he).1 rfl)
    have wi : w ∉ I := fun h => (out w h).2 wv.symm
    have bound := card_le_card inc
    rw [card_insert_of_notMem vw,card_insert_of_notMem wi,card_neighborFinset_eq_degree] at bound
    have := degree_cap h4 cap y
    omega
  have limited (T) (ht : T ⊆ I) (hi : G.IsIndepSet T) :
      T.card ≤ C+1-G.degree v-A.card := by
    simpa using indep_card_le_j G v A T y safe (cap_finset cap) sub ind hy ht hi
  obtain ⟨le,rem⟩ := repair_partition h4 near limited
  change B.card ≤ C+1-G.degree v-A.card at le
  change (I \ B).card ≤ privateCap (C+1-G.degree v-A.card-B.card) at rem
  have count := card_sdiff_add_card_eq_card (show B ⊆ I from filter_subset _ _)
  have eq : groupCharge2 G v A y = I.card + B.card := by
    change (∑ x ∈ I, if Bare G x y then 2 else 1) = I.card + B.card
    simp_rw [show ∀ x, (if Bare G x y then (2 : Nat) else 1) =
      1 + if Bare G x y then 1 else 0 from fun x => by split <;> decide]
    rw [sum_add_distrib,sum_boole]
    simp [B]
  unfold markedColumnAt
  refine le_trans ?_ (le_sup (b := B.card) (mem_range.mpr (by omega)))
  omega

theorem marked_column_le (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    {A : Finset (Fin n)} (sub : A ⊆ addableSet G v) (ind : G.IsIndepSet A)
    (hy : y ∈ G.neighborFinset v) (hm : ¬Bare G v y) :
    groupCharge2 G v A y ≤ markedColumn (15-G.degree v-A.card) :=
  marked_column_le_at h4 cap sub ind hy hm

def bareInto (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :=
  (Y.filter (Bare G v)).card

def unusedColumns (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :=
  ∑ y ∈ G.neighborFinset v, if Bare G v y ∧ bareInto G Y y = 0 then 1 else 0

def clippedTo (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :=
  ∑ x ∈ coverOutsiders G v ∩ Y, contactLambda2 G v x

private theorem columns_to (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {A : Finset (Fin n)} (sub : A ⊆ addableSet G v) (ind : G.IsIndepSet A)
    (fit : G.degree v+A.card ≤ C) (Y : Finset (Fin n)) :
    let j := C+1-G.degree v-A.card
    (∑ x ∈ missA G v A ∩ Y, charge2 G v x) + 2*unusedColumns G Y v ≤
      2*j*bareDegree G v + markedColumnAt C j*(G.degree v-bareDegree G v) := by
  intro j
  let R (y : Fin n) := (missA G v A ∩ Y).filter (fun x => x ∈ repairGroup G v y)
  let f (x y : Fin n) := if Bare G x y then 2 else 1
  have safe : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have aux (y) (hy : y ∈ G.neighborFinset v) :
      (∑ x ∈ R y, f x y) + 2*(if Bare G v y ∧ bareInto G Y y = 0 then 1 else 0) ≤
        if Bare G v y then 2*j else markedColumnAt C j := by
    have small : R y ⊆ missingA G v A y := by
      intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      exact missA_eq_filter_repair.mp (mem_filter.mpr ⟨(mem_inter.mp h).1,hx⟩)
    have bound : (∑ x ∈ R y, f x y) ≤ groupCharge2 G v A y :=
      sum_le_sum_of_subset small
    by_cases b : Bare G v y
    · by_cases zero : bareInto G Y y = 0
      · have empty : R y = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          have bare := bare_of_mem_repairGroup_of_bare_root G v y x safe b (mem_filter.mp hx).2
          have pos : 0 < bareInto G Y y := card_pos.mpr
            ⟨x,mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,bare_flip bare⟩⟩
          omega
        simp only [empty,sum_empty,b,zero,and_self,if_true]
        unfold j
        omega
      simp only [b,zero,and_false,if_false,if_true,mul_zero,add_zero]
      apply bound.trans
      simpa [j] using group_charge_bare_le G v A y safe (cap_finset cap) sub ind hy b
    simp only [b,false_and,if_false,mul_zero,add_zero]
    exact bound.trans (marked_column_le_at h4 cap sub ind hy b)
  have total := sum_le_sum aux
  rw [sum_add_distrib,← mul_sum] at total
  have exchange : (∑ x ∈ missA G v A ∩ Y, charge2 G v x) =
      ∑ y ∈ G.neighborFinset v, ∑ x ∈ R y, f x y := by
    unfold charge2
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    unfold R f
    rw [sum_filter]
  rw [exchange]
  apply total.trans
  rw [sum_ite, sum_const,sum_const,nonbare_filter_card,← bareDegree_eq_neighborFilter,
    card_neighborFinset_eq_degree,smul_eq_mul,smul_eq_mul]
  exact le_of_eq (by ring)

/-- The clipped estimate for any specified destination set. A bare
column with no bare contact into the set saves at least two units. -/
theorem directional_repair_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (Y : Finset (Fin n)) (v : Fin n) :
    4*(coverOutsiders G v ∩ Y).card + 2*unusedColumns G Y v ≤
      clippedTo G Y v + cost (G.degree v) (bareDegree G v) := by
  let X := coverOutsiders G v
  let R := addableSet G v
  obtain ⟨A,sub,ind,mx⟩ := exists_max_independent_addable G v
  let M := meetA G v A
  let N := missA G v A
  have safe : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have dis := (disjoint_neighbor_coverOutsiders G v).mono_right
    (sub.trans (addableSet_subset_coverOutsiders G v))
  have fit := cap_finset cap _ (independent_addable_union safe ind
    (fun _ hx => (mem_filter.mp (sub hx)).2))
  rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at fit
  have per (x) (hx : x ∈ X ∩ Y) :
      4 ≤ contactLambda2 G v x + (if x ∈ R then 4 else 0) +
        (if x ∈ M then 2 else 0) + (if x ∈ N ∩ Y then charge2 G v x else 0) := by
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    by_cases hr : x ∈ R
    · rw [if_pos hr]
      omega
    have price := pointwise_charge_bound G v x h4 safe hx hr
    by_cases hm : x ∈ M
    · have := charge2_le_two G v x safe hx hr
      rw [if_pos hm]
      omega
    have hn : x ∈ N ∩ Y := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hr⟩,fun a ha e =>
        hm (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hr⟩,a,ha,e.symm⟩)⟩,hy⟩
    rw [if_pos hn]
    omega
  have total := sum_le_sum per
  have inc : N ∩ Y ⊆ X ∩ Y := fun _ hx =>
    mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).1,(mem_inter.mp hx).2⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_ite_mem,sum_ite_mem,
    sum_ite_mem,inter_eq_right.mpr inc,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at total
  have rl := card_le_card (show X ∩ Y ∩ R ⊆ R from inter_subset_right)
  have ml := card_le_card (show X ∩ Y ∩ M ⊆ M from inter_subset_right)
  have meet := meeting_bound h4 (cap_finset cap) sub ind mx
  have groups := columns_to h4 cap sub ind fit Y
  have term : 2*(C+2 + if A.card+G.degree v=C then 0 else 1)*A.card +
      2*(C+1-G.degree v-A.card)*bareDegree G v +
      markedColumnAt C (C+1-G.degree v-A.card)*(G.degree v-bareDegree G v) ≤
      cost (G.degree v) (bareDegree G v) :=
    by
      apply le_trans _ (valid _ _ (degree_cap h4 cap v) (by have := split G v; omega))
      unfold repairEnvelopeAt
      refine le_trans ?_ (le_sup (b := A.card) (mem_range.mpr (by omega)))
      exact le_rfl
  dsimp [R,M,N,X] at total rl ml groups
  unfold clippedTo
  rw [mul_assoc 2 _ A.card] at term
  omega

theorem directional_repair (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (Y : Finset (Fin n)) (v : Fin n) :
    4*(coverOutsiders G v ∩ Y).card + 2*unusedColumns G Y v ≤
      clippedTo G Y v + repairBill (G.degree v) (bareDegree G v) :=
  directional_repair_of covers14 h4 cap Y v

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
