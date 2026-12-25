import GeneralCap14ActiveRank
import GeneralCap14Repair

/-!
Count contacts on both sides of an arbitrary cut. The raw upper estimate
uses all paths ending in a bare edge and all paths with two marked edges.
Return walks, adjacent endpoints and clipping on pure columns give three
separate deductions.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

open G11Core.Excess (cd score)

def degTo (F : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :=
  (Y.filter (F.Adj v)).card

def paths (F H : SimpleGraph (Fin n)) (v x : Fin n) :=
  ((F.neighborFinset v).filter (H.Adj x)).card

theorem degTo_partition (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    degTo G Y v = bareInto G Y v + degTo (markedGraph G) Y v := by
  have split := card_filter_add_card_filter_not (s := Y.filter (G.Adj v)) (Bare G v)
  have le : (Y.filter (G.Adj v)).filter (Bare G v) = Y.filter (Bare G v) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have ri : (Y.filter (G.Adj v)).filter (fun x => ¬Bare G v x) =
      Y.filter ((markedGraph G).Adj v) := by
    ext x
    constructor
    · intro h
      obtain ⟨a,nb⟩ := mem_filter.mp h
      obtain ⟨s,e⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨s,e,by by_contra z; exact nb ⟨e,z⟩⟩
    · intro h
      obtain ⟨a,m⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,m.1⟩,fun b => b.2 m.2⟩
  rw [le,ri] at split
  exact split.symm

theorem degTo_univ (G : SimpleGraph (Fin n)) (v : Fin n) : degTo G univ v = G.degree v := by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  rfl

theorem mark_univ (G : SimpleGraph (Fin n)) (v : Fin n) :
    degTo (markedGraph G) univ v = graphMarkedDegree G v := by
  have := degTo_partition G univ v
  rw [degTo_univ] at this
  have bare : bareInto G univ v = bareDegree G v := rfl
  have := split G v
  omega

theorem degTo_compl (F : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    degTo F Y v + degTo F Yᶜ v = degTo F univ v := by
  simpa only [degTo,← card_filter] using
    sum_add_sum_compl Y (fun x => if F.Adj v x then 1 else (0 : Nat))

theorem degTo_sum (F : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (f : Fin n → Nat) :
    (∑ v ∈ X, ∑ x ∈ Y.filter (F.Adj v), f x) = ∑ x ∈ Y, degTo F X x * f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,smul_eq_mul]
  congr 2
  ext v
  simp [adj_comm]

theorem cut_symm (F : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :
    (∑ v ∈ X, degTo F Y v) = ∑ x ∈ Y, degTo F X x := by
  simpa [degTo] using degTo_sum F X Y (fun _ => 1)

theorem paths_from (F H : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (∑ x ∈ Y, paths F H v x) = ∑ y ∈ F.neighborFinset v, degTo H Y y := by
  have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Y) (t := F.neighborFinset v) H.Adj
  apply swap.trans
  apply sum_congr rfl
  intro y _
  unfold degTo bipartiteBelow
  congr 1
  ext x
  simp [adj_comm]

theorem paths_total (F H : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :
    (∑ v ∈ X, ∑ x ∈ Y, paths F H v x) = ∑ y, degTo F X y * degTo H Y y := by
  simp_rw [paths_from,neighborFinset_eq_filter]
  exact degTo_sum _ _ _ _

def budget (G : SimpleGraph (Fin n)) (v x : Fin n) :=
  2*paths G (bare G) v x + paths (markedGraph G) (markedGraph G) v x

def clipped (G : SimpleGraph (Fin n)) (v x : Fin n) :=
  if x ∈ coverOutsiders G v then contactLambda2 G v x else 0

theorem budget_total (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :
    (∑ v ∈ X, ∑ x ∈ Y, budget G v x) =
      ∑ y, (2*degTo G X y * bareInto G Y y +
        degTo (markedGraph G) X y * degTo (markedGraph G) Y y) := by
  unfold budget
  simp only [sum_add_distrib,← mul_sum,paths_total]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun y _ => (Nat.mul_assoc _ _ _).symm

theorem sum_clipped (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (∑ x ∈ Y, clipped G v x) = clippedTo G Y v := by
  unfold clipped clippedTo
  rw [sum_ite_mem,inter_comm]

theorem clipped_le (G : SimpleGraph (Fin n)) (v x : Fin n) :
    clipped G v x ≤ budget G v x := by
  have le : contactU G v x ≤ paths (markedGraph G) (markedGraph G) v x := by
    rw [contactU_eq_card_nonisolated]
    apply card_le_card
    intro y hy
    obtain ⟨a,z,b,yz⟩ := mem_nonisolatedCommon.mp hy
    obtain ⟨vy,xy⟩ := (mem_filter.mp a).2
    obtain ⟨vz,xz⟩ := (mem_filter.mp b).2
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨vy,z,vz.symm,yz.symm⟩,
      xy,z,xz.symm,yz.symm⟩
  unfold clipped
  split
  · exact le_trans (min_le_right _ _) (Nat.add_le_add_left le _)
  · exact Nat.zero_le _

theorem budget_self (G : SimpleGraph (Fin n)) (v : Fin n) :
    budget G v v = 2*bareDegree G v + graphMarkedDegree G v := by
  have left : paths G (bare G) v v = bareDegree G v := (bareDegree_eq_neighborFilter G v).symm
  have right : paths (markedGraph G) (markedGraph G) v v = graphMarkedDegree G v := by
    rw [← mark_univ]
    unfold paths degTo
    rw [neighborFinset_eq_filter,filter_filter]
    simp
  rw [budget,left,right]

theorem budget_mark (e : (markedGraph G).Adj v x) :
    1 ≤ budget G v x := by
  obtain ⟨vx,y,yv,yx⟩ := e
  have pos : 0 < paths (markedGraph G) (markedGraph G) v x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ⟨yv.symm,x,vx.symm,yx.symm⟩,yx.symm,v,vx,yv.symm⟩⟩
  unfold budget
  omega

theorem marked_active (hv : active G v) :
    degTo (markedGraph G) (activeSet G) v = (J G).degree v := by
  rw [← degTo_univ]
  unfold degTo
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_activeSet]
  exact ⟨fun h => ⟨h.2,hv,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩

theorem eight_active (h4 : G.CliqueFree 4) (hv : active G v) :
    8 ≤ degTo (markedGraph G) (activeSet G) v := by
  rw [marked_active hv,← degree_eq]
  exact active_degree_J h4 hv

theorem outside_symm : v ∈ coverOutsiders G x ↔ x ∈ coverOutsiders G v := by
  rw [mem_coverOutsiders,mem_coverOutsiders,ne_comm,adj_comm]

theorem contact_room (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (coverOutsiders G v ∩ Y).card + degTo G Y v + (if v ∈ Y then 1 else 0) = Y.card := by
  have rem : coverOutsiders G v ∩ Y = (Y.filter fun x => ¬ G.Adj v x).erase v := by
    ext x
    simp only [mem_inter,mem_coverOutsiders,mem_erase,mem_filter]
    tauto
  have eq := card_filter_add_card_filter_not (s := Y) (G.Adj v)
  rw [rem]
  unfold degTo
  by_cases h : v ∈ Y
  · have mem : v ∈ Y.filter (fun x => ¬G.Adj v x) := mem_filter.mpr ⟨h,G.irrefl⟩
    rw [if_pos h,card_erase_of_mem mem]
    have := card_pos.mpr ⟨v,mem⟩
    omega
  · rw [if_neg h,erase_eq_of_notMem (fun h' => h (mem_filter.mp h').1)]
    omega

theorem no_clipped (e : G.Adj v x) : clipped G v x = 0 :=
  if_neg fun hx => (mem_coverOutsiders.mp hx).2 e

theorem clipping_self (G : SimpleGraph (Fin n)) (v : Fin n) : clipped G v v = 0 :=
  if_neg fun hx => (mem_coverOutsiders.mp hx).1 rfl

theorem clip_reverse (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) :
    (∑ x ∈ X, clipped G x v) ≤ 4*(coverOutsiders G v ∩ X).card := by
  calc
    _ ≤ ∑ x ∈ X, if x ∈ coverOutsiders G v then 4 else 0 := by
      apply sum_le_sum
      intro x _
      unfold clipped
      split
      · rename_i hx
        rw [if_pos (outside_symm.mp hx)]
        exact min_le_left _ _
      · exact Nat.zero_le _
    _ = _ := by rw [sum_ite_mem,inter_comm,sum_const,smul_eq_mul,Nat.mul_comm]

/-- A pure destination has a bare final edge along every incoming
two-step walk. Turning these walks around loses the marked first edges. -/
theorem pure_asym (hv : v ∈ pures G) (x : Fin n) :
    budget G x v = budget G v x + 2*paths G (markedGraph G) v x := by
  have whole : paths G (bare G) x v = degTo G (G.neighborFinset v) x := by
    unfold paths degTo
    congr 1
    ext y
    simp only [mem_filter,mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,pure_bare hv h.1⟩⟩
  have rev : paths (markedGraph G) (markedGraph G) x v =
      paths (markedGraph G) (markedGraph G) v x := G11Core.Excess.cd_symm _ _ _
  rw [budget,budget,rev,whole,degTo_partition]
  change 2*(paths G (bare G) v x + paths G (markedGraph G) v x)+ _ = _
  omega

def pureLossAt (cost : Nat → Nat → Nat) (G : SimpleGraph (Fin n)) (v : Fin n) :=
  if graphMarkedDegree G v = 0 then
    16*bareInto G (activeSet G) v - cost (G.degree v) (bareDegree G v) else 0

def pureLoss (G : SimpleGraph (Fin n)) (v : Fin n) := pureLossAt repairBill G v

variable {C : Nat} {cost : Nat → Nat → Nat}

theorem pure_incoming_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hv : v ∈ pures G) :
    (∑ x ∈ activeSet G, clipped G x v) + pureLossAt cost G v ≤ ∑ x ∈ activeSet G, budget G x v := by
  let A := activeSet G
  have high : 8 * bareInto G A v ≤ ∑ y ∈ G.neighborFinset v, degTo (markedGraph G) A y := by
    have sub : A.filter (Bare G v) ⊆ G.neighborFinset v :=
      fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2.1
    calc
      _ = ∑ _y ∈ A.filter (Bare G v), 8 := by simp [bareInto,Nat.mul_comm]
      _ ≤ ∑ y ∈ A.filter (Bare G v), degTo (markedGraph G) A y := sum_le_sum
        fun _ hy => eight_active h4 (mem_activeSet.mp (mem_filter.mp hy).1)
      _ ≤ _ := sum_le_sum_of_subset sub
  have lo := directional_repair_of valid h4 cap A v
  have hi := clip_reverse G A v
  have raw : clippedTo G A v ≤ ∑ x ∈ A, budget G v x := by
    rw [← sum_clipped]
    exact sum_le_sum (fun _ _ => clipped_le _ _ _)
  change (∑ x ∈ A, clipped G x v) + _ ≤ ∑ x ∈ A, budget G x v
  have basic : (∑ x ∈ A, clipped G x v) ≤ ∑ x ∈ A, budget G x v :=
    sum_le_sum fun _ _ => clipped_le _ _ _
  rw [sum_congr rfl (fun x _ => pure_asym hv x),sum_add_distrib,← mul_sum,paths_from] at basic ⊢
  unfold pureLossAt
  rw [if_pos (mem_pures.mp hv)]
  change _ + (16*bareInto G A v - _) ≤ _
  omega

theorem pure_incoming (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (hv : v ∈ pures G) :
    (∑ x ∈ activeSet G, clipped G x v) + pureLoss G v ≤ ∑ x ∈ activeSet G, budget G x v :=
  pure_incoming_of covers14 h4 cap hv

theorem inactive_outgoing (G : SimpleGraph (Fin n)) (v : Fin n) (X : Finset (Fin n)) :
    clippedTo G X v + degTo (markedGraph G) X v ≤ ∑ x ∈ X, budget G v x := by
  rw [← sum_clipped,degTo,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · rename_i e
    rw [no_clipped e.1,zero_add]
    exact budget_mark e
  · rw [add_zero]
    exact clipped_le _ _ _

theorem active_incoming_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (v : Fin n) :
    (∑ x ∈ activeSet G, clipped G x v) + pureLossAt cost G v +
      (if active G v then 2*bareDegree G v + graphMarkedDegree G v + score (J G) v
        else degTo (markedGraph G) (activeSet G) v) ≤ ∑ x ∈ activeSet G, budget G x v := by
  by_cases p : graphMarkedDegree G v = 0
  · have zero : degTo (markedGraph G) (activeSet G) v = 0 := by
      have eq := degTo_compl (markedGraph G) (activeSet G) v
      rw [mark_univ,p] at eq
      omega
    have out : ¬active G v := fun h => by have := eight_active h4 h; omega
    rw [if_neg out,zero,add_zero]
    exact pure_incoming_of valid h4 cap (mem_pures.mpr p)
  rw [pureLossAt,if_neg p,add_zero]
  by_cases hv : active G v
  · have hit : v ∈ activeSet G := mem_activeSet.mpr hv
    have counted : score (J G) v = ∑ x ∈ activeSet G, if (J G).Adj v x then cd (J G) v x else 0 := by
      rw [← sum_filter,score]
      congr 1
      ext x
      rw [mem_neighborFinset,mem_filter]
      exact ⟨fun e => ⟨mem_activeSet.mpr e.2.2,e⟩,And.right⟩
    have self : 2*bareDegree G v + graphMarkedDegree G v =
        ∑ x ∈ activeSet G, if v=x then budget G v v else 0 := by
      rw [sum_ite_eq_of_mem _ _ _ hit,budget_self]
    rw [if_pos hv,counted,self,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases e : v=x
    · subst x
      simp [clipping_self]
    rw [if_neg e,zero_add]
    split
    · rename_i adj
      rw [no_clipped adj.1.1.symm,zero_add,G11Core.Excess.cd_symm]
      apply le_trans _ (Nat.le_add_left _ _)
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2.1⟩
    rw [add_zero]
    exact clipped_le _ _ _
  · rw [if_neg hv,degTo,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · rename_i e
      rw [no_clipped e.1.symm,zero_add]
      exact budget_mark e.symm
    rw [add_zero]
    exact clipped_le _ _ _
theorem active_incoming (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (v : Fin n) :
    (∑ x ∈ activeSet G, clipped G x v) + pureLoss G v +
      (if active G v then 2*bareDegree G v + graphMarkedDegree G v + score (J G) v
        else degTo (markedGraph G) (activeSet G) v) ≤ ∑ x ∈ activeSet G, budget G x v :=
  active_incoming_of covers14 h4 cap v

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
