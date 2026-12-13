import Order67ThirteenHighTwelveSplitCycleFamilyTable
import Order67ThirteenHighTwelveTwoSupportPrivateCapacity

/-! Pull a pair of realized support budgets back along the same physical labelling. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankElevenLowIncidence (highMask)
open scoped Classical

def splitPhysicalSupport (M : Finset (Fin 67)) (f : Fin 10 ↪ Fin 67) (T : Finset (Fin 10)) :=
  M ∪ T.image f

theorem split_cycle_family_mass_budget {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hH : H.card = 13) (hm : M.card = 3) (hMH : M ⊆ H)
    (f : Fin 10 ↪ Fin 67) (hf : univ.image f = H \ M)
    (hEdges : ∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j))
    (E : Finset (Fin 10)) (F : Finset (Fin 4))
    (hSp : ∀ i, spokes G H (f i) = if i ∈ E then 6 else 7)
    (hp : ∀ i, splitFamilyPrivate E F i ≤ (highBarePrivateFiber G H (f i)).card)
    (hM : ∀ z ∈ M, spokes G H z = 8 ∧ 1 ≤ (highBarePrivateFiber G H z).card)
    (a b : Fin 4) (hSide : a.val % 2 = b.val % 2)
    (hLoss : ∀ t ∈ ({a,b} : Finset (Fin 4)), (∑ l ∈ lows H,
      ((highMask G H l ∩ splitPhysicalSupport M f (indexedSplitClass t)).card - 2)) ≤ splitFamilyLoss E t) :
    splitFamilyMass E F a b ≤ 108 + splitFamilyLoss E a + splitFamilyLoss E b := by
  let A := indexedSplitClass a
  let B := indexedSplitClass b
  let V := A ∪ B
  let PA := splitPhysicalSupport M f A
  let PB := splitPhysicalSupport M f B
  let W := PA ∪ PB
  let p (z : Fin 67) := (highBarePrivateFiber G H z).card
  have hU (i : Fin 10) : f i ∈ H \ M := hf ▸ mem_image_of_mem f (mem_univ i)
  have hSub (T : Finset (Fin 10)) : splitPhysicalSupport M f T ⊆ H :=
    union_subset hMH (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (mem_sdiff.mp (hU i)).1)
  have hDiff {T R : Finset (Fin 10)} {z : Fin 67}
      (hz : z ∈ splitPhysicalSupport M f T \ splitPhysicalSupport M f R) :
      ∃ i ∈ T \ R, f i = z := by
    obtain ⟨ht,hr⟩ := mem_sdiff.mp hz
    have hnM : z ∉ M := fun hzM => hr (mem_union_left _ hzM)
    obtain ⟨i,hi,he⟩ := mem_image.mp ((mem_union.mp ht).resolve_left hnM)
    exact ⟨i,mem_sdiff.mpr ⟨hi,fun hiR => hr (mem_union_right _ (mem_image.mpr ⟨i,hiR,he⟩))⟩,he⟩
  have hJoin (u : Fin 67) (hu : u ∈ PA \ PB) (v : Fin 67) (hv : v ∈ PB \ PA) : Bare G u v := by
    obtain ⟨i,hi,rfl⟩ := hDiff hu
    obtain ⟨j,hj,rfl⟩ := hDiff hv
    exact hEdges i j (indexed_split_differences_joined a b hSide i j hi hj)
  have hW : W = M ∪ V.image f := by
    ext z
    simp only [W,PA,PB,splitPhysicalSupport,V,image_union,mem_union]
    tauto
  have hInside := sum_le_sum (s := V) (fun i _ => Nat.add_le_add_left (hp i) (spokes G H (f i)))
  have hInside' : (∑ i ∈ V, ((if i ∈ E then 6 else 7) + splitFamilyPrivate E F i)) ≤
      ∑ i ∈ V, (spokes G H (f i)+p (f i)) := by simpa only [hSp,p] using hInside
  have hMark (z : Fin 67) (hz : z ∈ M) : 9 ≤ spokes G H z+p z := by
    obtain ⟨hs,hh⟩ := hM z hz
    change 1 ≤ p z at hh
    omega
  have hMarkSum := sum_le_sum hMark
  rw [sum_const,smul_eq_mul,hm] at hMarkSum
  have hDis : Disjoint M (V.image f) := disjoint_left.mpr (by
    intro z hz hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (mem_sdiff.mp (hU i)).2 hz)
  have hSum : (∑ z ∈ W,(spokes G H z+p z)) = (∑ z ∈ M,(spokes G H z+p z)) +
      ∑ i ∈ V,(spokes G H (f i)+p (f i)) := by
    rw [hW,sum_union hDis,sum_image (fun _ _ _ _ eq => f.injective eq)]
  have hO : (univ \ V).image f ⊆ H \ W := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (hU i)).1,?_⟩
    rw [hW]
    intro hiW
    rcases mem_union.mp hiW with hiM|hImg
    · exact (mem_sdiff.mp (hU i)).2 hiM
    · obtain ⟨j,hj,he⟩ := mem_image.mp hImg
      exact (mem_sdiff.mp hi).2 (f.injective he ▸ hj)
  have hOsum := sum_le_sum_of_subset_of_nonneg (f := p) hO (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (fun _ _ _ _ eq => f.injective eq)] at hOsum
  have hPsum := sum_le_sum (s := univ \ V) (fun i _ => hp i)
  change (∑ i ∈ univ \ V, splitFamilyPrivate E F i) ≤ ∑ i ∈ univ \ V,p (f i) at hPsum
  have bound := two_support_private_capacity (G := G) (hSub A) (hSub B) hJoin
  change (∑ z ∈ W,spokes G H z)+(∑ z ∈ W,p z)+2*(∑ z ∈ H \ W,p z) ≤ _ at bound
  rw [← sum_add_distrib,hSum] at bound
  have hLow : (lows H).card = 54 := by simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  rw [hLow] at bound
  have hA := hLoss a (mem_insert_self _ _)
  have hB := hLoss b (mem_insert_of_mem (mem_singleton_self _))
  change (∑ l ∈ lows H, ((highMask G H l ∩ PA).card-2)) ≤ _ at hA
  change (∑ l ∈ lows H, ((highMask G H l ∩ PB).card-2)) ≤ _ at hB
  change _ ≤ 2*54+(∑ l ∈ lows H, ((highMask G H l ∩ PA).card-2))+
      (∑ l ∈ lows H, ((highMask G H l ∩ PB).card-2)) at bound
  change 27+(∑ i ∈ V, ((if i ∈ E then 6 else 7)+splitFamilyPrivate E F i))+
    2*(∑ i ∈ univ \ V,splitFamilyPrivate E F i) ≤ _
  omega

#print axioms split_cycle_family_mass_budget
end Erdos151.Order67.AfterIsolation
