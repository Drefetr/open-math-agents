import Order67ThirteenHighTwelveSplitCyclePrivateTable
import Order67ThirteenHighTwelveCycleTenPairedSupports

/-! Transport an actual three-mark terminal and its private counts to the ten unmarked labels. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem split_support_private_labels {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    {x : Fin 67} (A : RegularCycleSupport G H M x) (hm : M.card = 3)
    (f : Fin 10 ↪ Fin 67) (hf : univ.image f = H \ M)
    (hEdges : ∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j))
    {E : Finset (Fin 10)} (hE : ∀ i, i ∈ E ↔ spokes G H (f i) = 6) :
    let T := univ.filter (fun i : Fin 10 => f i ∈ A.S)
    T ∈ splitClassList ∧ (T ∩ E).card ≤ 1 ∧
      (¬ Disjoint T E → (∃ y ∈ A.S, spokes G H y = 6)) := by
  intro T
  have memT (i : Fin 10) : i ∈ T ↔ f i ∈ A.S := by simp [T]
  have hU (i : Fin 10) : f i ∈ H \ M := hf ▸ mem_image_of_mem f (mem_univ i)
  have hTI : T.image f = A.S \ M := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_sdiff.mpr ⟨(memT i).mp hi,(mem_sdiff.mp (hU i)).2⟩
    · intro hz
      obtain ⟨hs,hOff⟩ := mem_sdiff.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hf.symm ▸ (mem_sdiff.mpr ⟨A.sub hs,hOff⟩ : z ∈ H \ M))
      exact mem_image.mpr ⟨i,(memT i).mpr hs,rfl⟩
  have hCard := card_image_of_injective T f.injective
  rw [hTI,card_sdiff_of_subset A.marks,A.card,hm] at hCard
  have hi : splitCycleIndependent T := by
    intro i hi j hj hne he
    exact A.indep ((memT i).mp hi) ((memT j).mp hj) (fun eq => hne (f.injective eq)) (hEdges i j he).1
  have hClass : T ∈ splitClassList := by
    rcases split_cycle_independent_five_is_parity_class T (by omega) hi with hh|hh|hh|hh <;> simp [splitClassList,hh]
  have hSub : (T ∩ E).image f ⊆ A.S.filter (fun j => spokes G H j = 6) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,he⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨(memT i).mp ht,(hE i).mp he⟩
  have hB := card_le_card hSub
  rw [card_image_of_injective _ f.injective] at hB
  refine ⟨hClass,hB.trans A.sixCount,?_⟩
  intro hOverlap
  by_contra! hNo
  apply hOverlap
  exact disjoint_left.mpr (fun i ht he => hNo (f i) ((memT i).mp ht) ((hE i).mp he))

theorem split_support_private_cost_le {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)} {x : Fin 67}
    (A : RegularCycleSupport G H M x) (hm : M.card = 3)
    (f : Fin 10 ↪ Fin 67) (hf : univ.image f = H \ M)
    {E : Finset (Fin 10)} (hp : ∀ i, splitNinePrivateFloor E i ≤ (highBarePrivateFiber G H (f i)).card)
    (hmP : ∀ j ∈ M, 1 ≤ (highBarePrivateFiber G H j).card)
    (hsix : ∃ j ∈ A.S, spokes G H j = 6) :
    splitSupportCost E (univ.filter (fun i : Fin 10 => f i ∈ A.S)) ≤ 50 := by
  let T := univ.filter (fun i : Fin 10 => f i ∈ A.S)
  let O := (univ : Finset (Fin 10)) \ T
  let p (z : Fin 67) := (highBarePrivateFiber G H z).card
  have hU (i : Fin 10) : f i ∈ H \ M := hf ▸ mem_image_of_mem f (mem_univ i)
  have hI : M ∪ T.image f ⊆ A.S := union_subset A.marks (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2)
  have hO : O.image f ⊆ H \ A.S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hU i)).1,fun hs => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
  have hD : Disjoint M (T.image f) := disjoint_left.mpr (by
    intro z hz hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (mem_sdiff.mp (hU i)).2 hz)
  have inP := sum_le_sum_of_subset_of_nonneg (f := p) hI (fun _ _ _ => Nat.zero_le _)
  have outP := sum_le_sum_of_subset_of_nonneg (f := p) hO (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hD,sum_image (fun _ _ _ _ he => f.injective he)] at inP
  rw [sum_image (fun _ _ _ _ he => f.injective he)] at outP
  have hIn := sum_le_sum (s := T) (fun i _ => hp i)
  have hOut := sum_le_sum (s := O) (fun i _ => hp i)
  have hMark := sum_le_sum hmP
  rw [sum_const,smul_eq_mul,mul_one,hm] at hMark
  change (∑ i ∈ T,splitNinePrivateFloor E i) ≤ ∑ i ∈ T,p (f i) at hIn
  change (∑ i ∈ O,splitNinePrivateFloor E i) ≤ ∑ i ∈ O,p (f i) at hOut
  change 3 ≤ ∑ j ∈ M,p j at hMark
  have hB := (A.charge hsix).2
  change (∑ j ∈ A.S,p j)+2*(∑ j ∈ H \ A.S,p j) ≤ 50 at hB
  change 3+(∑ i ∈ T,splitNinePrivateFloor E i)+2*(∑ i ∈ O,splitNinePrivateFloor E i) ≤ 50
  omega

#print axioms split_support_private_labels
#print axioms split_support_private_cost_le
end Erdos151.Order67.AfterIsolation
