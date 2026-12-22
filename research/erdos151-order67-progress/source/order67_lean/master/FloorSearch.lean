import order67_lean.master.Floor31Transfer
import order67_lean.master.Floor39Side
import order67_lean.master.Lower

/-! Resolve the order-31 comparison by testing one neighbourhood at
equality in the preceding order. The order-39 search uses both the
degree count and the obstruction to a small bipartite side. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

namespace Sparse

/-- The remaining 25 vertices have 46 to 48 edges. Every member of
the independent five must miss a separate independent eight there. -/
def FiveSearch : Prop :=
  ∀ (F : Host) (R U B : Set67), TF F → Bound F R 9 → count R = 30 → mass F R R = 132 →
    (∀ i, R i → into F R i ≤ 5) →
    (∀ i, U i → R i ∧ into F R i ≤ 4) → count U = 5 → Independent F U →
    (∀ i, B i ↔ R i ∧ ¬ U i) → count B = 25 → Bound F B 8 →
    92 ≤ mass F B B → mass F B B ≤ 96 →
    (∀ i, U i → ∃ A : Set67, (∀ j, A j → B j ∧ ¬ F.adj i j) ∧
      Independent F A ∧ count A = 8 ∧ ∀ y, U y → y ≠ i → ∃ j, A j ∧ F.adj y j) → False

theorem avoid_five (prev : Floor 9 30 66) (no : FiveSearch) : NoFiveTransversal := by
  intro F R U tf cap n m hi sub size budget ind
  apply Classical.byContradiction
  intro miss
  let B := fun i => R i ∧ ¬ U i
  have inc i (p : U i) := (sub i p).1
  have card : count B = 25 := by
    have le : count R ≤ count U + count B :=
      count_cover_le fun i r => (Classical.em (U i)).imp_right (fun h => ⟨r,h⟩)
    have ge : count U + count B ≤ count R :=
      count_disjoint_le inc (fun _ b => b.1) (fun _ u b => b.2 u)
    omega
  have bound : Bound F B 8 := by
    intro I s p
    have := cap I (fun i a => (s i a).1) p
    have ne : count I ≠ 9 := fun e => miss ⟨I,s,p,e⟩
    omega
  have low : 92 ≤ mass F B B := pair_valid 25 F tf B bound card
  have split (T : Set67) : mass F R T = mass F B T + mass F U T := by
    unfold mass
    rw [← total_add]
    apply total_congr
    intro i
    by_cases u : U i
    · simp [keep,B,u,inc i u]
    simp [keep,B,u]
  have upper : mass F B B ≤ 96 := by
    have z : mass F U U = 0 := by
      apply Eq.trans _ total_zero
      apply total_congr
      intro i
      by_cases u : U i
      · have d : into F U i = 0 := count_empty fun j a => ind i j u a.1 a.2
        simp [keep,d]
      simp [keep,u]
    have a := split R
    have b := split B
    have c := split U
    rw [mass_symm F B R] at a
    rw [mass_symm F R U,mass_symm F B U,z] at c
    omega
  refine no F R U B tf cap n m hi sub size ind (fun _ => Iff.rfl) card bound low upper ?_
  intro i ui
  have hit (I : Set67) (s : ∀ j, I j → R j) (p : Independent F I) (eq : count I = 9) :
      ∃ j, I j ∧ U j := by
    apply Classical.byContradiction
    intro h
    exact miss ⟨I,fun j a => ⟨s j a,fun b => h ⟨j,a,b⟩⟩,p,eq⟩
  obtain ⟨I,s,p,eq,a,uniq⟩ := private_nine prev tf cap n m inc size ind hit ui
  have num := (erase_identity a F).1
  refine ⟨without I i,fun j b => ⟨⟨s j b.1,fun u => b.2 (uniq j b.1 u)⟩,
    p i j a b.1⟩,fun j k b c => p j k b.1 c.1,by omega,?_⟩
  intro y uy ne
  apply Classical.byContradiction
  intro none
  have out : ¬ I y := fun b => ne (uniq y b uy)
  have ok : ∀ j, I j → ¬ F.adj y j := by
    intro j b e
    by_cases same : j = i
    · subst j
      exact ind y i uy ui e
    exact none ⟨j,⟨b,same⟩,e⟩
  have := cap (addOne I y) (fun j b => b.elim (s j) (fun e => e.symm ▸ inc y uy))
    (independent_plus p ok)
  rw [add_count out] at this
  omega

end Sparse

open Sparse

/-- This constructor retains the same comparison floors on the original
labels. In particular no conclusion at a larger order is used to derive
a premise at a smaller order. -/
theorem Lower.ofSearch
    (n29 : ExcludeCandidates 9 29 57 57 51 pairRow core7)
    (n30 : ExcludeCandidates 9 30 63 65 58 pairRow core7)
    (five : FiveSearch)
    (n32 : ExcludeCandidates 9 32 77 78 72 pairRow core7)
    (n33 : ExcludeCandidates 9 33 85 89 79 pairRow core7)
    (n34 : ExcludeCandidates 9 34 96 98 90 pairRow core7)
    (n37 : ExcludeCandidates 10 37 99 100 92 overlapRow pairRow)
    (n38 : ExcludeCandidates 10 38 107 109 101 overlapRow pairRow)
    (n39 : Ten39Search) : Lower := by
  have a := sparse_floor n29 pair_valid validCore7 (validCore9 28) floor29_57
    (by decide +kernel)
  have b := sparse_floor n30 pair_valid validCore7 a (validCore9 30) (by decide +kernel)
  have c := transfer31 b (avoid_five b five)
  refine ⟨n29,n30,?_,n32,n33,n34,n37,n38,excluded_ten39 n39⟩
  intro F P m l u h
  have := c F h.triangleFree P h.bound h.order
  have := h.size
  omega

end Erdos151.Order67.Master
