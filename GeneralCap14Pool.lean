import GeneralCap14Contact

/-!
The private-neighbour count of `Order67G11CoreCharge` without a
diameter assumption. At a missing contact, the anchor itself pays
from its degree deficit. This argument works at any safe-set cap.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

variable {s : Nat} {A : Finset (Fin n)} {a : Fin n}

/-- A full-degree vertex has a common neighbour with every non-neighbour. -/
theorem full_meets (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ s)
    (full : G.degree a = s) (ha : a ∈ coverOutsiders G v) :
    1 ≤ ((G.neighborFinset v).filter (G.Adj a)).card := by
  by_contra! zero
  have miss (y : Fin n) (hy : y ∈ G.neighborFinset a) : ¬ G.Adj v y := fun e =>
    (Nat.not_lt_of_le (card_pos.mpr ⟨y,mem_filter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr e,(mem_neighborFinset _ _ _).mp hy⟩⟩)) zero
  have safe : Safe G (G.neighborFinset a) := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 a
  have tooMany := cap _ (safe_insert (v := v) safe (fun y hy e => miss y hy e.1)
    (fun y hy _ _ tri => miss y hy tri.1))
  have absent : v ∉ G.neighborFinset a := fun h =>
    (mem_coverOutsiders.mp ha).2 ((mem_neighborFinset _ _ _).mp h).symm
  rw [card_insert_of_notMem absent,card_neighborFinset_eq_degree,full] at tooMany
  omega


/- The saturated two-private case follows the private-contact argument
from Order67G11CoreCharge.lean. -/
private theorem private_common
    (cap : ∀ T, Safe G T → T.card ≤ s) (safe : Safe G (G.neighborFinset v))
    (sub : A ⊆ addableSet G v) (ind : G.IsIndepSet A)
    (sat : A.card + G.degree v = s) (ha : a ∈ A)
    (hx : x ∈ privateFiber G (addableSet G v) A a) (mark : ¬Bare G x a) :
    ∃ y ∈ G.neighborFinset v, G.Adj a y ∧ G.Adj x y := by
  let S := G.neighborFinset v
  have dis := (disjoint_neighbor_coverOutsiders G v).mono_right
    (sub.trans (addableSet_subset_coverOutsiders G v))
  have union : Safe G (S ∪ A) := independent_addable_union safe ind
    (fun _ hz => (mem_filter.mp (sub hz)).2)
  have xr := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have add : Safe G (insert x S) := (mem_filter.mp xr).2
  obtain ⟨notA,_,other⟩ := private_fiber_unique_anchor ha hx
  have out : x ∉ S ∪ A := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_coverOutsiders.mp (mem_filter.mp xr).1).2 ((G.mem_neighborFinset _ _).mp h)
    · exact notA h
  have onlyA (y : Fin n) (hy : y ∈ A) (xy : G.Adj x y) : y = a := by
    by_contra ne
    exact other _ (mem_erase.mpr ⟨ne,hy⟩) xy.symm
  by_contra! miss
  have good : Safe G (insert x (S ∪ A)) := by
    apply safe_insert union
    · intro y hy bare
      rcases mem_union.mp hy with hy|hy
      · exact add.2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) bare
      · exact mark ((onlyA y hy bare.1) ▸ bare)
    · rintro y hy z hz ⟨xy,xz,yz⟩
      rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
      · exact add.1 x (mem_insert_self _ _) y (mem_insert_of_mem hy) z
          (mem_insert_of_mem hz) ⟨xy,xz,yz⟩
      · exact miss y hy ((onlyA z hz xz) ▸ yz.symm) xy
      · exact miss z hz ((onlyA y hy xy) ▸ yz) xz
      · exact ind hy hz yz.ne yz
  have := cap _ good
  rw [card_insert_of_notMem out,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at this
  omega

private theorem column_private (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s) (sub : A ⊆ addableSet G v)
    (ind : G.IsIndepSet A) (mx : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card)
    (ha : a ∈ A) :
    G.degree a + (privateFiber G (addableSet G v) A a).card ≤
      s + ((G.neighborFinset v).filter (G.Adj a)).card +
        (if A.card + G.degree v = s then 0 else 1) := by
  have upper := private_fiber_card_le_two h4 ind sub mx ha
  have degree : G.degree a ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 a)
  have full := fun h => full_meets h4 cap h (mem_filter.mp (sub ha)).1
  split
  next sat =>
    by_cases two : (privateFiber G (addableSet G v) A a).card = 2
    · obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
      have hx : x ∈ privateFiber G (addableSet G v) A a := by rw [eq]; simp
      have hy : y ∈ privateFiber G (addableSet G v) A a := by rw [eq]; simp
      have ax := (private_fiber_unique_anchor ha hx).2.1
      have ay := (private_fiber_unique_anchor ha hy).2.1
      have xy := private_fiber_pair_adj ind sub mx ha hx hy ne
      have safe := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
      obtain ⟨p,hp,ap,xp⟩ := private_common cap safe sub ind sat ha hx
        (fun b => b.2 ⟨y,xy.symm,ay.symm⟩)
      obtain ⟨q,hq,aq,yq⟩ := private_common cap safe sub ind sat ha hy
        (fun b => b.2 ⟨x,xy,ax.symm⟩)
      have pq : p ≠ q := by
        rintro rfl
        have tri := G.is3Clique_triple_iff.mpr ⟨ax,ay,xy⟩
        apply h4 _ (tri.insert (a := p) ?_)
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ap.symm
        · exact xp.symm
        · exact yq.symm
      have pair : ({p,q} : Finset (Fin n)) ⊆ (G.neighborFinset v).filter (G.Adj a) := by
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact mem_filter.mpr ⟨hp,ap⟩
        · exact (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨hq,aq⟩
      have size := card_le_card pair
      simp only [card_insert_of_notMem (by simpa using pq : p ∉ ({q} : Finset (Fin n))),card_singleton] at size
      omega
    · omega
  next => omega


/-- The addable, met and neighbouring sets are pairwise disjoint. -/
private theorem pools_fit (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) (a : Fin n) :
    ((addableSet G v).filter (G.Adj a)).card + ((meetA G v A).filter (G.Adj a)).card +
    ((G.neighborFinset v).filter (G.Adj a)).card ≤ G.degree a := by
  have d : Disjoint (addableSet G v) (meetA G v A) := disjoint_left.mpr
    fun _ hr hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 hr
  have e : Disjoint (addableSet G v ∪ meetA G v A) (G.neighborFinset v) := by
    apply Disjoint.symm
    apply (disjoint_neighbor_coverOutsiders G v).mono_right
    exact union_subset (addableSet_subset_coverOutsiders _ _)
      fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  rw [← card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union,← card_union_of_disjoint (e.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union,← card_neighborFinset_eq_degree]
  exact card_le_card fun _ h => (mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2

/-- The strong meeting allowance holds at every root. A private
column with no neighbour of the root has degree strictly below the cap. -/
theorem meeting_bound (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s) (sub : A ⊆ addableSet G v)
    (ind : G.IsIndepSet A) (mx : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card) :
    2 * (addableSet G v).card + (meetA G v A).card ≤
      (s + 2 + (if A.card + G.degree v = s then 0 else 1)) * A.card := by
  let R := addableSet G v
  let D := R \ A
  let M := meetA G v A
  let penalty := if A.card + G.degree v = s then 0 else 1
  let f (x : Fin n) := (A.filter fun a => G.Adj a x).card
  let pay (x a : Fin n) :=
    (if G.Adj a x then 1 else 0) + (if G.Adj a x ∧ f x = 1 then 1 else 0)
  have row (x : Fin n) (hx : x ∈ D) : 2 ≤ ∑ a ∈ A, pay x a := by
    have pos : 0 < f x := by
      by_contra! z
      have miss (a : Fin n) (ha : a ∈ A) : ¬ G.Adj x a := fun e =>
        Nat.not_lt_of_le z (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e.symm⟩⟩)
      have h := mx (insert x A) (insert_subset (mem_sdiff.mp hx).1 sub)
        (indep_insert_misses ind miss)
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2] at h
      omega
    dsimp only [pay]
    rw [sum_add_distrib,← card_filter,← card_filter]
    by_cases one : f x = 1
    · simp only [one,and_true]
      dsimp only [f] at one
      omega
    · change 2 ≤ f x + _
      omega
  have meet : M.card ≤ ∑ a ∈ A, (M.filter (G.Adj a)).card := by
    change M.card ≤ ∑ a ∈ A, (bipartiteAbove G.Adj M a).card
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      _ = ∑ _x ∈ M, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨y,hy,e⟩ := (mem_filter.mp hx).2
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
  have col (a : Fin n) (ha : a ∈ A) :
      (∑ x ∈ D,pay x a) + (M.filter (G.Adj a)).card ≤ s + penalty := by
    have q := column_private h4 cap sub ind mx ha
    have all := pools_fit G v A a
    have part : (D.filter (G.Adj a)).card ≤ (R.filter (G.Adj a)).card :=
      card_le_card fun _ h => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    dsimp only [pay]
    rw [sum_add_distrib,← card_filter,← card_filter]
    change (D.filter (G.Adj a)).card + (privateFiber G R A a).card + _ ≤ _
    unfold penalty M R at *
    omega
  have rows := sum_le_sum row
  have cols := sum_le_sum col
  rw [sum_const,smul_eq_mul,sum_comm] at rows
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cols
  have count : D.card = R.card - A.card := card_sdiff_of_subset sub
  change 2*R.card + M.card ≤ (s+2+penalty)*A.card
  rw [mul_add] at cols
  rw [add_mul,add_mul,mul_comm s,mul_comm penalty]
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
