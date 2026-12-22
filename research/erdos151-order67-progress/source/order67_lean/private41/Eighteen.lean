import order67_lean.private41.Ramsey
import order67_lean.private41.Density

/-! The upper half of R(3,6) = 18. All graphs here are induced on
predicates, so the proof also applies to a smaller exterior. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

namespace Eighteen

variable {F : Host} {W : Set67} {x y : V}

def N (F : Host) (W : Set67) (x : V) : Set67 := fun y => W y ∧ F.adj x y

theorem pick {S : Set67} (h : 0 < count S) : ∃ x, S x := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := S) (fun y a => no ⟨y,a⟩)
  omega

theorem constSum {S : Set67} {f : V → Int} {k : Int} (h : ∀ x, S x → f x = k) :
    over S f = (count S : Int) * k := by
  rw [← total_keep]
  apply total_congr
  intro x
  by_cases hx : S x
  · rw [h x hx]
  · simp [keep,hx]

theorem sumCap {S : Set67} {f : V → Int} {k : Int} (h : ∀ x, S x → f x ≤ k) :
    over S f ≤ (count S : Int) * k := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases hx : S x
  · simp [keep,hx,h x hx]
  · simp [keep,hx]

theorem tight {S : Set67} {f g : V → Int} (le : ∀ x, S x → f x ≤ g x)
    (eq : over S g ≤ over S f) (x : V) (hx : S x) : f x = g x := by
  have := le x hx
  apply Int.le_antisymm this
  apply Int.le_of_not_gt
  intro lt
  have add : over S f + count (fun y => y = x) ≤ over S g := by
    unfold over
    rw [← indicator,← total_add]
    apply total_le
    intro y
    by_cases e : y = x
    · subst y
      simp [keep,hx]
      omega
    · by_cases hy : S y
      · simp [keep,e,hy,le y hy]
      · simp [keep,e,hy]
  rw [count_singleton] at add
  omega

structure Base (F : Host) (W : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 5
  n : count W = 18

namespace Base

variable (b : Base F W)
include b

/-- Each degree-four vertex would have at least 46−m degree-four
neighbours. Across any edge between two such vertices those sets
are disjoint, but only 90−2m degree-four vertices exist. -/
theorem reg (hx : W x) : into F W x = 5 := by
  let D := fun y => W y ∧ into F W y = 4
  have n := b.n
  have split (S : Set67) (sub : ∀ z, S z → W z) :
      over S (fun z => (into F W z : Int)) + count (fun z => S z ∧ D z) =
        (count S : Int) * 5 := by
    unfold over
    rw [← indicator,← total_add,← total_keep]
    apply total_congr
    intro z
    by_cases hz : S z
    · have := degree5 b.tf b.bound (sub z hz)
      simp [keep,hz,D,sub z hz]
      split <;> omega
    · simp [keep,hz]
  have tot := split W (fun _ h => h)
  have dist : (fun z => W z ∧ D z) = D := by
    funext z
    exact propext ⟨And.right,fun h => ⟨h.1,h⟩⟩
  rw [dist,countIntoSum,n] at tot
  have loc (v) (hv : D v) :
      46 - edges (cut F W) ≤ (count (fun z => N F W v z ∧ D z) : Int) := by
    have e := remoteEdges b.tf hv.1
    change _ = edges (cut F (remote F W v)) + over (N F W v) _ at e
    have s := split (N F W v) (fun _ h => h.1)
    rw [show count (N F W v) = 4 from hv.2] at s
    have nr := remote_count F hv.1
    rw [hv.2] at nr
    have lb := edgeAtLeast (W := remote F W v) (F := F) (k := 4) fun _ hy => by
      have := degree4 b.tf (remote_bound b.bound hv.1) hy
      omega
    omega
  have := degree5 b.tf b.bound hx
  apply Classical.byContradiction
  intro no
  have dx : D x := ⟨hx,by omega⟩
  have a := loc x dx
  have positive : 0 < count (fun z => N F W x z ∧ D z) := by omega
  obtain ⟨y,hy,dy⟩ := pick positive
  have c := loc y dy
  have := count_disjoint_le (U := D) (S := fun z => N F W x z ∧ D z)
    (T := fun z => N F W y z ∧ D z) (fun _ h => h.2) (fun _ h => h.2)
    (fun z p q => b.tf x y z ⟨hy.2,q.1.2,F.symm p.1.2⟩)
  omega

theorem n12 (hx : W x) : count (remote F W x) = 12 := by
  have := remote_count F hx
  rw [b.reg hx,b.n] at this
  omega

theorem e20 (hx : W x) : edges (cut F (remote F W x)) = 20 := by
  have e := remoteEdges b.tf hx
  change _ = edges (cut F (remote F W x)) + over (N F W x) _ at e
  have s := countIntoSum F W
  have eq (S : Set67) (sub : ∀ z, S z → W z) :
      over S (fun z => (into F W z : Int)) = (count S : Int) * 5 :=
    constSum fun z h => by simp [b.reg (sub z h)]
  rw [eq _ fun _ h => h,b.n] at s
  rw [eq _ fun _ h => h.1,show count (N F W x) = 5 from b.reg hx] at e
  omega


end Base

/-- Non-neighbours of x having just one common neighbour with x. -/
def C (F : Host) (W : Set67) (x : V) : Set67 :=
  fun y => remote F W x y ∧ into F (N F W x) y = 1

theorem codegSymm (F : Host) (W : Set67) (x y : V) :
    into F (N F W x) y = into F (N F W y) x := by
  apply congrArg count
  funext z
  exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem csymm (hx : W x) (h : C F W x y) : C F W y x :=
  ⟨⟨hx,Ne.symm h.1.2.1,fun a => h.1.2.2 (F.symm a)⟩,
    (codegSymm F W y x).trans h.2⟩

namespace Base

variable (b : Base F W)
include b

theorem split (hy : remote F W x y) :
    into F (remote F W x) y + into F (N F W x) y = 5 := by
  rw [← b.reg hy.1]
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩)
      (fun _ p q => p.1.2.2 q.1.2)
  · apply count_cover_le
    intro z h
    by_cases e : F.adj x z
    · exact .inr ⟨⟨h.1,e⟩,h.2⟩
    · exact .inl ⟨⟨h.1,fun a => hy.2.2 (a ▸ F.symm h.2),e⟩,h.2⟩

theorem degrees (hx : W x) (hy : remote F W x y) :
    3 ≤ into F (remote F W x) y ∧ into F (remote F W x) y ≤ 4 := by
  have := degree4 b.tf (remote_bound b.bound hx) hy
  rw [b.n12 hx] at this
  omega

theorem countC (hx : W x) : count (C F W x) = 4 := by
  have eq : over (remote F W x) (fun z => (into F (remote F W x) z : Int)) =
      (count (remote F W x) : Int) * 3 + count (C F W x) := by
    unfold over
    rw [← total_keep,← indicator,← total_add]
    apply total_congr
    intro z
    by_cases hz : remote F W x z
    · have := b.degrees hx hz
      have := b.split hz
      simp [keep,C,hz]
      split <;> omega
    · simp [keep,C,hz]
  rw [countIntoSum,b.e20 hx,b.n12 hx] at eq
  omega

/-- Inside the twelve non-neighbours, a degree-three vertex can see
at most one degree-four vertex, by deleting it and its neighbourhood. -/
theorem low (hx : W x) (hy : remote F W x y) (no : ¬ C F W x y) :
    into F (C F W x) y ≤ 1 := by
  let R := remote F W x
  have d : into F R y = 3 := by
    have := b.degrees hx hy
    have := b.split hy
    have : into F (N F W x) y ≠ 1 := fun e => no ⟨hy,e⟩
    unfold R
    omega
  have n := b.n12 hx
  have m := b.e20 hx
  have nr := remote_count F hy
  change into F (remote F W x) y = 3 at d
  have lb := dense8 b.tf (remote_bound (remote_bound b.bound hx) hy) (by omega)
  have hi := remoteEdges b.tf hy
  change _ = edges (cut F (remote F R y)) + over (N F R y) _ at hi
  have p := sumIntoPlus (k := 3) (F := F) (W := R)
    (fun _ hz => (b.degrees hx hz).1) (N F R y) (N F (C F W x) y)
    (fun _ hz => hz.1) (fun _ hz => ⟨hz.1.1,hz.2⟩) (fun _ hz => by
      have := b.split hz.1.1
      rw [hz.1.2] at this
      unfold R
      omega)
  rw [show count (N F R y) = 3 from d] at p
  change (3 : Int) * 3 + (into F (C F W x) y : Int) ≤ _ at p
  unfold R at hi p
  omega


theorem sumC (hx : W x) :
    over (remote F W x) (fun z => (into F (C F W x) z : Int)) = 16 := by
  rw [swap]
  have eq : over (C F W x) (fun z => (into F (remote F W x) z : Int)) =
      (count (C F W x) : Int) * 4 := by
    apply constSum
    intro z hz
    have := b.split hz.1
    rw [hz.2] at this
    omega
  rw [eq,b.countC hx]
  rfl

/-- Three neighbours within C would form a star on its four vertices.
Then the twelve non-neighbours send at most fourteen edges into C. -/
theorem high (hx : W x) (hy : C F W x y) : into F (C F W x) y ≤ 2 := by
  apply Classical.byContradiction
  intro no
  have m := b.countC hx
  have r := remote_count F hy
  have all (z) (cz : C F W x z) (ne : z ≠ y) : F.adj y z := by
    apply Classical.byContradiction
    intro miss
    have l := count_mono (S := fun w => w = z) (T := remote F (C F W x) y)
      fun _ e => e.symm ▸ (show remote F (C F W x) y z from ⟨cz,ne,miss⟩)
    rw [count_singleton] at l
    omega
  have bound (z) (hz : remote F W x z) (ne : z ≠ y) : into F (C F W x) z ≤ 1 := by
    by_cases cz : C F W x z
    · have s := count_mono (S := N F (C F W x) z) (T := fun w => w = y) fun w hw =>
        Classical.byContradiction fun e =>
          b.tf y z w ⟨all z cz ne,hw.2,F.symm (all w hw.1 e)⟩
      rwa [count_singleton] at s
    · exact b.low hx hz cz
  have u : over (remote F W x) (fun z => (into F (C F W x) z : Int)) ≤
      (count (remote F W x) : Int) * 1 + (count (fun z => z = y) : Int) * 2 := by
    unfold over
    rw [← total_keep,← total_keep,← total_add]
    apply total_le
    intro z
    by_cases eq : z = y
    · subst z
      simp [keep,hy.1]
      omega
    · by_cases hz : remote F W x z
      · have := bound z hz eq
        simp [keep,eq,hz]
        omega
      · simp [keep,hz,eq]
  rw [b.sumC hx,b.n12 hx,count_singleton] at u
  omega


/-- Equality forces the four vertices of C to induce a 4-cycle.
Every other non-neighbour has exactly one edge to that cycle. -/
theorem exactC (hx : W x) (hy : remote F W x y) :
    (into F (C F W x) y : Int) = 1 + keep (C F W x y) 1 := by
  refine tight (S := remote F W x) (f := fun z => (into F (C F W x) z : Int))
    (g := fun z => 1 + keep (C F W x z) 1) ?_ ?_ y hy
  · intro z hz
    by_cases cz : C F W x z
    · have := b.high hx cz
      simp [keep,cz]
      omega
    · have := b.low hx hz cz
      simp [keep,cz]
      omega
  · rw [b.sumC hx]
    have eq : over (remote F W x) (fun z => 1 + keep (C F W x z) 1) =
        (count (remote F W x) : Int) + count (C F W x) := by
      unfold over
      rw [← indicator,← indicator,← total_add]
      apply total_congr
      intro z
      by_cases hz : remote F W x z <;> simp [keep,C,hz]
    rw [eq,b.n12 hx,b.countC hx]
    decide


theorem sumN (hx : W x) :
    over (N F W x) (fun z => (into F (C F W x) z : Int)) = 4 := by
  rw [swap]
  have eq : over (C F W x) (fun z => (into F (N F W x) z : Int)) =
      (count (C F W x) : Int) * 1 := by
    apply constSum
    intro z hz
    simp [hz.2]
  rw [eq,b.countC hx]
  rfl

/-- Count edges from the neighbours of y into C(x). The vertex x
contributes zero. Each of the other four contributes one, plus
one more if it lies on the cycle. -/
theorem fromN (hx : W x) (hy : N F W x y) :
    over (N F W y) (fun z => (into F (C F W x) z : Int)) =
      4 + (into F (C F W x) y : Int) := by
  have eq : over (N F W y) (fun z => (into F (C F W x) z : Int)) +
      (count (fun z => z = x) : Int) =
      (count (N F W y) : Int) + (count (N F (C F W x) y) : Int) := by
    unfold over
    rw [← indicator,← indicator,← indicator,← total_add,← total_add]
    apply total_congr
    intro z
    by_cases e : z = x
    · subst z
      have zero : into F (C F W x) x = 0 :=
        count_empty fun _ h => h.1.1.2.2 h.2
      have no : ¬ C F W x x := fun h => h.1.2.1 rfl
      simp [N,keep,zero,no,hx,F.symm hy.2]
    · by_cases nz : N F W y z
      · have t : remote F W x z := ⟨nz.1,e,fun xz => b.tf x y z ⟨hy.2,nz.2,F.symm xz⟩⟩
        simp only [b.exactC hx t]
        have yz : F.adj y z := nz.2
        simp [keep,N,e,nz.1,yz]
        all_goals grind
      · have no : ¬ N F (C F W x) y z := fun h => nz ⟨h.1.1.1,h.2⟩
        simp [keep,e,nz,no]
  rw [count_singleton,show count (N F W y) = 5 from b.reg hy.1] at eq
  change _ + 1 = _ + (into F (C F W x) y : Int) at eq
  omega


/-- The same edge count read from C(x). Adjacent vertices have
no common neighbour, members of C(y) have one and the rest two. -/
theorem fromC (hx : W x) (hy : N F W x y) :
    over (C F W x) (fun z => (into F (N F W y) z : Int)) +
      2 * (into F (C F W x) y : Int) +
      count (fun z => C F W x z ∧ C F W y z) = 8 := by
  have eq : over (C F W x) (fun z => (into F (N F W y) z : Int)) +
      2 * (count (N F (C F W x) y) : Int) +
      count (fun z => C F W x z ∧ C F W y z) = (count (C F W x) : Int) * 2 := by
    unfold over
    rw [← indicator,← indicator,← total_keep,← total_mul,← total_add,← total_add]
    apply total_congr
    intro z
    by_cases cz : C F W x z
    · by_cases yz : F.adj y z
      · have zero : into F (N F W y) z = 0 :=
          count_empty fun w h => b.tf y z w ⟨yz,h.2,F.symm h.1.2⟩
        have no : ¬ C F W y z := fun h => h.1.2.2 yz
        simp [N,keep,cz,yz,no,zero]
      · have r : remote F W y z :=
          ⟨cz.1.1,fun e => cz.1.2.2 (e.symm ▸ hy.2),yz⟩
        have := b.degrees hy.1 r
        have := b.split r
        by_cases cy : C F W y z
        · have := cy.2
          simp [keep,cz,cy,show ¬ N F (C F W x) y z from fun h => yz h.2]
          omega
        · have : into F (N F W y) z ≠ 1 := fun e => cy ⟨r,e⟩
          simp [keep,cz,cy,show ¬ N F (C F W x) y z from fun h => yz h.2]
          omega
    · simp [N,keep,cz]
  rw [b.countC hx] at eq
  exact eq

theorem intersection (hx : W x) (hy : N F W x y) :
    3 * into F (C F W x) y + count (fun z => C F W x z ∧ C F W y z) = 4 := by
  have a := b.fromN hx hy
  have c := b.fromC hx hy
  rw [swap] at a
  omega


/-- Four incidences distributed over five neighbours leave some
adjacent partner with identical C. -/
theorem partner (hx : W x) : ∃ y, N F W x y ∧ (∀ z, C F W x z → C F W y z) := by
  have zero : ∃ y, N F W x y ∧ into F (C F W x) y = 0 := by
    apply Classical.byContradiction
    intro no
    have h : (count (N F W x) : Int) * 1 ≤
        over (N F W x) (fun z => (into F (C F W x) z : Int)) := by
      rw [← total_keep]
      apply total_le
      intro z
      by_cases nz : N F W x z
      · have : into F (C F W x) z ≠ 0 := fun e => no ⟨z,nz,e⟩
        simp [keep,nz]
        omega
      · simp [keep,nz]
    rw [b.sumN hx,show count (N F W x) = 5 from b.reg hx] at h
    omega
  obtain ⟨y,hy,zero⟩ := zero
  refine ⟨y,hy,?_⟩
  intro z hz
  apply Classical.byContradiction
  intro no
  have l := count_lt (S := fun t => C F W x t ∧ C F W y t) (T := C F W x)
    (fun _ h => h.1) hz (fun h => no h.2)
  rw [b.countC hx] at l
  have := b.intersection hx hy
  omega

/-- A neighbour seeing C intersects it in exactly one vertex of its
own C. The partner of that vertex would give a second one. -/
theorem impossible : False := by
  obtain ⟨x,hx⟩ := pick (S := W) (by rw [b.n]; decide)
  have pos : 0 < count (C F W x) := by rw [b.countC hx]; decide
  obtain ⟨u,hu⟩ := pick pos
  have has : 0 < count (N F (N F W x) u) := by
    change 0 < into F (N F W x) u
    rw [hu.2]
    decide
  obtain ⟨y,hy,uy⟩ := pick has
  have lo := count_mono (S := fun z => z = u) (T := N F (C F W x) y)
    (fun _ e => e.symm ▸ (show N F (C F W x) y u from ⟨hu,F.symm uy⟩))
  rw [count_singleton] at lo
  change 1 ≤ into F (C F W x) y at lo
  have i := b.intersection hx hy
  let I := fun z => C F W x z ∧ C F W y z
  change 3 * into F (C F W x) y + count I = 4 at i
  have k : count I = 1 := by omega
  obtain ⟨z,hz⟩ := pick (S := I) (by rw [k]; decide)
  obtain ⟨t,ht,f⟩ := b.partner hz.1.1.1
  have it : I t :=
    ⟨csymm ht.1 (f x (csymm hx hz.1)),csymm ht.1 (f y (csymm hy.1 hz.2))⟩
  have e := one (A := I) (by omega) hz it
  exact F.loopless t (e ▸ ht.2)

end Base
end Eighteen

theorem w5 {F : Host} {W : Set67} (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 5) :
    count W ≤ 17 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,sub,n⟩ := Exterior41.select (P := W) (k := 18) (by omega)
  exact Eighteen.Base.impossible (F := F) (W := A)
    ⟨tf,fun S s ind => bound S (fun x h => sub x (s x h)) ind,n⟩

end Erdos151.Order67.Private41
