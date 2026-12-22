import order67_lean.pathrank.Core
import order67_lean.histogram27.Mantel

/-! Incidence accounting for a prescribed failure in an individual witness.
The induced degree may exceed the degree in the minimal failure. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 Lower33
open scoped Classical

variable {G Q H : Host} {u v x y z : V}

def omitted (Q H : Host) : Set67 := fun t => support Q t ∧ ¬ support H t
noncomputable def keptDegree (Q H : Host) (x : V) := degree (cut Q (support H)) x
noncomputable def omittedExcess (Q H : Host) :=
  total fun x => keep (omitted Q H x) (weight Q x)
noncomputable def omittedHeavy (Q H : Host) :=
  count fun x => omitted Q H x ∧ 9 ≤ degree Q x
noncomputable def omittedEdges (Q H : Host) := edges (cut Q (omitted Q H))
noncomputable def loss (Q H : Host) : Int :=
  8 * (count (omitted Q H) : Int) + 2 * omittedExcess Q H - 2 * omittedEdges Q H

theorem omitted_size (sub : Sub H Q) :
    order H + count (omitted Q H) = order Q := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ ⟨y,e⟩ => ⟨y,sub e⟩)
      (fun _ h => h.1) (fun _ h k => k.2 h)
  · exact count_cover_le (fun x h => (Classical.em (support H x)).imp_right (fun a => ⟨h,a⟩))

theorem two_omitted (vout : omitted Q H v) (uout : omitted Q H u) (e : Q.adj v u) :
    2 ≤ count (omitted Q H) := by
  have a := count_disjoint_le (S := fun x => x = v) (T := fun x => x = u)
    (U := omitted Q H) (fun _ h => h.symm ▸ vout) (fun _ h => h.symm ▸ uout)
    (fun _ h k => Q.loopless v ((k.symm.trans h) ▸ e))
  rw [count_singleton,count_singleton] at a
  exact a

theorem omitted_internal (eight : MinEight Q) (H : Host) :
    8 * (count (omitted Q H) : Int) + 2 * (omittedHeavy Q H : Int) -
      2 * omittedEdges Q H ≤ loss Q H := by
  have le : (omittedHeavy Q H : Int) ≤ omittedExcess Q H := by
    unfold omittedHeavy omittedExcess
    rw [← indicator]
    apply total_le
    intro x
    by_cases a : omitted Q H x
    · have := eight x a.1
      simp only [keep,a,true_and,if_true,weight,a.1]
      split <;> omega
    · simp [keep,a]
  unfold loss
  omega

private theorem degree_partition (Q H : Host) (x : V) :
    into Q (support H) x + into Q (omitted Q H) x = degree Q x := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ a => a.2) (fun _ a => a.2) (fun _ a b => b.1.2 a.1)
  · apply count_cover_le
    intro y e
    by_cases a : support H y
    · exact .inl ⟨a,e⟩
    · exact .inr ⟨⟨⟨x,Q.symm e⟩,a⟩,e⟩

private theorem omitted_balance (Q H : Host) :
    twice Q = twice (cut Q (support H)) + twice (cut Q (omitted Q H)) +
      mass Q (support H) (omitted Q H) + mass Q (omitted Q H) (support H) := by
  unfold mass
  rw [← sum_degree,← sum_degree,← sum_degree,← total_add,← total_add,← total_add]
  apply total_congr
  intro x
  have d := degree_partition Q H x
  by_cases a : support H x
  · have b : ¬ omitted Q H x := fun h => h.2 a
    have off : degree (cut Q (omitted Q H)) x = 0 := count_empty fun _ h => b h.2.1
    simp only [inside_degree a,off,keep,a,b,if_true,if_false]
    omega
  · have off : degree (cut Q (support H)) x = 0 := count_empty fun _ h => a h.2.1
    by_cases b : omitted Q H x
    · simp only [inside_degree b,off,keep,a,b,if_true,if_false]
      omega
    · have off' : degree (cut Q (omitted Q H)) x = 0 := count_empty fun _ h => b h.2.1
      have iso : ¬ support Q x := fun hx => b ⟨hx,a⟩
      simp [off,off',keep,a,b,isolated iso]

private theorem omitted_sum (Q H : Host) :
    omittedExcess Q H = twice (cut Q (omitted Q H)) +
      mass Q (omitted Q H) (support H) - 8 * (count (omitted Q H) : Int) := by
  unfold omittedExcess mass
  rw [← sum_degree,← indicator,← total_mul,← total_add,← total_sub]
  apply total_congr
  intro x
  by_cases a : omitted Q H x
  · have := degree_partition Q H x
    simp only [weight,keep,a,if_true,a.1,inside_degree a]
    omega
  · have off : degree (cut Q (omitted Q H)) x = 0 := count_empty fun _ h => a h.2.1
    simp [keep,a,off]

theorem induced_support (sub : Sub H Q) :
    support (cut Q (support H)) = support H := by
  funext x
  exact propext ⟨fun ⟨_,h⟩ => h.2.1, fun ⟨y,e⟩ =>
    ⟨y,sub e,⟨y,e⟩,⟨x,H.symm e⟩⟩⟩

theorem loss_exact (sub : Sub H Q) :
    exc Q - loss Q H = exc (cut Q (support H)) := by
  have n := omitted_size sub
  have t := omitted_balance Q H
  rw [mass_symm Q (support H),twice_edges (cut Q (omitted Q H))] at t
  have m := omitted_sum Q H
  rw [twice_edges] at m
  have eq : order (cut Q (support H)) = order H := by
    unfold order
    rw [induced_support sub]
  unfold exc loss omittedEdges
  omega

theorem kept_mono (sub : Sub H Q) (x : V) : degree H x ≤ keptDegree Q H x :=
  degree_mono (H := cut Q (support H)) (fun i j e => ⟨sub e,⟨j,e⟩,⟨i,H.symm e⟩⟩) x

theorem kept_bounds (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sx : support H x) (out : ¬ support H v) (vx : Q.adj v x) :
    8 - (count (omitted Q H) : Int) ≤ (keptDegree Q H x : Int) ∧
      keptDegree Q H x ≤ 12 := by
  have lo := minimum k w x ⟨v,Q.symm vx⟩
  have hi := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) x) (degree_le k cap x)
  have sub : into Q (omitted Q H) x ≤ count (omitted Q H) := count_mono fun _ h => h.1
  have add := degree_partition Q H x
  have dec : into Q (support H) x < degree Q x :=
    count_lt (fun _ h => h.2) (Q.symm vx) (fun h => out h.1)
  unfold keptDegree
  rw [inside_degree sx]
  omega

theorem loss_bound (sub : Sub H Q) {X : Set67} (inside : ∀ i, X i → support H i) :
    exc Q - loss Q H ≥
      (total fun w => keep (¬ X w) (weight H w)) +
      (total fun i => keep (X i) ((keptDegree Q H i : Int) - 8)) := by
  rw [loss_exact sub,← total_add]
  unfold exc
  rw [← sum_weight]
  apply total_le
  intro i
  have h := kept_mono sub i
  unfold keptDegree at h
  by_cases a : X i
  · simp [weight,induced_support sub,keep,a,inside i a,keptDegree]
  · simp [weight,induced_support sub,keep,a]
    omega

theorem PathCore.loss_bound_path (p : PathCore Q H v x y z) :
    exc Q - loss Q H ≥
      (total fun w => keep (¬ pathSet x y z w) (weight H w)) +
      ((keptDegree Q H x : Int) - 8) + ((keptDegree Q H y : Int) - 8) +
      ((keptDegree Q H z : Int) - 8) := by
  have := loss_bound p.subQ p.supp
  rw [p.total_path] at this
  omega

/-- Adjacent eights have at most one common neighbour of degree eight. -/
def LightDiamond (Q : Host) : Prop :=
  ∀ w i j t, degree Q w = 8 → degree Q i = 8 → degree Q j = 8 → degree Q t = 8 →
    Q.adj w i → Q.adj w j → Q.adj w t → Q.adj i j → Q.adj i t → j = t

private theorem six_two (eight : MinEight Q) (sx : support H x)
    (size : count (omitted Q H) = 2) (kx : keptDegree Q H x = 6) :
    degree Q x = 8 ∧ ∀ t, omitted Q H t → Q.adj t x := by
  have sum := degree_partition Q H x
  unfold keptDegree at kx
  rw [inside_degree sx] at kx
  have d : degree Q x ≥ 8 := eight x (by
    apply Classical.byContradiction
    intro s
    rw [isolated s] at sum
    omega)
  have bound : into Q (omitted Q H) x ≤ count (omitted Q H) := count_mono fun _ h => h.1
  refine ⟨by omega,fun t out => ?_⟩
  apply Classical.byContradiction
  intro neg
  have : into Q (omitted Q H) x < count (omitted Q H) :=
    count_lt (fun _ h => h.1) out (fun h => neg (Q.symm h.2))
  omega

theorem pair_diamond (eight : MinEight Q) (diamond : LightDiamond Q)
    (e : Q.adj v u) (vout : omitted Q H v) (uout : omitted Q H u)
    (size : count (omitted Q H) = 2) (light : omittedHeavy Q H = 0)
    (sx : support H x) (sy : support H y) (ne : x ≠ y) :
    (keptDegree Q H x : Int) ≠ 6 ∨ (keptDegree Q H y : Int) ≠ 6 := by
  have low (i) (o : omitted Q H i) : degree Q i = 8 := by
    have a := eight i o.1
    by_cases b : 9 ≤ degree Q i
    · have t : count (fun j => j = i) ≤ omittedHeavy Q H :=
        count_mono (fun _ h => h.symm ▸ (show omitted Q H i ∧ 9 ≤ degree Q i from ⟨o,b⟩))
      rw [count_singleton] at t
      omega
    omega
  by_cases kx : keptDegree Q H x = 6
  · right
    intro ky
    obtain ⟨dx,ax⟩ := six_two eight sx size kx
    obtain ⟨dy,ay⟩ := six_two eight sy size (by omega)
    exact ne (diamond v u x y (low v vout) (low u uout) dx dy
      e (ax v vout) (ay v vout) (ax u uout) (ay u uout))
  left
  omega

theorem mass_eq (Q : Host) (P : Set67) : mass Q P P = 2 * edges (cut Q P) := by
  unfold mass
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro x
  by_cases a : P x
  · simp [keep,a,inside_degree a]
  · have off : degree (cut Q P) x = 0 := count_empty fun _ e => a e.2.1
    simp [keep,a,off]

theorem part_bound {A B P : Set67}
    (a : ∀ x, A x → P x) (b : ∀ x, B x → P x) (dis : ∀ x, A x → ¬ B x)
    (cov : ∀ x, P x → A x ∨ B x) (deg : ∀ x, B x → into Q P x ≤ count A) :
    (count P : Int) = (count A : Int) + count B ∧
    mass Q P P ≤ mass Q A A + 2 * ((count A : Int) * count B) := by
  have split := Nat.le_antisymm (count_cover_le cov) (count_disjoint_le a b dis)
  refine ⟨by omega,?_⟩
  suffices mass Q P P ≤ mass Q A A + (count A : Int) * count B + (count B : Int) * count A by
    rw [Int.mul_comm (count B : Int) (count A : Int)] at this
    omega
  unfold mass
  rw [← total_keep,← total_keep,← total_add,← total_add]
  apply total_le
  intro x
  by_cases px : P x
  · rcases cov x px with ax | bx
    · have h : into Q P x ≤ into Q A x + count B := by
        apply count_cover_le
        intro i t
        exact (cov i t.1).imp_left fun ai => ⟨ai,t.2⟩
      simp [keep,px,ax,dis x ax]; omega
    · have na : ¬ A x := fun h => dis x h bx
      simpa [keep,px,na,bx] using deg x bx
  · simp [keep,px,show ¬ A x from fun h => px (a x h),show ¬ B x from fun h => px (b x h)]

theorem maxcut (Q : Host) (P : Set67) (nonempty : ∃ v, P v) :
    ∃ (A B : Set67) (v : V), P v ∧ (∀ x, P x → into Q P x ≤ count A) ∧ (∀ x, A x → P x ∧ Q.adj v x) ∧
        (count P : Int) = (count A : Int) + count B ∧
        mass Q P P ≤ mass Q A A + 2 * ((count A : Int) * count B) := by
  obtain ⟨u,pu⟩ := nonempty
  obtain ⟨v,pv,best⟩ := minimise (fun i => count P - into Q P i) P u pu
  let A := fun i => P i ∧ Q.adj v i
  let B := fun i => P i ∧ ¬ Q.adj v i
  refine ⟨A,B,v,pv,?_,fun _ h => h,part_bound (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h k => k.2 h.2) ?_ ?_⟩
  · intro x px
    have := best x px
    have d : into Q P x ≤ count P := count_mono fun _ hx => hx.1
    change into Q P x ≤ into Q P v
    omega
  · intro x px
    exact (Classical.em (Q.adj v x)).imp (fun h => ⟨px,h⟩) (fun h => ⟨px,h⟩)
  · intro x h
    have := best x h.1
    have d : into Q P x ≤ count P := count_mono fun _ hx => hx.1
    change into Q P x ≤ into Q P v
    omega

private theorem square (n : Int) : 0 ≤ n*n := by
  rcases Int.le_total 0 n with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem turan_num {a b m : Int} (h : 2*m ≤ a*a + 4*(a*b)) : 3*m ≤ 2*((a+b)*(a+b)) := by
  have sq := square (a - (b+b))
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm b a] at sq ⊢
  omega

private theorem partition_mantel {A : Set67} (k : K4Free Q)
    (a : ∀ i, A i → Q.adj v i) : 2 * mass Q A A ≤ (count A : Int) * count A := by
  have tf : ∀ i j t, ¬ Tri (cut Q A) i j t :=
    fun i j t tri => k v i j t (a i tri.1.2.1) (a j tri.2.1.2.1)
      (a t tri.2.2.2.1) (tri.mono (cut_sub ..))
  have eq : mass (cut Q A) A A = mass Q A A := by
    rw [mass_eq,mass_eq]
    have : cut (cut Q A) A = cut Q A :=
      Graph.ext (cut_sub ..) fun _ _ e => ⟨e,e.2⟩
    rw [this]
  have t := Weighted27.mantel tf A
  rw [eq] at t
  exact t

theorem omitted_turan (k : K4Free Q) (H : Host) :
    3 * omittedEdges Q H ≤ (count (omitted Q H) : Int) * count (omitted Q H) := by
  let P := omitted Q H
  have h : 3 * mass Q P P ≤ 2 * ((count P : Int) * count P) := by
    by_cases ex : ∃ v, P v
    · obtain ⟨A,B,v,_,_,a,size,bd⟩ := maxcut Q P ex
      have t := partition_mantel (v := v) (A := A) k (fun i h => (a i h).2)
      rw [size]
      exact turan_num (by omega)
    · have nil : mass Q P P = 0 := by
        unfold mass
        rw [← total_zero]
        exact total_congr fun i => by simp [keep,show ¬ P i from fun hi => ex ⟨i,hi⟩]
      rw [nil]
      have := square (count P : Int)
      omega
  rw [mass_eq] at h
  change 3 * edges (cut Q P) ≤ (count P : Int) * count P
  omega

private theorem light_num {a b m : Int} (h : m ≤ a + 2*(a*b)) :
    8*m ≤ (2*(a+b)+1)*(2*(a+b)+1) := by
  have sq := square ((a+a) - (b+b+1))
  simp only [Int.two_mul,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.one_mul,
    Int.mul_one,Int.mul_comm b a] at sq ⊢
  omega

theorem light_mass (diamond : LightDiamond Q) (P : Set67)
    (light : ∀ i, P i → degree Q i = 8) (ex : ∃ v, P v) :
    8 * mass Q P P ≤ (2*(count P : Int)+1)*(2*(count P : Int)+1) := by
  obtain ⟨A,B,v,pv,_,a,size,bd⟩ := maxcut Q P ex
  have bound : mass Q A A ≤ (count A : Int) := by
    unfold mass
    rw [← indicator]
    apply total_le
    intro i
    by_cases ai : A i
    · have cap : into Q A i ≤ 1 := by
        by_cases has : ∃ j, A j ∧ Q.adj i j
        · obtain ⟨j,aj,ij⟩ := has
          have h : into Q A i ≤ count (fun t => t = j) := by
            apply count_mono
            intro t ht
            exact diamond v i t j (light v pv) (light i (a i ai).1)
              (light t (a t ht.1).1) (light j (a j aj).1)
              (a i ai).2 (a t ht.1).2 (a j aj).2 ht.2 ij
          rw [count_singleton] at h
          exact h
        · have nil : into Q A i = 0 := count_empty fun j h => has ⟨j,h⟩
          omega
      simp [keep,ai]; omega
    · simp [keep,ai]
  rw [size]
  exact light_num (by omega)

/-- If there is at most one omitted heavy, the mixed contribution costs
at most the size of the light part. The light graph uses only the diamond
test. Its maximum neighbourhood has internal degree at most one. -/
theorem omitted_light (eight : MinEight Q) (diamond : LightDiamond Q)
    (r : 9 ≤ (count (omitted Q H) : Int)) (h : (omittedHeavy Q H : Int) ≤ 1) :
    ∃ b : Int, omittedEdges Q H ≤ b + (omittedHeavy Q H : Int) *
        ((count (omitted Q H) : Int) - omittedHeavy Q H) ∧
      16*b ≤ (2*((count (omitted Q H) : Int) - omittedHeavy Q H)+1)*
        (2*((count (omitted Q H) : Int) - omittedHeavy Q H)+1) := by
  let A : Set67 := fun i => omitted Q H i ∧ degree Q i = 8
  let B : Set67 := fun i => omitted Q H i ∧ 9 ≤ degree Q i
  change (count B : Int) ≤ 1 at h
  have deg (i) (bi : B i) : into Q (omitted Q H) i ≤ count A := by
    apply count_mono
    intro j t
    have lo := eight j t.1.1
    have hi : ¬ 9 ≤ degree Q j := fun hh =>
      Q.loopless i ((one (A := B) (by omega) ⟨t.1,hh⟩ bi) ▸ t.2)
    exact ⟨t.1,by omega⟩
  have cov (i) (hi : omitted Q H i) : A i ∨ B i := by
    have := eight i hi.1
    by_cases d : degree Q i = 8
    · exact .inl ⟨hi,d⟩
    exact .inr ⟨hi,by omega⟩
  obtain ⟨size,bd⟩ := part_bound (A := A) (B := B) (fun _ a => a.1) (fun _ b => b.1)
    (fun _ a b => by have := a.2; have := b.2; omega) cov deg
  have ex : ∃ i, A i := by
    apply Classical.byContradiction
    intro no
    have nil : count A = 0 := count_empty fun i hi => no ⟨i,hi⟩
    omega
  have cap := light_mass diamond A (fun _ t => t.2) ex
  rw [mass_eq,mass_eq,Int.mul_comm (count A : Int) (count B : Int)] at bd
  rw [mass_eq] at cap
  refine ⟨edges (cut Q A),?_⟩
  have eq : (count (omitted Q H) : Int) - omittedHeavy Q H = count A := by
    change (count (omitted Q H) : Int) - count B = count A
    omega
  rw [eq]
  change edges (cut Q (omitted Q H)) ≤ edges (cut Q A) + (count B : Int) * count A ∧ _
  omega


/-- Equality in the ten-vertex Turán bound forces maximum degree seven. -/
private theorem tenMax {P : Set67} (k : K4Free Q) (size : count P = 10)
    (many : 66 ≤ mass Q P P) : ∀ i, P i → into Q P i ≤ 7 := by
  have ex : ∃ v, P v := by
    apply Classical.byContradiction
    intro no
    have nil : count P = 0 := count_empty fun i hi => no ⟨i,hi⟩
    omega
  obtain ⟨A,B,v,_,maxd,a,n,bd⟩ := maxcut Q P ex
  have t := partition_mantel (v := v) (A := A) k (fun i h => (a i h).2)
  intro i pi
  have := maxd i pi
  by_cases small : count A ≤ 7
  · omega
  have cases : (count A = 8 ∧ count B = 2) ∨
      (count A = 9 ∧ count B = 1) ∨ (count A = 10 ∧ count B = 0) := by omega
  rcases cases with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at bd <;> rw [x] at t <;>
    simp at t bd <;> omega

theorem light_common (eight : MinEight Q) (diamond : LightDiamond Q)
    (e : Q.adj x y) (dx : degree Q x = 8) (dy : degree Q y = 8) :
    into Q (omitted Q H) x + into Q (omitted Q H) y ≤
      count (omitted Q H) + omittedHeavy Q H + 1 := by
  let P := omitted Q H
  let U := fun i => P i ∧ Q.adj x i
  let T := fun i => P i ∧ Q.adj y i
  let C := fun i => P i ∧ Q.adj x i ∧ Q.adj y i ∧ degree Q i = 8
  let B := fun i => P i ∧ 9 ≤ degree Q i
  have few : count C ≤ 1 := by
    by_cases ex : ∃ i, C i
    · obtain ⟨i,a⟩ := ex
      have cp : count C ≤ count (fun j => j = i) :=
        count_mono fun j b => diamond x y j i dx dy b.2.2.2 a.2.2.2
          e b.2.1 a.2.1 b.2.2.1 a.2.2.1
      rw [count_singleton] at cp
      exact cp
    · rw [count_empty fun i hi => ex ⟨i,hi⟩]; decide
  have bound : (count U : Int) + count T ≤ (count P : Int) + count B + count C := by
    rw [← indicator,← indicator,← indicator,← indicator,← indicator,
      ← total_add,← total_add,← total_add]
    apply total_le
    intro i
    by_cases pi : P i
    · have := eight i pi.1
      by_cases a : Q.adj x i <;> by_cases b : Q.adj y i <;>
        simp [keep,U,T,pi,a,b,B,C] <;> split <;> first | omega | split <;> omega
    · simp [keep,U,T,pi,B,C]
  change count U + count T ≤ count P + count B + 1
  omega

/-- The light vertices at internal degree seven would be independent,
but there would be at least four and a seven can miss at most three. -/
theorem omitted_ten (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (r : (count (omitted Q H) : Int) = 10) (h : (omittedHeavy Q H : Int) = 2) :
    omittedEdges Q H ≤ 32 := by
  let P := omitted Q H
  let B := fun i => P i ∧ 9 ≤ degree Q i
  let L := fun i => P i ∧ degree Q i = 8 ∧ 7 ≤ into Q P i
  apply Int.le_of_not_gt
  intro large
  have many : 66 ≤ mass Q P P := by
    rw [mass_eq]
    change 66 ≤ 2 * omittedEdges Q H
    omega
  have maxd := tenMax (P := P) k (by change (count P : Int) = 10 at r; omega) many
  have sum : mass Q P P ≤ (count P : Int) * 6 + count B + count L := by
    rw [← total_keep,← indicator,← indicator,← total_add,← total_add]
    apply total_le
    intro i
    by_cases pi : P i
    · have lo := eight i pi.1
      have hi := maxd i pi
      simp only [keep,B,L,pi,if_true,true_and]
      split <;> split <;> omega
    · simp [keep,B,L,pi]
  have four : 4 ≤ count L := by
    change (count P : Int) = 10 at r
    change (count B : Int) = 2 at h
    omega
  have ex : ∃ i, L i := by
    apply Classical.byContradiction
    intro no
    have nil : count L = 0 := count_empty fun i hi => no ⟨i,hi⟩
    omega
  obtain ⟨i,hi⟩ := ex
  have dis : count L + into Q P i ≤ count P := by
    apply count_disjoint_le (fun _ a => a.1) (fun _ b => b.1)
    intro j hj e
    have bd := light_common (H := H) eight diamond e.2 hi.2.1 hj.2.1
    have gi := hi.2.2; have gj := hj.2.2; unfold P at gi gj
    omega
  change (count P : Int) = 10 at r
  have := hi.2.2
  omega

end Erdos151.Order67.PathRank
