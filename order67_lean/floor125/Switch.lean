import order67_lean.floor125.Assignment

/-! The local interface for Rank.md and Rank26.md, followed by the
double count and the equality-only gap used in Round 15. Coordinates
in this file are directed incidences of the individual witness. -/

namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

namespace Switch

abbrev Choice := List (V × V)

def Fits (Q : Host) (a : Choice) : Prop :=
  a.Nodup ∧ (∀ x y, (x,y) ∈ a ↔ edgeMask Q x y) ∧ Paired a (triangleList Q)


/-- A cycle in a star, represented by its positions and their assigned
spokes. The simple cycle in the assignment digraph uses these same
spokes. Position adjacencies refer to Q, not the ambient graph. -/
def Ring (Q : Host) (a : Choice) (x : V) (S : Set67) : Prop :=
  ∃ n : Nat, ∃ p : Fin (n+1) → V,
    (∀ i j, p i = p j → i = j) ∧
    (∀ i, S (p i)) ∧
    (∀ i, Q.adj x (p i)) ∧
    (∀ i, Q.adj (p i) (p (i+1))) ∧
    DirectedCycle Q a (fun i => if x < p i then (x,p i) else (p i,x))

theorem ring_length {Q : Host} {a : Choice} {x : V} {S : Set67}
    (four : K4Free Q) (odd : OddCycles Q a) (fa : Fits Q a) (r : Ring Q a x S) :
    5 ≤ count S := by
  obtain ⟨n,p,inj,sm,near,step,cyc⟩ := r
  have parity := odd fa.1 fa.2.1 fa.2.2 cyc
  have lb : 5 ≤ n+1 := by
    by_cases z : n = 0
    · subst n
      exact (Q.loopless _ (step 0)).elim
    by_cases t : n = 2
    · subst n
      exact (four x (p 0) (p 1) (p 2) (near 0) (near 1) (near 2)
        ⟨step 0,step 1,step 2⟩).elim
    omega
  have unique : ((List.finRange (n+1)).map p).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne h => ne (inj _ _ h)) (List.nodup_finRange _)
  have sub : (List.finRange (n+1)).map p ⊆
      (List.finRange 67).filter (fun v => decide (S v)) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    simp [sm]
  have card := unique.length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at card
  exact Nat.le_trans lb card

/-- At an assignment a, use both possible reversals at y. An absent
second cycle can use the identity reversal. An incidence (x,y) can
account for a gain or a drop only in the reversal through x at y. -/
structure Stars where
  cycle : Coordinates
  sw : Coordinates
  drop : Coordinates
  inside : Coordinates
  gain : Coordinates
  tree : V → V → Set67
  which : V → V → Bool
  rev : V → Bool → Choice

noncomputable def Stars.size (c : Stars) (x y : V) := count (c.tree x y)

def paid (c : Stars) (x y : V) := c.inside y x ∧ c.cycle x y

def charged (c : Stars) (x y : V) := c.sw x y ∨ c.drop x y ∨ paid c x y

/-- Distinct marks have disjoint feeder sets, and the interior
positions for distinct chosen switches are disjoint too. -/
def Groups (S T : Set67) (k : Nat) : Prop :=
  ∃ family : Coordinates, (∀ y, S y → k ≤ count (family y)) ∧
    (∀ y z, family y z → T z) ∧
    (∀ y y' z, family y z → family y' z → y = y')

theorem groups_le {S T : Set67} {k : Nat} (h : Groups S T k) :
    k * count S ≤ count T := by
  obtain ⟨family,sz,sub,unique⟩ := h
  have lower : total (fun y => keep (S y) (k : Int)) ≤
      total (fun y => total fun z => keep (family y z) 1) := by
    apply total_le
    intro y
    rw [indicator]
    by_cases sy : S y
    · rw [show keep (S y) (k : Int) = k from if_pos sy]
      have := sz y sy
      omega
    · rw [show keep (S y) (k : Int) = 0 from if_neg sy]
      omega
  have upper : total (fun z => total fun y => keep (family y z) 1) ≤
      total (fun z => keep (T z) 1) := by
    apply total_le
    intro z
    rw [indicator]
    by_cases ex : ∃ y, family y z
    · obtain ⟨y,hy⟩ := ex
      have bound := count_mono (S := fun i => family i z) (T := fun i => i = y)
        (fun i hi => unique i y z hi hy)
      rw [count_singleton] at bound
      rw [show keep (T z) 1 = 1 from if_pos (sub y z hy)]
      exact Int.ofNat_le.mpr bound
    · rw [count_empty (fun y hy => ex ⟨y,hy⟩)]
      unfold keep
      split <;> omega
  rw [total_keep,transpose (fun y z => keep (family y z) 1)] at lower
  rw [indicator] at upper
  rw [Nat.mul_comm]
  exact Int.ofNat_le.mp (by rw [Int.natCast_mul]; exact Int.le_trans lower upper)

/-- Local facts still required from the two main trees and the reversal
construction. No global bound on drops, gains, charges, or doubles. -/
structure Local (Q : Host) (two : Choice → Set67) (a : Choice) (c : Stars) : Prop where
  edge : ∀ x y, c.cycle x y → Q.adj x y
  ring : ∀ x, support Q x → Ring Q a x (c.cycle x)
  second : ∀ x, two a x → ∃ A B : Set67,
    Ring Q a x A ∧ Ring Q a x B ∧
    (∀ y, A y → c.cycle x y) ∧ (∀ y, B y → c.cycle x y) ∧ (∀ y, A y → ¬ B y)
  double : ∀ x y, c.cycle x y → c.cycle y x →
    c.sw x y ∨ c.drop x y ∨ c.sw y x ∨ c.drop y x
  switchAt : ∀ x y, c.sw x y → c.cycle x y ∧ c.cycle y x ∧ ¬ two a x
  dropAt : ∀ x y, c.drop x y → c.cycle x y ∧ c.cycle y x ∧ two a x
  interior : ∀ x, Groups (c.sw x) (c.inside x) 2
  feeds : ∀ x y, c.inside x y → Q.adj x y ∧ ¬ c.cycle x y
  marks : ∀ x, ¬ two a x →
    Groups (charged c x) (fun y => Q.adj x y ∧ ¬ c.cycle x y) 4
  reverse : ∀ y b, Fits Q (c.rev y b)
  loses : ∀ x y, c.drop x y → ¬ two (c.rev y (c.which x y)) x
  gains : ∀ x y b, ¬ two a x → two (c.rev y b) x → c.gain x y ∧ c.which x y = b
  subtree : ∀ x y, c.gain x y →
    ¬ two a x ∧ (∀ i, c.tree x y i → Q.adj x i ∧ ¬ c.cycle x i) ∧
    Ring Q (c.rev y (c.which x y)) x (c.tree x y)
  laminar : ∀ x y z, c.gain x y → c.gain x z → y ≠ z →
    (∀ i, c.tree x y i → ¬ c.tree x z i) ∨
    ((∀ i, c.tree x y i → c.tree x z i) ∧ ∃ i, c.tree x z i ∧ ¬ c.tree x y i) ∨
    ((∀ i, c.tree x z i → c.tree x y i) ∧ ∃ i, c.tree x y i ∧ ¬ c.tree x z i)

noncomputable def bit (P : Prop) : Int := keep P 1

noncomputable def row (R : Coordinates) (x : V) : Int := count (R x)

noncomputable def massOf (R : Coordinates) : Int := total (row R)

theorem row_eq (R : Coordinates) (x : V) :
    row R x = total (fun y => bit (R x y)) := (indicator _).symm

theorem reverse_total (R : Coordinates) :
    total (fun y => total fun x => bit (R x y)) = massOf R := by
  rw [← transpose (fun x y => bit (R x y))]
  exact total_congr fun x => (row_eq R x).symm

variable {Q : Host} {two : Choice → Set67} {a : Choice} {c : Stars}

/-- One reversal cannot reduce the number of two-cycle stars. Sum the
two local comparisons before exchanging origin and target. -/
theorem drops_le_gains (h : Local Q two a c)
    (least : ∀ d, Fits Q d → ¬ count (two d) < count (two a)) :
    massOf c.drop ≤ massOf c.gain := by
  have per (y : V) (b : Bool) :
      total (fun x => bit (c.drop x y ∧ c.which x y = b)) ≤
      total (fun x => bit (c.gain x y ∧ c.which x y = b)) := by
    have min := least _ (h.reverse y b)
    have bound := total_le (f := fun x =>
        bit (c.drop x y ∧ c.which x y = b) + bit (two (c.rev y b) x))
      (g := fun x => bit (c.gain x y ∧ c.which x y = b) + bit (two a x)) (by
        intro x
        by_cases d : c.drop x y ∧ c.which x y = b
        · have z := h.loses x y d.1
          rw [d.2] at z
          simp only [bit,keep,d,z,(h.dropAt x y d.1).2.2,if_true,if_false]
          split <;> omega
        by_cases t : two (c.rev y b) x
        · by_cases old : two a x
          · simp only [bit,keep,d,t,old,if_true,if_false]
            split <;> omega
          · have g := h.gains x y b old t
            unfold bit keep
            rw [if_neg d,if_pos t,if_pos g,if_neg old]
            omega
        · simp only [bit,keep,d,t,if_false]
          (repeat' split) <;> omega)
    simp only [total_add,bit,indicator] at bound
    simp only [bit,indicator]
    omega
  rw [← reverse_total,← reverse_total]
  apply total_le
  intro y
  have both (R : Coordinates) :
      total (fun x => bit (R x y ∧ c.which x y = true)) +
      total (fun x => bit (R x y ∧ c.which x y = false)) =
      total (fun x => bit (R x y)) := by
    rw [← total_add]
    apply total_congr
    intro x
    cases c.which x y <;> simp [bit,keep]
  rw [← both,← both]
  exact Int.add_le_add (per _ _) (per _ _)

/-- A gain creates a new cycle among the old off-cycle descendants.
Two disjoint qualifying subtrees would use at least fifteen positions. -/
theorem tree_size (h : Local Q two a c) (four : K4Free Q)
    (odd : ∀ d, Fits Q d → OddCycles Q d) {x y : V} (g : c.gain x y) :
    5 ≤ c.size x y ∧ c.size x y + count (c.cycle x) ≤ degree Q x := by
  obtain ⟨_,sub,r⟩ := h.subtree x y g
  have fit := h.reverse y (c.which x y)
  exact ⟨ring_length four (odd _ fit) fit r,
    count_disjoint_le (fun i e => (sub i e).1) (h.edge x) (fun i e => (sub i e).2)⟩

theorem distinct_sizes (h : Local Q two a c) (four : K4Free Q)
    (odd : ∀ d, Fits Q d → OddCycles Q d) (fa : Fits Q a) (hi : ∀ x, degree Q x ≤ 12)
    {x y z : V} (gy : c.gain x y) (gz : c.gain x z) (ne : y ≠ z) :
    c.size x y ≠ c.size x z := by
  rcases h.laminar x y z gy gz ne with disj|⟨sub,i,iz,iy⟩|⟨sub,i,iy,iz⟩
  · have ⟨ly,uy⟩ := tree_size h four odd gy
    have ⟨lz,_⟩ := tree_size h four odd gz
    have sx : support Q x := Classical.byContradiction fun no => by
      have := isolated no
      omega
    have len := ring_length four (odd _ fa) fa (h.ring x sx)
    let off := fun i => Q.adj x i ∧ ¬ c.cycle x i
    have atMost : count off + count (c.cycle x) ≤ degree Q x :=
      count_disjoint_le (fun _ e => e.1) (h.edge x) (fun _ e => e.2)
    have atLeast : c.size x y + c.size x z ≤ count off :=
      count_disjoint_le (h.subtree x y gy).2.1 (h.subtree x z gz).2.1 disj
    have := hi x
    omega
  · exact Nat.ne_of_lt (count_lt sub iz iy)
  · exact Ne.symm (Nat.ne_of_lt (count_lt sub iy iz))

/-- The distinct nested subtree sizes lie in [5,d-5]. -/
theorem gains_at (h : Local Q two a c)
    (four : K4Free Q) (odd : ∀ d, Fits Q d → OddCycles Q d)
    (fa : Fits Q a) (hi : ∀ x, degree Q x ≤ 12) (x : V) :
    count (c.gain x) ≤ degree Q x - 9 := by
  let ys := (List.finRange 67).filter fun y => decide (c.gain x y)
  have mem (y : V) : y ∈ ys ↔ c.gain x y := by simp [ys]
  have nd : ys.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have inj : (ys.map (c.size x)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun hy hz => distinct_sizes h four odd fa hi ((mem _).mp hy) ((mem _).mp hz)) nd
  have sub : ys.map (c.size x) ⊆ List.range' 5 (degree Q x - 9) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,u⟩ := tree_size h four odd ((mem _).mp hy)
    have supp : support Q x := Classical.byContradiction fun no => by
      have := isolated no
      omega
    have := ring_length four (odd _ fa) fa (h.ring x supp)
    exact List.mem_range'.mpr ⟨c.size x y - 5, by omega, by omega⟩
  have := inj.length_le_of_subset sub
  rw [List.length_map,List.length_range'] at this
  exact this

private theorem bounds (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  unfold bit keep
  split <;> omega

/-- If an edge is double, its selected end supplies one charge and
either a switch or a drop. For an interior position the opposite end
pays whenever it is on-cycle. If neither is on-cycle the edge term
pays for both potential incidences. -/
theorem edge_charge (h : Local Q two a c) (x y : V) :
    3 * (bit (c.cycle x y) + bit (c.cycle y x)) +
      (bit (c.inside x y) + bit (c.inside y x)) ≤
    3 * bit (Q.adj x y) + 2 * (bit (c.sw x y) + bit (c.sw y x)) +
      2 * (bit (c.drop x y) + bit (c.drop y x)) +
      (bit (charged c x y) + bit (charged c y x)) := by
  have yes {P : Prop} (p : P) : bit P = 1 := if_pos p
  have no {P : Prop} (p : ¬ P) : bit P = 0 := if_neg p
  have u (v w : V) : 0 ≤ 2 * bit (c.sw v w) + 2 * bit (c.drop v w) +
      bit (charged c v w) := by
    have := bounds (c.sw v w)
    have := bounds (c.drop v w)
    have := bounds (charged c v w)
    omega
  have token (v w : V) (d : c.sw v w ∨ c.drop v w) :
      3 ≤ 2 * bit (c.sw v w) + 2 * bit (c.drop v w) + bit (charged c v w) := by
    have hit : charged c v w := d.elim Or.inl (fun t => Or.inr (Or.inl t))
    have := bounds (c.sw v w)
    have := bounds (c.drop v w)
    rw [yes hit]
    rcases d with s|s <;> rw [yes s] <;> omega
  have off (v w : V) (d : c.cycle v w) : bit (c.inside v w) = 0 :=
    no fun i => (h.feeds v w i).2 d
  have one (v w : V) (d : c.cycle v w) :
      bit (c.inside w v) ≤ 2 * bit (c.sw v w) + 2 * bit (c.drop v w) +
        bit (charged c v w) := by
    by_cases hi : c.inside w v
    · have hit : charged c v w := .inr (.inr ⟨hi,d⟩)
      have := bounds (c.sw v w)
      have := bounds (c.drop v w)
      rw [yes hit,yes hi]
      omega
    · rw [no hi]
      exact u v w
  have := u x y
  have := u y x
  by_cases e : Q.adj x y
  · rw [yes e]
    by_cases p : c.cycle x y
    · rw [yes p,off x y p]
      by_cases q : c.cycle y x
      · rw [yes q,off y x q]
        rcases h.double x y p q with sw|dr|other
        · have := token x y (.inl sw)
          omega
        · have := token x y (.inr dr)
          omega
        · have := token y x other
          omega
      · rw [no q]
        have := one x y p
        omega
    rw [no p]
    by_cases q : c.cycle y x
    · rw [yes q,off y x q]
      have := one y x q
      omega
    rw [no q]
    have := bounds (c.inside x y)
    have := bounds (c.inside y x)
    omega
  · rw [no e,no (mt (h.edge x y) e),no (mt (h.edge y x) (fun t => e (Q.symm t))),
        no (show ¬ c.inside x y from fun t => e (h.feeds x y t).1),
        no (show ¬ c.inside y x from fun t => e (Q.symm (h.feeds y x t).1))]
    omega

theorem charges (h : Local Q two a c) :
    3 * (massOf c.cycle - edges Q) ≤ 2 * massOf c.drop + massOf (charged c) := by
  have sum := total_le fun x => total_le fun y => edge_charge h x y
  have rev (R : Coordinates) : total (fun x => total fun y => bit (R y x)) =
      total (fun x => total fun y => bit (R x y)) := (transpose (fun x y => bit (R x y))).symm
  simp only [total_add,total_mul] at sum
  rw [rev c.cycle,rev c.inside,rev c.sw,rev c.drop,rev (charged c)] at sum
  simp only [← row_eq] at sum
  have aux : 2 * massOf c.sw ≤ massOf c.inside := by
    unfold massOf
    rw [← total_mul]
    apply total_le
    intro x
    have := groups_le (h.interior x)
    unfold row
    omega
  have ed : massOf Q.adj = 2 * edges Q := (sum_degree Q).trans (twice_edges Q)
  have eta (R : Coordinates) : total (fun x => row R x) = massOf R := rfl
  simp only [eta] at sum
  omega

noncomputable def heavy (Q : Host) (S : Set67) (x : V) :=
  bit (support Q x) - bit (degree Q x = 8) - bit (S x)

theorem budget (h : Local Q two a c)
    (four : K4Free Q) (odd : ∀ d, Fits Q d → OddCycles Q d) (fa : Fits Q a) (lo : MinEight Q) (hi : ∀ x, degree Q x ≤ 12) (x : V) :
    15 * bit (support Q x) - 15 * bit (two a x) - heavy Q (two a) x ≤
      3 * row c.cycle x - 2 * row c.drop x - row (charged c) x ∧
    15 * bit (support Q x) + 5 * bit (two a x) - heavy Q (two a) x ≤
      3 * row c.cycle x - row (charged c) x ∧
    row c.gain x + 2 * bit (two a x) + heavy Q (two a) x ≤ weight Q x ∧
    row c.gain x ≤ 3 * heavy Q (two a) x := by
  have top := hi x
  have sub : count (c.cycle x) ≤ degree Q x := count_mono (h.edge x)
  have cost : count (charged c x) ≤ count (c.cycle x) := by
    apply count_mono
    rintro y (s|d|i)
    · exact (h.switchAt x y s).1
    · exact (h.dropAt x y d).1
    · exact i.2
  have dg : count (c.drop x) ≤ count (c.cycle x) :=
    count_mono fun y e => (h.dropAt x y e).1
  have long (y : V) (sy : support Q y) := ring_length four (odd _ fa) fa (h.ring y sy)
  have g := gains_at h four odd fa hi x
  unfold heavy bit keep row weight
  by_cases t : two a x
  · obtain ⟨A,B,r,s,ac,bc,disj⟩ := h.second x t
    have len : 10 ≤ count (c.cycle x) :=
      Nat.le_trans (Nat.add_le_add (ring_length four (odd _ fa) fa r) (ring_length four (odd _ fa) fa s))
        (count_disjoint_le ac bc disj)
    have z : count (c.gain x) = 0 := count_empty fun y e => (h.subtree x y e).1 t
    have sup : support Q x := Classical.byContradiction fun no => by
      have := isolated no
      omega
    simp only [keep,t,sup,if_true]
    split <;> omega
  have marks := groups_le (h.marks x t)
  have sum : count (fun y => Q.adj x y ∧ ¬ c.cycle x y) + count (c.cycle x) ≤ degree Q x :=
    count_disjoint_le (fun _ e => e.1) (h.edge x) (fun _ e => e.2)
  generalize count (fun y => Q.adj x y ∧ ¬ c.cycle x y) = spare at marks sum
  have z : count (c.drop x) = 0 := count_empty fun y e => t (h.dropAt x y e).2.2
  by_cases sup : support Q x
  · have len := long x sup
    have low := lo x sup
    simp only [keep,t,sup,if_true,if_false]
    split <;> omega
  · have := isolated sup
    simp only [keep,t,sup,if_false]
    split <;> omega

theorem gap (h : Local Q two a c)
    (four : K4Free Q) (odd : ∀ d, Fits Q d → OddCycles Q d) (fa : Fits Q a) (lo : MinEight Q) (hi : ∀ x, degree Q x ≤ 12)
    (least : ∀ d, Fits Q d → ¬ count (two d) < count (two a))
    (n : order Q = 27) (m : edges Q = 124) :
    count (fun v => degree Q v = 8) ≤ 8 ∨ 12 ≤ count (fun v => degree Q v = 8) := by
  have b₁ := total_le fun x => (budget h four odd fa lo hi x).1
  have b₂ := total_le fun x => (budget h four odd fa lo hi x).2.1
  have b₃ := total_le fun x => (budget h four odd fa lo hi x).2.2.1
  have b₄ := total_le fun x => (budget h four odd fa lo hi x).2.2.2
  have eta (R : Coordinates) : total (fun x => row R x) = massOf R := rfl
  simp only [heavy,total_add,total_sub,total_mul,eta,bit,indicator,sum_weight,
    twice_edges,n,m] at b₁ b₂ b₃ b₄
  have ch := charges h
  have dr := drops_le_gains h least
  unfold order at n
  generalize count (fun v => degree Q v = 8) = lights at b₁ b₂ b₃ b₄ ⊢
  omega

end Switch

open Switch

/-- It remains to construct the local reversal and mark data for a
minimizing assignment. The two-cycle predicate is fixed *before*
minimization. The no-even-cycle theorem applies to every reassignment. -/
structure SwitchInput (Q : Host) (lights : Nat) : Prop where
  lights_eq : lights = count (fun v => degree Q v = 8)
  four : K4Free Q
  lower : MinEight Q
  upper : ∀ x, degree Q x ≤ 12
  stars : (∀ a, Fits Q a → OddCycles Q a) →
    ∃ two : Choice → Set67, ∀ a, Fits Q a →
      (∀ d, Fits Q d → ¬ count (two d) < count (two a)) → ∃ c, Local Q two a c

theorem light_gap {Q : Host} {lights : Nat} (w : Minimal Q) (n : order Q = 27)
    (m : edges Q = 124) (eq : triangles Q = edges Q) (data : SwitchInput Q lights) :
    lights ≤ 8 ∨ 12 ≤ lights := by
  obtain ⟨start,fit⟩ := assignment w eq
  have odd : ∀ a, Fits Q a → OddCycles Q a := fun _ f =>
    odd_cycles (no_alternation w f.1 f.2.1 f.2.2)
  obtain ⟨two,stars⟩ := data.stars odd
  obtain ⟨a,fa,least⟩ := minimise (fun d => count (two d)) (Fits Q) start fit
  obtain ⟨c,h⟩ := stars a fa least
  rw [data.lights_eq]
  exact gap h data.four odd fa data.lower data.upper least n m

end Erdos151.Order67.Floor125
