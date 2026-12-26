import WitnessOrder.Response
import order67_lean.master.SmallScreenDiamond
import order67_lean.lowerdensity.PriceTen
import order67_lean.r13survival.Light

/-! The mask bound is extracted from Witness16.Screens. -/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Master
open scoped Classical

variable {Q : Host} {v : V} {r : List Nat}

private theorem local_mask_size (a : Frame Q v r) : a.mask (fun _ => False) < 2^r.length := by
  have low (L : List (Fin r.length)) :
      L.foldr (fun i b => (2^i.val : Nat) ||| b) 0 < 2^r.length := by
    induction L with
    | nil => exact Nat.two_pow_pos _
    | cons i L ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih
  have bound (X : Set67) : a.mask X < 2^r.length :=
    low ((List.finRange r.length).filter fun i => decide (X (a.f i) ∨ 9 ≤ degree Q (a.f i)))
  exact bound _

end Erdos151.Witness16

/-!
# Counting light positions in the eight-vertex link

An edge between vertices of degree eight has at most three common
neighbours, at most one of them of degree eight. Check the resulting
edge budget on the seven already classified link shapes.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

def heavy (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :=
  H.filter fun y => 9 ≤ Q.degree y

theorem split_light (k : Q.CliqueFree 4) (m : Minimal Q) (sub : H ⊆ sites Q) :
    (lights Q H).card + (heavy Q H).card = H.card := by
  have hs : heavy Q H = H.filter (fun y => ¬ Q.degree y = 8) := by
    ext y
    simp only [heavy,mem_filter]
    by_cases t : y ∈ H
    · have := minimum k m (sub t)
      simp only [t,true_and]
      omega
    simp [t]
  rw [hs]
  exact card_filter_add_card_filter_not ..

section
open Erdos151.Order67 Erdos151.Order67.PathRank Erdos151.Order67.LowerDensity
open Erdos151.Order67.Master
variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem degree_transport (R : SimpleGraph (Fin 67)) (a : Fin 67) :
    Reduction.degree (toOrderGraph R) a = R.degree a := by
  rw [← DirectBand.degree_eq]
  exact orderCount_eq_gcount (fun y => R.Adj a y)

theorem order_free (k : R.CliqueFree 4) : Reduction.K4Free (toOrderGraph R) :=
  fun _ _ _ _ p q r t => graphCliqueFour_false k p q r t.1 t.2.1 t.2.2

theorem joint_transport (R : SimpleGraph (Fin 67)) (a v : Fin 67) :
    Reduction.count (fun z => (toOrderGraph R).adj a z ∧ (toOrderGraph R).adj v z) =
      degIn R (R.neighborFinset a) v := by
  rw [orderCount_eq_gcount,gcount,degIn]
  congr 1
  ext z
  rw [Relabel.mem_set,mem_filter,mem_neighborFinset]
  rfl

theorem common_bound (k : R.CliqueFree 4) (m : Minimal R) {v} (e : R.Adj a v) :
    degIn R (R.neighborFinset a) v + 4 ≤ R.degree v := by
  have s := R13.root_strong (order_free k) (minimal_iff_orderMinimal.mp m)
    (x := v) ⟨a,e.symm⟩
  have t := s.codegree (order_free k) (show (toOrderGraph R).adj v a from e.symm)
  rw [degree_transport] at t
  rw [← joint_transport]
  simpa only [and_comm] using t

private def numLight (r : List ℕ) (p : ℕ) (i : Fin r.length) :=
  (List.finRange r.length).countP fun j =>
    (r.get i).testBit j.val && !(p.testBit j.val)

private def matched (r : List ℕ) (p : ℕ) : Bool :=
  (List.finRange r.length).all fun i => p.testBit i.val ||
    (decide (bits r.length (r.get i) ≤ 3) && decide (numLight r p i ≤ 1))

private def weight (r : List ℕ) :=
  ((List.finRange r.length).map fun i => bits r.length (r.get i)).sum

private def wide (r : List ℕ) (p : ℕ) :=
  (List.finRange r.length).any fun i =>
    p.testBit i.val && decide (4 ≤ bits r.length (r.get i))

private def linkCheck (c : Small.Case) : Bool :=
  let r := c.rows
  r.length != 8 || (decide (weight r ≤ 24) &&
    (List.range (2^r.length)).all fun p =>
      !matched r p || (decide (weight r ≤ 16 + 2 * bits r.length p) &&
        (bits r.length p != 2 || wide r p)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem link_checked : Small.cases89.all linkCheck = true := by decide +kernel

theorem eight_profile (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8) :
    mass R (R.neighborFinset a) ≤ 24 ∧
    mass R (R.neighborFinset a) ≤ 16 + 2*((heavy R (R.neighborFinset a)).card : ℤ) ∧
    ((heavy R (R.neighborFinset a)).card = 2 →
      ∃ y ∈ heavy R (R.neighborFinset a), 4 ≤ degIn R (R.neighborFinset a) y) := by
  let O := toOrderGraph R
  have f := order_free k
  have l := minimal_iff_orderMinimal.mp m
  have d : Reduction.degree O a = 8 := (degree_transport R a).trans da
  have root := R13.root_strong f l (WitnessCore.support_iff_degree_pos.mpr
    (show 0 < Reduction.degree O a by omega))
  obtain ⟨c,hc,⟨g⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 f root
    (fun _ e => l.two_triangles e) (small_census _ d.ge (by rw [d]; decide))
  let r := c.group.rows
  let base : Frame O a r := ⟨g.f,g.inj,g.adj,g.onto,g.row⟩
  let p := base.mask (fun _ => False)
  let h : Chart O a c.group p := base.chart (fun _ => False) c.group.paths c.group.masks
  have size : r.length = 8 := h.size.trans d
  have one (i : Fin r.length) : bits r.length (r.get i) = degIn R (R.neighborFinset a) (h.f i) := by
    rw [← joint_transport]
    have e := h.codegree i
    simp only [joint,and_true] at e
    exact e
  have eq : (weight r : ℤ) = mass R (R.neighborFinset a) := by
    have allSlots : (List.finRange r.length).toFinset = univ := by ext; simp
    rw [weight,← List.sum_toFinset _ (List.nodup_finRange r.length),allSlots,Nat.cast_sum]
    apply sum_bij (fun i _ => h.f i)
    · exact fun i _ => (mem_neighborFinset _ _ _).mpr (h.adj i)
    · exact fun _ _ _ _ e => h.inj e
    · intro y hy
      obtain ⟨i,hi⟩ := h.onto y ((mem_neighborFinset _ _ _).mp hy)
      exact ⟨i,mem_univ _,hi⟩
    · intro i _
      rw [one,valence]
  have mask : bits r.length p = (heavy R (R.neighborFinset a)).card := by
    trans Reduction.count (fun y => O.adj a y ∧ 9 ≤ Reduction.degree O y)
    · rw [bits,List.countP_eq_length_filter,← List.length_map (f := h.f)]
      apply List.Perm.length_eq
      apply h.perm _ _ (fun _ t => t.1)
      intro i
      simp only [h.heavy,h.adj,true_and]
    rw [orderCount_eq_gcount,gcount,heavy]
    congr 1
    ext y
    simp [graphSupport,O,degree_transport]
    exact fun _ => Iff.rfl
  have check : matched r p = true := by
    apply List.all_eq_true.mpr
    intro i _
    rw [Bool.or_eq_true]
    by_cases hi : p.testBit i.val
    · exact .inl hi
    right
    have lo := WitnessCore.minimum_degree f l (show Exterior41.support O (h.f i) from
      ⟨a,O.symm (h.adj i)⟩)
    have no : ¬ 9 ≤ Reduction.degree O (h.f i) := mt (h.heavy i).mpr hi
    change 8 ≤ Reduction.degree O (h.f i) at lo
    have di : Reduction.degree O (h.f i) = 8 := by omega
    have three := R13.light_codegree f l (h.adj i) d di
    have oneLight := small_diamond f l a _ (h.adj i) d di
    have count : numLight r p i =
        Reduction.count (fun z => O.adj a z ∧ O.adj (h.f i) z ∧ Reduction.degree O z = 8) := by
      rw [numLight,List.countP_eq_length_filter,← List.length_map (f := h.f)]
      apply List.Perm.length_eq
      apply h.perm _ _ (fun _ t => t.1)
      intro j
      have := WitnessCore.minimum_degree f l (show Exterior41.support O (h.f j) from
        ⟨a,O.symm (h.adj j)⟩)
      change 8 ≤ Reduction.degree O (h.f j) at this
      change ((c.group.rows.get i).testBit j.val && !(p.testBit j.val)) = true ↔
        O.adj a (h.f j) ∧ O.adj (h.f i) (h.f j) ∧ Reduction.degree O (h.f j) = 8
      rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h.heavy j,h.row i j]
      rw [and_iff_right (h.adj j)]
      apply and_congr_right
      intro _
      omega
    rw [joint_transport] at three
    rw [one,count]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true three,decide_eq_true oneLight⟩
  have ok := List.all_eq_true.mp link_checked _ hc
  change (r.length != 8 || _) = true at ok
  simp only [size,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok
  have test := List.all_eq_true.mp ok.2 p (List.mem_range.mpr (Witness16.local_mask_size base))
  change (!matched r p || (decide (weight r ≤ 16 + 2 * bits r.length p) &&
    (bits r.length p != 2 || wide r p))) = true at test
  rw [check] at test
  have high : weight r ≤ 24 := ok.1
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at test
  refine ⟨by omega,by omega,?_⟩
  intro pair
  have w := test.2
  rw [mask,pair] at w
  simp only [bne_self_eq_false,Bool.false_or,wide,List.any_eq_true] at w
  obtain ⟨i,_,t⟩ := w
  rw [Bool.and_eq_true,decide_eq_true_eq,one] at t
  have lo := (h.heavy i).mp t.1
  rw [degree_transport] at lo
  exact ⟨h.f i,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (h.adj i),lo⟩,t.2⟩

theorem eight_load (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8) :
    mass R (R.neighborFinset a) ≤ 24 ∧
    mass R (R.neighborFinset a) ≤ 16 + 2*((heavy R (R.neighborFinset a)).card : ℤ) :=
  ⟨(eight_profile k m da).1,(eight_profile k m da).2.1⟩

end

end
end Erdos151.GeneralLower.Order27
