import order67_lean.pathrank.Data
import order67_lean.pathrank.Core

/-! The matrix and the heavy mask have separate semantics. A chart has
no inequality field. The common counts are transported in both directions
using one numbering of the neighbours of its root. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 Lower33
open scoped Classical

noncomputable def joint (Q : Host) (v w : V) (P : Set67) :=
  count fun z => Q.adj v z ∧ Q.adj w z ∧ P z

noncomputable def tax (Q : Host) (v w : V) : Int :=
  signed (degree Q v == 8) (!(degree Q w == 8))
    (joint Q v w (fun _ => True)) (joint Q v w (fun z => degree Q z ≠ 8))

noncomputable def net (Q : Host) (v : V) := neighbours Q (tax Q v) v

variable {Q : Host} {v w : V} {g : Group} {m : Nat}

theorem joint_swap (Q : Host) (v w : V) (P : Set67) : joint Q v w P = joint Q w v P := by
  unfold joint
  apply congrArg count
  funext z
  exact propext ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem tax_swap (Q : Host) (v w : V) : tax Q v w + tax Q w v = 0 := by
  unfold tax
  rw [joint_swap Q v w, joint_swap Q v w]
  cases degree Q v == 8 <;> cases degree Q w == 8 <;> simp [signed] <;> omega

theorem cancel (Q : Host) : total (net Q) = 0 := by
  let f := fun v w => keep (Q.adj v w) (tax Q v w)
  have eq : total (fun v => total (f v)) + total (fun w => total (fun v => f v w)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro v
    rw [← total_add, ← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simpa [f,keep,e,Q.symm e] using tax_swap Q v w
    · have ne : ¬ Q.adj w v := fun a => e (Q.symm a)
      simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun v => total (f v)) = 0
  omega

theorem large (d : Nat) (hd : 10 ≤ d) :
    64 - 102 * ((d : Int) - 8) ≤ (d : Int) * (-14) := by omega

theorem large_net (d : 10 ≤ degree Q v) :
    64 - 102 * ((degree Q v : Int) - 8) ≤ net Q v := by
  apply Int.le_trans (large _ d)
  rw [← neighbours_const]
  apply neighbours_le
  intro w _
  unfold tax
  generalize joint Q v w (fun _ => True) = p
  generalize joint Q v w (fun z => degree Q z ≠ 8) = j
  have := fee_range p j
  unfold signed
  split <;> split <;> omega

structure Chart (Q : Host) (v : V) (g : Group) (m : Nat) (X : Set67 := fun _ => False) where
  f : Fin g.rows.length → V
  inj : ∀ {i j}, f i = f j → i = j
  adj : ∀ i, Q.adj v (f i)
  onto : ∀ y, Q.adj v y → ∃ i, f i = y
  row : ∀ i j, (g.rows.get i).testBit j.val = true ↔ Q.adj (f i) (f j)
  label : ∀ i, m.testBit i.val = true ↔ X (f i) ∨ 9 ≤ degree Q (f i)

theorem Chart.heavy (a : Chart Q v g m) (i : Fin g.rows.length) :
    m.testBit i.val = true ↔ 9 ≤ degree Q (a.f i) := by
  simpa using a.label i

def Forces (a : Chart Q v g m) : Prop :=
  ∀ p ∈ g.paths, ∃ x y z, BadPath Q v x y z ∧
    ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet x y z (a.f i)

def LightCovered (Q : Host) : Prop :=
  ∀ v, degree Q v ≤ 9 → ∀ x y z, BadPath Q v x y z →
    ∀ u, Q.adj v u → degree Q u = 8 → pathSet x y z u

def CatalogueCover (Q : Host) : Prop :=
  ∀ v, support Q v → degree Q v ≤ 9 →
    ∃ g ∈ book, ∃ m ∈ g.masks, ∃ a : Chart Q v g m, Forces a

namespace Chart
section
variable {X : Set67} (a : Chart Q v g m X)
include a

theorem perm (P : Set67) (b : Fin g.rows.length → Bool)
    (inside : ∀ y, P y → Q.adj v y) (eq : ∀ i, b i = true ↔ P (a.f i)) :
    (((List.finRange g.rows.length).filter b).map a.f).Perm
      ((List.finRange 67).filter (fun y => decide (P y))) := by
  have nd := (List.nodup_finRange g.rows.length).sublist
    (List.filter_sublist (p := b))
  apply (List.perm_ext_iff_of_nodup (nd.map a.f (fun _ _ ne h => ne (a.inj h)))
    ((List.nodup_finRange 67).sublist List.filter_sublist)).mpr
  intro z
  simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact (eq i).mp h
  · intro hz
    obtain ⟨i,rfl⟩ := a.onto z (inside z hz)
    exact ⟨i,(eq i).mpr hz,rfl⟩

theorem allPerm : ((List.finRange g.rows.length).map a.f).Perm
    ((List.finRange 67).filter (fun y => decide (Q.adj v y))) := by
  have h := a.perm (Q.adj v) (fun _ => true) (fun _ h => h) (fun i => by simp [a.adj])
  rw [List.filter_eq_self.mpr (by simp)] at h
  exact h

theorem size : g.rows.length = degree Q v := by
  have h := a.allPerm.length_eq
  rw [List.length_map, List.length_finRange] at h
  exact h

theorem codegree (i : Fin g.rows.length) :
    bits g.rows.length (g.rows.get i) = joint Q v (a.f i) (fun _ => True) := by
  unfold bits
  rw [List.countP_eq_length_filter, ← List.length_map (f := a.f)]
  exact (a.perm _ _ (fun _ h => h.1) (fun j => by simp only [a.row,a.adj,true_and,and_true])).length_eq

end

variable (a : Chart Q v g m)
include a

theorem commonHeavy (lo : MinEight Q) (i : Fin g.rows.length) :
    bits g.rows.length (g.rows.get i &&& m) =
      joint Q v (a.f i) (fun z => degree Q z ≠ 8) := by
  unfold bits
  rw [List.countP_eq_length_filter, ← List.length_map (f := a.f)]
  apply List.Perm.length_eq
  apply a.perm _ _ (fun _ h => h.1)
  intro j
  have d := lo (a.f j) ⟨v,Q.symm (a.adj j)⟩
  simp only [Nat.testBit_and,Bool.and_eq_true,a.row,a.heavy,a.adj,true_and,show 9 ≤ degree Q (a.f j) ↔
    degree Q (a.f j) ≠ 8 by omega]

theorem part_eq (lo : MinEight Q) (i : Fin g.rows.length) :
    g.part m i = tax Q v (a.f i) := by
  have d := lo (a.f i) ⟨v,Q.symm (a.adj i)⟩
  have b : m.testBit i.val = (!(degree Q (a.f i) == 8)) := by
    apply Bool.eq_iff_iff.mpr
    rw [a.heavy]
    simp
    omega
  simp only [Group.part,tax]
  rw [a.codegree, a.commonHeavy lo, b]
  simp only [a.size]

omit a in
private theorem permSum {s t : List Int} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons x _ h => rw [List.sum_cons,List.sum_cons,h]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem transfer (lo : MinEight Q) : g.charge m = net Q v := by
  have h := permSum (a.allPerm.map (tax Q v))
  rw [List.map_map] at h
  unfold Group.charge
  rw [show g.part m = tax Q v ∘ a.f from funext (a.part_eq lo),h]
  unfold net neighbours Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons w ws ih => by_cases e : Q.adj v w <;> simp [e,keep] at ih ⊢ <;> omega

theorem accepted (d : degree Q v ≤ 9) (lo : MinEight Q) (forced : Forces a)
    (paths : LightCovered Q) : g.accept m = true := by
  apply (g.accept_iff m).mpr
  intro p hp i
  obtain ⟨x,y,z,bad,h⟩ := forced p hp
  rw [a.heavy,h]
  by_cases h9 : 9 ≤ degree Q (a.f i)
  · exact .inl h9
  have h8 := lo _ ⟨_,Q.symm (a.adj i)⟩
  exact .inr (paths _ d _ _ _ bad _ (a.adj i) (by omega))

end Chart

theorem lower (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q)
    (v : V) : keep (support Q v) 64 - 102 * weight Q v ≤ net Q v := by
  by_cases h : support Q v
  · simp only [weight,keep,if_pos h]
    by_cases d : degree Q v ≤ 9
    · obtain ⟨g,hg,m,hm,a,forces⟩ := cov v h d
      have bound := Group.sound (List.all_eq_true.mp checked g hg) hm
        (a.accepted d lo forces paths)
      rw [a.transfer lo,a.size] at bound
      exact bound
    exact large_net (by omega)
  · have none : ∀ y, ¬ Q.adj v y := fun y e => h ⟨y,e⟩
    simp [net,neighbours,weight,keep,h,isolated h,none]

theorem endpoints (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q) :
    64 * (order Q : Int) ≤ 102 * exc Q := by
  have bound := total_le (lower lo cov paths)
  rw [cancel,total_sub,total_keep,total_mul,sum_weight] at bound
  unfold exc
  unfold order at *
  omega

end Erdos151.Order67.PathRank
