import order67_lean.failure65.Charge
import order67_lean.failure65.Tag

/-! Read the projected star directly from the graph. Membership of a
neighbour in the light mask and both common-neighbour counts are taken
in the same eleven-set with the same labelling. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

noncomputable def common (K : Host) (S : Set67) (v u : V) : Nat :=
  count (fun x => S x ∧ K.adj v x ∧ K.adj u x)

theorem common_symm (K : Host) (S : Set67) (v u : V) :
    common K S v u = common K S u v := by
  unfold common
  exact congrArg count (funext fun _ => propext (and_congr_right fun _ => and_comm))

noncomputable def tripleTag (K : Host) (X : Set67) (v u : V) : Nat :=
  tag (decide (degree K u = 8)) (common K (free K X) v u) (common K (light K X) v u)

noncomputable def profile (K : Host) (X : Set67) (v : V) : Int :=
  total fun u => keep (free K X u) (keep (K.adj v u) (tripleTag K X v u : Int))

variable {K : Host} {X : Set67} {f : Fin 11 → V} {c : Nat}

/-- Each bit of a row intersection counts one actual common neighbour.
The final mask narrows this to degree-eight neighbours outside X. -/
theorem project_common (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) (i j : Fin 11) :
    common K (free K X) (f i) (f j) = pop (row c i &&& row c j) ∧
    common K (light K X) (f i) (f j) = pop (row c i &&& row c j &&& mask (lamps K f)) := by
  constructor
  · rw [common,eleven_count inj ran,pop_count]
    apply congrArg count
    funext t
    simp only [Nat.testBit_and,Bool.and_eq_true,row_bit,link]
  · unfold common light
    simp only [and_assoc]
    rw [eleven_count inj ran,pop_count]
    apply congrArg count
    funext t
    simp only [Nat.testBit_and,Bool.and_eq_true,row_bit,mask_bit,lamp_iff,link,and_comm]

/-- Project all signatures and also the individual position tags needed
when matching two incident stars. No inference of graph equivalence from
equal signatures is required. -/
theorem project (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) :
    (∀ i, profile K X (f i) = (sig c (mask (lamps K f)) i : Int)) ∧
    ∀ i j, tripleTag K X (f i) (f j) = tag ((mask (lamps K f)).testBit j.val)
      (pop (row c i &&& row c j)) (pop (row c i &&& row c j &&& mask (lamps K f))) := by
  have tags (i j : Fin 11) : tripleTag K X (f i) (f j) = tag ((mask (lamps K f)).testBit j.val)
      (pop (row c i &&& row c j)) (pop (row c i &&& row c j &&& mask (lamps K f))) := by
    obtain ⟨all,lit⟩ := project_common inj ran link i j
    have h : decide (degree K (f j) = 8) = (mask (lamps K f)).testBit j.val :=
      Bool.eq_iff_iff.mpr (by rw [mask_bit,lamp_iff,decide_eq_true_eq])
    rw [tripleTag,h,all,lit]
  refine ⟨?_,tags⟩
  intro i
  unfold profile sig
  rw [eleven_total inj ran]
  induction List.finRange 11 with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
    by_cases e : K.adj (f i) (f j)
    · have h := (row_bit c i j).mpr ((link i j).mp e)
      simp [keep,e,h,tags]
    · have h := mt (row_bit c i j).mp (mt (link i j).mpr e)
      simp [keep,e,h]

end Erdos151.Order67.Failure
