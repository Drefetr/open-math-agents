import order67_lean.floor125.Caps
import order67_lean.floor125.Joint

/-! The large-root filters of R14/Deficit.cpp and R15/Joint.cpp.
Each start has its own surviving subset U. The omitted positions Z
are all paid for in the same failed prescription. -/

namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

def heavyMask (Q : Host) (x : V) : Set67 := fun y => Q.adj x y ∧ 9 ≤ degree Q y
def fatMask (Q : Host) (x : V) : Set67 := fun y => Q.adj x y ∧ 10 ≤ degree Q y
def apart (A B : Set67) : Set67 := fun y => A y ∧ ¬ B y

def linkLimit (d : Nat) : Int :=
  if d = 12 then 6 else if d = 11 then 14 else if d = 10 then 15 else 16

noncomputable def largeMask (Q : Host) (U Z : Set67) : Set67 :=
  fun y => U y ∧ 0 < into Q Z y

def penalty (d c : Nat) : Int :=
  (if 3 < c then 20 else 0) + (if d = 11 then max 0 ((c : Int)-1) else 0)

noncomputable def extraMask (Q : Host) (x : V) (U Z : Set67) : Int :=
  total fun y => keep (U y) (penalty (degree Q x) (into Q Z y))

noncomputable def maskRoom (joint : Bool) (Q : Host) (x : V) (U Z : Set67) : Int :=
  (if joint then 124 else 123) - 65 - degree Q x - 7 * (count Z : Int) +
    edges (cut Q Z) + count U

/-- The integer recursive label test. The extra unit at eleven counts
every unit above two, so a degree-twelve neighbour contributes two. -/
structure LabelTests (Q : Host) (x : V) : Prop where
  forced : ∀ y, Q.adj x y → 4 < into Q (Q.adj x) y → heavyMask Q x y
  forcedFat : ∀ y, Q.adj x y → 5 < into Q (Q.adj x) y → fatMask Q x y
  masks : (count (heavyMask Q x) : Int) + count (fatMask Q x) ≤ linkLimit (degree Q x)
  nine : degree Q x = 9 → excess Q x = 16 →
    16 ≤ (count (heavyMask Q x) : Int) + count (fatMask Q x) + 1
  ten : degree Q x = 10 → excess Q x = 15 →
    15 ≤ (count (heavyMask Q x) : Int) + count (fatMask Q x)
  limit : excess Q x + keep (degree Q x = 11) (mult Q x 11 + 2*mult Q x 12)
    ≤ linkLimit (degree Q x)

structure Passes (joint : Bool) (Q : Host) (x v : V) (U : Set67) : Prop where
  missing : ¬ U v
  retained : ∀ y, U y → heavyMask Q x y
  loss : ∀ y, U y → 9 + into Q (apart (Q.adj x) U) y ≤ degree Q y
  bounded : ∀ y, U y → into Q (apart (Q.adj x) U) y ≤ 3
  large : ∀ y, largeMask Q U (apart (Q.adj x) U) y → fatMask Q x y
  crossing :
    let Z := apart (Q.adj x) U
    (count (heavyMask Q x) : Int) + mass Q U Z + extraMask Q x U Z +
      count (apart (fatMask Q x) (largeMask Q U Z)) ≤ linkLimit (degree Q x)
  room :
    let Z := apart (Q.adj x) U
    (count (heavyMask Q x) : Int) + count (apart (fatMask Q x) U) ≤
      maskRoom joint Q x U Z

def Preliminary (joint : Bool) (Q : Host) : Prop :=
  ∀ x v, Start Q x v → ∃ U, Passes joint Q x v U

variable {Q : Host} {x v : V} {S U Z : Set67}

/-- Count the weights by their first two units and their excess above two. -/
theorem mask_weight (caps : AllCaps40 Q) (x : V) :
    excess Q x = (count (heavyMask Q x) : Int) + count (fatMask Q x) +
      (mult Q x 11 + 2*mult Q x 12) := by
  unfold excess mult neighbours
  rw [← indicator,← indicator,← total_mul,← total_add,← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : Q.adj x y
  · have := (caps y ⟨x,Q.symm e⟩).range
    simp only [incident_weight e,heavyMask,fatMask,e,true_and,keep,if_true]
    split <;> split <;> split <;> split <;> omega
  · simp [heavyMask,fatMask,keep,e]

theorem label_tests (k : K4Free Q) (m : Minimal Q) (caps : AllCaps40 Q)
    (hx : support Q x) : LabelTests Q x := by
  have c := caps x hx
  have bound : excess Q x + keep (degree Q x = 11) (mult Q x 11 + 2*mult Q x 12)
      ≤ linkLimit (degree Q x) := by
    obtain ⟨⟨lo,hi⟩,e,n,t,j,l⟩ := c
    simp only [keep,linkLimit]
    repeat' first | split | omega
  have := mask_weight caps x
  have := mult_nonneg Q x 11
  have := mult_nonneg Q x 12
  have code (y) (e : Q.adj x y) : into Q (Q.adj x) y + 4 ≤ degree Q y := by
    have h := codegree k m y x (Q.symm e)
    have eq : (fun i => Q.adj y i ∧ Q.adj x i) = (fun i => Q.adj x i ∧ Q.adj y i) :=
      funext fun _ => propext and_comm
    rw [eq] at h
    exact h
  refine ⟨fun y e h => ⟨e,?_⟩, fun y e h => ⟨e,?_⟩,?_,?_,?_,bound⟩
  · have := code y e
    omega
  · have := code y e
    omega
  · unfold keep at bound
    split at bound <;> omega
  · intro h s
    have := (c.nine h).2 s
    omega
  · intro h s
    have := (c.ten h).2 s
    omega

private theorem loss_count (r : Remainder Q x v S) (start : Start Q x v) {y : V}
    (xy : Q.adj x y) (sy : S y) :
    9 + into Q (apart (Q.adj x) (fun i => Q.adj x i ∧ S i)) y ≤ degree Q y := by
  let D := fun z => Q.adj x z ∧ ¬ S z
  have cl : Closed Q x true D := r.closed true (fun _ => r.centre_out start)
  have lower : 8 + count (fun z => Q.adj y z ∧ D z) + 1 ≤ degree Q y :=
    Nat.le_of_not_gt fun low => (cl y xy (.inl rfl) low).2 sy
  have eq : (fun i => apart (Q.adj x) (fun j => Q.adj x j ∧ S j) i ∧ Q.adj y i) =
      (fun i => Q.adj y i ∧ D i) := by
    funext i
    exact propext ⟨fun h => ⟨h.2,h.1.1,fun si => h.1.2 ⟨h.1.1,si⟩⟩,
      fun h => ⟨⟨h.2.1,fun a => h.2.2 a.2⟩,h.1⟩⟩
  unfold into
  rw [eq]
  apply Nat.le_trans _ lower
  rw [Nat.add_right_comm]
  exact Nat.le_refl _

private theorem boosted (caps : AllCaps40 Q) (x : V) :
    neighbours Q (fun y => weight Q y +
      keep (degree Q x = 11) (max 0 ((degree Q y : Int)-10))) x =
    excess Q x + keep (degree Q x = 11) (mult Q x 11 + 2*mult Q x 12) := by
  rw [neighbours_add]
  unfold excess
  apply congrArg (neighbours Q (weight Q) x + ·)
  by_cases e : degree Q x = 11
  · simp only [keep, e, if_true]
    unfold mult
    rw [← neighbours_mul,← neighbours_add]
    unfold neighbours
    apply total_congr
    intro y
    by_cases xy : Q.adj x y
    · have := (caps y ⟨x,Q.symm xy⟩).range
      simp only [keep,xy,if_true]
      split <;> split <;> omega
    · simp [keep,xy]
  · simp [keep, e, neighbours_const]

private theorem crossing_bound (caps : AllCaps40 Q) (tests : LabelTests Q x)
    (sub : ∀ i, U i → Q.adj x i)
    (surv : ∀ i, U i → 9 + into Q Z i ≤ degree Q i) :
    (count (heavyMask Q x) : Int) + mass Q U Z + extraMask Q x U Z +
      count (apart (fatMask Q x) (largeMask Q U Z)) ≤ linkLimit (degree Q x) := by
  apply Int.le_trans _ tests.limit
  rw [← boosted caps]
  unfold mass extraMask neighbours
  rw [← indicator,← indicator,← total_add,← total_add,← total_add]
  apply total_le
  intro i
  by_cases xi : Q.adj x i
  · have hi := (caps i ⟨x,Q.symm xi⟩).range
    simp only [apart,fatMask,largeMask,heavyMask,xi,true_and,incident_weight xi]
    by_cases u : U i
    · have lo := surv i u
      have bound : ¬ 3 < into Q Z i := by omega
      simp only [keep,u,true_and,if_true,penalty,if_neg bound,show 9 ≤ degree Q i by omega]
      split <;> split <;> omega
    · simp only [keep,u,false_and,not_false_eq_true,and_true,if_false,if_true]
      split <;> split <;> split <;> omega
  · have no : ¬ U i := fun h => xi (sub i h)
    simp [keep,heavyMask,fatMask,apart,xi,no]

private theorem room_bound (joint : Bool) (caps : AllCaps40 Q)
    (sub : ∀ i, U i → Q.adj x i)
    (paid : cost Q x (apart (Q.adj x) U) ≤ edges Q - 65)
    (budget : edges Q ≤ if joint then 124 else 123) :
    (count (heavyMask Q x) : Int) + count (apart (fatMask Q x) U) ≤
      maskRoom joint Q x U (apart (Q.adj x) U) := by
  let Z := apart (Q.adj x) U
  have le : (count (heavyMask Q x) : Int) + count (apart (fatMask Q x) U) +
      (count Z : Int) * 7 ≤
      total (fun i => keep (Z i) ((degree Q i : Int) - 1)) + count U := by
    rw [← indicator,← indicator,← total_keep,← indicator,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    by_cases xi : Q.adj x i
    · have := (caps i ⟨x,Q.symm xi⟩).range
      by_cases ui : U i
      · simp only [keep,Z,heavyMask,fatMask,apart,ui,xi,true_and,not_true_eq_false,
          and_false,if_false,if_true]
        split <;> omega
      · simp only [keep,Z,heavyMask,fatMask,apart,ui,xi,true_and,not_false_eq_true,
          and_true,if_false,if_true]
        split <;> split <;> omega
    · have no : ¬ U i := fun h => xi (sub i h)
      simp [keep,heavyMask,fatMask,apart,xi,no,Z]
  change cost Q x Z ≤ _ at paid
  change _ ≤ maskRoom joint Q x U Z
  unfold cost at paid
  unfold maskRoom
  omega

theorem Remainder.passes (joint : Bool) (r : Remainder Q x v S) (start : Start Q x v)
    (k : K4Free Q) (m : Minimal Q) (caps : AllCaps40 Q)
    (budget : edges Q ≤ if joint then 124 else 123) :
    Passes joint Q x v (fun i => Q.adj x i ∧ S i) := by
  let U := fun i => Q.adj x i ∧ S i
  let Z := apart (Q.adj x) U
  have sub (i) (ui : U i) : Q.adj x i := ui.1
  have surv (i) (ui : U i) : 9 + into Q Z i ≤ degree Q i :=
    loss_count r start ui.1 ui.2
  have paid : cost Q x Z ≤ edges Q - 65 :=
    r.budget start (fun _ z => z.1) (fun _ z si => z.2 ⟨z.1,si⟩)
  have tests := label_tests k m caps (show support Q x from ⟨v,start.1⟩)
  refine ⟨fun u => r.dropV u.2,?_,surv,?_,?_,crossing_bound caps tests sub surv,
    room_bound joint caps sub paid budget⟩
  · intro i h
    have := surv i h
    exact ⟨h.1,by omega⟩
  · intro i h
    have := surv i h
    have := (caps i ⟨x,Q.symm h.1⟩).range
    change into Q Z i ≤ 3
    omega
  · intro i h
    have := surv i h.1
    have : 0 < into Q Z i := h.2
    exact ⟨h.1.1,by omega⟩

theorem preliminary (joint : Bool) (k : K4Free Q) (m : Minimal Q) (caps : AllCaps40 Q)
    (floor : Failure65 Q) (budget : edges Q ≤ if joint then 124 else 123) :
    Preliminary joint Q := by
  intro x v start
  obtain ⟨S,r⟩ := remainder_exists k m (fun _ _ => prescribe_size40 m caps) floor start.1
  exact ⟨_,r.passes joint start k m caps budget⟩

private theorem internal_twice (Q : Host) (A : Set67) :
    mass Q A A = 2 * edges (cut Q A) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro i
  by_cases ai : A i
  · simp [keep,ai,inside_degree ai]
  · have zero : degree (cut Q A) i = 0 := count_empty (fun _ e => ai e.2.1)
    simp [keep,ai,zero]

private theorem split_mass (Q : Host) {H U : Set67} (sub : ∀ i, U i → H i) (A : Set67) :
    mass Q H A = mass Q U A + mass Q (apart H U) A := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro y
  by_cases uy : U y
  · simp [apart,keep,uy,sub y uy]
  · simp [apart,keep,uy]

/-- The crossing mass is exactly cost[full] - cost[Z] - cost[U]. -/
theorem crossing_eq (Q : Host) {H U : Set67} (sub : ∀ i, U i → H i) :
    mass Q U (apart H U) =
      edges (cut Q H) - edges (cut Q (apart H U)) - edges (cut Q U) := by
  have all := split_mass Q sub H
  rw [mass_symm Q U H,mass_symm Q (apart H U) H,
      split_mass Q sub U,split_mass Q sub (apart H U),mass_symm Q (apart H U) U,
      internal_twice,internal_twice,internal_twice] at all
  omega

/-- These are the two passes before fixing F. At either stage the same
actual U suffices, since omitting F only weakens both inequalities. -/
theorem Passes.weaker {joint : Bool} (p : Passes joint Q x v U) :
    let Z := apart (Q.adj x) U
    edges (cut Q (Q.adj x)) - edges (cut Q Z) - edges (cut Q U) +
      extraMask Q x U Z ≤ linkLimit (degree Q x) - count (heavyMask Q x) ∧
    (count (heavyMask Q x) : Int) ≤ maskRoom joint Q x U Z := by
  have a := p.crossing
  have b := p.room
  dsimp only at a b ⊢
  rw [crossing_eq Q (fun i h => (p.retained i h).1)] at a
  omega

/-- The early test considers deleting the pivot and the light positions
beside it. A cut obstruction there remains an obstruction after closure. -/
theorem start_of_light (e : Q.adj x v)
    (bad : ¬ Strong Q (fun i => Q.adj x i ∧ i ≠ v ∧ ¬ (Q.adj v i ∧ degree Q i = 8))) :
    Start Q x v := by
  refine ⟨e,fun strong => bad (strong.mono ?_)⟩
  intro i h
  let L := losses Q x false (· = v)
  have pivot : L v := ⟨e,fun _ _ init => init v e rfl⟩
  refine ⟨h.1,fun eq => h.2 (eq.symm ▸ pivot),?_⟩
  rintro ⟨vi,d⟩
  have pos : 1 ≤ count (fun t => Q.adj i t ∧ L t) := by
    rw [← count_singleton v]
    exact count_mono (fun _ eq => eq.symm ▸ (show Q.adj i v ∧ L v from ⟨Q.symm vi,pivot⟩))
  apply h.2
  apply losses_closed Q x false (· = v) i h.1 (.inr (by omega))
  change degree Q i < 8 + count (fun t => Q.adj i t ∧ L t) + 0
  exact Nat.lt_of_lt_of_le (by rw [d]; exact Nat.lt_succ_self _) (Nat.add_le_add_left pos _)

/-- Each start bit is removed by at least one accepted U. The start
sets can differ between the two preliminary passes and the final pass. -/
theorem Preliminary.no_residual {joint : Bool} (p : Preliminary joint Q)
    (starts : Set67) (sound : ∀ i, starts i → Start Q x i) (hv : starts v) :
    ¬ (∀ U, Passes joint Q x v U → U v) := by
  obtain ⟨U,h⟩ := p x v (sound v hv)
  exact fun all => h.missing (all U h)

/-- Model a partial run of forceStarts. An update may use any subset of
the eights and nines that have already lost the requisite neighbours.
This includes the run in which no nines are processed. -/
inductive Before (Q : Host) (x v : V) : Set67 → Prop where
  | init : Q.adj x v → Before Q x v (· = v)
  | add {T : Set67} {y : V} : Before Q x v T → Q.adj x y →
      ((degree Q y = 8 ∧ 1 ≤ into Q T y) ∨ (degree Q y = 9 ∧ 2 ≤ into Q T y)) →
      Before Q x v (fun i => i = y ∨ T i)

theorem Before.sound (b : Before Q x v S) :
    ∀ i, S i → losses Q x false (· = v) i := by
  induction b with
  | init e =>
    rintro i rfl
    exact ⟨e,fun _ _ init => init _ e rfl⟩
  | @add T y _ xy deg ih =>
    rintro i (eq|h)
    · subst i
      let L := losses Q x false (· = v)
      have le : into Q T y ≤ count (fun t => Q.adj y t ∧ L t) :=
        count_mono (fun t h => ⟨h.2,ih t h.1⟩)
      apply losses_closed Q x false (· = v) y xy (.inr (by omega))
      have lt : degree Q y < 8 + into Q T y := by omega
      exact Nat.lt_of_lt_of_le lt (Nat.add_le_add_left le 8)
    · exact ih i h

theorem Before.start (b : Before Q x v S) (xv : Q.adj x v)
    (bad : ¬ Strong Q (apart (Q.adj x) S)) : Start Q x v :=
  ⟨xv,fun strong => bad (strong.mono fun i h => ⟨h.1,fun a => h.2 (b.sound i a)⟩)⟩

/-- An early exit as soon as fewer than eight positions remain. -/
theorem Before.stop (b : Before Q x v S) (xv : Q.adj x v)
    (small : degree Q x < count S + 8) : Start Q x v := by
  apply b.start xv
  intro strong
  have hi : count S + count (apart (Q.adj x) S) ≤ degree Q x :=
    count_disjoint_le (fun i h => (b.sound i h).1) (fun _ h => h.1) (fun _ p h => h.2 p)
  have := strong.1
  omega

/-- A pass is a sequence of intersections with retained masks. For
each initial bit one accepted mask omitting the bit suffices. -/
def intersectMasks (A : Set67) : List Set67 → Set67
  | [] => A
  | U :: rest => intersectMasks (fun i => A i ∧ U i) rest

theorem survives_intersection (A : Set67) (masks : List Set67) (i : V) :
    intersectMasks A masks i ↔ A i ∧ ∀ U ∈ masks, U i := by
  induction masks generalizing A with
  | nil => simp [intersectMasks]
  | cons U rest ih =>
    rw [intersectMasks,ih]
    simp [and_assoc]

theorem Preliminary.clears {joint : Bool} (p : Preliminary joint Q)
    (A : Set67) (sound : ∀ i, A i → Start Q x i)
    (accepted : List Set67)
    (coverage : ∀ i U, A i → Passes joint Q x i U → U ∈ accepted) :
    count (intersectMasks A accepted) = 0 := by
  apply count_empty
  intro i h
  obtain ⟨a,all⟩ := (survives_intersection A accepted i).mp h
  exact p.no_residual A sound a (fun U pass => all U (coverage i U a pass))

/-- Final refers to the pass where F has been fixed. The earlier two
passes use identical acceptance tests, with different initial bits. -/
def MaskOK (joint finalPass : Bool) (Q : Host) (x : V) (U : Set67) : Prop :=
  let Z := apart (Q.adj x) U
  let L := largeMask Q U Z
  let F := fatMask Q x
  let q := (count (heavyMask Q x) : Int)
  let cross := edges (cut Q (Q.adj x)) - edges (cut Q Z) - edges (cut Q U)
  (finalPass = true → ∀ i, L i → F i) ∧
    cross + extraMask Q x U Z + keep (finalPass = true) (count (apart F L) : Int)
      ≤ linkLimit (degree Q x) - q ∧
    q + keep (finalPass = true) (count (apart F U) : Int) ≤ maskRoom joint Q x U Z

noncomputable def acceptedMasks (joint finalPass : Bool) (Q : Host) (x : V) : List Set67 :=
  let h := (List.finRange 67).filter (fun i => decide (heavyMask Q x i))
  (subsets h).filter (fun U => decide (MaskOK joint finalPass Q x U))

theorem Passes.accepted {joint : Bool} (p : Passes joint Q x v U) (finalPass : Bool) :
    U ∈ acceptedMasks joint finalPass Q x := by
  unfold acceptedMasks
  dsimp only
  rw [List.mem_filter,in_subsets]
  refine ⟨fun i h => ?_,decide_eq_true ?_⟩
  · simp [p.retained i h]
  · refine ⟨fun _ => p.large,?_⟩
    have a := p.crossing
    have b := p.room
    dsimp only at a b ⊢
    rw [crossing_eq Q (fun i h => (p.retained i h).1)] at a
    cases finalPass <;> simp only [keep,Bool.false_eq_true,if_false,if_true] <;> omega

theorem Preliminary.all_masks {joint : Bool} (p : Preliminary joint Q)
    (finalPass : Bool) (A : Set67) (sound : ∀ i, A i → Start Q x i) :
    count (intersectMasks A (acceptedMasks joint finalPass Q x)) = 0 :=
  p.clears A sound _ (fun _ _ _ h => h.accepted finalPass)

end Erdos151.Order67.Floor125
