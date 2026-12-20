import order67_lean.failure65.Minimal
import order67_lean.failure65.Head

/-! Small negative tests. All examples are spanning relations on Fin 67.
These tests are independent of the orientation census. -/

namespace Erdos151.Order67.Failure.Tests
open Reduction Exterior41

/-- On the empty prescription failure detects precisely unrestricted
noncolourability, with no edge or clique condition. -/
theorem empty_iff (K : Host) : Blue K (fun _ => False) ↔ Colourable K := by
  constructor
  · rintro ⟨c,g,_⟩
    exact ⟨c,g⟩
  · rintro ⟨c,g⟩
    exact ⟨c,g,fun _ _ h => h.elim⟩

def six : Host where
  adj i j := i.val < 6 ∧ j.val < 6 ∧ i ≠ j
  symm := fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  loopless := fun _ h => h.2.2 rfl

private theorem five_spokes : ∀ a b c d e : Bool,
    (a = b ∧ b = c) ∨ (a = b ∧ b = d) ∨ (a = b ∧ b = e) ∨
    (a = c ∧ c = d) ∨ (a = c ∧ c = e) ∨ (a = d ∧ d = e) ∨
    (b = c ∧ c = d) ∨ (b = c ∧ c = e) ∨ (b = d ∧ d = e) ∨
    (c = d ∧ d = e) := by decide

private theorem six_bad : ¬ Colourable six := by
  rintro ⟨f,good⟩
  have opposite (i j : V) (a : six.adj 0 i) (b : six.adj 0 j) (e : six.adj i j)
      (eq : f 0 i = f 0 j) : f i j = !(f 0 i) := by
    have no : f i j ≠ f 0 i := fun t =>
      good.2 0 i j a e (six.symm b) ⟨t.symm,t.trans (eq.trans (good.1 0 j))⟩
    cases c : f 0 i <;> cases d : f i j <;> simp [c,d] at no ⊢
  have clash (i j k : V) (same : f 0 i = f 0 j ∧ f 0 j = f 0 k)
      (a : six.adj 0 i) (b : six.adj 0 j) (c : six.adj 0 k)
      (ij : six.adj i j) (jk : six.adj j k) (ki : six.adj k i) : False := by
    apply good.2 i j k ij jk ki
    rw [opposite i j a b ij same.1,opposite j k b c jk same.2,
      opposite k i c a ki (same.1.trans same.2).symm,same.1,same.2]
    exact ⟨rfl,rfl⟩
  rcases five_spokes (f 0 1) (f 0 2) (f 0 3) (f 0 4) (f 0 5) with
    h | h | h | h | h | h | h | h | h | h <;>
    apply clash _ _ _ h <;> change _ < 6 ∧ _ < 6 ∧ _ ≠ _ <;> decide

/-- The six-clique is an explicit test of the unrestricted premise alone.
It also violates K₄-freeness and hence is not a counterexample to Failure65. -/
theorem unrestricted_test :
    ¬ Colourable six ∧ ¬ Blue six (fun _ => False) ∧ ¬ K4Free six := by
  refine ⟨six_bad,mt (empty_iff six).mp six_bad,?_⟩
  intro no
  apply no 0 1 2 3
  all_goals simp [Tri,six] <;> decide

/-- Triangle 012 with a pendant edge 13. Prescribe 01 and 13.
Deleting only 01 leaves a nonempty prescription. -/
def pendant : Host where
  adj i j := (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)
  symm := by
    rintro i j (⟨a,b,h⟩|⟨a,b⟩|⟨a,b⟩)
    · exact .inl ⟨b,a,Ne.symm h⟩
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inr (.inl ⟨b,a⟩)
  loopless := by
    rintro i (h|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact h.2.2 rfl
    · contradiction
    · contradiction

def path : Set67 := fun i => i = 0 ∨ i = 1 ∨ i = 3

def redAt (v : V) : Paint := fun i j =>
  decide (¬ (i = 0 ∧ j = v ∨ i = v ∧ j = 0))

def respects (K : Host) (c : Paint) : Prop :=
  ∀ i j, path i → path j → K.adj i j → c i j = true

private theorem pendant_edge {i j : V} (e : pendant.adj i j) :
    i ≠ j ∧ (i = 3 → j = 1) ∧ (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) := by
  change (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) at e
  simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
  omega

private theorem triangle {i j k : V} (ij : pendant.adj i j)
    (jk : pendant.adj j k) (ki : pendant.adj k i) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have := pendant_edge ij
  have := pendant_edge (pendant.symm ki)
  have := (pendant_edge jk).1
  simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
  omega

private theorem red_good {v : V} (hv : v = 1 ∨ v = 2) : Good pendant (redAt v) := by
  refine ⟨fun i j => by simp [redAt,and_comm,or_comm],?_⟩
  intro i j k ij jk ki
  have ne := (pendant_edge ij).1
  have nk := (pendant_edge jk).1
  have ni := (pendant_edge ki).1
  rcases triangle ij jk ki with rfl|rfl|rfl <;>
    rcases triangle jk ki ij with rfl|rfl|rfl <;> try contradiction
  all_goals rcases triangle ki ij jk with rfl|rfl|rfl <;> try contradiction
  all_goals rcases hv with rfl|rfl <;> decide

private theorem path_tf : NoTriangle pendant path := by
  rintro i j k h g p ⟨ij,jk,ki⟩
  have ne := (pendant_edge ij).1
  have nk := (pendant_edge jk).1
  have ni := (pendant_edge ki).1
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    rcases p with rfl|rfl|rfl <;> try contradiction
  all_goals
    have x := triangle ij jk ki
    have y := triangle jk ki ij
    have z := triangle ki ij jk
    simp at x y z

private theorem path_free : K4Free pendant := by
  rintro v i j k vi vj vk ⟨ij,jk,ki⟩
  have ne := (pendant_edge ij).1
  have nk := (pendant_edge jk).1
  have ni := (pendant_edge ki).1
  have x := triangle ij jk ki
  have y := triangle jk ki ij
  have z := triangle ki ij jk
  have a := triangle vi ij (pendant.symm vj)
  have b := (pendant_edge vi).1
  have c := (pendant_edge vj).1
  have d := (pendant_edge vk).1
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> try contradiction
  all_goals rcases z with rfl|rfl|rfl <;> try contradiction
  all_goals rcases a with rfl|rfl|rfl <;> contradiction

private theorem old_good : Good (withoutEdge pendant 0 1) (redAt 1) :=
  ⟨(red_good (.inl rfl)).1,fun i j k a b c => (red_good (.inl rfl)).2 i j k a.1 b.1 c.1⟩

private theorem old_prescribed : respects (withoutEdge pendant 0 1) (redAt 1) :=
  fun _ _ _ _ e => decide_eq_true e.2

private theorem new_prescribed : respects pendant (redAt 2) := by
  rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) _ <;> decide

private theorem e01 : pendant.adj 0 1 := .inl (by decide)
private theorem e02 : pendant.adj 0 2 := .inl (by decide)
private theorem e12 : pendant.adj 1 2 := .inl (by decide)
private theorem e13 : pendant.adj 1 3 := .inr (.inl ⟨rfl,rfl⟩)

private theorem zero : path 0 := .inl rfl
private theorem one : path 1 := .inr (.inl rfl)

/-- Replacing the deleted prescribed edge by blue would make 012 blue.
No extension preserving this particular old colouring can work. The
prescription itself succeeds by changing the unprescribed edge 02. -/
theorem extension_test :
    K4Free pendant ∧ NoTriangle pendant path ∧
    (withoutEdge pendant 0 1).adj 1 3 ∧
    Good (withoutEdge pendant 0 1) (redAt 1) ∧ respects (withoutEdge pendant 0 1) (redAt 1) ∧
    (¬ ∃ f, Good pendant f ∧ respects pendant f ∧
      ∀ i j, (withoutEdge pendant 0 1).adj i j → f i j = redAt 1 i j) ∧
    Good pendant (redAt 2) ∧ respects pendant (redAt 2) ∧ Blue pendant path := by
  have g := red_good (.inr rfl)
  refine ⟨path_free,path_tf,⟨e13,?_⟩,old_good,old_prescribed,?_,g,new_prescribed,
    redAt 2,g,new_prescribed⟩
  · rintro (⟨h,_⟩|⟨_,h⟩) <;> contradiction
  rintro ⟨f,good,p,keep⟩
  have a : f 1 2 = true := keep 1 2 ⟨e12,by rintro (⟨h,_⟩|⟨_,h⟩) <;> contradiction⟩
  have b : f 2 0 = true :=
    keep 2 0 ⟨pendant.symm e02,by rintro (⟨h,_⟩|⟨h,_⟩) <;> contradiction⟩
  exact good.2 0 1 2 e01 e12 (pendant.symm e02) ⟨(p 0 1 zero one e01).trans a.symm,
    a.trans b.symm⟩

/-- Restoring the inside centre 0 with red 01 and blue 02 preserves
every old colour and remains good, yet loses the prescription. -/
theorem mutation_test :
    path 0 ∧ Blue (minus pendant 0) path ∧
    (minus pendant 0).adj 1 3 ∧
    Good pendant (redAt 1) ∧ (∀ i j, (minus pendant 0).adj i j → redAt 1 i j = true) ∧
    ¬ respects pendant (redAt 1) := by
  have good := red_good (.inl rfl)
  have keep (i j) (e : (minus pendant 0).adj i j) : redAt 1 i j = true :=
    decide_eq_true (fun h => h.elim (fun a => e.2.1 a.1) (fun a => e.2.2 a.2))
  have old : Good (minus pendant 0) (redAt 1) :=
    ⟨good.1,fun i j k a b c => good.2 i j k a.1 b.1 c.1⟩
  exact ⟨zero,⟨redAt 1,old,fun i j _ _ => keep i j⟩,⟨e13,by decide,by decide⟩,
    good,keep,fun p => Bool.false_ne_true (p 0 1 zero one e01)⟩

end Erdos151.Order67.Failure.Tests
