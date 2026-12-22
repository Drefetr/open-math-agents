import order67_lean.exterior41.Private
import order67_lean.reduction.TwoTriangles

/-! The failed prescription at each oriented edge and the exact scope
of the external Round 11 input. True denotes blue. -/

namespace Erdos151.Order67.Exterior41
open Reduction
open scoped Classical

def prescribed (Q : Host) (x v y : V) : Prop :=
  Q.adj v y ∧ y ≠ x ∧ ¬ Q.adj x y

def Blue (F : Host) (X : Set67) : Prop :=
  ∃ c, Good F c ∧ ∀ i j, X i → X j → F.adj i j → c i j = true

def NoTriangle (Q : Host) (X : Set67) : Prop :=
  ∀ i j k, X i → X j → X k → ¬ Tri Q i j k

def minus (Q : Host) (v : V) := cut Q (fun y => y ≠ v)

theorem cut_sub (Q : Host) (S : Set67) : Sub (cut Q S) Q := fun _ _ e => e.1

variable {Q : Host} {x v : V}

theorem prescribe_size (m : Minimal Q) (caps : AllCaps Q) (e : Q.adj x v) :
    count (prescribed Q x v) ≤ 9 := by
  obtain ⟨a,b,ne,xa,va,xb,vb⟩ := m.two_triangles e
  let S := fun y => Q.adj v y ∧ Q.adj x y
  let U := fun y => y = x ∨ S y
  have two := count_disjoint_le (U := S) (S := fun i => i = a) (T := fun i => i = b)
    (fun _ h => h.symm ▸ (show S a from ⟨va,xa⟩)) (fun _ h => h.symm ▸ (show S b from ⟨vb,xb⟩))
    (fun _ h k => ne (h.symm.trans k))
  have three := count_disjoint_le (U := U) (S := fun i => i = x) (T := S)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ h k => Q.loopless x (h ▸ k.2))
  have rest := count_disjoint_le (U := Q.adj v) (S := prescribed Q x v) (T := U)
    (fun _ h => h.1) (fun _ h => h.elim (fun k => k.symm ▸ Q.symm e) (fun k => k.1))
    (fun _ h k => h.2.2 (k.resolve_left h.2.1).2)
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  have hi := (caps v ⟨x,Q.symm e⟩).range.2
  unfold degree at hi
  omega

theorem unrestricted (m : Minimal Q) (e : Q.adj x v) : Colourable (minus Q v) :=
  m.2 _ (cut_sub ..) (fun rev => (rev e).2.2 rfl)

/-- A successful blue prescription extends by colouring precisely the
spokes from v to common neighbours blue. -/
theorem failed (h4 : K4Free Q) (m : Minimal Q) (e : Q.adj x v) :
    ¬ Blue (minus Q v) (prescribed Q x v) := by
  rintro ⟨c,good,blue⟩
  let f : Paint := fun i j =>
    if i = v then decide (Q.adj x j) else if j = v then decide (Q.adj x i) else c i j
  have sym (i j) : f i j = f j i := by
    by_cases iv : i = v <;> by_cases jv : j = v <;> simp [f,iv,jv,good.1 i j]
  have star (i j) (vi : Q.adj v i) (ij : Q.adj i j) (jv : Q.adj j v)
      (a : f v i = f i j) (b : f i j = f j v) : False := by
    have iv : i ≠ v := fun h => Q.loopless v (h ▸ vi)
    have jn : j ≠ v := fun h => Q.loopless v (h ▸ jv)
    have both : decide (Q.adj x i) = decide (Q.adj x j) := by
      simpa [f,iv,jn] using a.trans b
    by_cases xi : Q.adj x i
    · have xj : Q.adj x j := of_decide_eq_true (both.symm.trans (decide_eq_true xi))
      exact h4 x v i j e xi xj ⟨vi,ij,jv⟩
    · have xj : ¬ Q.adj x j := fun h => xi (of_decide_eq_true (both.trans (decide_eq_true h)))
      have h := blue i j ⟨vi,fun u => xj (u ▸ ij),xi⟩
        ⟨Q.symm jv,fun u => xi (u ▸ Q.symm ij),xj⟩ ⟨ij,iv,jn⟩
      simp [f,iv,jn,xi,h] at a
  apply m.1
  refine ⟨f,sym,?_⟩
  rintro i j k ij jk ki ⟨a,b⟩
  by_cases iv : i = v
  · subst i; exact star j k ij jk ki a b
  by_cases jv : j = v
  · subst j; exact star k i jk ki ij b (a.trans b).symm
  by_cases kv : k = v
  · subst k; exact star i j ki ij jk (a.trans b).symm a
  simp only [f,iv,jv,kv,if_false] at a b
  exact good.2 i j k ⟨ij,iv,jv⟩ ⟨jk,jv,kv⟩ ⟨ki,kv,iv⟩ ⟨a,b⟩

/-- Only needed on subgraphs of this witness. Unrestricted colourability
is mandatory. 130 ordered pairs means 65 edges. -/
def Failure65 (Q : Host) : Prop :=
  ∀ F X, Sub F Q → K4Free F → Colourable F → NoTriangle F X →
    count X ≤ 9 → ¬ Blue F X → 130 ≤ twice F

def Starts (Q : Host) : Prop :=
  ∀ x v, Q.adj x v →
    let X := prescribed Q x v
    count X ≤ 9 ∧ Colourable (minus Q v) ∧ ¬ Blue (minus Q v) X ∧
      ∀ S : Set67, (∀ y, X y → S y) → ¬ S v → ¬ Blue (cut Q S) X →
        twice Q - twice (cut Q S) ≤ 116

theorem loss_budget (h4 : K4Free Q) (m : Minimal Q) (caps : AllCaps Q)
    (small : order Q ≤ 26) (floor : Failure65 Q) : Starts Q := by
  intro x v e
  have size := prescribe_size m caps e
  have ok := unrestricted m e
  refine ⟨size,ok,failed h4 m e,?_⟩
  intro S _ nv bad
  have le : Sub (cut Q S) (minus Q v) := fun _ _ h =>
    ⟨h.1,fun eq => nv (eq ▸ h.2.1),fun eq => nv (eq ▸ h.2.2)⟩
  have tf : NoTriangle (cut Q S) (prescribed Q x v) :=
    fun i j k a b c t => h4 v i j k a.1 b.1 c.1 (t.mono (cut_sub ..))
  have := floor _ _ (cut_sub ..) (h4.mono (cut_sub ..)) (ok.mono le) tf size bad
  have := edge_bound caps small
  omega

end Erdos151.Order67.Exterior41
