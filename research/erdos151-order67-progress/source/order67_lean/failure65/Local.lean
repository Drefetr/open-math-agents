import order67_lean.failure65.Move

/-! Local consequences for a future proof of star coverage. The set A of
centres can include the root and any outside light neighbours. No
assumption of unrestricted noncolourability enters these tests. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {K J : Host} {X A : Set67} {v : V}

/-- Simultaneous restoration, with arbitrary colours on the affected
stars. It suffices to check triangles at their centres. The old graph
may, for instance, be missing just a single light-light edge. -/
theorem patch (out : ∀ i, A i → ¬ X i)
    (remain : ∀ i j, K.adj i j → ¬ A i → ¬ A j → J.adj i j)
    {c f : Paint} (old : Good J c)
    (blue : ∀ i j, X i → X j → J.adj i j → c i j = true)
    (sym : ∀ i j, f i j = f j i)
    (fixed : ∀ i j, K.adj i j → ¬ A i → ¬ A j → f i j = c i j)
    (stars : ∀ i j k, A i → K.adj i j → K.adj j k → K.adj k i →
      ¬ (f i j = f j k ∧ f j k = f k i)) : Blue K X := by
  have keep (i) (hi : X i) : ¬ A i := fun a => out _ a hi
  refine ⟨f,⟨sym,?_⟩,?_⟩
  · rintro i j k ij jk ki ⟨p,q⟩
    by_cases ai : A i
    · exact stars i j k ai ij jk ki ⟨p,q⟩
    by_cases aj : A j
    · exact stars j k i aj jk ki ij ⟨q,(p.trans q).symm⟩
    by_cases ak : A k
    · exact stars k i j ak ki ij jk ⟨(p.trans q).symm,p⟩
    rw [fixed _ _ ij ai aj,fixed _ _ jk aj ak] at p
    rw [fixed _ _ jk aj ak,fixed _ _ ki ak ai] at q
    exact old.2 i j k (remain _ _ ij ai aj) (remain _ _ jk aj ak) (remain _ _ ki ak ai) ⟨p,q⟩
  · intro i j hi hj ij
    rw [fixed i j ij (keep _ hi) (keep _ hj)]
    exact blue i j hi hj (remain _ _ ij (keep _ hi) (keep _ hj))

/-- This version has no prescription in its conclusion. It isolates
the test required of a local recolouring algorithm. -/
theorem Critical.obstruct (m : Critical K X) (le : Sub J K) (proper : ¬ Sub K J)
    (out : ∀ i, A i → ¬ X i)
    (remain : ∀ i j, K.adj i j → ¬ A i → ¬ A j → J.adj i j) :
    ∃ c, Good J c ∧ ∀ f : Paint, (∀ i j, f i j = f j i) →
      (∀ i j, K.adj i j → ¬ A i → ¬ A j → f i j = c i j) →
      ∃ i j k, A i ∧ K.adj i j ∧ K.adj j k ∧ K.adj k i ∧
        f i j = f j k ∧ f j k = f k i := by
  obtain ⟨c,g,b⟩ := m.minimal J le proper
  refine ⟨c,g,?_⟩
  intro f sym fixed
  apply Classical.byContradiction
  intro no
  exact m.bad (patch out remain g b sym fixed (fun i j k a p q r t => no ⟨i,j,k,a,p,q,r,t⟩))

/-- The old colours on the link block every assignment to the spokes.
This also holds for any other prescribed colouring of the deletion. -/
theorem Critical.blocked (m : Critical K X) (hv : free K X v)
    {c : Paint} (g : Good (minus K v) c)
    (p : ∀ i j, X i → X j → (minus K v).adj i j → c i j = true)
    (a : V → Bool) :
    ∃ i j, K.adj v i ∧ K.adj v j ∧ K.adj i j ∧ a i = c i j ∧ c i j = a j := by
  let f : Paint := fun i j => if i = v then a j else if j = v then a i else c i j
  have sym (i j) : f i j = f j i := by
    by_cases vi : i = v <;> by_cases vj : j = v <;> simp [f,vi,vj,g.1 i j]
  apply Classical.byContradiction
  intro no
  apply m.bad
  refine patch (J := minus K v) (X := X) (K := K) (A := fun i => i = v) (fun _ e => e.symm ▸ hv.2)
    (fun _ _ ij u w => ⟨ij,u,w⟩) g p sym (fun i j _ u w => by simp [f,u,w]) ?_
  intro w i j hw vi ij jv t
  change w = v at hw
  subst w
  have iv : i ≠ v := fun e => K.loopless _ (e ▸ vi)
  have jn : j ≠ v := fun e => K.loopless _ (e ▸ jv)
  exact no ⟨i,j,vi,K.symm jv,ij,by simpa [f,iv,jn] using t⟩

theorem Critical.blocked_link (m : Critical K X) (hv : free K X v) :
    ∃ c : Paint, Good (minus K v) c ∧
      (∀ i j, X i → X j → (minus K v).adj i j → c i j = true) ∧
      ∀ a : V → Bool, ∃ i j, K.adj v i ∧ K.adj v j ∧ K.adj i j ∧
        a i = c i j ∧ c i j = a j := by
  obtain ⟨u,vu⟩ := hv.1
  obtain ⟨c,g,p⟩ := m.minimal (minus K v) (cut_sub ..) (fun h => (h vu).2.1 rfl)
  exact ⟨c,g,p,m.blocked hv g p⟩

end Erdos151.Order67.Failure
