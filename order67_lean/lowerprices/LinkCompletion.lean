import order67_lean.lowerprices.Domain
import order67_lean.lowerprices.LinkFloor

/-! Complete the marked links locally, with all ambient labels fixed.
No edge is added to the host. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical
noncomputable section

variable {G : Host}

private theorem biggest (F : Host) (S : Set67) (sub : ∀ ⦃x y⦄, F.adj x y → S x)
    (free : ∀ x y z, ¬ Tri F x y z) :
    ∃ I : Set67, (∀ x, I x → S x) ∧ (∀ ⦃x y⦄, I x → I y → ¬ F.adj x y) ∧
      ∀ x, degree F x ≤ count I := by
  let P := fun I : Set67 => (∀ x, I x → S x) ∧ ∀ ⦃x y⦄, I x → I y → ¬ F.adj x y
  have all (I : Set67) : count I ≤ 67 := by
    exact Nat.le_trans (count_mono (T := fun _ => True) fun _ _ => trivial)
      (Nat.le_of_eq (count_all 67))
  obtain ⟨I,⟨a,b⟩,largest⟩ := minimise (fun I => 67 - count I) P
    (fun _ => False) ⟨fun _ i => i.elim,fun _ _ i => i.elim⟩
  refine ⟨I,a,b,fun x => ?_⟩
  have n : P (F.adj x) :=
    ⟨fun _ e => sub (F.symm e),fun y z xy xz yz => free x y z ⟨xy,yz,F.symm xz⟩⟩
  have bound := largest _ n
  have := all (F.adj x)
  unfold degree
  omega

private theorem one_link (h4 : K4Free G) (v : V) :
    ∃ B : Host × Set67, Saturated B.1 ((marked G).adj v) B.2 ∧
      ∀ x y, G.adj v x → G.adj v y → G.adj x y → B.1.adj x y := by
  let S := (marked G).adj v
  let P := fun F : Host => (∀ ⦃x y⦄, F.adj x y → S x) ∧
    (∀ x y z, ¬ Tri F x y z) ∧
    ∀ x y, G.adj v x → G.adj v y → G.adj x y → F.adj x y
  have initial : P (WitnessCore.restrict G S) := by
    refine ⟨fun _ _ e => e.2.1,?_,?_⟩
    · intro x y z t
      exact h4 v x y z t.1.2.1.1 t.2.1.2.1.1 t.2.2.2.1.1 ⟨t.1.1,t.2.1.1,t.2.2.1⟩
    · intro x y vx vy xy
      exact ⟨xy,⟨vx,y,G.symm vy,G.symm xy⟩,vy,x,G.symm vx,xy⟩
  obtain ⟨F,⟨sub,free,ext⟩,maximal⟩ :=
    minimise (fun F : Host => pairs (fun i j => ¬ F.adj i j)) P _ initial
  obtain ⟨I,inside,ind,cap⟩ := biggest F S sub free
  refine ⟨⟨F,I⟩,⟨sub,free,?_,?_,inside,ind,cap⟩,ext⟩
  · intro x y hx hy ne miss
    apply Classical.byContradiction
    intro none
    let p : Gap F x y := ⟨ne,miss,none⟩
    have good : P p.fill := by
      refine ⟨?_,fun i j k t => free i j k (p.fill_tri_iff.mp t),
        fun i j vi vj ij => p.sub_fill (ext i j vi vj ij)⟩
      rintro i j (e|⟨rfl,_⟩|⟨rfl,_⟩)
      · exact sub e
      · exact hx
      · exact hy
    exact maximal _ good (pairs_lt (fun _ _ t e => t (p.sub_fill e)) miss
      (fun t => t p.fill_bare.1))
  · rintro x ⟨vx,z,zv,zx⟩
    exact ⟨z,ext x z vx (G.symm zv) (G.symm zx)⟩

/-- Every K₄-free original host has simultaneous completed links and
retained independent sets realizing the catalogue's numerical link tests. -/
theorem completedLinks (h4 : K4Free G) :
    ∃ (k : V → Nat) (L : Links G k), (∀ x, Retains G x (k x)) ∧
      ∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I := by
  let B := fun v => Classical.choose (one_link h4 v)
  have A (v : V) : Saturated (B v).1 ((marked G).adj v) (B v).2 :=
    (Classical.choose_spec (one_link h4 v)).1
  have ext (v x y : V) : G.adj v x → G.adj v y → G.adj x y → (B v).1.adj x y :=
    (Classical.choose_spec (one_link h4 v)).2 x y
  let k := fun v => count (B v).2
  let L : Links G k :=
    { F := fun v => (B v).1
      onLink := fun v _ _ e => (A v).inside e
      extendsLink := ext
      free := fun v => (A v).free
      minDegree := fun v _ x => (A v).minimum x
      maxDegree := fun v x _ => (A v).cap x
      floor := fun v => (A v).floor }
  refine ⟨k,L,(fun v => ⟨(B v).2,rfl,(A v).sub,?_⟩),fun v => ⟨(B v).2,rfl,A v⟩⟩
  intro i j hi hj e
  exact (A v).ind hi hj (ext v i j ((A v).sub i hi).1 ((A v).sub j hj).1 e)

theorem existsLinks (h4 : K4Free G) :
    ∃ k : V → Nat, Nonempty (Links G k) ∧ ∀ x, Retains G x (k x) := by
  obtain ⟨k,L,ret,_⟩ := completedLinks h4
  exact ⟨k,⟨L⟩,ret⟩

theorem existsProfile (h4 : K4Free G)
    (eleven : ∀ x r, Retains G x r → 11 ≤ bareDegree G x + r →
      bareDegree G x - highBare G x ≤ 6)
    (twelve : ∀ x r, Retains G x r → 12 ≤ bareDegree G x + r →
      bareDegree G x - highBare G x ≤ 5)
    (raw : ∀ x, contacts (degree G x) (bareDegree G x) ≤
      2 * (4 * (bareDegree G x - highBare G x) + 12 * highBare G x + 11 * degree (marked G) x))
    (five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x) :
    ∃ k : V → Nat, Nonempty (Links G k) ∧ LocalProfile G k := by
  obtain ⟨k,⟨L⟩,ret⟩ := existsLinks h4
  exact ⟨k,⟨L⟩,ret,fun x => L.linkOK_of_retains (ret x),
    fun x => eleven x _ (ret x),fun x => twelve x _ (ret x),raw,five⟩

end
end Erdos151.Order67.LowerPrices
