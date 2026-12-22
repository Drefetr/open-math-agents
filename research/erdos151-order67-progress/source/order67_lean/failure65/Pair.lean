import order67_lean.r13survival.Sieve
import order67_lean.failure65.Local

/-! The pair sieve on the unprescribed stars. A word here is the whole
colouring of the deletion. Its visible pattern uses only the root link.
Every lift again colours the prescribed edges blue. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41 R13.Sieve

def FreePair (K : Host) (X : Set67) (x y z : V) : Prop :=
  Pair K x y z ∧ ¬ X y ∧ ¬ X z

def PairWord (K : Host) (X : Set67) (x : V) (c : Paint) : Prop :=
  Good (minus K x) c ∧ ∀ i j, X i → X j → (minus K x).adj i j → c i j = true

/-- A nonempty set of blocking words closed under the permitted pair tests. -/
def PairTest (K : Host) (X : Set67) (x : V) : Prop :=
  ∃ D : Paint → Prop, (∃ w, D w) ∧ (∀ u, D u → Blocking K x u) ∧
    ∀ y z, FreePair K X x y z → ∀ w, D w → Supported K x y z D w

variable {K : Host} {X : Set67} {x y z : V} {c : Paint}

private theorem adj_ne {i j : V} (e : K.adj i j) : i ≠ j :=
  fun h => K.loopless _ (h ▸ e)

/-- Both variables in a prescribed edge are outside both restored stars.
The full equality away from y,z in recolour is essential for this step. -/
theorem PairWord.supported (word : PairWord K X x c) (pair : FreePair K X x y z) :
    Supported K x y z (PairWord K X x) c := by
  obtain ⟨old,prescribed⟩ := word
  obtain ⟨⟨xy,xz,yz,_,_⟩,ny,nz⟩ := pair
  obtain ⟨F,anchorY,subY⟩ := shrink old.1 (old_spokes old y z)
  obtain ⟨H,anchorZ,subZ⟩ := shrink old.1 (old_spokes old z y)
  refine ⟨F,H,c y,c z,anchorY,anchorZ,?_,?_,?_⟩
  · exact old_legal old ⟨yz,Ne.symm (adj_ne xy),Ne.symm (adj_ne xz)⟩
  · exact ⟨rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => rfl⟩
  intro f g t hf hg ok
  obtain ⟨a,ya,left⟩ := subY f hf
  obtain ⟨b,zb,right⟩ := subZ g hg
  have compatible : Legal K x y z a b t := by
    intro i yi zi eq
    apply ok i yi zi
    rw [left i ⟨yi,Ne.symm (adj_ne zi),.inr zi.1⟩,
      right i ⟨zi,Ne.symm (adj_ne yi),.inr yi.1⟩]
    exact eq
  obtain ⟨d,good,edge,star,away⟩ := recolour old yz ya zb compatible
  refine ⟨d,⟨good,?_⟩,⟨edge,?_,?_,?_⟩⟩
  · intro i j hi hj ij
    rw [away i j (fun e => ny (e ▸ hi)) (fun e => nz (e ▸ hi))
      (fun e => ny (e ▸ hj)) (fun e => nz (e ▸ hj))]
    exact prescribed i j hi hj ij
  · intro i xi yi iz
    exact (star i (Ne.symm (adj_ne yi)) iz).1.trans
      (left i ⟨⟨yi,Ne.symm (adj_ne xy),Ne.symm (adj_ne xi)⟩,iz,.inl xi⟩).symm
  · intro i xi zi iy
    exact (star i iy (Ne.symm (adj_ne zi))).2.trans
      (right i ⟨⟨zi,Ne.symm (adj_ne xz),Ne.symm (adj_ne xi)⟩,iy,.inl xi⟩).symm
  · exact fun i j _ _ _ => away i j

theorem Critical.pair_test (m : Critical K X) (hx : free K X x) : PairTest K X x := by
  obtain ⟨c,g,p,_⟩ := m.blocked_link hx
  exact ⟨PairWord K X x,⟨c,g,p⟩,fun _ h => ⟨h.1.1,m.blocked hx h.1 h.2⟩,
    fun _ _ pair _ h => h.supported pair⟩

/-- Any finite schedule, including repeated sweeps, retains the same
original word. Each scheduled pair must consist of outside light vertices. -/
theorem PairTest.nonempty (test : PairTest K X x) (L : List (V × V))
    (pairs : ∀ p ∈ L, FreePair K X x p.1 p.2) : ∃ u, run K x L u := by
  obtain ⟨D,⟨u,hu⟩,initial,stable⟩ := test
  suffices ∀ w, D w → run K x L w from ⟨u,this u hu⟩
  induction L with
  | nil => exact initial
  | cons p L ih =>
    obtain ⟨y,z⟩ := p
    have sub := ih fun p hp => pairs p (List.mem_cons_of_mem _ hp)
    intro w hw
    exact ⟨sub w hw,(stable y z (pairs (y,z) List.mem_cons_self) w hw).mono sub⟩

theorem Critical.pair_survive (m : Critical K X) (hx : free K X x)
    (L : List (V × V)) (pairs : ∀ p ∈ L, FreePair K X x p.1 p.2) :
    ∃ u, run K x L u :=
  (m.pair_test hx).nonempty L pairs

end Erdos151.Order67.Failure
