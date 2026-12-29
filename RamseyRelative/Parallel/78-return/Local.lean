import PairCount
import Pair

/-!
# Expensive pairs near each thick edge

The abstract order input is needed only for pairs with two or more common
neighbours.  The graph input is local rigidity of the links on thick
edges.  Both inputs are justified for the original minimiser in README.md.
Rows need not be optimal.  Set limit to M(C) - M(C-2).
-/
namespace Erdos151.Return78

variable {V : Type*} [DecidableEq V] {G : Graph V} {U : V → Finset V}
  {limit : ℕ} {x y z : V}

def Thick (G : Graph V) (x y : V) : Prop :=
  G.adj x y ∧ ∃ v w, G.adj x v ∧ G.adj y v ∧ G.adj x w ∧ G.adj y w ∧ v ≠ w

omit [DecidableEq V] in
theorem Thick.flip (h : Thick G x y) : Thick G y x := by
  obtain ⟨a,v,w,b,c,d,e,f⟩ := h
  exact ⟨G.symm a,v,w,c,b,e,d,f⟩

/-- No nonempty union of components of a thick link is bipartite.
The two predicates mark the two parts. -/
def Rigid (G : Graph V) : Prop :=
  ∀ (x : V) (P N : V → Prop),
    (∀ y, P y → Thick G x y) → (∀ y, N y → Thick G x y) →
    (∀ y, P y → ¬ N y) →
    (∀ y z, Thick G x y → Thick G x z → Thick G y z →
      (P y → N z) ∧ (N y → P z)) →
    ∀ y, ¬ P y ∧ ¬ N y

def Within (U : V → Finset V) (limit : ℕ) (x y : V) : Prop :=
  (U x).card + (U y).card ≤ limit + 2

/-- No expensive edge at x or opposite x in any all-thick triangle. -/
def Quiet (G : Graph V) (U : V → Finset V) (limit : ℕ) (x : V) : Prop :=
  (∀ y, Thick G x y → Within U limit x y) ∧
  (∀ y z, Thick G x y → Thick G x z → Thick G y z → Within U limit y z)

def PairOrder (G : Graph V) (U : V → Finset V) (limit : ℕ) : Prop :=
  ∀ x y, Thick G x y →
    Returns G (pair x y) (fun v => v ∉ U x ∪ U y) → limit < (U x ∪ U y).card

private theorem tips_order (rows : ∀ a, Row G a (fun b => b ∈ U a))
    (order : PairOrder G U limit) (e : Thick G x y)
    (tips : ∀ t, G.adj x t → G.adj y t → t ∈ U x ∨ t ∈ U y) :
    limit < (U x ∪ U y).card := by
  obtain ⟨z,_,xz,yz,_⟩ := e.2
  apply order x y e
  simp only [Finset.mem_union]
  exact pair_returns (rows x) (rows y) ⟨e.1,z,trivial,xz,yz⟩ tips

private theorem turn (rows : ∀ a, Row G a (fun b => b ∈ U a))
    (order : PairOrder G U limit) (e : Thick G x y)
    (cheap : Within U limit x y) (off : y ∉ U x) :
    x ∈ U y ∧ ∀ z, G.adj x z → G.adj y z → z ∉ U y := by
  have inside : x ∈ U y := by
    by_contra h
    obtain ⟨v,w,a,b,c,d,ne⟩ := e.2
    exact ne (pair_neither rows e.1 cheap (tips_order rows order e) off h a b c d)
  exact ⟨inside, fun _ a b => pair_one_way rows e.1 cheap
    (tips_order rows order e) off inside a b⟩

/-- At a quiet vertex every thick spoke lies in both rows. -/
theorem quiet_rows (rows : ∀ a, Row G a (fun b => b ∈ U a))
    (order : PairOrder G U limit) (rigid : Rigid G) (q : Quiet G U limit x)
    (e : Thick G x y) : y ∈ U x ∧ x ∈ U y := by
  let P := fun v => Thick G x v ∧ v ∉ U x
  let N := fun v => Thick G x v ∧ x ∉ U v
  have disj : ∀ v, P v → ¬ N v := fun v p n =>
    n.2 (turn rows order p.1 (q.1 v p.1) p.2).1
  have alt : ∀ a b, Thick G x a → Thick G x b → Thick G a b →
      (P a → N b) ∧ (N a → P b) := by
    intro a b xa xb ab
    constructor
    · intro p
      have out := (turn rows order xa (q.1 _ xa) p.2).2 b xb.1 ab.1
      exact ⟨xb,(turn rows order ab (q.2 a b xa xb ab) out).2 x
        (G.symm xa.1) (G.symm xb.1)⟩
    · intro n
      have rev : Within U limit a x := by
        simpa only [Within, Nat.add_comm (U a).card] using q.1 a xa
      exact ⟨xb,(turn rows order xa.flip rev n.2).2 b ab.1 xb.1⟩
  have no := rigid x P N (fun _ p => p.1) (fun _ n => n.1) disj alt y
  exact ⟨Classical.byContradiction fun h => no.1 ⟨e,h⟩,
    Classical.byContradiction fun h => no.2 ⟨e,h⟩⟩

/-- Two quiet ends cannot share a thick edge if each triangle
has at most one edge of multiplicity one. -/
theorem expensive_near (rows : ∀ a, Row G a (fun b => b ∈ U a))
    (order : PairOrder G U limit) (rigid : Rigid G) (e : Thick G x y)
    (sides : ∀ t, G.adj x t → G.adj y t → Thick G x t ∨ Thick G y t) :
    ¬ (Quiet G U limit x ∧ Quiet G U limit y) := by
  rintro ⟨qx,qy⟩
  obtain ⟨a,b⟩ := quiet_rows rows order rigid qx e
  obtain ⟨v,c,d,h,k⟩ := pair_mutual rows e.1 (qx.1 y e)
    (tips_order rows order e) a b
  exact (sides v c d).elim (fun s => h (quiet_rows rows order rigid qx s).1)
    (fun s => k (quiet_rows rows order rigid qy s).1)

/-- If all sides at x are thick, every marked x is nonquiet as soon
as the row retains a marked neighbour. -/
theorem expensive_at (rows : ∀ a, Row G a (fun b => b ∈ U a))
    (order : PairOrder G U limit) (rigid : Rigid G)
    (kept : ∃ y, Thick G x y ∧ y ∉ U x) : ¬ Quiet G U limit x := by
  obtain ⟨y,xy,h⟩ := kept
  exact fun q => h (quiet_rows rows order rigid q xy).1

#print axioms quiet_rows
#print axioms expensive_near
#print axioms expensive_at
end Erdos151.Return78
