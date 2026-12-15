import Order67G11PairResults
import Order67G11PairSize67
import Order67G11PairSize66
import Order67G11PairSize65
import Order67G11PairSize64
import Order67G11PairSize63
import Order67G11PairSize62
import Order67G11PairSize61
import Order67G11PairSize60
import Order67G11PairSize59

/-! Each of the three nonlinear weights has a proved upper bound in terms
of the order and the actual number of edges. Unlisted keys have the
uniform fallback of 14 per vertex. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph TriangleFloor TriangleTwelve
open scoped Classical
set_option maxRecDepth 32000

def byOrder : Nat → List Entry
  | 67 => Size67.entries
  | 66 => Size66.entries
  | 65 => Size65.entries
  | 64 => Size64.entries
  | 63 => Size63.entries
  | 62 => Size62.entries
  | 61 => Size61.entries
  | 60 => Size60.entries
  | 59 => Size59.entries
  | _ => []

theorem valid (n : Nat) : ∀ x ∈ byOrder n, priced x := by
  unfold byOrder
  split
  · exact Size67.valid
  · exact Size66.valid
  · exact Size65.valid
  · exact Size64.valid
  · exact Size63.valid
  · exact Size62.valid
  · exact Size61.valid
  · exact Size60.valid
  · exact Size59.valid
  · simp

def quote (n E : Nat) (kind : Shape) : List Entry → Nat
  | [] => 14*n
  | x :: xs =>
    if x.cap = 13 ∧ x.order = n ∧ x.edges = E ∧ x.shape = kind then x.bound
    else quote n E kind xs

def limit (n E : Nat) (kind : Shape) := quote n E kind (byOrder n)

theorem Shape.upper (kind : Shape) {i : Nat} (hi : i ≤ 13) : kind.weight i ≤ 14 := by
  cases kind <;> simp only [Shape.weight] <;> omega

theorem Shape.mono (kind : Shape) {i j : Nat} (hi : i ≤ j) :
    kind.weight i ≤ kind.weight j := by
  cases kind <;> simp only [Shape.weight] <;> first | omega | gcongr

theorem limit_sound {n : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 13) (kind : Shape) :
    (∑ v, kind.weight (G.degree v)) ≤ limit n G.edgeFinset.card kind := by
  suffices aux : ∀ es, (∀ x ∈ es, priced x) →
      (∑ v, kind.weight (G.degree v)) ≤ quote n G.edgeFinset.card kind es from
    aux _ (valid n)
  intro es ok
  induction es with
  | nil =>
    have every := sum_le_sum (s := univ) fun v _ => kind.upper (degree_le (s := 11) G ht cap v)
    simpa [quote,Nat.mul_comm] using every
  | cons x xs ih =>
    rw [quote]
    split
    next h =>
      have entry := ok x List.mem_cons_self
      rcases x with ⟨c,k,e,f,t⟩
      change c = 13 ∧ k = n ∧ e = G.edgeFinset.card ∧ f = kind at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact bound_of_priced (s := 11) (by decide) entry G ht cap rfl
    next => exact ih fun y hy => ok y (List.mem_cons_of_mem _ hy)

theorem lower_of_limit {n T v : Nat} {kind : Shape}
    (checked : ∀ k ∈ List.range v,
      ((twelveRow 13)[n]?).getD 10000 ≤ k → limit n k kind < T)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 13)
    (heavy : T ≤ ∑ x, kind.weight (G.degree x)) :
    v ≤ G.edgeFinset.card := by
  obtain ⟨t,eq,le⟩ := twelve_covered (by decide : 13 ≤ 13)
    (show Feasible 13 n G.edgeFinset.card from ⟨G,ht,cap,rfl⟩)
  by_contra! lt
  have bad := checked _ (List.mem_range.mpr lt) (by rwa [eq,Option.getD_some])
  exact (heavy.trans (limit_sound G ht cap kind)).not_gt bad

#print axioms limit_sound
#print axioms lower_of_limit
end Erdos151.Order67.G11.Pair
