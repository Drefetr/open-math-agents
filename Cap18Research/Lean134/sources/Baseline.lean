import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Extracted, unchanged definitions for the standalone verification path. -/
namespace Erdos151
open scoped Classical
namespace GeneralContactEstimates
noncomputable def graphSupport {N : ℕ} (A : Fin N → Prop) : Finset (Fin N) :=
  Finset.univ.filter A

noncomputable def gcount {N : ℕ} (A : Fin N → Prop) : ℕ :=
  (graphSupport A).card

def graphBare {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

noncomputable def graphDegree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => G.Adj v u)).card

noncomputable def graphBareDegree {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => graphBare G v u)).card

def graphMarkedAdj {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) : Prop :=
  G.Adj u v ∧ ∃ w : Fin N, G.Adj w u ∧ G.Adj w v

noncomputable def graphWidth {N : ℕ} (G : SimpleGraph (Fin N)) : ℤ :=
  ∑ v : Fin N, ((graphDegree G v : ℤ) + (graphBareDegree G v : ℤ))

def graphTri {N : ℕ} (G : SimpleGraph (Fin N)) (x y z : Fin N) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

def graphSafe {N : ℕ} (G : SimpleGraph (Fin N)) (A : Fin N → Prop) : Prop :=
  (∀ x, A x → ∀ y, A y → ∀ z, A z → ¬ graphTri G x y z) ∧
    (∀ x, A x → ∀ y, A y → ¬ graphBare G x y)

def graphCap {N : ℕ} (G : SimpleGraph (Fin N)) (C : ℕ) : Prop :=
  ∀ A : Fin N → Prop, graphSafe G A → gcount A ≤ C

theorem graphBare_symm {N : ℕ} (G : SimpleGraph (Fin N)) {u v : Fin N}
    (h : graphBare G u v) : graphBare G v u := by
  rcases h with ⟨huv, hno⟩
  refine ⟨G.adj_symm huv, ?_⟩
  rintro ⟨w, hwv, hwu⟩
  exact hno ⟨w, hwu, hwv⟩


end GeneralContactEstimates
open GeneralContactEstimates
namespace General
def markedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ∃ w : Fin n, G.Adj w u ∧ G.Adj w v
  symm.symm := by
    rintro u v ⟨huv, w, hwu, hwv⟩
    exact ⟨huv.symm, w, hwv, hwu⟩
  loopless.irrefl := fun u h => G.irrefl h.1

def GoodColouring {n : ℕ} (H : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) : Prop :=
  (∀ a b, c a b = c b a) ∧
    ∀ a b e, H.Adj a b → H.Adj b e → H.Adj e a →
      ¬ (c a b = c b e ∧ c b e = c e a)

def Colourable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c, GoodColouring (markedGraph G) c

def comparisonGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hsymm : ∀ a b, c a b = c b a) (keep : Bool) :
    SimpleGraph (Fin n) where
  Adj u v := graphBare G u v ∨ ((markedGraph G).Adj u v ∧ c u v = keep)
  symm.symm := by
    rintro u v (hb | ⟨hm, hc⟩)
    · exact Or.inl (graphBare_symm G hb)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hm with ⟨huv, w, hwu, hwv⟩
        exact ⟨huv.symm, w, hwv, hwu⟩
      · exact (hsymm u v).symm.trans hc
  loopless.irrefl := fun u h => by
    rcases h with hb | ⟨hm, _⟩
    · exact G.irrefl hb.1
    · exact G.irrefl hm.1


end General
open General
namespace GeneralLower
def GraphColourable {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Fin n → Bool, Erdos151.General.GoodColouring Q c

def Minimal {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ¬ GraphColourable Q ∧
  ∀ J : SimpleGraph (Fin n),
    (∀ ⦃x y : Fin n⦄, J.Adj x y → Q.Adj x y) →
    ¬ (∀ ⦃x y : Fin n⦄, Q.Adj x y → J.Adj x y) →
    GraphColourable J

def Witness {n : ℕ} (G Q : SimpleGraph (Fin n)) : Prop :=
  (∀ ⦃x y : Fin n⦄, Q.Adj x y → (markedGraph G).Adj x y) ∧ Minimal Q

noncomputable def order {n : ℕ} (Q : SimpleGraph (Fin n)) : ℕ :=
  gcount (fun v : Fin n => ∃ y : Fin n, Q.Adj v y)

noncomputable def twice {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  ∑ v : Fin n, (graphDegree Q v : ℤ)

noncomputable def exc {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  twice Q - 8 * (order Q : ℤ)

def OrderFloor {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → q ≤ order Q

def active {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ Q : SimpleGraph (Fin n), Witness G Q ∧ ∃ y : Fin n, Q.Adj v y

noncomputable def supportSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  gcount (active G)

def J {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := (markedGraph G).Adj x y ∧ active G x ∧ active G y
  symm.symm := by
    rintro x y ⟨e, hx, hy⟩
    exact ⟨(markedGraph G).adj_symm e, hy, hx⟩
  loopless.irrefl := fun x ⟨e, _, _⟩ => G.irrefl e.1


namespace PaidDeletion
variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}
def restrict (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := F.Adj x y ∧ x ∈ P ∧ y ∈ P
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h => F.irrefl h.1

def Live (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ Q, Witness G Q ∧ (∀ v, v ∈ Q.support → v ∈ P) ∧ x ∈ Q.support

theorem Live.mem {x : Fin n} (h : Live G P x) : x ∈ P := by
  obtain ⟨Q, w, sub, hx⟩ := h
  exact sub x hx

noncomputable def liveSet (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  P.filter (Live G P)

def bare (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj := graphBare G
  symm.symm := fun _ _ => graphBare_symm G
  loopless.irrefl := fun _ h => G.irrefl h.1

noncomputable def incidence (F : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  if F.Adj x y then 1 else 0

noncomputable def into (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  ∑ y ∈ P, incidence F x y

noncomputable def mass (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) : ℤ :=
  ∑ x ∈ P, into F P x

noncomputable def payAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  4 * into (bare G) P x + 2 * into (markedGraph G) (liveSet G P) x

noncomputable def creditAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  into (markedGraph G) P x - into (markedGraph G) (liveSet G P) x

noncomputable def residual (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  2 * mass (bare G) P + mass (markedGraph G) P

inductive Walk (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) → ℤ → ℤ → Prop where
  | root : Walk G 0 Finset.univ 0 0
  | step {j P p a x} : Walk G j P p a → Live G P x →
      Walk G (j + 1) (P.erase x) (p + payAt G P x) (a + creditAt G P x)

noncomputable def energy (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  exc (restrict (markedGraph G) (liveSet G P))

noncomputable def extraAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  into (markedGraph G) (liveSet G P) x - 8

noncomputable def cutMass (F : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℤ :=
  ∑ x ∈ S, into F T x

noncomputable def lostWeight (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℤ :=
  ∑ x ∈ liveSet G B \ liveSet G A, (into (markedGraph G) (liveSet G B) x - 8)

def WitnessExcessFloor (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q, Witness G Q → 8 ≤ exc Q


namespace DirectBand
open Finset
noncomputable section
def activeSet (G : SimpleGraph (Fin n)) := univ.filter (active G)
def supported (Q : SimpleGraph (Fin n)) := univ.filter (fun v => ∃ y, Q.Adj v y)
def insideTriangles (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (G.cliqueFinset 3).filter (· ⊆ S)

def deficit (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  (C : Int) - 8 - into (bare G) P x

def reserve (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Int :=
  2 * (∑ x ∈ liveSet G P, deficit C G P x) + mass (bare G) (liveSet G P)

def shortfall (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  2 * deficit C G P x - extraAt G P x


end
end DirectBand
end PaidDeletion
end GeneralLower
end Erdos151
