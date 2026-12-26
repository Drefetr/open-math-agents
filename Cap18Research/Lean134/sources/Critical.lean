import DegreeBase
import order67_lean.witness.Core
import order67_lean.witness.Restriction
import order67_lean.reduction.Presentation
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Standalone compilation of the witness cut, local energy and reserve
lemmas from GeneralContactEstimates, GeneralLower and GeneralDirectWalk. -/
namespace Erdos151.GeneralContactEstimates
theorem graphCliqueFour_false {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) {a x y z : Fin N}
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let s : Finset (Fin N) := {a, x, y, z}
  have hax' : a ≠ x := G.ne_of_adj hax
  have hay' : a ≠ y := G.ne_of_adj hay
  have haz' : a ≠ z := G.ne_of_adj haz
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hxz' : x ≠ z := (G.ne_of_adj hzx).symm
  have hyz' : y ≠ z := G.ne_of_adj hyz
  have hclique : G.IsClique (s : Set (Fin N)) := by
    intro u hu v hv huv
    have hu' : u ∈ s := by simpa using hu
    have hv' : v ∈ s := by simpa using hv
    have hmem : ∀ (t : Fin N), t ∈ s ↔ t = a ∨ t = x ∨ t = y ∨ t = z := by
      intro t
      simp [s]
    rw [hmem] at hu' hv'
    rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (huv rfl).elim
      | exact hax | exact G.adj_symm hax
      | exact hay | exact G.adj_symm hay
      | exact haz | exact G.adj_symm haz
      | exact hxy | exact G.adj_symm hxy
      | exact hyz | exact G.adj_symm hyz
      | exact hzx | exact G.adj_symm hzx
  have hcard : s.card = 4 := by
    rw [Finset.card_eq_four]
    exact ⟨a, x, y, z, hax', hay', haz', hxy', hxz', hyz', rfl⟩
  exact h4 s ⟨hclique, hcard⟩


end Erdos151.GeneralContactEstimates
namespace Erdos151.GeneralLower
open scoped Classical
open Erdos151.General Erdos151.GeneralContactEstimates
/-- The order-67 relation presentation of an arbitrary `n`-vertex graph. -/
def toOrderGraph {n : ℕ} (Q : SimpleGraph (Fin n)) :
    Erdos151.Order67.Reduction.Graph (Fin n) where
  adj := Q.Adj
  symm := fun h => Q.adj_symm h
  loopless := fun _ h => Q.irrefl h

/-- The inverse view, used to transport minimality tests. -/
def ofOrderGraph {n : ℕ} (J : Erdos151.Order67.Reduction.Graph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj := J.adj
  symm.symm := fun _ _ h => J.symm h
  loopless.irrefl := fun x h => J.loopless x h

private theorem orderColourable_of_graphColourable {n : ℕ}
    {H : SimpleGraph (Fin n)} (hc : GraphColourable H) :
    Erdos151.Order67.Reduction.Colourable (toOrderGraph H) := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

private theorem graphColourable_of_orderColourable {n : ℕ}
    {H : SimpleGraph (Fin n)}
    (hc : Erdos151.Order67.Reduction.Colourable (toOrderGraph H)) :
    GraphColourable H := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

/-- Edge-minimal non-colourability transports to the order-67 relation
presentation. -/
private theorem orderMinimal_of_minimal {n : ℕ} {Q : SimpleGraph (Fin n)}
    (m : Minimal Q) :
    Erdos151.Order67.Reduction.Minimal (toOrderGraph Q) := by
  constructor
  · intro hc
    exact m.1 (graphColourable_of_orderColourable hc)
  · intro J sub proper
    let Js : SimpleGraph (Fin n) := ofOrderGraph J
    have hsub : ∀ ⦃x y⦄, Js.Adj x y → Q.Adj x y :=
      fun _ _ h => sub h
    have hproper : ¬ (∀ ⦃x y⦄, Q.Adj x y → Js.Adj x y) := by
      intro rev
      exact proper (fun _ _ h => rev h)
    obtain ⟨c, hc⟩ := m.2 Js hsub hproper
    exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

theorem toOrderGraph_ofOrderGraph {n : ℕ}
    (J : Erdos151.Order67.Reduction.Graph (Fin n)) :
    toOrderGraph (ofOrderGraph J) = J := by
  cases J with
  | mk adj symm loopless => rfl

/-- The two colourability predicates agree under the relation presentation. -/
theorem graphColourable_iff_orderColourable {n : ℕ}
    {H : SimpleGraph (Fin n)} :
    GraphColourable H ↔ Erdos151.Order67.Reduction.Colourable (toOrderGraph H) :=
  ⟨orderColourable_of_graphColourable, graphColourable_of_orderColourable⟩

/-- Minimality transports in both directions under the relation presentation. -/
theorem minimal_iff_orderMinimal {n : ℕ} {Q : SimpleGraph (Fin n)} :
    Minimal Q ↔ Erdos151.Order67.Reduction.Minimal (toOrderGraph Q) := by
  constructor
  · exact orderMinimal_of_minimal
  · intro m
    constructor
    · intro hc
      exact m.1 ((graphColourable_iff_orderColourable).mp hc)
    · intro J sub proper
      let Jo : Erdos151.Order67.Reduction.Graph (Fin n) := toOrderGraph J
      have hsub : Erdos151.Order67.Reduction.Sub Jo (toOrderGraph Q) :=
        fun _ _ h => sub h
      have hproper : ¬ Erdos151.Order67.Reduction.Sub (toOrderGraph Q) Jo := by
        intro rev
        exact proper (fun _ _ h => rev h)
      obtain ⟨c, hc⟩ := m.2 Jo hsub hproper
      exact (graphColourable_iff_orderColourable).mpr ⟨c, hc⟩

/-- The marked graphs agree under the relation presentation. -/
private theorem marked_toOrderGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : Fin n) :
    (Erdos151.Order67.Reduction.marked (toOrderGraph G)).adj x y ↔
      (markedGraph G).Adj x y :=
  Iff.rfl

/-- A relation-presentation witness on `toOrderGraph G` yields a general witness. -/
theorem witness_of_orderWitness {n : ℕ} {G : SimpleGraph (Fin n)}
    {J : Erdos151.Order67.Reduction.Graph (Fin n)}
    (w : Erdos151.Order67.Reduction.Witness (toOrderGraph G) J) :
    Witness G (ofOrderGraph J) := by
  have hm : Erdos151.Order67.Reduction.Minimal (toOrderGraph (ofOrderGraph J)) := by
    rw [toOrderGraph_ofOrderGraph]
    exact w.2
  refine ⟨?_, (minimal_iff_orderMinimal).mpr hm⟩
  intro x y hxy
  exact (marked_toOrderGraph_iff G x y).mp (w.1 hxy)

/-- A general witness yields a relation-presentation witness on `toOrderGraph G`. -/
theorem orderWitness_of_witness {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) :
    Erdos151.Order67.Reduction.Witness (toOrderGraph G) (toOrderGraph Q) := by
  refine ⟨?_, (minimal_iff_orderMinimal).mp w.2⟩
  intro x y hxy
  exact w.1 hxy

/-- Non-colourability of a finite graph is equivalent to the existence of a
minimal non-colourable witness.  This generalizes the order-67 finite
minimisation theorem `Reduction.noncolourable_iff_witness` to an arbitrary
ambient order, and discharges `Local.noncolourableWitness`. -/
theorem noncolourable_iff_witness {n : ℕ} {G : SimpleGraph (Fin n)} :
    ¬ Erdos151.General.Colourable G ↔ ∃ Q, Witness G Q := by
  have hred := Erdos151.Order67.Reduction.noncolourable_iff_witness
    (G := toOrderGraph G)
  constructor
  · intro bad
    have hbad : ¬ Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked (toOrderGraph G)) := by
      intro hc
      obtain ⟨c, hc⟩ := hc
      refine bad ⟨c, hc.1, ?_⟩
      intro a b e hab hbc hca
      exact hc.2 a b e hab hbc hca
    obtain ⟨J, w⟩ := hred.mp hbad
    exact ⟨ofOrderGraph J, witness_of_orderWitness w⟩
  · rintro ⟨Q, w⟩ hc
    have hc' : Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked (toOrderGraph G)) := by
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, hc.1, fun a b e hab hbc hca => hc.2 a b e hab hbc hca⟩
    exact hred.mpr ⟨toOrderGraph Q, orderWitness_of_witness w⟩ hc'

/-- Exact order-67 specialization of the witness-existence theorem. -/
theorem noncolourable_iff_witness_at_67 {G : SimpleGraph (Fin 67)} :
    ¬ Erdos151.General.Colourable G ↔ ∃ Q, Witness G Q :=
  noncolourable_iff_witness

/-- A witness of a `K₄`-free host is `K₄`-free in the order-67 relation
presentation. -/
private theorem orderK4Free_of_witness {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    Erdos151.Order67.Reduction.K4Free (toOrderGraph Q) := by
  intro v x y z hvx hvy hvz htri
  have qToG : ∀ ⦃a b : Fin n⦄, Q.Adj a b → G.Adj a b :=
    fun _ _ h => (w.1 h).1
  exact Erdos151.GeneralContactEstimates.graphCliqueFour_false (G := G) h4
    (qToG hvx) (qToG hvy) (qToG hvz)
    (qToG htri.1) (qToG htri.2.1) (qToG htri.2.2)

/-- The order-67 predicate cardinality agrees with `gcount`. -/
theorem orderCount_eq_gcount {n : ℕ} (P : Fin n → Prop) :
    Erdos151.Order67.Reduction.count P = gcount P := by
  classical
  unfold Erdos151.Order67.Reduction.count gcount graphSupport
  let l := (List.finRange n).filter (fun x => decide (P x))
  have hnodup : l.Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  calc
    l.length = l.toFinset.card := hcard.symm
    _ = (Finset.univ.filter P).card := by
      congr 1
      ext x
      simp [l]

/-- Parametric witness minimum-degree bound: every vertex incident with an
edge of a minimal non-colourable witness in a `K₄`-free host has witness
degree at least `8`. -/
theorem witnessDegree {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q)
    {v y : Fin n} (hy : Q.Adj v y) : 8 ≤ graphDegree Q v := by
  have hK := orderK4Free_of_witness h4 w
  have hM := orderMinimal_of_minimal w.2
  have hv : Erdos151.Order67.WitnessCore.support (toOrderGraph Q) v := ⟨y, hy⟩
  have hdeg := Erdos151.Order67.WitnessCore.minimum_degree hK hM hv
  have hcount :
      Erdos151.Order67.Reduction.degree (toOrderGraph Q) v =
        graphDegree Q v := by
    unfold Erdos151.Order67.Reduction.degree graphDegree
    exact orderCount_eq_gcount (fun u => Q.Adj v u)
  simpa [hcount] using hdeg

namespace CriticalCut

open Erdos151.Order67
open Erdos151.Order67.WitnessCore (support)
open Erdos151.Order67.Reduction
open scoped Classical
variable {n : ℕ} {Q : Graph (Fin n)}

private def conflicts (Q : Graph (Fin n)) : Graph (Fin n × Fin n) where
  adj a b := (a.1 = b.1 ∧ Q.adj a.2 b.2) ∨ (a.2 = b.2 ∧ Q.adj a.1 b.1)
  symm := fun e => e.imp (fun h => ⟨h.1.symm,Q.symm h.2⟩) (fun h => ⟨h.1.symm,Q.symm h.2⟩)
  loopless := fun _ e => e.elim (fun h => Q.loopless _ h.2) (fun h => Q.loopless _ h.2)

private theorem conflict_free (k : K4Free Q) (a b c : Fin n × Fin n)
    (ha : Q.adj a.1 a.2) (hb : Q.adj b.1 b.2) (hc : Q.adj c.1 c.2) :
    ¬ Tri (conflicts Q) a b c := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨r,s⟩ := c
  intro t
  simp only [conflicts,Tri] at t ha hb hc
  rcases t with ⟨⟨rfl,e⟩ | ⟨rfl,e⟩,⟨rfl,f⟩ | ⟨rfl,f⟩,⟨g,h⟩ | ⟨g,h⟩⟩
  · exact k x y v s ha hb hc ⟨e,f,h⟩
  · exact Q.loopless _ h
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ h
  · exact k y x u r (Q.symm ha) (Q.symm hb) (Q.symm hc) ⟨e,f,h⟩

noncomputable def crossEdges (Q : Graph (Fin n)) (S : Fin n → Prop) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun a => S a.1 ∧ ¬ S a.2 ∧ Q.adj a.1 a.2

private noncomputable def crossList (Q : Graph (Fin n)) (S : Fin n → Prop) :=
  (crossEdges Q S).toList

private theorem cross_mem {S : Fin n → Prop} {a : Fin n × Fin n} :
    a ∈ crossList Q S ↔ S a.1 ∧ ¬ S a.2 ∧ Q.adj a.1 a.2 := by
  simp [crossList, crossEdges]

private theorem orient_conflicts {α : Type} {C : Graph α} (f : α → α → Bool)
    (sym : ∀ a b, f a b = f b a) (split : WitnessCore.Split C (fun _ => True)) :
    ∃ b : α → Bool, ∀ x y, C.adj x y → ¬ (b x = f x y ∧ f x y = b y) := by
  obtain ⟨b,one⟩ := split
  by_cases bad : ∃ i j, C.adj i j ∧ b i = f i j ∧ f i j = b j
  · obtain ⟨i,j,ij,p,q⟩ := bad
    refine ⟨fun a => !(b a),?_⟩
    rintro x y xy ⟨u,v⟩
    have h : b x = b y := by simpa using u.trans v
    rcases one trivial trivial xy h trivial trivial ij (p.trans q) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have ne := u.trans p.symm
      cases e : b x <;> simp [e] at ne
    · have ne := u.trans ((sym x y).trans q)
      cases e : b x <;> simp [e] at ne
  · exact ⟨b,fun x y e h => bad ⟨x,y,e,h⟩⟩

private theorem paint_cut (k : K4Free Q) (S : Fin n → Prop)
    (small : (crossEdges Q S).card < 8)
    (f : (Fin n × Fin n) → (Fin n × Fin n) → Bool) (sym : ∀ a b, f a b = f b a) :
    ∃ b : Fin n × Fin n → Bool, ∀ a c, a ∈ crossList Q S → c ∈ crossList Q S →
      (conflicts Q).adj a c → ¬ (b a = f a c ∧ f a c = b c) := by
  let L := crossList Q S
  let C := pull (conflicts Q) L.get
  have adj (i : Fin L.length) : Q.adj (L.get i).1 (L.get i).2 :=
    (cross_mem.mp (List.get_mem L i)).2.2
  have tf : WitnessCore.TriangleFreeOn C (fun _ => True) := fun i j r _ _ _ =>
    conflict_free k _ _ _ (adj i) (adj j) (adj r)
  have seven : count (fun _ : Fin L.length => True) ≤ 7 := by
    rw [count_all]
    simpa [L, crossList] using (show (crossEdges Q S).card ≤ 7 by omega)
  obtain ⟨col,ok⟩ := orient_conflicts (fun i j => f (L.get i) (L.get j))
    (fun _ _ => sym _ _) (WitnessCore.split_of_le_seven tf seven)
  have pick : ∀ a ∈ L, ∃ i, L.get i = a := fun _ h => List.mem_iff_get.mp h
  let idx (a) (h : a ∈ L) := Classical.choose (pick a h)
  have eq (a) (h : a ∈ L) : L.get (idx a h) = a := Classical.choose_spec (pick a h)
  refine ⟨fun a => if h : a ∈ L then col (idx a h) else false,?_⟩
  intro a c ha hc
  change a ∈ L at ha
  change c ∈ L at hc
  simp only [dif_pos ha,dif_pos hc]
  have step := ok (idx a ha) (idx c hc)
  change (conflicts Q).adj (L.get (idx a ha)) (L.get (idx c hc)) → _ at step
  rw [eq a ha,eq c hc] at step
  exact step

/-- Choose good colourings on the two sides. Any mixed triangle has
two cut edges. A split of the conflict graph leaves at most one pair of
these with equal colours, and the orientation is chosen against that
pair's third edge. -/
theorem cut_eight (k : K4Free Q) (m : Erdos151.Order67.Reduction.Minimal Q) (S : Fin n → Prop)
    (left : ∃ v, support Q v ∧ S v) (right : ∃ v, support Q v ∧ ¬ S v) :
    8 ≤ (crossEdges Q S).card := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,⟨j,e⟩,si⟩ := left
  obtain ⟨u,⟨v,t⟩,nu⟩ := right
  obtain ⟨c,gc⟩ := m.2 (WitnessCore.restrict Q S) (fun _ _ e => e.1) (fun h => nu (h t).2.1)
  obtain ⟨d,gd⟩ := m.2 (WitnessCore.restrict Q (fun x => ¬ S x)) (fun _ _ e => e.1) (fun h => (h e).2.1 si)
  let f (a b : Fin n × Fin n) := if a.1 = b.1 then d a.2 b.2 else c a.1 b.1
  have sym : ∀ a b, f a b = f b a := by
    intro a b
    by_cases eq : a.1 = b.1
    · simp [f,eq,gd.1 a.2 b.2]
    · simp [f,eq,Ne.symm eq,gc.1 a.1 b.1]
  obtain ⟨b,ok⟩ := paint_cut k S small f sym
  let p (x y : Fin n) :=
    if S x then (if S y then c x y else b (x,y))
    else (if S y then b (y,x) else d x y)
  have leftOnly (x y z : Fin n) (sx : S x) (ny : ¬ S y) (nz : ¬ S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have step := ok (x,y) (x,z) (cross_mem.mpr ⟨sx,ny,xy⟩)
      (cross_mem.mpr ⟨sx,nz,Q.symm zx⟩) (.inl ⟨rfl,yz⟩)
    simpa [p,f,sx,ny,nz] using step
  have rightOnly (x y z : Fin n) (nx : ¬ S x) (sy : S y) (sz : S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have ne : y ≠ z := fun h => Q.loopless _ (h ▸ yz)
    have step := ok (y,x) (z,x) (cross_mem.mpr ⟨sy,nx,Q.symm xy⟩)
      (cross_mem.mpr ⟨sz,nx,zx⟩) (.inr ⟨rfl,yz⟩)
    simpa [p,f,nx,sy,sz,ne] using step
  apply m.1
  refine ⟨p,?_,?_⟩
  · intro x y
    by_cases sx : S x <;> by_cases sy : S y <;> simp [p,sx,sy,gc.1 x y,gd.1 x y]
  rintro x y z xy yz zx ⟨a,h⟩
  have r := (a.trans h).symm
  by_cases sx : S x <;> by_cases sy : S y <;> by_cases sz : S z
  · apply gc.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩
  · exact rightOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · exact rightOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact rightOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact leftOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · apply gd.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩

end CriticalCut

private theorem exc_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) :
    exc H = ∑ v : Fin n,
      ((graphDegree H v : ℤ) -
        8 * (if ∃ y : Fin n, H.Adj v y then (1 : ℤ) else 0)) := by
  classical
  have horder : (order H : ℤ) =
      ∑ v : Fin n, if (∃ y : Fin n, H.Adj v y) then (1 : ℤ) else 0 := by
    classical
    unfold order gcount graphSupport
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ y : Fin n, H.Adj x y <;> simp [h]
  unfold exc twice
  rw [horder, Finset.mul_sum, ← Finset.sum_sub_distrib]



namespace PaidDeletion
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B P : Finset (Fin n)}
theorem exists_live_of_bad (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ x, Live G P x := by
  have noColour : ¬ Erdos151.Order67.Reduction.Colourable
      (toOrderGraph (restrict (markedGraph G) P)) :=
    fun h => bad (graphColourable_iff_orderColourable.mpr h)
  obtain ⟨Q, sub, minimal⟩ := Erdos151.Order67.Reduction.exists_minimal noColour
  let F := ofOrderGraph Q
  have eq : toOrderGraph F = Q := toOrderGraph_ofOrderGraph Q
  have wit : Witness G F := by
    refine ⟨fun {x y} e => ?_, minimal_iff_orderMinimal.mpr (eq.symm ▸ minimal)⟩
    have e' : Q.adj x y := eq ▸ (show (toOrderGraph F).adj x y from e)
    exact (sub e').1
  obtain ⟨x, y, edge⟩ := Erdos151.Order67.WitnessCore.support_nonempty minimal
  have live : Live G P x := by
    refine ⟨F, wit, ?_, y, edge⟩
    rintro v ⟨u, e⟩
    exact (sub (show Q.adj v u from e)).2.1
  exact ⟨x, live⟩

theorem live_degree (h4 : G.CliqueFree 4) {x : Fin n} (h : Live G P x) :
    8 ≤ ((liveSet G P).filter ((markedGraph G).Adj x)).card := by
  obtain ⟨Q, w, sub, hx⟩ := h
  obtain ⟨y, hy⟩ := hx
  have le : graphDegree Q x ≤ ((liveSet G P).filter ((markedGraph G).Adj x)).card := by
    apply Finset.card_le_card
    intro z hz
    have edge := (Finset.mem_filter.mp hz).2
    have support : z ∈ Q.support := ⟨x, edge.symm⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨sub z support, Q, w, sub, support⟩, w.1 edge⟩
  exact (witnessDegree h4 w hy).trans le

theorem liveSet_nonempty_of_bad (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    (liveSet G P).Nonempty := by
  obtain ⟨x,hx⟩ := exists_live_of_bad bad
  exact ⟨x,Finset.mem_filter.mpr ⟨hx.mem,hx⟩⟩

theorem live_weight_nonneg (h4 : G.CliqueFree 4) {x : Fin n} (hx : x ∈ liveSet G B) :
    0 ≤ into (markedGraph G) (liveSet G B) x - 8 := by
  have d := live_degree h4 (Finset.mem_filter.mp hx).2
  rw [into_card]
  omega

theorem energy_nonneg (h4 : G.CliqueFree 4) : 0 ≤ energy G B := by
  rw [energy_sum]
  exact Finset.sum_nonneg fun _ hx => live_weight_nonneg h4 hx

theorem lost_nonneg (h4 : G.CliqueFree 4) : 0 ≤ lostWeight G A B :=
  Finset.sum_nonneg fun _ hx => live_weight_nonneg h4 (Finset.mem_sdiff.mp hx).1

theorem lost_witness (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (off : ∀ x ∈ Q.support, x ∈ liveSet G B \ liveSet G A) :
    exc Q ≤ lostWeight G A B := by
  rw [exc_eq_sum]
  unfold lostWeight
  let T := liveSet G B \ liveSet G A
  let f (x : Fin n) := (graphDegree Q x : ℤ) - 8 * (if ∃ y, Q.Adj x y then 1 else 0)
  have zero {x} (hx : x ∉ Q.support) : graphDegree Q x = 0 := by
    unfold graphDegree
    have empty : Finset.univ.filter (Q.Adj x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y _ e => hx ⟨y,e⟩
    rw [empty]
    rfl
  change (∑ x, f x) ≤ _
  have eq : (∑ x ∈ T, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have no : x ∉ Q.support := fun h => hx (off x h)
    simp [f, zero no, show ¬ ∃ y, Q.Adj x y from no]
  rw [← eq]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : x ∈ Q.support
  · have deg : graphDegree Q x ≤ ((liveSet G B).filter ((markedGraph G).Adj x)).card := by
      apply Finset.card_le_card
      intro y hy
      have e := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (off y ⟨x,e.symm⟩)).1, w.1 e⟩
    rw [into_card]
    simp only [f, if_pos (show ∃ y, Q.Adj x y from h)]
    omega
  · have low := live_weight_nonneg h4 (Finset.mem_sdiff.mp hx).1
    simpa [f, zero h, show ¬ ∃ y, Q.Adj x y from h] using low

theorem energy_contains (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (inside : ∀ v ∈ Q.support, v ∈ P) : exc Q ≤ energy G P := by
  have h := lost_witness h4 w (A := ∅) (B := P) (fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨inside v hv, Q,w,inside,hv⟩, by simp [liveSet]⟩)
  have empty : liveSet G ∅ = ∅ := Finset.filter_empty _
  simpa only [lostWeight, empty, Finset.sdiff_empty, ← energy_sum] using h

theorem cutMass_card (F : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    cutMass F S T = (((S ×ˢ T).filter fun e => F.Adj e.1 e.2).card : ℤ) := by
  unfold cutMass into incidence
  rw [← Finset.sum_product (f := fun e : Fin n × Fin n => if F.Adj e.1 e.2 then (1 : ℤ) else 0)]
  exact Finset.sum_boole _ _

theorem witness_cut_lower (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) {S U : Finset (Fin n)}
    (inU : ∀ v ∈ Q.support, v ∈ U)
    (left : ∃ v, v ∈ Q.support ∧ v ∈ S)
    (right : ∃ v, v ∈ Q.support ∧ v ∉ S) :
    8 ≤ cutMass (markedGraph G) S (U \ S) := by
  have cut := CriticalCut.cut_eight (orderK4Free_of_witness h4 w)
    (minimal_iff_orderMinimal.mp w.2) (· ∈ S) left right
  have comparison : CriticalCut.crossEdges (toOrderGraph Q) (· ∈ S) ⊆
      (S ×ˢ (U \ S)).filter (fun e => (markedGraph G).Adj e.1 e.2) := by
    intro e he
    obtain ⟨sl, sr, edge⟩ := CriticalCut.cross_mem.mp (Finset.mem_toList.mpr he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨sl, Finset.mem_sdiff.mpr ⟨inU _ ⟨_,edge.symm⟩, sr⟩⟩, w.1 edge⟩
  have hc := Finset.card_le_card comparison
  rw [cutMass_card]
  omega

theorem energy_erase_with_extra (h4 : G.CliqueFree 4)
    {x : Fin n} {Q : SimpleGraph (Fin n)} (w : Witness G Q)
    (inside : ∀ v ∈ Q.support, v ∈ P) (hit : x ∈ Q.support)
    (meets : ∃ v, v ∈ Q.support ∧ v ∈ liveSet G (P.erase x)) :
    energy G (P.erase x) + 8 + (into (markedGraph G) (liveSet G P) x - 8) ≤ energy G P := by
  have out : x ∉ liveSet G (P.erase x) :=
    fun h => Finset.notMem_erase x P (Finset.mem_filter.mp h).1
  have inU (v) (hv : v ∈ Q.support) : v ∈ liveSet G P :=
    Finset.mem_filter.mpr ⟨inside v hv, Q, w, inside, hv⟩
  have cut := witness_cut_lower h4 w inU meets ⟨x, hit, out⟩
  have drop := energy_drop (G := G) (Finset.erase_subset x P)
  have lost : into (markedGraph G) (liveSet G P) x - 8 ≤ lostWeight G (P.erase x) P :=
    Finset.single_le_sum (f := fun v => into (markedGraph G) (liveSet G P) v - 8)
      (fun v hv => live_weight_nonneg h4 (Finset.mem_sdiff.mp hv).1)
      (Finset.mem_sdiff.mpr ⟨inU x hit, out⟩)
  omega

theorem energy_erase (h4 : G.CliqueFree 4) (floor : WitnessExcessFloor G)
    {x : Fin n} (hx : Live G P x) :
    energy G (P.erase x) + 8 ≤ energy G P := by
  let S := liveSet G (P.erase x)
  let U := liveSet G P
  have decomp := energy_drop (G := G) (Finset.erase_subset x P)
  have nonneg := lost_nonneg (A := P.erase x) (B := P) h4
  obtain ⟨Q,w,inside,hit⟩ := hx
  have out : x ∉ S := fun h => Finset.notMem_erase x P (Finset.mem_filter.mp h).1
  have inU (v) (hv : v ∈ Q.support) : v ∈ U :=
    Finset.mem_filter.mpr ⟨inside v hv, Q, w, inside, hv⟩
  by_cases meets : ∃ v, v ∈ Q.support ∧ v ∈ S
  · have hc := witness_cut_lower h4 w inU meets ⟨x, hit, out⟩
    change _ - _ = _ + cutMass (markedGraph G) S (U \ S) at decomp
    omega
  · have lost := lost_witness h4 w (A := P.erase x) (B := P) fun v hv =>
      Finset.mem_sdiff.mpr ⟨inU v hv, fun hs => meets ⟨v,hv,hs⟩⟩
    have hq := floor Q w
    have hc : 0 ≤ cutMass (markedGraph G) S (U \ S) :=
      Finset.sum_nonneg fun v _ => into_nonneg _ _ v
    change _ - _ = _ + cutMass (markedGraph G) S (U \ S) at decomp
    omega


namespace DirectBand
open Finset
variable {C : ℕ} {x : Fin n}
theorem shortfall_eq (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    payAt G P x = 4*(C : Int)-16-2*shortfall C G P x := by
  unfold payAt shortfall deficit extraAt
  ring

theorem deficit_bounds (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (mem : x ∈ liveSet G P) :
    0 ≤ extraAt G P x ∧ extraAt G P x ≤ deficit C G P x := by
  refine ⟨live_weight_nonneg h4 mem,?_⟩
  have b := into_mono (bare G) (subset_univ P) x
  have m := into_mono (markedGraph G) (subset_univ (liveSet G P)) x
  rw [into_card (bare G) univ] at b
  rw [into_card (markedGraph G) univ] at m
  have d := degree_partition G x
  have capD := graphDegree_le_of_cap h4 cap x
  change into (bare G) P x ≤ (graphDegree (bare G) x : Int) at b
  change into (markedGraph G) (liveSet G P) x ≤
    (graphDegree (markedGraph G) x : Int) at m
  unfold deficit extraAt
  omega

theorem reserve_energy (h4 : G.CliqueFree 4) (cap : graphCap G C) :
    2*energy G P ≤ reserve C G P := by
  have le : energy G P ≤ ∑ x ∈ liveSet G P, deficit C G P x := by
    rw [energy_sum]
    exact sum_le_sum fun _ mem => (deficit_bounds h4 cap mem).2
  have pos : 0 ≤ mass (bare G) (liveSet G P) := sum_nonneg fun _ _ => into_nonneg _ _ _
  rw [reserve]
  omega

theorem reserve_erase (h4 : G.CliqueFree 4) (cap : graphCap G C) (hx : Live G P x) :
    reserve C G (P.erase x) + 2*deficit C G P x ≤ reserve C G P := by
  let U := liveSet G P
  let S := liveSet G (P.erase x)
  have liveX : x ∈ U := mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : S ⊆ U.erase x := fun v hv => mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hv).1).1, liveSet_subset (erase_subset x P) hv⟩
  have old : (∑ v ∈ S, deficit C G P v) ≤ ∑ v ∈ U.erase x, deficit C G P v := by
    refine sum_le_sum_of_subset_of_nonneg sub fun v hv _ => ?_
    have h := deficit_bounds h4 cap (mem_of_mem_erase hv)
    exact h.1.trans h.2
  have links : mass (bare G) S ≤ mass (bare G) (U.erase x) := by
    unfold mass
    exact (sum_le_sum (s := S) fun v _ => into_mono (bare G) sub v).trans
      (sum_le_sum_of_subset_of_nonneg sub fun v _ _ => into_nonneg _ _ _)
  have inc := into_mono (bare G) (sub.trans (erase_subset x U)) x
  have row (v : Fin n) : deficit C G (P.erase x) v =
      deficit C G P v + incidence (bare G) x v := by
    have cut : into (bare G) (P.erase x) v + incidence (bare G) v x =
        into (bare G) P v := sum_erase_add P _ hx.mem
    have sym : incidence (bare G) v x = incidence (bare G) x v := by
      simp only [incidence, (bare G).adj_comm v x]
    rw [sym] at cut
    unfold deficit
    omega
  have decomp := sum_erase_add U (deficit C G P) liveX
  have bareDrop := mass_erase (bare G) liveX
  unfold reserve
  change 2 * (∑ v ∈ S, deficit C G (P.erase x) v) + mass (bare G) S + _ ≤
    2 * (∑ v ∈ U, deficit C G P v) + mass (bare G) U
  simp only [row,sum_add_distrib]
  change (∑ v ∈ S, incidence (bare G) x v) ≤ into (bare G) U x at inc
  omega

theorem shortfall_price (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (mem : x ∈ liveSet G P) (least : ∀ y ∈ liveSet G P,
      shortfall C G P x ≤ shortfall C G P y)
    {l : Nat} (size : l ≤ (liveSet G P).card) :
    (l : Int) * shortfall C G P x + energy G P ≤ reserve C G P := by
  have h := deficit_bounds h4 cap mem
  have pos : 0 ≤ shortfall C G P x := by unfold shortfall; omega
  have le := mul_le_mul_of_nonneg_right (show (l : Int) ≤ (liveSet G P).card by omega) pos
  have avg : (∑ _y ∈ liveSet G P, shortfall C G P x) ≤
      ∑ y ∈ liveSet G P, shortfall C G P y := sum_le_sum least
  have m : 0 ≤ mass (bare G) (liveSet G P) := sum_nonneg fun _ _ => into_nonneg _ _ _
  rw [sum_const,nsmul_eq_mul] at avg
  unfold shortfall at avg le
  rw [sum_sub_distrib,← mul_sum] at avg
  have e : energy G P = ∑ y ∈ liveSet G P, extraAt G P y := energy_sum
  rw [reserve,e,shortfall]
  omega


end DirectBand
end PaidDeletion
end Erdos151.GeneralLower
