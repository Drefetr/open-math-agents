import Order67G11CoreFacts

/-! Surviving obstructions after deleting vertices.

We only discard vertices. A critical subgraph keeps its meaning in the
original marked graph at every step. This makes the union of its possible
supports monotone. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Generalisation12.Luna G14
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

/-- Vertices belonging to at least one critical graph supported in R. -/
noncomputable def live (R : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => ∃ Q, Critical G Q ∧ active Q ⊆ R ∧ v ∈ active Q)

/-- The marked degree into S, always using the labels of G. -/
noncomputable def insideMarked (S : Finset (Fin n)) (v : Fin n) : Nat :=
  (S.filter ((markedGraph (labelOriginal G)).Adj v)).card

variable {G} {R S : Finset (Fin n)} {v : Fin n} {Q : SimpleGraph (Fin n)}

theorem mem_live : v ∈ live G R ↔ ∃ Q, Critical G Q ∧ active Q ⊆ R ∧ v ∈ active Q := by
  simp only [live,mem_filter,mem_univ,true_and]

theorem live_subset (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : live G R ⊆ R := by
  intro v hv
  obtain ⟨_,_,sub,av⟩ := mem_live.mp hv
  exact sub av

theorem live_mono (G : SimpleGraph (Fin n)) (h : S ⊆ R) : live G S ⊆ live G R := by
  intro v hv
  obtain ⟨Q,c,sub,av⟩ := mem_live.mp hv
  exact mem_live.mpr ⟨Q,c,sub.trans h,av⟩

theorem Critical.live (c : Critical G Q) (h : active Q ⊆ R) : active Q ⊆ G11Core.live G R :=
  fun _ hv => mem_live.mpr ⟨Q,c,h,hv⟩

theorem insideMarked_mono (G : SimpleGraph (Fin n)) (h : S ⊆ R) (v : Fin n) :
    insideMarked G S v ≤ insideMarked G R v :=
  card_le_card (filter_subset_filter _ h)

theorem insideMarked_univ (G : SimpleGraph (Fin n)) (v : Fin n) :
    insideMarked G univ v = G.degree v - bareDegree G v := by
  have eq : univ.filter ((markedGraph (labelOriginal G)).Adj v) =
      (markedGraph (labelOriginal G)).neighborFinset v := by ext; simp
  unfold insideMarked
  rw [eq,card_neighborFinset_eq_degree,← markedDegree_eq_markedGraph_degree,marked_original_card]
  have := original_partition G v
  omega

theorem Critical.degree_inside (c : Critical G Q) (h : active Q ⊆ R) (v : Fin n) :
    Q.degree v ≤ insideMarked G R v := by
  rw [← Q.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  have a := (Q.mem_neighborFinset _ _).mp hy
  exact mem_filter.mpr ⟨h (active_of_adj a),c.sub a⟩

theorem live_degree (hv : v ∈ live G R) : 8 ≤ insideMarked G (live G R) v := by
  obtain ⟨Q,c,sub,av⟩ := mem_live.mp hv
  exact (c.positive v av).trans (c.degree_inside (c.live sub) v)

private noncomputable def onSet (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := M.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm.symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => h.1.ne rfl

/-- A good colouring of the restricted marked graph excludes every
obstruction whose support lies in the retained set. -/
theorem live_empty_of_good
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c) :
    live G R = ∅ := by
  obtain ⟨c,hc⟩ := good
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨Q,crit,sub,_⟩ := mem_live.mp hv
  let f (x y : Fin n) := if hx : x ∈ R then
    if hy : y ∈ R then c ⟨x,hx⟩ ⟨y,hy⟩ else false else false
  apply crit.no
  refine ⟨f,?_,?_⟩
  · intro x y
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [f,hx,hy,hc.1]
  intro x y z xy yz zx
  have hx := sub (active_of_adj zx)
  have hy := sub (active_of_adj xy)
  have hz := sub (active_of_adj yz)
  simpa only [f,dif_pos hx,dif_pos hy,dif_pos hz] using
    hc.2 ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ (crit.sub xy) (crit.sub yz) (crit.sub zx)

/-- Once all supports have disappeared the same inherited marked graph
on the remaining vertices has a good colouring. -/
theorem good_of_live_empty (h4 : G.CliqueFree 4) (none : live G R = ∅) :
    ∃ c, GoodEdgeColoring ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c := by
  let M := markedGraph (labelOriginal G)
  let J := onSet M R
  suffices ∃ c, GoodEdgeColoring J c by
    obtain ⟨c,hc⟩ := this
    refine ⟨fun x y => c x.val y.val,fun x y => hc.1 _ _,?_⟩
    intro x y z xy yz zx
    exact hc.2 _ _ _ ⟨xy,x.property,y.property⟩ ⟨yz,y.property,z.property⟩
      ⟨zx,z.property,x.property⟩
  by_contra no
  have sub : J ≤ G := fun _ _ h => h.1.1
  obtain ⟨Q,hQ,q4,qno,qmin,hd⟩ := exists_minimal_uncolourable_core (h4.anti sub) no
  have pos (x) (hx : x ∈ active Q) := hd x (mem_filter.mp hx).2
  have order := fifteen_of_critical Q q4 qno pos qmin
  obtain ⟨edges,large⟩ := sixty_one_edges_of_ramsey_core Q q4 qno order pos
  have crit : Critical G Q := ⟨fun _ _ h => (hQ h).1,q4,qno,qmin,order,edges,pos,large,
    fun _ _ e => two_triangles_of_minimal Q qno qmin e⟩
  have hs : active Q ⊆ R := by
    intro v hv
    have deg : 0 < Q.degree v := (mem_filter.mp hv).2
    rw [← Q.card_neighborFinset_eq_degree] at deg
    obtain ⟨w,hw⟩ := card_pos.mp deg
    exact (hQ ((Q.mem_neighborFinset _ _).mp hw)).2.1
  obtain ⟨x,hx,_⟩ := large
  simpa [none] using crit.live hs hx

#print axioms live_degree
#print axioms live_empty_of_good
#print axioms good_of_live_empty
end Erdos151.Order67.G11Core
