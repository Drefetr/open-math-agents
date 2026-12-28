import Comparison21

/-! Apply the degree comparison a second time inside each induced
    antineighbourhood. The loss of neighbours is counted exactly. -/
namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def outer (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  (S \ S.filter (G.Adj x)).erase x

private theorem into_partition (F : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (sub : T ⊆ S) (x : Fin n) : into F S x = into F T x + into F (S \ T) x := by
  unfold into
  rw [add_comm, Finset.sum_sdiff sub]

private theorem into_eq_degree (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
  (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) (y : Fin n) :
    into G S y = (graphDegree G y : ℤ) := by
  rw [into_card]
  unfold graphDegree
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨(supported h).2,h⟩⟩

theorem reduce {C m : ℕ} {x : Fin n}
    (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (hx : x ∈ S) :
    let R := outer G S x
    graphDegree G x ≤ C ∧ graphDegree G x < m ∧ R.card = m - graphDegree G x - 1 ∧
    (restrict G R).CliqueFree 3 ∧
    (∀ W : Finset (Fin n), W ⊆ R → (restrict G R).IsIndepSet (W : Set (Fin n)) → W.card ≤ C-1) ∧
    (∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ)) + graphEdgeCount (restrict G R) =
      graphEdgeCount G := by
  let d := graphDegree G x
  let A := S.filter (G.Adj x)
  let T := S \ A
  let B := T.erase x
  have Asub : A ⊆ S := Finset.filter_subset _ _
  have inneigh (y : Fin n) : y ∈ A ↔ G.Adj x y := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
      Finset.mem_filter.mpr ⟨(supported h).2,h⟩⟩
  have dcard : A.card = d := by
    unfold d graphDegree
    congr 1
    ext y
    rw [inneigh]
    simp
  have Aind : G.IsIndepSet (A : Set (Fin n)) := by
    intro y hy z hz _ yz
    exact tf {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(inneigh y).mp hy,(inneigh z).mp hz,yz⟩)
  have dcap : d ≤ C := dcard ▸ cap A Asub Aind
  have xoff : x ∉ A := fun h => G.irrefl ((inneigh x).mp h)
  have dlt : d < m := by
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Asub,fun eq =>
      xoff (eq.symm ▸ hx)⟩)
    omega
  have xt : x ∈ T := Finset.mem_sdiff.mpr ⟨hx,xoff⟩
  have Bsub : B ⊆ S := fun _ h => Finset.sdiff_subset (Finset.mem_of_mem_erase h)
  have Bcard : B.card = m-d-1 := by
    have ht := Finset.card_sdiff_of_subset Asub
    have hb := Finset.card_erase_add_one xt
    change T.card = S.card - A.card at ht
    change B.card + 1 = T.card at hb
    omega
  have noCross (y : Fin n) (hy : y ∈ T) : ¬ G.Adj x y :=
    fun e => (Finset.mem_sdiff.mp hy).2 ((inneigh y).mpr e)
  have zero : into G T x = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [incidence, noCross y hy]
  have bt := mass_erase G xt
  change mass G T = mass G B + 2 * into G T x at bt
  rw [zero, mul_zero, add_zero, restrict_edge_mass G B] at bt
  have Bcap (R : Finset (Fin n)) (sub : R ⊆ B)
      (ind : G.IsIndepSet (R : Set (Fin n))) : R.card ≤ C-1 := by
    have off : x ∉ R := fun h => Finset.notMem_erase x T (sub h)
    have ins : insert x R ⊆ S := by
      intro y hy
      exact (Finset.mem_insert.mp hy).elim (fun h => h.symm ▸ hx) (fun h => Bsub (sub h))
    have ii : G.IsIndepSet (↑(insert x R) : Set (Fin n)) := by
      intro y hy z hz ne edge
      have hy' : y = x ∨ y ∈ R := Finset.mem_insert.mp hy
      have hz' : z = x ∨ z ∈ R := Finset.mem_insert.mp hz
      by_cases ey : y = x
      · have hzR := hz'.resolve_left (fun ez => ne (ey.trans ez.symm))
        exact noCross z (Finset.mem_of_mem_erase (sub hzR)) (ey ▸ edge)
      by_cases ez : z = x
      · exact noCross y (Finset.mem_of_mem_erase (sub (hy'.resolve_left ey))) (ez ▸ edge.symm)
      exact ind (hy'.resolve_left ey) (hz'.resolve_left ez) ne edge
    have h := cap _ ins ii
    rw [Finset.card_insert_of_notMem off] at h
    omega
  have noA (y : Fin n) (hy : y ∈ A) : into G A y = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have none : ¬ G.Adj y z := fun h => Aind hy hz h.ne h
    simp [incidence, none]
  have cross : (∑ y ∈ A, (graphDegree G y : ℤ)) = cutMass G A T := by
    apply Finset.sum_congr rfl
    intro y hy
    have row := into_partition G Asub y
    change _ = _ + into G T y at row
    rw [into_eq_degree G S supported, noA y hy, zero_add] at row
    exact row
  have zeroA : mass G A = 0 := Finset.sum_eq_zero noA
  have partition := mass_partition G Asub
  change mass G S = mass G A + mass G T + 2 * cutMass G A T at partition
  rw [supported_mass supported] at partition
  refine ⟨dcap,dlt,Bcard,?_,?_,?_⟩
  · intro U h
    exact tf U ⟨fun _ hy _ hz ne => (h.1 hy hz ne).1,h.2⟩
  · intro W sub ind
    exact Bcap W sub (fun _ hy _ hz ne e => ind hy hz ne ⟨e,sub hy,sub hz⟩)
  · change (∑ y ∈ A, (graphDegree G y : ℤ)) + graphEdgeCount (restrict G B) = graphEdgeCount G
    omega

theorem mem_outer {x y : Fin n} : y ∈ outer G S x ↔ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y := by
  simp [outer,ne_comm]
  tauto

theorem swap_sum {V : Type} (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y ↔ R y x) (A : Finset V) (f : V → V → ℤ) :
    (∑ x ∈ A, ∑ y ∈ A.filter (R x), f x y) =
      ∑ x ∈ A, ∑ y ∈ A.filter (R x), f y x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [sym y x]

theorem deg_sum (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) :
    (∑ x ∈ S, (graphDegree G x : ℤ)) = 2 * graphEdgeCount G := by
  rw [← supported_mass sup]
  exact Finset.sum_congr rfl fun x _ => (into_eq_degree G S sup x).symm

theorem card_neigh (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) (x : Fin n) :
    ((S.filter (G.Adj x)).card : ℤ) = graphDegree G x := by
  rw [← into_card, into_eq_degree G S sup]

#print axioms reduce
end
end Erdos151.Cap21.Nested
