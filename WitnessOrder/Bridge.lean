import WitnessOrder.Drop

/-!
The two deletion outcomes from the support of a prescribed critical subgraph.
Only incident edges of the centre and absent positions enter the loss bill.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

variable {K : SimpleGraph (Fin n)} {Z : Finset (Fin n)}

theorem neighbors_mono (sub : K ≤ Q) (v : Fin n) :
    K.neighborFinset v ⊆ Q.neighborFinset v :=
  fun _ h => (mem_neighborFinset _ _ _).mpr (sub ((mem_neighborFinset _ _ _).mp h))

theorem mass_mono_graph (sub : K ≤ Q) (A : Finset (Fin n)) :
    mass K A ≤ mass Q A := by
  apply sum_le_sum
  intro y _
  rw [into_card,into_card]
  exact_mod_cast card_le_card (show A.filter (K.Adj y) ⊆ A.filter (Q.Adj y) from
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩)

theorem deg_all (Q : SimpleGraph (Fin n)) (v : Fin n) : degIn Q univ v = Q.degree v :=
  DirectBand.degree_eq _ _

theorem price_missing (sub : K ≤ Q) (lost : Disjoint A (sites K)) :
    twice K + 2 * ∑ y ∈ A, (Q.degree y : ℤ) - mass Q A ≤ twice Q := by
  have far (y) (hy : y ∈ sites K) : y ∈ univ \ A :=
    mem_sdiff.mpr ⟨mem_univ _,fun t => disjoint_left.mp lost t hy⟩
  have mono := mass_mono_graph sub (univ \ A)
  have s : mass K (univ \ A) = twice K := by
    rw [supported_mass (F := K) (fun _ _ e => ⟨far _ (member e),far _ (member e.symm)⟩),
      twice_eq_edges]
  rw [s] at mono
  have parts := mass_partition Q (subset_univ A)
  rw [mass_univ] at parts
  have add := volume Q (subset_univ A)
  simp_rw [valence,deg_all] at add
  omega

theorem bill_of_missing (k : Q.CliqueFree 4) (m : Minimal Q) (sub : K ≤ Q)
    (si : 120 ≤ twice K) (pos : Z ⊆ Q.neighborFinset x) (gone : Disjoint Z (sites K))
    (absent : x ∉ sites K) :
    120 + lossBill Q (Q.neighborFinset x) Z ≤ 2 * (Q.edgeFinset.card : ℤ) := by
  have miss : x ∉ Z := fun h => Q.irrefl ((mem_neighborFinset _ _ _).mp (pos h))
  have low (y) (hy : y ∈ Z) : 8 ≤ Q.degree y := minimum k m (neighbors_in Q _ (pos hy))
  have all : Disjoint (insert x Z) (sites K) := disjoint_insert_left.mpr ⟨absent,gone⟩
  have massStar := mass_erase Q (mem_insert_self x Z)
  have eq : Z.filter (Q.Adj x) = Z :=
    filter_eq_self.mpr fun _ h => (mem_neighborFinset _ _ _).mp (pos h)
  rw [erase_insert miss,into_card,filter_insert,if_neg (Q.irrefl),eq] at massStar
  have bill := price_missing sub all
  rw [Relabel.mass_size Q,sum_insert miss,← Nat.cast_sum,← load_eq Q Z low] at bill
  rw [lossBill,card_neighborFinset_eq_degree]
  omega

/-- A surviving position of degree at least eight pays for
every lost neighbour, including any outside the link. -/
theorem missing_degree (sub : K ≤ Q) (lost : Disjoint A (sites K)) (y)
    (hy : 8 ≤ K.degree y) :
    degIn Q A y ≤ wt Q y := by
  have under : K.neighborFinset y ⊆ ((univ \ A).filter (Q.Adj y)) := by
    intro z hz
    have e := (mem_neighborFinset _ _ _).mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun t =>
      disjoint_left.mp lost t (member e.symm)⟩,sub e⟩
  have cmp := card_le_card under
  rw [card_neighborFinset_eq_degree] at cmp
  have bal := deg_split Q (subset_univ A) y
  rw [deg_all] at bal
  change K.degree y ≤ degIn Q (univ \ A) y at cmp
  unfold wt
  omega

theorem spread_eight (sub : K ≤ Q) (lost : Disjoint Z (sites K)) (y) (hy : y ∈ Z)
    (z) (u : Q.degree z = 8) (adj : Q.Adj y z) (low : 8 ≤ K.degree z) : False := by
  have price := missing_degree sub lost z low
  have pos : 0 < degIn Q Z z := card_pos.mpr ⟨_,mem_filter.mpr ⟨hy,adj.symm⟩⟩
  unfold wt at price
  omega

theorem lost_of_absent (k : Q.CliqueFree 4) (m : Minimal Q) (sub : K ≤ Q)
    (si : 120 ≤ twice K) (low : ∀ y ∈ Q.neighborFinset x, y ∈ sites K → 8 ≤ K.degree y)
    (removed : v ∉ sites K) (absent : x ∉ sites K) :
    Lost Q (Q.neighborFinset x) v := by
  let H := Q.neighborFinset x
  let A := H ∩ sites K
  have s : A ⊆ H := inter_subset_left
  have other : Disjoint (H \ A) (sites K) :=
    disjoint_left.mpr fun _ hz ht => (mem_sdiff.mp hz).2
      (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,ht⟩)
  refine ⟨A,⟨s,?_⟩,fun h => removed (mem_inter.mp h).2,
    bill_of_missing k m sub si sdiff_subset other absent⟩
  intro y hy
  have edge := (mem_neighborFinset _ _ _).mp (s hy)
  have miss : x ∉ H \ A := fun h => Q.irrefl
    ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1)
  have bound := missing_degree sub (disjoint_insert_left.mpr ⟨absent,other⟩) y
    (low y (s hy) (mem_inter.mp hy).2)
  rw [degIn,filter_insert,if_pos edge.symm,card_insert_of_notMem
    (fun h => miss (mem_filter.mp h).1),Nat.add_comm] at bound
  exact bound

end
end Erdos151.GeneralLower.Order27
