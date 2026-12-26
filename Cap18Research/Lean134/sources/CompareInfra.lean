import DegreeBase
import Critical
import order67_lean.comparisonfloors.Core

/-!
Standalone baseline proof extract. The original files are GeneralAllowance,
GeneralLower, GeneralHypothesisEquivalence67, GeneralCap14CoreBandGraph,
GeneralCap14Average, GeneralCap14Endpoint and GeneralActiveLoad.
The full project build may replace this module by GeneralActiveLoad.
-/
namespace Erdos151

open scoped Classical
namespace GeneralAllowance

noncomputable def graphEdgeCount {N : ℕ} (F : SimpleGraph (Fin N)) : ℤ :=
  (F.edgeFinset.card : ℤ)

def ComparisonEdgeFloor {N : ℕ} (C m f : ℕ) : Prop :=
  ∀ (S : Finset (Fin N)) (F : SimpleGraph (Fin N)),
    S.card = m → F.CliqueFree 3 →
    (∀ ⦃x y⦄, F.Adj x y → x ∈ S ∧ y ∈ S) →
    (∀ T : Finset (Fin N), T ⊆ S → F.IsIndepSet (T : Set (Fin N)) → T.card ≤ C) →
    f ≤ F.edgeFinset.card

private theorem comparison_relabel_cap {N M C : ℕ}
    {S : Finset (Fin N)} {F : SimpleGraph (Fin N)} (e : S ↪ Fin M)
    (cap : ∀ T : Finset (Fin N), T ⊆ S → F.IsIndepSet (T : Set (Fin N)) → T.card ≤ C)
    (T : Finset (Fin M)) (sub : T ⊆ Finset.univ.map e)
    (ind : ((F.induce (S : Set (Fin N))).map e).IsIndepSet (T : Set (Fin M))) :
    T.card ≤ C := by
  classical
  let A := Finset.univ.filter (fun a : S => e a ∈ T)
  let V := A.map (Function.Embedding.subtype (· ∈ S))
  have eq : A.map e = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (sub hx)
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have card : V.card = T.card := by
    rw [← eq, Finset.card_map]
    simp
  rw [← card]
  apply cap V
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  · intro x hx y hy ne edge
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    have aneb : a ≠ b := fun h => ne (congrArg Subtype.val h)
    exact ind (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (e.injective.ne aneb) (SimpleGraph.map_adj_apply.mpr edge)

private theorem edge_card_canonical {V : Type*} (F : SimpleGraph V) [Fintype F.edgeSet] :
    F.edgeFinset.card = Nat.card F.edgeSet := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]

private theorem comparison_relabel_edges {N M : ℕ}
    {S : Finset (Fin N)} {F : SimpleGraph (Fin N)} (e : S ↪ Fin M)
    (supp : ∀ ⦃x y⦄, F.Adj x y → x ∈ S ∧ y ∈ S) :
    Nat.card ((F.induce (S : Set (Fin N))).map e).edgeSet = Nat.card F.edgeSet := by
  classical
  have support : F.support ⊆ (S : Set (Fin N)) := by
    rintro x ⟨y,xy⟩
    exact (supp xy).1
  have mapped := SimpleGraph.card_edgeFinset_map e (F.induce (S : Set (Fin N)))
  have induced := SimpleGraph.card_edgeFinset_induce_of_support_subset support
  simp only [edge_card_canonical] at mapped induced
  exact mapped.trans induced

private theorem comparisonEdgeFloor_of_embedding {N M C m f : ℕ}
    (cert : ComparisonEdgeFloor (N := M) C m f)
    (S : Finset (Fin N)) (F : SimpleGraph (Fin N)) (e : S ↪ Fin M)
    (size : S.card = m) (tf : F.CliqueFree 3)
    (supp : ∀ ⦃x y⦄, F.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin N), T ⊆ S → F.IsIndepSet (T : Set (Fin N)) → T.card ≤ C) :
    f ≤ F.edgeFinset.card := by
  classical
  let H := (F.induce (S : Set (Fin N))).map e
  let P := Finset.univ.map e
  have psize : P.card = m := by simp [P, size]
  have htf : H.CliqueFree 3 := by
    have small : (F.induce (S : Set (Fin N))).CliqueFree 3 :=
      (SimpleGraph.cliqueFree_induce_iff F _ 3).mpr (fun {T} _ => tf T)
    intro T h
    obtain ⟨V,hV,_⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1 < 3)).mp h
    exact small V hV
  have hs {x y} (h : H.Adj x y) : x ∈ P ∧ y ∈ P := by
    obtain ⟨a,b,_,ea,eb⟩ := (SimpleGraph.map_adj e (F.induce _) x y).mp h
    exact ⟨Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ea⟩,
      Finset.mem_map.mpr ⟨b,Finset.mem_univ _,eb⟩⟩
  have h := cert P H psize htf (fun {_ _} h => hs h) (comparison_relabel_cap e cap)
  rw [edge_card_canonical] at h ⊢
  exact h.trans_eq (comparison_relabel_edges e supp)

theorem ComparisonEdgeFloor.relabel {N M C m f : ℕ}
    (cert : ComparisonEdgeFloor (N := M) C m f) (room : m ≤ M) :
    ComparisonEdgeFloor (N := N) C m f := by
  classical
  intro S F size tf supp cap
  let e : S ↪ Fin M := (Fintype.equivFin S).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Fintype.card_coe, size] using room))
  exact comparisonEdgeFloor_of_embedding cert S F e size tf supp cap

end GeneralAllowance
namespace GeneralLower

open Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralAllowance

namespace PaidDeletion
variable {n : ℕ} {G F : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem twice_eq_edges (F : SimpleGraph (Fin n)) : twice F = 2 * graphEdgeCount F := by
  have eq (x : Fin n) : graphDegree F x = F.degree x := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  unfold twice graphEdgeCount
  simp_rw [eq, ← Nat.cast_sum, F.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

theorem supported_mass {F : SimpleGraph (Fin n)}
    (h : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P) :
    mass F P = 2 * graphEdgeCount F := by
  rw [← twice_eq_edges, ← mass_univ]
  have row (x : Fin n) : into F P x = into F Finset.univ x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    simp [incidence, show ¬ F.Adj x y from fun e => hy (h e).2]
  unfold mass
  simp_rw [row]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply Finset.sum_eq_zero
  intro y _
  simp [incidence, show ¬ F.Adj x y from fun e => hx (h e).1]

theorem restrict_edge_mass (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    mass F S = 2 * graphEdgeCount (restrict F S) := by
  rw [← mass_restrict F, mass_univ, twice_eq_edges]

private theorem restrict_floor_bound {C m f : ℕ}
    (floor : ComparisonEdgeFloor (N := n) C m f)
    (size : P.card = m) (tf : F.CliqueFree 3)
    (cap : ∀ T : Finset (Fin n), T ⊆ P → F.IsIndepSet (T : Set (Fin n)) → T.card ≤ C) :
    (f : ℤ) ≤ graphEdgeCount (restrict F P) := by
  have htf : (restrict F P).CliqueFree 3 := by
    intro S h
    apply tf S
    refine ⟨?_,h.2⟩
    intro x hx y hy ne
    exact (h.1 hx hy ne).1
  have h := floor P (restrict F P) size htf (fun {_ _} e => e.2) (by
    intro T sub ind
    apply cap T sub
    intro x hx y hy ne edge
    exact ind hx hy ne ⟨edge, sub hx, sub hy⟩)
  unfold graphEdgeCount
  exact_mod_cast h

private theorem into_partition (F : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (sub : T ⊆ S) (x : Fin n) : into F S x = into F T x + into F (S \ T) x := by
  unfold into
  rw [add_comm, Finset.sum_sdiff sub]

theorem mass_partition (F : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (sub : T ⊆ S) :
    mass F S = mass F T + mass F (S \ T) + 2 * cutMass F T (S \ T) := by
  have sym : cutMass F (S \ T) T = cutMass F T (S \ T) := by
    unfold cutMass into
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [incidence, F.adj_comm y x]
  have total := Finset.sum_sdiff (f := into F S) sub
  have rows (R : Finset (Fin n)) : (∑ x ∈ R, into F S x) =
      (∑ x ∈ R, into F T x) + ∑ x ∈ R, into F (S \ T) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => into_partition F sub x
  rw [rows, rows] at total
  change cutMass F (S \ T) T + mass F (S \ T) +
    (mass F T + cutMass F T (S \ T)) = mass F S at total
  omega

private theorem into_eq_degree (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
  (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) (y : Fin n) :
    into G S y = (graphDegree G y : ℤ) := by
  rw [into_card]
  unfold graphDegree
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨(supported h).2,h⟩⟩

theorem comparison_closed_charge {C m : ℕ} {b : ℕ → ℕ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {x : Fin n}
    (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (hx : x ∈ S)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d)) :
    graphDegree G x ≤ C ∧ graphDegree G x < m ∧
      (∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ)) + (b (graphDegree G x) : ℤ) ≤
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
  have smallB := restrict_floor_bound (closed d dcap dlt) Bcard tf Bcap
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
  have nonnegA : 0 ≤ mass G A :=
    Finset.sum_nonneg fun y _ => into_nonneg G A y
  have partition := mass_partition G Asub
  change mass G S = mass G A + mass G T + 2 * cutMass G A T at partition
  rw [supported_mass supported] at partition
  refine ⟨dcap,dlt,?_⟩
  change (∑ y ∈ A, (graphDegree G y : ℤ)) + (b d : ℤ) ≤ graphEdgeCount G
  omega

theorem comparisonEdgeFloor_lift_order {C m t f : ℕ} (le : t ≤ m)
    (floor : ComparisonEdgeFloor (N := n) C t f) : ComparisonEdgeFloor (N := n) C m f := by
  intro S F size tf _ cap
  obtain ⟨T,sub,tcard⟩ := Finset.exists_subset_card_eq (size.symm ▸ le)
  have h := restrict_floor_bound floor tcard tf
    (fun R rsub ind => cap R (rsub.trans sub) ind)
  have edges := Finset.card_le_card (SimpleGraph.edgeFinset_mono
    (show restrict F T ≤ F from fun _ _ e => e.1))
  unfold graphEdgeCount at h
  omega

theorem comparison_supporting_line_with_bonus {C m : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (bonus : Fin n → ℤ)
    (line : ∀ x ∈ S, graphDegree G x ≤ C → graphDegree G x < m →
      slope * (graphDegree G x : ℤ) + intercept + bonus x ≤
        (graphDegree G x : ℤ)*graphDegree G x + b (graphDegree G x)) :
    slope * (2 * graphEdgeCount G) + (m : ℤ) * intercept + (∑ x ∈ S, bonus x) ≤
      (m : ℤ) * graphEdgeCount G := by
  let d (x : Fin n) : ℤ := graphDegree G x
  let f (x : Fin n) : ℤ := b (graphDegree G x)
  have nneigh (x : Fin n) : ((S.filter (G.Adj x)).card : ℤ) = d x := by
    change ((S.filter (G.Adj x)).card : ℤ) = (graphDegree G x : ℤ)
    rw [← into_eq_degree G S supported, into_card]
  have square : (∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), d y) =
      ∑ x ∈ S, d x * d x := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then d y else 0 := by
        simp only [Finset.sum_filter]
      _ = ∑ y ∈ S, ∑ x ∈ S.filter (G.Adj y), d y := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
          rw [G.adj_comm x y]
      _ = _ := Finset.sum_congr rfl fun y _ => by simp [nneigh]
  have sum_degree : (∑ x ∈ S, d x) = 2 * graphEdgeCount G := by
    rw [← supported_mass supported]
    exact Finset.sum_congr rfl fun x _ => (into_eq_degree G S supported x).symm
  have one (x : Fin n) (hx : x ∈ S) := comparison_closed_charge size tf supported cap hx closed
  have charges : (∑ x ∈ S, ((∑ y ∈ S.filter (G.Adj x), d y) + f x)) ≤
      ∑ _ ∈ S, graphEdgeCount G :=
    Finset.sum_le_sum fun x hx => (one x hx).2.2
  have lines : (∑ x ∈ S, (slope * d x + intercept + bonus x)) ≤
      ∑ x ∈ S, (d x * d x + f x) :=
    Finset.sum_le_sum fun x hx => line x hx (one x hx).1 (one x hx).2.1
  simp only [Finset.sum_add_distrib, square, Finset.sum_const, nsmul_eq_mul, size] at charges
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degree, Finset.sum_const,
    nsmul_eq_mul, size] at lines
  omega

theorem comparison_supporting_line {C m : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (line : ∀ d, d ≤ C → d < m → slope * (d : ℤ) + intercept ≤ (d : ℤ)*d + b d) :
    slope * (2 * graphEdgeCount G) + (m : ℤ) * intercept ≤ (m : ℤ) * graphEdgeCount G := by
  simpa using comparison_supporting_line_with_bonus size tf supported cap closed (fun _ => 0)
    (fun x _ hc hm => by simpa using line (graphDegree G x) hc hm)

theorem comparisonEdgeFloor_supportingLine {C m f : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (line : ∀ d, d ≤ C → d < m → slope * (d : ℤ) + intercept ≤ (d : ℤ)*d + b d)
    (arith : ∀ e : ℕ, slope * (2 * (e : ℤ)) + (m : ℤ)*intercept ≤ (m : ℤ)*e → f ≤ e) :
    ComparisonEdgeFloor (N := n) C m f := by
  intro S G size tf supported cap
  exact arith _ (comparison_supporting_line size tf supported cap closed line)

section
open Erdos151.Order67 Erdos151.Order67.Reduction

theorem twice_toOrderGraph_at_67 (Q : SimpleGraph (Fin 67)) :
    Exterior41.twice (toOrderGraph Q) = twice Q := by
  have degree (v : Fin 67) : Erdos151.Order67.Reduction.degree (toOrderGraph Q) v = graphDegree Q v :=
    orderCount_eq_gcount (fun y => Q.Adj v y)
  rw [← Exterior41.sum_degree]
  unfold Exterior41.total twice
  simp_rw [degree]
  have allVertices : (List.finRange 67).toFinset = (Finset.univ : Finset (Fin 67)) := by
    ext x
    simp
  rw [← allVertices, List.sum_toFinset _ (List.nodup_finRange 67)]

theorem comparisonEdgeFloor_at_67 {C m f : ℕ}
    (floor : ComparisonFloors.Floor C m f) :
    GeneralAllowance.ComparisonEdgeFloor (N := 67) C m f := by
  intro S F size tf supported cap
  have tri (i j k : Fin 67) :
      ¬ Tri (toOrderGraph F) i j k := by
    rintro ⟨ij,jk,ki⟩
    exact tf {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ij,F.adj_symm ki,jk⟩)
  have bounded : Weighted27.Ramsey.Bound (toOrderGraph F) (· ∈ S) C := by
    intro T sub ind
    rw [orderCount_eq_gcount]
    apply cap (Finset.univ.filter T)
    · intro x hx
      exact sub x (Finset.mem_filter.mp hx).2
    · intro x hx y hy _
      exact ind x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have count : Reduction.count (fun x => x ∈ S) = m := by
    rw [orderCount_eq_gcount, gcount, graphSupport, ← size]
    congr 1
    ext x
    simp
  have h := ComparisonFloors.restricted floor (fun i _ j _ k _ => tri i j k) bounded count
  have eq : Exterior41.cut (toOrderGraph F) (· ∈ S) = toOrderGraph F :=
    Reduction.Graph.ext (fun _ _ e => e.1) (fun _ _ e => ⟨e,supported e⟩)
  rw [eq, twice_toOrderGraph_at_67, twice_eq_edges] at h
  unfold GeneralAllowance.graphEdgeCount at h
  omega

end

namespace CoreBand
open Erdos151.Order67

private def extension : List (Nat × Nat × Nat) :=
  [(337,7,267),(351,7,279),(366,8,282),(382,7,306),(398,8,309),
    (414,10,300),(430,9,325),(447,9,339),(464,11,329)]

private def core12Floor (m : Nat) : Nat :=
  ComparisonFloors.val ComparisonFloors.core12 (min m 67)

private theorem core12_valid {n : Nat} (m : Nat) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 12 m (core12Floor m) :=
  comparisonEdgeFloor_lift_order (min_le_left m 67)
    (GeneralAllowance.ComparisonEdgeFloor.relabel
      (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore12 (min m 67))) (min_le_right m 67))

def core13Floor (m : Nat) : Nat :=
  if m ≤ 67 then ComparisonFloors.val ComparisonFloors.core13 m
  else (extension.getD (min (m-68) 8) (0,0,0)).1

private def extensionCheck (i : Nat) : Bool :=
  let m := 68+i
  let row := extension.getD i (0,0,0)
  decide (0 < (m : Int)-2*row.2.1 ∧
    ((m : Int)-2*row.2.1)*((row.1 : Int)-1) < (m : Int)*row.2.2) &&
  (List.range 14).all fun d => decide
    ((row.2.1 : Int)*d+row.2.2 ≤ (d : Int)*d+core12Floor (m-d-1))

private theorem extension_checked :
    (List.range 9).all extensionCheck = true := by decide +kernel

theorem core13Floor_valid {n : Nat} (m : Nat) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 13 m (core13Floor m) := by
  by_cases small : m ≤ 67
  · simpa only [core13Floor, if_pos small] using
      GeneralAllowance.ComparisonEdgeFloor.relabel
        (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore13 m)) small
  · let i := min (m-68) 8
    have cover : 68+i ≤ m := by dsimp [i]; omega
    unfold core13Floor
    rw [if_neg small]
    apply comparisonEdgeFloor_lift_order (t := 68+i) cover
    have checks := List.all_eq_true.mp extension_checked i
      (List.mem_range.mpr (by dsimp [i]; omega))
    obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp checks
    have arithmetic := of_decide_eq_true arith
    let row := extension.getD i (0,0,0)
    apply comparisonEdgeFloor_supportingLine (slope := (row.2.1 : Int))
      (intercept := (row.2.2 : Int)) (b := fun d => core12Floor (68+i-d-1))
    · intro d _ _
      exact core12_valid _
    · intro d hd _
      exact of_decide_eq_true (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
    · intro e he
      by_contra! bad
      have pos : (0 : Int) < ((68+i : Nat) : Int)-2*row.2.1 := arithmetic.1
      have strict : (((68+i : Nat) : Int)-2*row.2.1)*((row.1 : Int)-1) <
          ((68+i : Nat) : Int)*row.2.2 := arithmetic.2
      have mul := Int.mul_le_mul_of_nonneg_left
        (show (e : Int) ≤ (row.1 : Int)-1 by change e < row.1 at bad; omega) (le_of_lt pos)
      linarith only [strict,mul,he]

end CoreBand

theorem pay_step {x : Fin n} (h : Live G P x) :
    0 ≤ payAt G P x ∧ 0 ≤ creditAt G P x ∧
      residual G P = residual G (P.erase x) + payAt G P x + 2 * creditAt G P x := by
  have b := into_nonneg (bare G) P x
  have m := into_nonneg (markedGraph G) (liveSet G P) x
  have c : into (markedGraph G) (liveSet G P) x ≤ into (markedGraph G) P x :=
    into_mono (markedGraph G) (Finset.filter_subset (Live G P) P) x
  have db := mass_erase (bare G) h.mem
  have dm := mass_erase (markedGraph G) h.mem
  unfold payAt creditAt residual
  omega

theorem accounting {j p a} (w : Walk G j P p a) :
    P.card + j = n ∧ 0 ≤ p ∧ 0 ≤ a ∧
      residual G P + p + 2 * a = residual G Finset.univ := by
  induction w with
  | root => simp
  | step _ h ih =>
    have := pay_step h
    have := Finset.card_erase_add_one h.mem
    omega

structure Trim (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (D : SimpleGraph (Fin n)) (c : Fin n → Fin n → Bool) : Prop where
  sub : D ≤ markedGraph G
  symm : ∀ x y, c x y = c y x
  both : ∀ x y z, x ∈ P → y ∈ P → z ∈ P →
    G.Adj x y → G.Adj y z → G.Adj z x → ∀ b : Bool,
      (D.Adj x y ∧ c x y = b) ∨ (D.Adj y z ∧ c y z = b) ∨ (D.Adj z x ∧ c z x = b)

def side {D c} (t : Trim G P D c) (b : Bool) : SimpleGraph (Fin n) :=
  restrict {
    Adj := fun x y => graphBare G x y ∨ (D.Adj x y ∧ c x y = b)
    symm.symm := fun x y h => h.imp (graphBare_symm G)
      (fun e => ⟨e.1.symm, (t.symm y x).trans e.2⟩)
    loopless.irrefl := fun _ h => h.elim (fun e => G.irrefl e.1)
      (fun e => D.irrefl e.1) } P

theorem untrimmed {c} (h : GoodColouring (restrict (markedGraph G) P) c) :
    Trim G P (markedGraph G) c := by
  refine ⟨le_rfl, h.1, ?_⟩
  intro x y z hx hy hz xy yz zx b
  have a : (markedGraph G).Adj x y := ⟨xy, z, zx, yz.symm⟩
  have d : (markedGraph G).Adj y z := ⟨yz, x, xy, zx.symm⟩
  have e : (markedGraph G).Adj z x := ⟨zx, y, yz, xy.symm⟩
  have no := h.2 x y z ⟨a,hx,hy⟩ ⟨d,hy,hz⟩ ⟨e,hz,hx⟩
  cases b <;> cases hxy : c x y <;> cases hyz : c y z <;> cases hzx : c z x <;>
    simp_all

theorem side_triangleFree {D c} (t : Trim G P D c) (b : Bool) :
    (side t b).CliqueFree 3 := by
  intro T hT
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hT
  have host {u v} (e : (side t b).Adj u v) : G.Adj u v :=
    e.1.elim (fun a => a.1) (fun a => (t.sub a.1).1)
  have miss {u v} (e : (side t b).Adj u v) (d : D.Adj u v ∧ c u v = !b) : False := by
    obtain a | a := e.1
    · exact a.2 (t.sub d.1).2
    · cases b <;> simp_all
  have h := t.both x y z xy.2.1 yz.2.1 xz.2.2 (host xy) (host yz) (host xz).symm (!b)
  exact h.elim (miss xy) (fun h => h.elim (miss yz) (miss xz.symm))

theorem side_mass {D c} (t : Trim G P D c) :
    mass (side t false) P + mass (side t true) P =
      2 * mass (bare G) P + mass D P := by
  unfold mass into
  rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hd : D.Adj x y
  · have hb : ¬ graphBare G x y := fun h => h.2 (t.sub hd).2
    cases hc : c x y <;> simp [incidence, side, restrict, bare, hx, hy, hd, hb, hc]
  · by_cases hb : graphBare G x y <;>
      simp [incidence, side, restrict, bare, hx, hy, hd, hb]

theorem residual_root_eq_graphWidth : residual G Finset.univ = graphWidth G := by
  unfold residual graphWidth
  rw [mass_univ, mass_univ]
  unfold twice
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have part := degree_partition G x
  change 2 * (graphDegree (bare G) x : ℤ) + (graphDegree (markedGraph G) x : ℤ) =
    (graphDegree G x : ℤ) + (graphDegree (bare G) x : ℤ)
  omega

theorem raw_terminal_width {j p a c} (w : Walk G j P p a)
    (good : GoodColouring (restrict (markedGraph G) P) c) :
    graphWidth G = 2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false)+
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+p+2*a := by
  have massEq := side_mass (untrimmed good)
  rw [supported_mass (F := side (untrimmed good) false) (fun {_ _} e => e.2),
    supported_mass (F := side (untrimmed good) true) (fun {_ _} e => e.2)] at massEq
  have balance := (accounting w).2.2.2
  rw [residual_root_eq_graphWidth] at balance
  unfold residual at balance
  omega

namespace DirectBand
open Finset
variable {C j : Nat} {S : Finset (Fin n)} {x : Fin n} {p a : Int}
noncomputable section

def weighted (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  2 * into (bare G) P x + into (markedGraph G) P x

def loadOn (G : SimpleGraph (Fin n)) (P S : Finset (Fin n)) :=
  ∑ x ∈ S, weighted G P x

theorem load_erase (G : SimpleGraph (Fin n)) (inc : S ⊆ P) (hx : x ∈ S) :
    loadOn G P S = loadOn G (P.erase x) (S.erase x) +
      weighted G P x + weighted G (S.erase x) x := by
  have row (F : SimpleGraph (Fin n)) :
      (∑ y ∈ S.erase x, into F P y) =
        (∑ y ∈ S.erase x, into F (P.erase x) y) + into F (S.erase x) x := by
    unfold into
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have sym : incidence F x y = incidence F y x := by simp [incidence,F.adj_comm (u := x)]
    rw [sym,sum_erase_add _ _ (inc hx)]
  have rb := row (bare G)
  have rm := row (markedGraph G)
  unfold loadOn
  rw [← sum_erase_add S (weighted G P) hx]
  simp only [weighted,sum_add_distrib,← mul_sum]
  omega

private theorem cap_finset {C : Nat} (cap : graphCap G C) (T : Finset (Fin n))
    (hs : (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      ∀ a ∈ T, ∀ b ∈ T, ¬ graphBare G a b) : T.card ≤ C := by
  have safe : graphSafe G (· ∈ T) :=
    ⟨fun a ha b hb c hc e => hs.1 a ha b hb c hc ⟨e.1,e.2.2.symm,e.2.1⟩,hs.2⟩
  have h := cap _ safe
  simpa [gcount,graphSupport] using h

theorem side_cap_of {C : Nat} {D c} (t : Trim G P D c) (b : Bool) (cap : graphCap G C)
    (S : Finset (Fin n)) (inc : S ⊆ P) (ind : (side t b).IsIndepSet S) :
    S.card ≤ C := by
  apply cap_finset cap S
  constructor
  · intro x hx y hy z hz tri
    obtain ⟨xy,xz,yz⟩ := tri
    have no {u v} (hu : u ∈ S) (hv : v ∈ S) (e : D.Adj u v ∧ c u v = b) : False :=
      ind hu hv e.1.ne ⟨Or.inr e, inc hu, inc hv⟩
    exact (t.both x y z (inc hx) (inc hy) (inc hz) xy yz xz.symm b).elim
      (no hx hy) (fun h => h.elim (no hy hz) (no hz hx))
  · intro x hx y hy bareEdge
    exact ind hx hy bareEdge.1.ne ⟨Or.inl bareEdge, inc hx, inc hy⟩

theorem supported_degree (sub : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P) (x : Fin n) :
    into F P x = (graphDegree F x : Int) := by
  have full : into F P x = into F univ x := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    simp [incidence,show ¬ F.Adj x y from fun e => hy (sub e).2]
  rw [full,into_card]
  rfl

theorem initial_active_load (h4 : G.CliqueFree 4) (cap : graphCap G C) :
    loadOn G univ (activeSet G) + exc (J G) ≤ (2*(C : Int)-8)*supportSize G := by
  rw [← energy_root,energy_sum,root_live,loadOn,← sum_add_distrib]
  have price (x) (_ : x ∈ activeSet G) :
      weighted G univ x + (into (markedGraph G) (activeSet G) x-8) ≤ 2*(C : Int)-8 := by
    have deg := graphDegree_le_of_cap h4 cap x
    have parts := degree_partition G x
    have mono := into_mono (markedGraph G) (subset_univ (activeSet G)) x
    rw [into_card (markedGraph G) univ] at mono
    change _ ≤ (graphDegree (markedGraph G) x : Int) at mono
    unfold weighted
    rw [into_card (bare G) univ,into_card (markedGraph G) univ]
    change 2*(graphDegree (bare G) x : Int) + graphDegree (markedGraph G) x + _ ≤ _
    omega
  have bound := sum_le_sum price
  rw [sum_const,nsmul_eq_mul,mul_comm] at bound
  exact bound

theorem live_in_active : liveSet G P ⊆ P ∩ activeSet G := by
  intro v hv
  refine mem_inter.mpr ⟨(mem_filter.mp hv).1,?_⟩
  rw [← root_live]
  exact liveSet_subset (subset_univ _) hv

theorem sides_active_load (inc : S ⊆ P) {c} (t : Trim G P (markedGraph G) c) :
    (∑ x ∈ S, (graphDegree (side t false) x : Int)) +
      (∑ x ∈ S, (graphDegree (side t true) x : Int)) = loadOn G P S := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hs
  have hx := inc hs
  rw [← supported_degree (F := side t false) (P := P) (fun {_ _} e => e.2),
    ← supported_degree (F := side t true) (P := P) (fun {_ _} e => e.2)]
  unfold weighted into
  rw [two_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  by_cases hd : (markedGraph G).Adj x y
  · have hb : ¬ graphBare G x y := fun h => h.2 hd.2
    cases hc : c x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb,hc]
  · by_cases hb : graphBare G x y <;> simp [incidence,side,restrict,bare,hx,hy,hd,hb]

private theorem active_load_step (h4 : G.CliqueFree 4) (hx : Live G P x)
    (inc : S ⊆ P) (all : liveSet G P ⊆ S) :
    2 * loadOn G (P.erase x) (S.erase x) + payAt G P x + 16 ≤ 2 * loadOn G P S := by
  have mem := all (mem_filter.mpr ⟨hx.mem,hx⟩)
  have paid := (pay_step hx).2.1
  have b := into_nonneg (bare G) (S.erase x) x
  have m := into_mono (markedGraph G) all x
  have erase : into (markedGraph G) (S.erase x) x = into (markedGraph G) S x := by
    simpa [into,incidence] using sum_erase_add S (incidence (markedGraph G) x) mem
  have low : 8 ≤ into (markedGraph G) (liveSet G P) x := by
    rw [into_card]
    exact_mod_cast live_degree h4 hx
  rw [load_erase G inc mem]
  unfold payAt weighted
  unfold creditAt at paid
  omega

theorem walk_active_load (h4 : G.CliqueFree 4) (cap : graphCap G C) (w : Walk G j P p a) :
    (P ∩ activeSet G).card + j = supportSize G ∧
    2 * loadOn G P (P ∩ activeSet G) + p + 16*j ≤
      2*((2*(C : Int)-8)*supportSize G - exc (J G)) := by
  induction w with
  | root =>
    rw [univ_inter]
    exact ⟨rfl,by have := initial_active_load h4 cap; omega⟩
  | @step j P p a x prev hx ih =>
    have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
    have step := active_load_step h4 hx inter_subset_left live_in_active
    have change := card_erase_add_one (live_in_active live)
    rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by
      ext v
      simp]
    constructor <;> omega

end
end DirectBand
end PaidDeletion
end GeneralLower
end Erdos151
