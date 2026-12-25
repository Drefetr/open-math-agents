import GeneralActiveLoad

/-!
# A strict comparison floor at 49 vertices

The first deficiency sum permits 181 edges with independence number
at most 11. A degree-eight vertex with just three degree-seven
neighbours would leave a 6-regular graph on 40 vertices. Counting
two-step walks to the degree-seven vertices rules out that equality.
All degrees and independence bounds refer to the specified support.
-/
namespace Erdos151.GeneralLower.PaidDeletion.Deficiency

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open GeneralAllowance DirectBand Erdos151.Order67
open scoped Classical
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}

/-- The three graph conditions in a comparison floor. -/
structure Comparison (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (C : ℕ) : Prop where
  tf : G.CliqueFree 3
  supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S
  cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C

def neighbours (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  S.filter (G.Adj x)

def gaps (G : SimpleGraph (Fin n)) (k : ℤ) (x : Fin n) := k - graphDegree G x

theorem Comparison.adj (p : Comparison G S C) {y : Fin n} :
    y ∈ neighbours G S x ↔ G.Adj x y :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(p.supported h).2,h⟩⟩

theorem Comparison.degree (p : Comparison G S C) (x : Fin n) :
    (neighbours G S x).card = graphDegree G x := by
  have e := supported_degree p.supported x
  rw [into_card] at e
  exact_mod_cast e

theorem Comparison.total (p : Comparison G S C) (k : ℤ) :
    ∑ y ∈ S, gaps G k y = (S.card : ℤ)*k - 2*graphEdgeCount G := by
  have deg : ∑ y ∈ S, (graphDegree G y : ℤ) = 2*graphEdgeCount G := by
    rw [← supported_mass p.supported]
    exact sum_congr rfl fun y _ => (supported_degree p.supported y).symm
  rw [show gaps G k = fun y => k - graphDegree G y from rfl,
    sum_sub_distrib,deg,sum_const,nsmul_eq_mul]

theorem Comparison.row (p : Comparison G S C) (x : Fin n) (k : ℤ) :
    ∑ y ∈ neighbours G S x, gaps G k y =
      (graphDegree G x : ℤ)*k - ∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ) := by
  simp only [gaps,sum_sub_distrib,sum_const,nsmul_eq_mul,p.degree]
  rfl

theorem reverse (G : SimpleGraph (Fin n)) (S A : Finset (Fin n)) (w : Fin n → ℤ) :
    (∑ y ∈ A, ∑ z ∈ neighbours G S y, w z) = ∑ z ∈ S, w z * into G A z := by
  simp only [neighbours,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by
    unfold into
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by simp [incidence,G.adj_comm z y]

private def f9 (d : ℕ) := ComparisonFloors.val ComparisonFloors.core9 (40-d-1)
private def f10 (d : ℕ) := ComparisonFloors.val ComparisonFloors.core10 (49-d-1)

private theorem child9 (d : ℕ) (_ : d ≤ 10) (_ : d < 40) :
    ComparisonEdgeFloor (N := n) (10-1) (40-d-1) (f9 d) :=
  ComparisonEdgeFloor.relabel (comparisonEdgeFloor_at_67
    (ComparisonFloors.validCore9 (40-d-1))) (by omega)

private theorem child10 (d : ℕ) (_ : d ≤ 11) (_ : d < 49) :
    ComparisonEdgeFloor (N := n) (11-1) (49-d-1) (f10 d) :=
  ComparisonEdgeFloor.relabel (comparisonEdgeFloor_at_67
    (ComparisonFloors.validCore10 (49-d-1))) (by omega)

private def fee (d : ℕ) : ℤ :=
  if d = 7 ∨ d = 8 then 0 else if d = 6 then 2 else 4

private theorem fee_nonneg (d : ℕ) : 0 ≤ fee d := by unfold fee; split_ifs <;> omega

private theorem line40 (d : ℕ) (hd : d ≤ 10) :
    4*(d : ℤ)+96+(if d = 6 then 0 else 1) ≤ (d : ℤ)*d + f9 d := by
  have h : ((List.range 11).all fun i => decide
    (4*(i : ℤ)+96+(if i = 6 then 0 else 1) ≤ (i : ℤ)*i + f9 i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr (by omega)))

private theorem line49 (d : ℕ) (hd : d ≤ 11) :
    5*(d : ℤ)+144+fee d ≤ (d : ℤ)*d + f10 d := by
  have h : ((List.range 12).all fun i => decide
    (5*(i : ℤ)+144+fee i ≤ (i : ℤ)*i + f10 i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr (by omega)))

/-- At cap 10 the line of slope four on 40 vertices is strict
at every degree other than six. -/
theorem regular40 (p : Comparison G S 10) (size : S.card = 40)
    (few : graphEdgeCount G ≤ 120) (x : Fin n) (hx : x ∈ S) : graphDegree G x = 6 := by
  let b (y : Fin n) : ℤ := if graphDegree G y = 6 then 0 else 1
  have charge := comparison_supporting_line_with_bonus (slope := 4) (intercept := 96)
    size p.tf p.supported p.cap child9 b (fun y _ hd _ => line40 _ hd)
  have one := single_le_sum (f := b)
    (fun y _ => show 0 ≤ b y by dsimp [b]; split <;> omega) hx
  by_contra h
  rw [show b x = 1 by simp [b,h]] at one
  omega

private theorem degrees49 (p : Comparison G S 11) (size : S.card = 49)
    (few : graphEdgeCount G ≤ 181) :
    graphEdgeCount G = 181 ∧ ∀ y ∈ S, graphDegree G y = 7 ∨ graphDegree G y = 8 := by
  let b (y : Fin n) := fee (graphDegree G y)
  have charge := comparison_supporting_line_with_bonus (slope := 5) (intercept := 144)
    size p.tf p.supported p.cap child10 b (fun y _ hd _ => line49 _ hd)
  have nonneg (y : Fin n) (_ : y ∈ S) : 0 ≤ b y := fee_nonneg _
  have zero := sum_nonneg nonneg
  have budget : ∑ y ∈ S, b y ≤ 3 := by omega
  refine ⟨by omega,?_⟩
  intro y hy
  have one := (single_le_sum nonneg hy).trans budget
  by_contra bad
  have six : graphDegree G y = 6 := by
    unfold b fee at one
    split_ifs at one <;> omega
  have left := sum_erase_add S b hy
  have yfee : b y = 2 := by simp [b,fee,six]
  have large (z : Fin n) (hz : z ∈ neighbours G S y) : (7 : ℤ) ≤ graphDegree G z := by
    have e := p.adj.mp hz
    have mem : z ∈ S.erase y := mem_erase.mpr ⟨e.ne.symm,(p.supported e).2⟩
    have sm := single_le_sum (f := b) (fun z _ => fee_nonneg (graphDegree G z)) mem
    have feeZ : fee (graphDegree G z) ≤ 1 := by change b z ≤ 1; omega
    unfold fee at feeZ
    split_ifs at feeZ <;> omega
  have high := sum_le_sum large
  rw [sum_const,nsmul_eq_mul,p.degree,six] at high
  have bound := (comparison_closed_charge size p.tf p.supported p.cap hy child10).2.2
  rw [six,show f10 6 = 140 by decide +kernel] at bound
  unfold neighbours at high
  omega

/-- Keep the actual graph left outside a closed neighbourhood. This
retains the equality case of the closed-neighbourhood charge. -/
theorem Comparison.outside (p : Comparison G S (C+1)) (hx : x ∈ S) :
    let A := neighbours G S x
    let B := (S \ A).erase x
    Comparison (restrict G B) B C ∧
    B.card + A.card + 1 = S.card ∧
    graphEdgeCount (restrict G B) + (∑ y ∈ A, (graphDegree G y : ℤ)) = graphEdgeCount G ∧
    ∀ y ∈ A, into G A y = 0 := by
  intro A B
  have sub : A ⊆ S := filter_subset _ _
  have self : x ∈ S \ A := mem_sdiff.mpr ⟨hx,fun h => G.irrefl (p.adj.mp h)⟩
  have outside (y : Fin n) (hy : y ∈ S \ A) : ¬ G.Adj x y :=
    fun e => (mem_sdiff.mp hy).2 (p.adj.mpr e)
  have zero (y) (hy : y ∈ A) : into G A y = 0 := by
    apply sum_eq_zero
    intro z hz
    have no : ¬ G.Adj y z := fun e => p.tf {x,y,z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨p.adj.mp hy,p.adj.mp hz,e⟩)
    simp [incidence,no]
  refine ⟨⟨p.tf.anti (fun _ _ h => h.1),fun {_ _} h => h.2,?_⟩,?_,?_,zero⟩
  · intro T small indep
    have far (y : Fin n) (hy : y ∈ T) := mem_of_mem_erase (small hy)
    have off : x ∉ T := fun h => notMem_erase x _ (small h)
    have add : insert x T ⊆ S := insert_subset hx fun y hy => (mem_sdiff.mp (far y hy)).1
    have alone : G.IsIndepSet (↑(insert x T) : Set (Fin n)) := by
      intro y hy z hz ne edge
      have ys : y = x ∨ y ∈ T := mem_insert.mp hy
      have zs : z = x ∨ z ∈ T := mem_insert.mp hz
      rcases ys with rfl | h
      · exact outside z (far _ (zs.resolve_left ne.symm)) edge
      rcases zs with rfl | l
      · exact outside y (far _ h) edge.symm
      exact indep h l ne ⟨edge,small h,small l⟩
    have bound := p.cap _ add alone
    rw [card_insert_of_notMem off] at bound
    omega
  · dsimp only [B]
    rw [card_erase_of_mem self,card_sdiff_of_subset sub]
    have pos := card_pos.mpr ⟨x,self⟩
    rw [card_sdiff_of_subset sub] at pos
    omega
  · have empty : into G (S \ A) x = 0 := by
      apply sum_eq_zero
      exact fun y hy => by simp [incidence,outside y hy]
    have erase := mass_erase G self
    rw [empty,restrict_edge_mass G ((S \ A).erase x)] at erase
    have cross : cutMass G A (S \ A) = ∑ y ∈ A, (graphDegree G y : ℤ) := by
      apply sum_congr rfl
      intro y hy
      have row : into G (S \ A) y + into G A y = into G S y :=
        sum_sdiff (f := incidence G y) sub
      rw [zero _ hy,add_zero,supported_degree p.supported] at row
      exact row
    have partition := mass_partition G sub
    rw [supported_mass p.supported,show mass G A = 0 from sum_eq_zero zero,cross] at partition
    dsimp only [B]
    omega

/-- If x has degree eight, equality in its charge would leave 40
vertices of degree six. Each degree-seven vertex outside the closed
neighbourhood then contributes just one path from x. -/
private theorem paths49 (p : Comparison G S 11) (size : S.card = 49)
    (edges : graphEdgeCount G = 181)
    (deg : ∀ y ∈ S, graphDegree G y = 7 ∨ graphDegree G y = 8)
    (hx : x ∈ S) (dx : graphDegree G x = 8)
    (tight : ∑ z ∈ neighbours G S x, gaps G 8 z = 3) :
    (∑ y ∈ neighbours G S x, ∑ z ∈ neighbours G S y, gaps G 8 z) ≤ 27 := by
  let A := neighbours G S x
  let B := (S \ A).erase x
  have sub : A ⊆ S := filter_subset _ _
  obtain ⟨small,count,eq,zero⟩ := p.outside hx
  have sz : B.card = 40 := by
    change B.card + (neighbours G S x).card + 1 = S.card at count
    rw [p.degree,dx,size] at count
    omega
  have few : graphEdgeCount (restrict G B) ≤ 120 := by
    have row := p.row x 8
    rw [dx,tight] at row
    unfold B A neighbours
    unfold neighbours at eq
    omega
  have one_path (z : Fin n) (hz : z ∈ B) : gaps G 8 z * into G A z = gaps G 8 z := by
    have inS := (mem_sdiff.mp (mem_of_mem_erase hz)).1
    have no := (mem_sdiff.mp (mem_of_mem_erase hz)).2
    have off : ¬ G.Adj z x := fun h => no (p.adj.mpr h.symm)
    have six := regular40 small sz few z hz
    change graphDegree (restrict G B) z = 6 at six
    rw [restrict_degree hz] at six
    have six' : into G B z = 6 := by
      rw [into_card,six]
      norm_num
    have self : x ∈ S \ A := mem_sdiff.mpr ⟨hx,fun t => G.irrefl (p.adj.mp t)⟩
    have sum : into G B z + incidence G z x = into G (S \ A) z :=
      sum_erase_add _ (incidence G z) self
    have cut : into G (S \ A) z + into G A z = into G S z := sum_sdiff (f := incidence G z) sub
    rw [supported_degree p.supported,← sum,six',show incidence G z x = 0 by
      simp [incidence,off]] at cut
    unfold gaps
    rcases deg _ inS with d | d <;> rw [d] at cut ⊢ <;> norm_num at cut ⊢
    all_goals omega
  have whole := p.total 8
  rw [size,edges] at whole
  have erase (f : Fin n → ℤ) :
      (∑ z ∈ B, f z) + f x + (∑ z ∈ A, f z) = ∑ z ∈ S, f z := by
    have self : x ∈ S \ A := mem_sdiff.mpr ⟨hx,fun t => G.irrefl (p.adj.mp t)⟩
    dsimp only [B]
    rw [sum_erase_add _ _ self,sum_sdiff sub]
  have split := erase (gaps G 8)
  have noA : (∑ z ∈ A, gaps G 8 z * into G A z) = 0 :=
    sum_eq_zero fun z hz => by rw [zero z hz,mul_zero]
  have self : gaps G 8 x = 0 := by simp [gaps,dx]
  change ∑ z ∈ A, gaps G 8 z = 3 at tight
  have onB : (∑ z ∈ B, gaps G 8 z * into G A z) = ∑ z ∈ B, gaps G 8 z :=
    sum_congr rfl one_path
  rw [reverse]
  change ∑ z ∈ S, gaps G 8 z * into G A z ≤ 27
  rw [← erase (fun z => gaps G 8 z * into G A z),noA,self,zero_mul,onB]
  omega

/-- At 49 vertices and independence cap 11, the extra edge comes
from the degree distribution inside a closed-neighbourhood deletion. -/
theorem floor49 : ComparisonEdgeFloor (N := n) 11 49 182 := by
  intro S G size tf supp cap
  let p : Comparison G S 11 := ⟨tf,supp,cap⟩
  by_contra! few
  obtain ⟨edges,deg⟩ := degrees49 p size (by unfold graphEdgeCount; omega)
  let t (y : Fin n) := ∑ z ∈ neighbours G S y, gaps G 8 z
  have low (y) (hy : y ∈ S) : 3 + 2*gaps G 8 y ≤ t y := by
    have charge := (comparison_closed_charge size tf supp cap hy child10).2.2
    rw [show t y = _ from p.row y 8]
    unfold gaps
    rcases deg y hy with d | d
    · rw [d,show f10 7 = 130 by decide +kernel] at charge
      omega
    · rw [d,show f10 8 = 120 by decide +kernel] at charge
      omega
  have high (y) (hy : y ∈ S) : 4 + gaps G 8 y ≤ t y := by
    have lo := low y hy
    rcases deg y hy with d | d
    · have : gaps G 8 y = 1 := by simp [gaps,d]
      omega
    have : gaps G 8 y = 0 := by simp [gaps,d]
    by_contra! missed
    have eq : t y = 3 := by omega
    have paths := paths49 p size edges deg hy d eq
    have above := sum_le_sum (s := neighbours G S y)
      (fun z hz => low z (mem_filter.mp hz).1)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,p.degree,d] at above
    dsimp only [t] at eq above
    omega
  have total := p.total 8
  rw [size,edges] at total
  have small : ∑ y ∈ S, t y = 7 * ∑ y ∈ S, gaps G 8 y := by
    unfold t
    rw [reverse,mul_sum]
    exact sum_congr rfl fun z hz => by
      rw [supported_degree supp]
      rcases deg z hz with d | d <;> norm_num [gaps,d]
  have large := sum_le_sum high
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,size,small] at large
  omega

end
end Erdos151.GeneralLower.PaidDeletion.Deficiency
