import GeneralCap14Contact

/-!
Triangle rank on the union of critical supports. Adding a witness need
not add all its edges or triangles. Count only its edges incident to the
new vertices, and use the incident form of the rank bound. Every triangle
it pays for is then disjoint from the previous list of triangles.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

def activeSet (G : SimpleGraph (Fin n)) := univ.filter (active G)
def supported (Q : SimpleGraph (Fin n)) := univ.filter (fun v => ∃ y, Q.Adj v y)
def insideTriangles (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (G.cliqueFinset 3).filter (· ⊆ S)

@[simp] theorem mem_activeSet : v ∈ activeSet G ↔ active G v := by simp [activeSet]
@[simp] theorem mem_supported : v ∈ supported Q ↔ ∃ y, Q.Adj v y := by simp [supported]

theorem supported_subset (w : Witness G Q) : supported Q ⊆ activeSet G := by
  intro x hx
  exact mem_activeSet.mpr ⟨Q,w,mem_supported.mp hx⟩

theorem triangle_supported {T : Finset (Fin n)} (h : T ∈ Q.cliqueFinset 3) :
    T ⊆ supported Q := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (Q.mem_cliqueFinset_iff.mp h)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_supported.mpr ⟨b,ab⟩
  · exact mem_supported.mpr ⟨a,ab.symm⟩
  · exact mem_supported.mpr ⟨a,ac.symm⟩

theorem triangle_hits_grow (w : Witness G Q) (S : Finset (Fin n)) :
    (insideTriangles G S).card + (Clique151Rank.trHit Q (supported Q \ S)).card ≤
      (insideTriangles G (S ∪ supported Q)).card := by
  let W := supported Q \ S
  have dis : Disjoint (insideTriangles G S) (Clique151Rank.trHit Q W) := by
    apply Finset.disjoint_left.mpr
    intro T old fresh
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp (mem_filter.mp fresh).2
    exact (mem_sdiff.mp hw).2 ((mem_filter.mp old).2 hv)
  have all : insideTriangles G S ∪ Clique151Rank.trHit Q W ⊆
      insideTriangles G (S ∪ supported Q) := by
    intro T ht
    rcases mem_union.mp ht with old | fresh
    · exact mem_filter.mpr ⟨(mem_filter.mp old).1, (mem_filter.mp old).2.trans subset_union_left⟩
    · have hT := (mem_filter.mp fresh).1
      have mono : Q ≤ G := fun _ _ e => (w.1 e).1
      exact mem_filter.mpr ⟨cliqueFinset_mono G mono hT, (triangle_supported hT).trans subset_union_right⟩
  have count := card_le_card all
  rw [card_union_of_disjoint dis] at count
  exact count

theorem witness_triangle_growth (h4 : G.CliqueFree 4) (w : Witness G Q)
    (S : Finset (Fin n)) :
    (insideTriangles G S).card + 4*(supported Q \ S).card ≤
      (insideTriangles G (S ∪ supported Q)).card := by
  let W := supported Q \ S
  have core := critical_of_witness h4 w
  have rank := OMA.ramsey_core_incident_triangle_count Q core.oma_bad core.oma_del W
  have eq := Clique151Rank.selected_edge_identity Q W
  have lower : 8*W.card ≤ ∑ v ∈ W, Q.degree v := by
    calc
      _ = ∑ _ ∈ W, 8 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => by
        obtain ⟨y,e⟩ := mem_supported.mp (mem_sdiff.mp hv).1
        simpa [degree_eq] using witnessDegree h4 w e
  have more : 4*W.card ≤ (Clique151Rank.trHit Q W).card := by omega
  exact (Nat.add_le_add_left more _).trans (triangle_hits_grow w S)

/-- A triangle surplus on any part of the active set extends to the
entire active set, even if there is no witness covering the union. -/
theorem active_rank_extend (h4 : G.CliqueFree 4) {S : Finset (Fin n)} (sub : S ⊆ activeSet G)
    {β : Int} (seed : 8*(S.card : Int) + β ≤ 2*(insideTriangles G S).card) :
    8*(supportSize G : Int) + β ≤ 2*(insideTriangles G (activeSet G)).card := by
  let family := (activeSet G).powerset.filter
    (fun T => 8*(T.card : Int) + β ≤ 2*(insideTriangles G T).card)
  obtain ⟨T,hT,maximal⟩ := exists_max_image family card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,seed⟩⟩
  obtain ⟨le,price⟩ := mem_filter.mp hT
  have cover : T = activeSet G := by
    refine Subset.antisymm (mem_powerset.mp le) ?_
    intro v hv
    by_contra miss
    obtain ⟨L,c,hit⟩ := mem_activeSet.mp hv
    have grow := witness_triangle_growth h4 c T
    have cnt := card_sdiff_add_card (supported L) T
    rw [union_comm] at cnt
    have upper := maximal (T ∪ supported L) (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset (mem_powerset.mp le) (supported_subset c)),by omega⟩)
    have strict : T ⊂ T ∪ supported L :=
      (ssubset_iff_of_subset subset_union_left).mpr ⟨v,mem_union_right T (mem_supported.mpr hit),miss⟩
    exact (not_lt_of_ge upper) (card_lt_card strict)
  rw [cover] at price
  exact price

theorem witness_triangle_rank (h4 : G.CliqueFree 4) (w : Witness G Q) :
    8*((supported Q).card : Int) + exc Q ≤ 2*(insideTriangles G (supported Q)).card := by
  have core := critical_of_witness h4 w
  have rank := OMA.ramsey_core_incident_triangle_count Q core.oma_bad core.oma_del univ
  have all : Clique151Rank.selected Q univ = Q.edgeFinset := by
    ext e
    refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
    rcases e with ⟨a,b⟩
    exact ⟨a,mem_univ _,by simp⟩
  have sub : Clique151Rank.trHit Q univ ⊆ insideTriangles G (supported Q) := by
    intro T ht
    have t := (mem_filter.mp ht).1
    have mono : Q ≤ G := fun _ _ e => (w.1 e).1
    exact mem_filter.mpr ⟨cliqueFinset_mono G mono t,triangle_supported t⟩
  rw [all] at rank
  have h := rank.trans (card_le_card sub)
  have mass : twice Q = 2 * (Q.edgeFinset.card : Int) := by
    unfold twice
    simp_rw [degree_eq]
    exact_mod_cast Q.sum_degrees_eq_twice_card_edges
  have sz : (supported Q).card = order Q := by
    unfold order gcount graphSupport
    congr 1
    ext
    simp
  unfold exc
  omega

theorem active_triangle_rank (h4 : G.CliqueFree 4) (w : Witness G Q) :
    8*(supportSize G : Int) + exc Q ≤ 2*(insideTriangles G (activeSet G)).card :=
  active_rank_extend h4 (supported_subset w) (witness_triangle_rank h4 w)

theorem inside_eq (G : SimpleGraph (Fin n)) :
    insideTriangles G (activeSet G) = (J G).cliqueFinset 3 := by
  ext T
  constructor
  · intro ht
    obtain ⟨h,sub⟩ := mem_filter.mp ht
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (G.mem_cliqueFinset_iff.mp h)
    have ha := mem_activeSet.mp (sub (show a ∈ ({a,b,c} : Finset _) by simp))
    have hb := mem_activeSet.mp (sub (show b ∈ ({a,b,c} : Finset _) by simp))
    have hc := mem_activeSet.mp (sub (show c ∈ ({a,b,c} : Finset _) by simp))
    exact (J G).mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨⟨⟨ab,c,ac.symm,bc.symm⟩,ha,hb⟩,⟨⟨ac,b,ab.symm,bc⟩,ha,hc⟩,⟨⟨bc,a,ab,ac⟩,hb,hc⟩⟩)
  · intro ht
    exact mem_filter.mpr ⟨cliqueFinset_mono G (show J G ≤ G from fun _ _ e => e.1.1) ht,
      fun _ hv => mem_activeSet.mpr ((support_J_iff_active _).mp
        (mem_supported.mp (triangle_supported ht hv)))⟩

/-- The codegree sum restricted to active triangles counts each unordered
triangle six times. Only the original host determines its marked edges. -/
theorem active_triangle_sum_of_rank {β : Int}
    (rank : 8*(supportSize G : Int) + β ≤ 2*(insideTriangles G (activeSet G)).card) :
    24*(supportSize G : Int) + 3*β ≤
      ∑ v ∈ activeSet G, (G11Core.Excess.score (J G) v : Int) := by
  rw [inside_eq] at rank
  have total : (∑ v ∈ activeSet G, G11Core.Excess.score (J G) v) =
        6*((J G).cliqueFinset 3).card := by
    calc
      _ = ∑ v ∈ activeSet G, 2 * (((J G).cliqueFinset 3).filter (fun t => v ∈ t)).card := by
        apply sum_congr rfl
        exact fun v _ => FullNeighborhood.Case53Support.link_eq_twice_tri (J G) v
      _ = _ := by
        rw [← mul_sum,Clique151Rank.sum_incidence]
        have count (t : Finset (Fin n)) (ht : t ∈ (J G).cliqueFinset 3) :
            ((activeSet G).filter (fun v => v ∈ t)).card = 3 := by
          have eq : (activeSet G).filter (fun v => v ∈ t) = t := by
            ext v
            exact mem_filter.trans (and_iff_right_of_imp fun h =>
              mem_activeSet.mpr ((support_J_iff_active _).mp (mem_supported.mp (triangle_supported ht h))))
          rw [eq]
          exact ((J G).mem_cliqueFinset_iff.mp ht).2
        rw [sum_congr rfl count,sum_const,smul_eq_mul]
        omega
  rw [← Nat.cast_sum]
  omega

theorem active_triangle_sum (h4 : G.CliqueFree 4) (w : Witness G Q) :
    24*(supportSize G : Int) + 3*exc Q ≤
      ∑ v ∈ activeSet G, (G11Core.Excess.score (J G) v : Int) :=
  active_triangle_sum_of_rank (active_triangle_rank h4 w)

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
