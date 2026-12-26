import GeneralCap14ActiveRank

/-!
A walk gives a chain of critical graphs in reverse order. Each new
support contains its deleted vertex, absent from every later support.
A proper overlap pays the eight-edge cut. A disjoint support pays
the intrinsic excess. Both pay eight units of triangle surplus.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {S P : Finset (Fin n)}
  {p a β : Int} {j k : Nat}

/-- The orientation out of S represents each unordered cut edge once. -/
theorem cross_edges_card (Q : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (CriticalCut.crossEdges (toOrderGraph Q) (· ∈ S)).card ≤
      (Clique151Rank.crossEdges Q S).card := by
  have cross (U : Fin n → Prop) {e} (h : e ∈ CriticalCut.crossEdges (toOrderGraph Q) U) :
      U e.1 ∧ ¬U e.2 ∧ Q.Adj e.1 e.2 := (mem_filter.mp h).2
  have oriented {x y} (h : (x,y) ∈ CriticalCut.crossEdges (toOrderGraph Q) (· ∈ S)) :
      x ∈ S ∧ y ∉ S ∧ Q.Adj x y := cross _ h
  apply card_le_card_of_injOn (fun e => s(e.1,e.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,xy⟩ := oriented h
    have ends : Clique151Rank.endsIn S s(x,y) = {x} := by
      ext v
      simp only [Clique151Rank.endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
      exact ⟨fun ⟨e,t⟩ => t.resolve_right (fun eq => hy (eq ▸ e)),
        fun eq => ⟨eq.symm ▸ hx, .inl eq⟩⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,x,hx,by simp⟩,?_⟩
    · simpa using xy
    · rw [ends,card_singleton]
  · rintro ⟨x,y⟩ h ⟨u,v⟩ i eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((oriented i).2.1 (oriented h).1).elim

theorem witness_triangle_eight (h4 : G.CliqueFree 4) (w : Witness G Q)
    (eight : 8 ≤ exc Q)
    (fresh : (supported Q \ S).Nonempty) :
    2*((insideTriangles G S).card : Int) + 8*(supported Q \ S).card + 8 ≤
      2*(insideTriangles G (S ∪ supported Q)).card := by
  let U := supported Q \ S
  have core := critical_of_witness h4 w
  have hit := OMA.ramsey_core_incident_triangle_count Q core.oma_bad core.oma_del U
  have count := triangle_hits_grow w S
  have price : 8*U.card + 8 ≤ 2*(Clique151Rank.selected Q U).card := by
    by_cases all : U = supported Q
    · have sel : Clique151Rank.selected Q U = Q.edgeFinset := by
        ext e
        refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
        rcases e with ⟨x,y⟩
        have xy : Q.Adj x y := by simpa using h
        rw [all]
        exact ⟨x,mem_supported.mpr ⟨y,xy⟩,by simp⟩
      have mass : twice Q = 2 * (Q.edgeFinset.card : Int) := by
        unfold twice
        simp_rw [degree_eq]
        exact_mod_cast Q.sum_degrees_eq_twice_card_edges
      have sz : U.card = order Q := by
        rw [all]
        unfold order gcount graphSupport
        congr 1
        ext
        simp
      have e := eight
      unfold exc at e
      rw [sel]
      omega
    have left : ∃ x, x ∈ Q.support ∧ x ∈ U := by
      obtain ⟨x,hx⟩ := fresh
      exact ⟨x,mem_supported.mp (mem_sdiff.mp hx).1,hx⟩
    have right : ∃ x, x ∈ Q.support ∧ x ∉ U := by
      by_contra! none
      exact all (Subset.antisymm sdiff_subset (fun x hx => none x (mem_supported.mp hx)))
    have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
    have lift : Order67.Reduction.K4Free (toOrderGraph Q) := by
      intro v x y z vx vy vz t
      exact graphCliqueFour_false free vx vy vz t.1 t.2.1 t.2.2
    have cross := (CriticalCut.cut_eight lift (minimal_iff_orderMinimal.mp w.2)
      (· ∈ U) left right).trans (cross_edges_card Q U)
    have lower : 8*U.card ≤ ∑ v ∈ U, Q.degree v := by
      calc
        _ = ∑ _ ∈ U, 8 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by
          obtain ⟨y,e⟩ := mem_supported.mp (mem_sdiff.mp hv).1
          simpa [degree_eq] using witnessDegree h4 w e
    have := Clique151Rank.selected_edge_identity Q U
    omega
  dsimp only [U] at *
  omega

/-- Grow a seed in the current remainder back through all deletions. -/
theorem walk_rank_extend (h4 : G.CliqueFree 4) (w : Walk G j P p a)
    (credit : ∀ R, Witness G R → 8 ≤ exc R)
    (sub : S ⊆ P) (act : S ⊆ activeSet G)
    (seed : 8*(S.card : Int) + β ≤ 2*(insideTriangles G S).card) :
    8*(supportSize G : Int) + β + 8*j ≤ 2*(insideTriangles G (activeSet G)).card := by
  induction w generalizing S β with
  | root => simpa using active_rank_extend h4 act seed
  | @step j P p a x prev live ih =>
    obtain ⟨Q,h,inside,hx⟩ := live
    have fresh : (supported Q \ S).Nonempty :=
      ⟨x,mem_sdiff.mpr ⟨mem_supported.mpr hx,fun hit => notMem_erase x P (sub hit)⟩⟩
    have gain := witness_triangle_eight h4 h (credit _ h) fresh
    have cnt := card_sdiff_add_card (supported Q) S
    rw [union_comm] at cnt
    have cover : S ∪ supported Q ⊆ P :=
      union_subset (sub.trans (erase_subset ..)) (fun v hv => inside v (mem_supported.mp hv))
    have next := ih (β := β+8) cover (union_subset act (supported_subset h)) (by omega)
    omega

theorem walk_triangle_rank (h4 : G.CliqueFree 4) (w : Walk G (k+1) P p a)
    (hβ : 8 ≤ β) (floor : ∀ R, Witness G R → β ≤ exc R) :
    8*(supportSize G : Int) + (β+8*k) ≤ 2*(insideTriangles G (activeSet G)).card := by
  cases w with
  | step prev live =>
    obtain ⟨Q,h,inside,_⟩ := live
    have rank := walk_rank_extend h4 prev (fun R hh => hβ.trans (floor R hh)) (fun x hx => inside x (mem_supported.mp hx))
      (supported_subset h) (witness_triangle_rank h4 h)
    have := floor _ h
    omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
