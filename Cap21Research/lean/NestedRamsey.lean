import NestedGraph

/-! Independent sets in a triangle-free link. The improvement at
    nine vertices uses parity of the degree sum. -/
namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def limit : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | _ => 13

private theorem bounded {c : ℕ} (hc : c ≤ 4)
    (tf : G.CliqueFree 3) (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ c) :
    S.card ≤ limit c := by
  induction c generalizing S G with
  | zero =>
    by_contra! p
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card from p)
    have b := cap {x} (singleton_subset_iff.mpr hx)
      (by intro y hy z hz ne; exact (ne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim)
    simp at b
  | succ c ih =>
    have row (x) (hx : x ∈ S) : graphDegree G x ≤ c+1 ∧
        S.card-graphDegree G x-1 ≤ limit c := by
      obtain ⟨d,_,sz,t,ci,_⟩ := reduce rfl tf sup cap hx
      rw [← sz]
      exact ⟨d,ih (by omega) t (fun _ _ e => e.2) ci⟩
    by_contra! high
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have h := row x hx
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num [limit] at high h <;> try omega
    have eq (y) (hy : y ∈ S) : (graphDegree G y : ℤ) = 3 := by
      have yy := row y hy
      norm_num [limit] at yy
      omega
    have total := deg_sum sup
    rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at total
    omega

theorem retain {x : Fin n} (h4 : G.CliqueFree 4)
    (link : ∀ y ∈ S, G.Adj x y) {p : ℕ} (hp : p ≤ 5)
    (size : p = 0 ∨ limit (p-1) < S.card) :
    ∃ T ⊆ S, T.card = p ∧ G.IsIndepSet (T : Set (Fin n)) := by
  rcases size with rfl | size
  · exact ⟨∅,empty_subset _,rfl,by simp⟩
  by_contra bad
  have tf : (restrict G S).CliqueFree 3 := by
    intro R h
    obtain ⟨u,v,w,_,_,_,rfl⟩ := Finset.card_eq_three.mp h.2
    obtain ⟨uv,uw,vw⟩ := SimpleGraph.is3Clique_triple_iff.mp h
    have near (z) (hz : z ∈ ({u,v,w} : Finset (Fin n))) : G.Adj x z := by
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact link _ uv.2.1
      · exact link _ uv.2.2
      · exact link _ uw.2.2
    have outside : x ∉ ({u,v,w} : Finset (Fin n)) := fun e => G.irrefl (near _ e)
    apply h4 (insert x {u,v,w})
    refine ⟨?_,by rw [card_insert_of_notMem outside,h.2]⟩
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl | ha2
    · exact near _ ((Finset.mem_insert.mp hb).resolve_left ne.symm)
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (near _ ha2).symm
    exact (h.1 ha2 hb ne).1
  apply (not_le_of_gt size)
  refine bounded (by omega) tf (fun _ _ e => e.2) ?_
  intro T sub ind
  by_contra! high
  obtain ⟨V,inc,eq⟩ := exists_subset_card_eq (show p ≤ T.card by omega)
  refine bad ⟨V,inc.trans sub,eq,?_⟩
  intro y hy z hz ne e
  exact ind (inc hy) (inc hz) ne ⟨e,sub (inc hy),sub (inc hz)⟩

#print axioms retain
end
end Erdos151.Cap21.Nested
