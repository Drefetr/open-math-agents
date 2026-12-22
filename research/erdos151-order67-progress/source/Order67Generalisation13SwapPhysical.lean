import Order67Generalisation13SevenAnchors
import Order67Generalisation13SwapCensus

/-! The nine-seven root gives four physical anchors, and every remaining outsider scores. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}

theorem positive_score (rt : Root G v) (ba : Basis G v A)
    (x : Fin 67) (hx : x∈outside G v) (nx : x∉A) : 1≤ score G v A x := by
  classical
  by_contra! bad
  unfold score at bad
  have hS := Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  have miss (y) (hy : y∈A) : ¬G.Adj y x := by
    intro e
    have one : 0<hit G A x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
    omega
  have ind : G.IsIndepSet (insert x A : Finset (Fin 67)) := by
    intro a ha b hb ne ab
    rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with k|k
    · exact ne (h.trans k.symm)
    · exact miss b k (h ▸ ab.symm)
    · exact miss a h (k ▸ ab)
    · exact ba.ind h k ne ab
  have sub : insert x A ⊆ outside G v := insert_subset hx ba.sub
  have dis : Disjoint (G.neighborFinset v) (insert x A) :=
    disjoint_left.mpr fun z hz h => (mem_filter.mp (sub h)).2.2 ((G.mem_neighborFinset _ _).mp hz)
  have add (a) (ha : a∈insert x A) : Safe G (insert a (G.neighborFinset v)) := by
    apply addable_of_zero_eligible hS (sub ha)
    rcases mem_insert.mp ha with e|e
    · subst a; omega
    exact ba.zero a e
  have h := rt.safe _ (independent_addable_union hS ind add)
  rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,rt.deg,card_insert_of_notMem nx,ba.size] at h
  omega

theorem original_nine_seven_basis (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (hv : bareDegree G v=9)
    (hs : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card) :
    Root G v ∧ ∃ B, Basis G v B := by
  classical
  let P := univ.filter (Bare G v)
  let L := univ.filter fun y => Bare G v y ∧ bareDegree G y≤5
  have sub : L⊆P := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have cap (z : Fin 67) : bareDegree G z≤10 := by
    rcases ha with h|h
    · exact (bare_degree_le_independence_number G z).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h z
  let f (y : Fin 67) := 13-bareDegree G y
  have low := sum_le_sum (s:=L) (f:=fun _ => 8) (g:=f) (fun y hy => by
    have hl := (mem_filter.mp hy).2.2
    dsimp [f]
    omega)
  have rest := sum_le_sum (s:=P \ L) (f:=fun _ => 3) (g:=f) (fun y _ => by
    have := cap y
    dsimp [f]
    omega)
  have split := sum_sdiff sub (f:=f)
  have cards := card_sdiff_add_card_eq_card sub
  simp only [sum_const,smul_eq_mul] at low rest
  have bd := marked_contact_budget hG hn v (by omega)
  change contacts G v+(∑ y∈P,f y)+(G.degree v-P.card)≤12*G.degree v at bd
  change 7≤L.card at hs

  have pc : P.card=9 := hv
  have deg := original_nine_seven_pure hG hc hn ha v hv hs
  have dom := original_nine_seven_dominates hG hc hn ha v hv hs
  have eq : P=G.neighborFinset v := eq_of_subset_of_card_le
    (fun y hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1)
    (by rw [G.card_neighborFinset_eq_degree,deg,pc])
  have pure (y) (hy : y∈G.neighborFinset v) : Bare G v y :=
    (mem_filter.mp (show y∈P from eq.symm ▸ hy)).2
  have sp : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card := hs
  obtain ⟨B,M,hB,ind,size,safe,_⟩ := original_nine_seven_repairs hG hc hn ha v hv sp
  refine ⟨⟨hG,hn,deg,pure,dom,by omega,by omega⟩,B,fun a h => (mem_filter.mp (hB h)).1,by omega,ind,?_⟩
  intro a h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨ys,ey⟩ := mem_filter.mp hy
  exact safe.2 y (mem_union_left _ ys) a (mem_union_right _ h) (ey.2 (pure y ys))

#print axioms positive_score
#print axioms original_nine_seven_basis
end Erdos151.Order67.G13.Swap
