import Order67ThirteenHighElevenSevenEnlarge

/-! In the absence of grade ten, seven low spokes leave only a clique uncovered. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem no_ten_six_retained (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (top : ∀ z∈H, bareDegree G z≤9)
    (ind : G.IsIndepSet J) (size : J.card=10) (hx : x∈H) :
    bareContacts G (J \ H) x≤5 := by
  by_contra! six
  have loc := (ten_low_cap c hH ha cut ind size hx).2 six
  have floor : 63≤effective G J := effective_floor_at_local_ten c.fourFree c.no14 ind loc size
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ y∈J,bareDegree G y)=effective G J+∑ y∈univ \ J,(bareContacts G J y-2) at raw
  have xt : x∉J := by
    intro h
    have zt : bareContacts G (J \ H) x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ty,b⟩ := mem_filter.mp hy
      exact ind h (mem_sdiff.mp ty).1 b.1.ne b.1
    omega
  have a := single_le_sum (s:=univ \ J) (f:=fun y => bareContacts G J y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,xt⟩)
  have := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  have part := card_sdiff_add_card_inter J H
  have l : bareContacts G (J \ H) x≤(J \ H).card := card_le_card (filter_subset _ _)
  have up := c.raw_partition_bound J
  have b := sum_le_sum (s:=J∩H) (fun z hz => top z (mem_inter.mp hz).2)
  rw [sum_const,smul_eq_mul] at b
  omega

theorem no_ten_nine_seven (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (top : ∀ z∈H, bareDegree G z≤9)
    (ind : G.IsIndepSet J) (size : J.card=9) (hx : x∈H) :
    bareContacts G (J \ H) x≤6 := by
  by_contra! seven
  obtain ⟨_,T,ti,_,_,ts,_,six,_⟩ := seven_enlarge c hH ha cut ind size hx seven
  have := no_ten_six_retained c hH ha cut top ti ts hx
  omega

theorem no_ten_seven_missed (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (top : ∀ z∈H, bareDegree G z≤9)
    (hx : x∈H) {S D : Finset (Fin 67)} (size : S.card=7)
    (low : ∀ v∈S, Bare G x v ∧ v∉H) (dis : Disjoint S D)
    (anti : ∀ v∈S, ∀ z∈D, ¬ G.Adj v z) : G.IsClique D ∧ D.card≤3 := by
  have si : G.IsIndepSet S := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show S⊆bareRow G x from fun v hv => mem_filter.mpr ⟨mem_univ _,(low v hv).1⟩)
  have cl : G.IsClique D := by
    intro y hy z hz ne
    by_contra yz
    have sy : y∉S := fun h => disjoint_left.mp dis h hy
    have sz : z∉S := fun h => disjoint_left.mp dis h hz
    have yi := indep_insert_of_misses si (x:=y) (fun v hv h => anti v hv y hy h.symm)
    have zi := indep_insert_of_misses yi (x:=z) (by
      intro v hv h
      rcases mem_insert.mp hv with rfl|a
      · exact yz h.symm
      · exact anti v a z hz h.symm)
    have n : (insert z (insert y S)).card=9 := by
      rw [card_insert_of_notMem (by simp [sz,ne.symm]),card_insert_of_notMem sy,size]
    have cap := no_ten_nine_seven c hH ha cut top zi n hx
    have b : S.card≤bareContacts G (insert z (insert y S) \ H) x := by
      apply card_le_card
      intro v hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv),(low v hv).2⟩,(low v hv).1⟩
    omega
  refine ⟨cl,?_⟩
  by_contra! large
  obtain ⟨U,sub,n⟩ := exists_subset_card_eq (show 4≤D.card by omega)
  exact c.fourFree U ⟨fun _ h _ k ne => cl (sub h) (sub k) ne,n⟩

#print axioms no_ten_six_retained
#print axioms no_ten_nine_seven
#print axioms no_ten_seven_missed
end Erdos151.Order67.ElevenSlack
