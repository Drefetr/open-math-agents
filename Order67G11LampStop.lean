import Order67G11LampLight
import Order67G11DynamicCount

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open LiveEight

private theorem remain {x : Fin 67} (h4 : G.CliqueFree 4)
    (hx : x ∈ internalOffers G univ 2)
    (small : (live G univ).card ≤ 30) (mid : poolExcess G ≤ 27)
    (alive : (live G (univ.erase x)).Nonempty) :
    let T := live G univ
    let C := T \ live G (univ.erase x)
    C.card = 3 ∧ ∀ i ∈ C, insideMarked G T i ≤ 8 := by
  intro T C
  obtain ⟨size,lo⟩ := live_minimum_eight alive
  have eq : C.card = T.card - (live G (univ.erase x)).card :=
    card_sdiff_of_subset (live_mono G (erase_subset x univ))
  have lower : 3 ≤ C.card := internal_loss hx
  change T.card ≤ 30 at small
  have upper : C.card ≤ 9 := by omega
  have cut := internal_cut (S:=univ.erase x) h4 (erase_subset x univ) (by
    change C.card < 21; omega)
  let a := removed G univ (univ.erase x)
  let b := boundary G univ (univ.erase x)
  change 8*C.card + a ≤ 2*(C.card*C.card/3) + b at cut
  have cost := (exact_loss (G:=G) (erase_subset x univ)).trans_le ((excess_le_pool G).trans mid)
  change liveExcess G (univ.erase x) + a + b ≤ 27 at cost
  have cases : (C.card=3 ∨ C.card=9) ∧ a = 0 := by
    interval_cases C.card <;> omega
  have light (i) (hi : i ∈ C) : insideMarked G T i ≤ 8 := by
    have z : insideMarked G T i - 8 ≤ a :=
      single_le_sum (f:=fun j => insideMarked G T j - 8) (fun _ _ => Nat.zero_le _) hi
    omega
  refine ⟨cases.1.resolve_right (fun nine => ?_),light⟩
  have out := outside (show C ⊆ live G univ from sdiff_subset) light nine.ge
  have rem : live G univ \ C = live G (univ.erase x) := by
    exact Finset.sdiff_sdiff_eq_self (live_mono G (erase_subset x univ))
  rw [rem] at out
  change 27 ≤ b at out
  omega

theorem stop_or_hub {x : Fin 67} (h4 : G.CliqueFree 4) (hx : x ∈ internalOffers G univ 2)
    (small : (live G univ).card ≤ 30) (mid : poolExcess G ≤ 27) :
    live G (univ.erase x) = ∅ ∨
      ∃ z ∈ live G univ, 10 ≤ insideMarked G (live G univ) z ∧ live G (univ.erase z) = ∅ := by
  let R := univ.erase x
  let T := live G univ
  let C := T \ live G R
  let M := markedGraph (labelOriginal G)
  have inc : live G R ⊆ T := live_mono G (erase_subset _ _)
  rcases (live G R).eq_empty_or_nonempty with done | alive
  · exact .inl done
  obtain ⟨three,low⟩ := remain h4 hx small mid alive
  change C.card = 3 at three
  obtain ⟨lx,large⟩ := mem_filter.mp hx
  have xc : x ∈ C := mem_sdiff.mpr ⟨lx,fun z => notMem_erase _ _ (live_subset G R z)⟩
  have lit : x ∈ internalLight G univ := mem_filter.mpr ⟨lx,low x xc⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((internalLight G univ).filter (M.Adj x)).card from
    lt_of_lt_of_le (by decide : 0 < 2) large)
  obtain ⟨ly,xy⟩ := mem_filter.mp hy
  obtain ⟨vy,dy⟩ := mem_filter.mp ly
  have yc : y ∈ C := by
    refine mem_sdiff.mpr ⟨vy,fun sv => ?_⟩
    have nz : 0 < insideMarked G C y := card_pos.mpr ⟨x,mem_filter.mpr ⟨xc,xy.symm⟩⟩
    have l := live_degree sv
    have e := insideMarked_sdiff G T inc y
    change insideMarked G C y + _ = insideMarked G (live G univ) y at e
    omega
  obtain ⟨Q,q,sub,ax⟩ := mem_live.mp lx
  have edge : Q.Adj x y := by
    have p : Q.neighborFinset x ⊆ T.filter (M.Adj x) := by
      intro j hj
      have e := (Q.mem_neighborFinset _ _).mp hj
      exact mem_filter.mpr ⟨q.live sub (active_of_adj e),q.sub e⟩
    have eq := eq_of_subset_of_card_le p ((low x xc).trans
      ((q.positive x ax).trans (Q.card_neighborFinset_eq_degree x).ge))
    rw [← Q.mem_neighborFinset,eq]
    exact mem_filter.mpr ⟨vy,xy⟩
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := q.triangles _ _ edge
  obtain ⟨z,sz,xz,yz⟩ : ∃ z ∈ live G R, Q.Adj x z ∧ Q.Adj y z := by
    by_cases w : a ∈ live G R
    · exact ⟨a,w,xa,ya⟩
    by_cases u : b ∈ live G R
    · exact ⟨b,u,xb,yb⟩
    have ac : a ∈ C := mem_sdiff.mpr ⟨q.live sub (active_of_adj xa),w⟩
    have bc : b ∈ C := mem_sdiff.mpr ⟨q.live sub (active_of_adj xb),u⟩
    have eq : C = {x,y,a} := eq_of_subset_of_card_le
      (insert_subset xc (insert_subset yc (singleton_subset_iff.mpr ac)))
      (three.trans_le (card_eq_three.mpr ⟨x,y,a,xy.ne,xa.ne,ya.ne,rfl⟩).ge) |>.symm
    rw [eq] at bc
    simp [xb.ne.symm,yb.ne.symm,ab.symm] at bc
  have two (L : Finset (Fin 67)) (xl : x ∈ L) (yl : y ∈ L) : 2 ≤ insideMarked G L z := by
    apply (show 2 = ({x,y} : Finset (Fin 67)).card from (card_eq_two.mpr ⟨x,y,xy.ne,rfl⟩).symm).trans_le
    exact card_le_card (insert_subset (mem_filter.mpr ⟨xl,q.sub xz.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨yl,q.sub yz.symm⟩)))
  have big : 10 ≤ insideMarked G T z := by
    rw [←insideMarked_sdiff G T inc]
    exact Nat.add_le_add (two C xc yc) (live_degree sz)
  refine .inr ⟨z,inc sz,big,?_⟩
  by_contra! bad
  have o : z ∈ internalOffers G univ 2 := mem_filter.mpr ⟨inc sz,two _ lit ly⟩
  have l := (remain h4 o small mid bad).2 z
    (mem_sdiff.mpr ⟨inc sz,fun p => notMem_erase _ _ (live_subset _ _ p)⟩)
  change insideMarked G T z ≤ 8 at l
  omega

#print axioms stop_or_hub
end Erdos151.Order67.G11.Frontier.Transfer.Lamp