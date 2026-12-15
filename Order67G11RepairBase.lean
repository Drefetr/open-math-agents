import Order67G11CoreCharge
import Order67G11LowPoint

/-! Ignore bare contacts past the second at each outsider. When
the adjusted supply is at most 186, the remaining inequalities are
tight. These excess contacts will be accounted for separately. -/
namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

noncomputable def excess (G : SimpleGraph (Fin 67)) (v : Fin 67) :=
  ∑ x ∈ coverOutsiders G v, (contactB G v x - 2)

variable (G : SimpleGraph (Fin 67)) (X : ∀ y, SharedRoot G y 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (v : Fin 67) (d : G.degree v = 13)
  (raw : 2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
    ∑ y ∈ markedNbrs G v, markedPrice G X y v ≤ 186 + 2*excess G v)

theorem charged (v : Fin 67) :
    (∑ x ∈ coverOutsiders G v, (2 * contactB G v x + contactU G v x)) ≤
      2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
        ∑ y ∈ markedNbrs G v, markedPrice G X y v :=
  unclipped_price_bound G X v

include h4 cap d in
theorem paid (h : ∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x) ≤ 186 + 2*excess G v) :
    (∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x)) = 186 + 2*excess G v ∧
    (∀ i ∈ G.neighborFinset v, (∑ x ∈ repairGroup G v i, if Bare G x i then 2 else 1) = 2) ∧
    ∀ x ∈ coverOutsiders G v, 2*contactB G v x + contactU G v x + charge2 G v x = 4 + 2*(contactB G v x - 2) := by
  have hs := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have bound (i) (hi : i ∈ G.neighborFinset v) :
      (∑ x ∈ repairGroup G v i, if Bare G x i then 2 else 1) ≤ 2 := by
    have ha : G.IsIndepSet (↑(∅ : Finset (Fin 67))) := by simp
    by_cases hv : Bare G v i
    · have l := group_charge_bare_le G v ∅ i hs cap (empty_subset _) ha hi hv
      simpa [groupCharge2,missingA,d] using l
    · have l := group_charge_marked_le G v ∅ i h4 hs cap (empty_subset _) ha hi hv
      simpa [groupCharge2,missingA,d,privateCap] using l
  have pay (x) (hx : x ∈ coverOutsiders G v) :
      4 + 2*(contactB G v x - 2) ≤ 2*contactB G v x + contactU G v x + charge2 G v x := by
    have val : 4 ≤ contactLambda2 G v x + charge2 G v x := by
      apply pointwise_charge_bound G v x h4 hs hx
      intro add
      have ex := cap _ (mem_filter.mp add).2
      have out : x ∉ G.neighborFinset v := by
        simpa using (mem_coverOutsiders.mp hx).2
      rw [card_insert_of_notMem out,card_neighborFinset_eq_degree,d] at ex
      omega
    unfold contactLambda2 at val
    omega
  have flip : (∑ x ∈ coverOutsiders G v, charge2 G v x) =
      ∑ i ∈ G.neighborFinset v, ∑ x ∈ repairGroup G v i, if Bare G x i then 2 else 1 := by
    unfold charge2
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter]
    have sub : (coverOutsiders G v).filter (fun x => x ∈ repairGroup G v i) = repairGroup G v i := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_repairGroup.mp h).1,h⟩⟩
    rw [sub]
  unfold excess at h ⊢
  have total := sum_le_sum pay
  have rows := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,coverOutsiders_card,d,← mul_sum,sum_add_distrib,flip] at total
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree,d] at rows
  refine ⟨by omega,(sum_eq_sum_iff_of_le bound).mp ?_, fun x hx =>
    ((sum_eq_sum_iff_of_le pay).mp ?_ x hx).symm⟩
  · rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree,d]
    omega
  · rw [sum_add_distrib,sum_const,smul_eq_mul,coverOutsiders_card,d,← mul_sum,sum_add_distrib,flip]
    omega

include h4 cap d raw in
theorem raw_le_four (x) (hx : x ∈ coverOutsiders G v) (b : contactB G v x ≤ 2) :
    2*contactB G v x + contactU G v x ≤ 4 := by
  have := (paid G h4 cap v d ((charged G X v).trans raw)).2.2 x hx
  omega

include h4 cap d raw in
theorem raw_eq_four (x) (hx : x ∈ coverOutsiders G v)
    (b : contactB G v x ≤ 2)
    (none : ∀ i ∈ G.neighborFinset v, x ∉ repairGroup G v i) :
    2*contactB G v x + contactU G v x = 4 := by
  have zero : charge2 G v x = 0 := sum_eq_zero (fun i hi => if_neg (none i hi))
  have := (paid G h4 cap v d ((charged G X v).trans raw)).2.2 x hx
  omega

include h4 cap d raw in
theorem clean_of_raw {i x y : Fin 67} (hi : i ∈ G.neighborFinset v) (hx : x ∈ coverOutsiders G v)
    (hy : y ∈ coverOutsiders G v) (ix : G.Adj i x) (iy : G.Adj i y) (xy : G.Adj x y)
    (nx : i ∉ contactUTarget G v x) (ny : i ∉ contactUTarget G v y) : Bare G v i := by
  by_contra nb
  have vi : i ∈ markedNbrs G v := mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hi,nb⟩
  have aux := raw_fiber_bound G v
  have lower := (paid G h4 cap v d ((charged G X v).trans raw)).1
  have fn := fun i hi => (marked_fiber_bound G X v i hi).1
  have bound := sum_le_sum fn
  have eq := (sum_eq_sum_iff_of_le fn).mp (by omega) i vi
  have adj := (marked_fiber_bound G X v i vi).2 eq
  have mx : x ∈ markedNbrs G i := mem_filter.mpr ⟨mem_univ _,ix,not_bare_of_common iy xy.symm⟩
  have my : y ∈ markedNbrs G i := mem_filter.mpr ⟨mem_univ _,iy,not_bare_of_common ix xy⟩
  have tri : (X i).link.CliqueFree 3 := (X i).tri.comap (X i).iso.toCopy.isContained
  exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨adj x mx (mem_coverOutsiders.mp hx).1 nx mx,
    adj y my (mem_coverOutsiders.mp hy).1 ny my,(X i).extendsG _ _ xy⟩)

include h4 cap in
theorem U_bound (i : Fin 67) (hi : i ∈ markedNbrs G v) :
    ((coverOutsiders G v).filter (fun x => i ∈ contactUTarget G v x)).card + bareDegree G i ≤ 11 ∧
    (((coverOutsiders G v).filter (fun x => i ∈ contactUTarget G v x)).card + bareDegree G i = 11 →
      ∀ x ∈ coverOutsiders G v, ∀ y ∈ coverOutsiders G v,
        i ∈ contactUTarget G v x → i ∈ contactUTarget G v y → ¬G.Adj x y) := by
  let T := (coverOutsiders G v).filter (fun x => i ∈ contactUTarget G v x)
  let A := (G.neighborFinset v).filter (G.Adj i)
  have vi := (mem_filter.mp hi).2.1
  have pos : 0 < A.card := by
    apply card_pos.mpr
    by_contra empty
    apply (mem_filter.mp hi).2.2
    exact ⟨vi,fun ⟨z,zv,zi⟩ => empty ⟨z,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr zv.symm,zi.symm⟩⟩⟩
  have sub : insert v (T ∪ A) ⊆ markedNbrs G i := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact low_marked_flip G hi
    rcases mem_union.mp h with h|h
    · have g := mem_filter.mp (mem_filter.mp h).2
      exact (contactU_witness_marked g.1 g.2).2
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,not_bare_of_common vi.symm
        ((G.mem_neighborFinset _ _).mp (mem_filter.mp h).1)⟩
  have no : v ∉ T ∪ A := by
    intro e
    rcases mem_union.mp e with he|he
    · exact (mem_coverOutsiders.mp (mem_filter.mp he).1).1 rfl
    · exact G.irrefl ((G.mem_neighborFinset _ _).mp (mem_filter.mp he).1)
  have dis : Disjoint T A := disjoint_left.mpr (fun _ h g =>
    (mem_coverOutsiders.mp (mem_filter.mp h).1).2 ((G.mem_neighborFinset _ _).mp (mem_filter.mp g).1))
  have cnt := card_le_card sub
  rw [card_insert_of_notMem no,card_union_of_disjoint dis] at cnt
  have size := original_partition G i
  have bound : G.degree i ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 i)
  change T.card + bareDegree G i ≤ 11 ∧ (T.card + bareDegree G i = 11 → _)
  refine ⟨by omega,?_⟩
  intro eq x _ y _ ix iy xy
  obtain ⟨_,z,hz,iz⟩ := mem_filter.mp ix
  obtain ⟨_,w,hw,iw⟩ := mem_filter.mp iy
  have az : z ∈ A := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2.1,iz⟩
  have aw : w ∈ A := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2.1,iw⟩
  have zw := card_le_one.mp (show A.card ≤ 1 by omega) z az w aw
  subst w
  apply no_triangle_in_neighborSet G i h4
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp ix).1).2.2.symm)
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_filter.mp iy).1).2.2.symm)
    ((G.mem_neighborFinset _ _).mpr iz)
  exact ⟨xy,(mem_filter.mp hz).2.2,(mem_filter.mp hw).2.2⟩

end Erdos151.Order67.G11.Repair
