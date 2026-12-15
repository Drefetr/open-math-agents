import Order67G11CoreSizeTenSurface

/-! The two possible exceptional shapes on ten vertices both force
too few edges to the neighbourhood of a maximum-degree root. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph RootedColoring
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem no_domination (core : Critical G Q) {x v : Fin n}
    (hx : x ∈ active Q) (ne : x ≠ v) (sub : ∀ z, Q.Adj x z → Q.Adj v z) : False := by
  have lt : (Q.deleteIncidenceSet x).edgeFinset.card < Q.edgeFinset.card := by
    have hE := Q.card_edgeFinset_deleteIncidenceSet x
    have hL := Q.degree_le_card_edgeFinset (v:=x)
    have pos := core.positive x hx
    omega
  obtain ⟨c,hc⟩ := core.minimal _ (Q.deleteIncidenceSet_le x) (by
    convert! lt using 1; congr 3; apply Subsingleton.elim)
  let p (y : Fin n) := if y = x then v else y
  have keep (a b) (h : Q.Adj a b) : (Q.deleteIncidenceSet x).Adj (p a) (p b) := by
    apply deleteIncidenceSet_adj.mpr
    have avoid (y) : p y ≠ x := by unfold p; split <;> grind
    refine ⟨?_,avoid a,avoid b⟩
    by_cases ha : a = x
    · subst a; simpa [p,h.ne.symm] using sub _ h
    by_cases hb : b = x
    · subst b; simpa [p,h.ne] using (sub _ h.symm).symm
    simpa [p,ha,hb] using h
  exact core.no ⟨fun a b => c (p a) (p b),fun a b => hc.1 _ _,
    fun _ _ _ ab bc ca => hc.2 _ _ _ (keep _ _ ab) (keep _ _ bc) (keep _ _ ca)⟩

private theorem outside_three (core : Critical G Q) {v x : Fin n}
    (hx : x ∈ Q.neighborFinset v) :
    3 ≤ (((active Q \ insert v (Q.neighborFinset v)).filter (Q.Adj x))).card := by
  let R := active Q \ insert v (Q.neighborFinset v)
  let I := Q.neighborFinset x ∩ Q.neighborFinset v
  have vx := (Q.mem_neighborFinset _ _).mp hx
  have ind : Q.IsIndepSet I := by
    intro a ha b hb _ ab
    obtain ⟨xa,va⟩ := mem_inter.mp ha
    obtain ⟨xb,vb⟩ := mem_inter.mp hb
    exact no_adj_on_common_pair core.four vx ((Q.mem_neighborFinset _ _).mp va)
      ((Q.mem_neighborFinset _ _).mp xa) ((Q.mem_neighborFinset _ _).mp vb)
      ((Q.mem_neighborFinset _ _).mp xb) ab
  have low := core.unselected_ge_four_of_indep (active_of_adj vx) ind
  have sub : Q.neighborFinset x \ I ⊆ insert v (R.filter (Q.Adj x)) := by
    intro z hz
    rcases mem_sdiff.mp hz with ⟨h,ne⟩
    have xz := (Q.mem_neighborFinset _ _).mp h
    by_cases zv : z = v
    · exact mem_insert.mpr (Or.inl zv)
    have miss : z ∉ Q.neighborFinset v := fun y => ne (mem_inter.mpr ⟨h,y⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨active_of_adj xz,by simp [zv,miss]⟩,xz⟩)
  have bound := low.trans ((card_le_card sub).trans (card_insert_le _ _))
  exact Nat.le_of_succ_le_succ bound



private theorem cross_lower (core : Critical G Q)
    {v : Fin n} {f : U → Fin n} (inj : Function.Injective f)
    (im : univ.image f = pad Q v) :
    3 * Q.degree v ≤ ∑ i, if f i = v then 0 else
      ((Q.neighborFinset v).filter (Q.Adj (f i))).card := by
  have low := sum_le_sum (s := Q.neighborFinset v) (f := fun _ => 3)
    (g := fun x => ((rem Q v).filter (Q.Adj x)).card) (fun _ h => outside_three core h)
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree,mul_comm,sum_induced_cross_contacts_comm] at low
  let g (x : Fin n) := if x = v then 0 else ((Q.neighborFinset v).filter (Q.Adj x)).card
  have eq : ∑ x ∈ rem Q v, ((Q.neighborFinset v).filter (Q.Adj x)).card =
      ∑ x ∈ rem Q v, g x :=
    sum_congr rfl fun x hx => (if_neg (show x ≠ v from
      fun e => (mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl e)))).symm
  have up := sum_le_sum_of_subset (f := g) (rem_pad Q v)
  rw [← im,sum_image (fun _ _ _ _ h => inj h)] at up
  exact low.trans (eq.trans_le up)

private theorem slot (core : Critical G Q) (order : (active Q).card = 20)
    (cover : Covered Q) {v : Fin n} (d : 9 ≤ Q.degree v) (mx : ∀ x, Q.degree x ≤ Q.degree v)
    {f : U → Fin n} (inj : Function.Injective f) (im : univ.image f = pad Q v) (i : U) :
    (Q.comap f).degree i + bonus (Q.comap f) i +
      (if f i = v then 0 else ((Q.neighborFinset v).filter (Q.Adj (f i))).card) +
      (if f i = v then 9 else 0) ≤ Q.degree v := by
  let A := Q.comap f
  let C := (A.neighborFinset i).image f
  have inside : C ⊆ pad Q v := fun x hx => im ▸ image_mono f (subset_univ _) hx
  have adj (x) (hx : x ∈ C) : Q.Adj (f i) x := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (A.mem_neighborFinset _ _).mp hj
  have csize : C.card = (Q.comap f).degree i := by
    unfold C
    rw [card_image_of_injective _ inj,card_neighborFinset_eq_degree]
  have here : f i ∈ pad Q v := by rw [← im]; exact mem_image_of_mem _ (mem_univ i)
  by_cases e : f i = v
  · have large : 10 ≤ Q.degree v := by
      by_contra h
      simp [pad,h,e,rem] at here
    have zero : C = ∅ := eq_empty_of_forall_notMem fun x hx =>
      pad_miss (inside hx) (e ▸ adj x hx)
    rw [if_pos e,if_pos e]
    rw [zero,card_empty] at csize
    unfold bonus
    split <;> omega
  rw [if_neg e,if_neg e,add_zero]
  have hx : f i ∈ active Q := (mem_sdiff.mp ((mem_insert.mp (pad_sub Q v here)).resolve_left e)).1
  have pos : (Q.comap f).degree i ≠ 0 := by
    intro z
    apply no_domination core hx e
    intro y hy
    by_contra miss
    have inR : y ∈ rem Q v := mem_sdiff.mpr
      ⟨active_of_adj hy,by simp [show y ≠ v from fun eq => pad_miss here (eq ▸ hy.symm),miss]⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp (im.symm ▸ rem_pad Q v inR : y ∈ univ.image f)
    have yes : j ∈ A.neighborFinset i := (A.mem_neighborFinset _ _).mpr
      (show Q.Adj (f i) (f j) from eq.symm ▸ hy)
    have := card_pos.mpr (show C.Nonempty from ⟨f j,mem_image_of_mem _ yes⟩)
    omega
  let D := (Q.neighborFinset v).filter (Q.Adj (f i))
  have sep : Disjoint C D := disjoint_left.mpr fun x hx hd =>
    pad_miss (inside hx) ((Q.mem_neighborFinset _ _).mp (mem_filter.mp hd).1)
  have up := card_le_card (show C ∪ D ⊆ Q.neighborFinset (f i) from
    union_subset (fun x hx => (Q.mem_neighborFinset _ _).mpr (adj x hx))
      (fun x hx => (Q.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2))
  rw [card_union_of_disjoint sep,csize,card_neighborFinset_eq_degree] at up
  change _ + _ + D.card ≤ _
  unfold bonus
  split
  · rename_i h
    have := peer_light core order cover inj (h.resolve_left pos)
    omega
  · simpa using up.trans (mx _)

theorem impossible (core : Critical G Q) (order : (active Q).card = 20) (cover : Covered Q) :
    False := by
  obtain ⟨x,_,big⟩ := core.large
  obtain ⟨v,_,best⟩ := exists_max_image univ (fun w => Q.degree w) ⟨x,mem_univ _⟩
  have mx (y) := best y (mem_univ y)
  have d := big.trans (mx x)
  obtain ⟨f,inj,im,ob⟩ := cover v d
  have up := sum_le_sum (s := univ) fun i _ => slot core order cover d mx inj im i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  have low := cross_lower core inj im
  have total : 64 ≤ ∑ i, ((Q.comap f).degree i + bonus (Q.comap f) i) := ob.total
  have top := core.degree_add_ten v
  have ten : 10 ≤ Q.degree v := by omega
  obtain ⟨i,_,eq⟩ := mem_image.mp (show v ∈ univ.image f from by rw [im]; simp [pad,ten])
  have extra := single_le_sum (s := univ) (f := fun j => if f j = v then 9 else (0 : Nat))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [if_pos eq] at extra
  omega

#print axioms impossible
end Erdos151.Order67.G11Core.Ten
