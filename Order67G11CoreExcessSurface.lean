import Order67G11CoreSizeTwentyOne

/-! Use the ten-position obstruction at a root with at most ten active
non-neighbours. A missing position is filled by the isolated root. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y a b : Fin n}
open RootedColoring Ten

private theorem pullback_ten (h4 : Q.CliqueFree 4) (e : Ten.V → Fin n) :
    (Q.comap e).CliqueFree 4 := by
  intro T h
  apply h4 (T.image e)
  constructor
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h.1 ha hb (fun eq => ne (congrArg e eq))
  · refine (card_image_of_injOn ?_).trans h.2
    intro a ha b hb eq
    by_contra ne
    exact (show Q.Adj (e a) (e b) from h.1 ha hb ne).ne eq


private theorem choose_ten_order (R : Finset (Fin n))
    (e : Ten.V → Fin n) (cover : ∀ x ∈ R, ∃ i, e i = x)
    (ab : Q.Adj (e 9) (e 8)) (ac : Q.Adj (e 9) (e 7)) (bc : Q.Adj (e 8) (e 7)) :
    ∃ (f : Ten.V → Fin n) (r : Fin n → Ten.V), (∀ x ∈ R, f (r x) = x) ∧
      Q.Adj (f 9) (f 8) ∧ Q.Adj (f 9) (f 7) ∧ Q.Adj (f 8) (f 7) ∧
      Ten.Maximal (Q.comap f) := by
  let C : Finset (Ten.V → Fin n) := univ.filter fun f =>
    (∀ x ∈ R, ∃ i, f i = x) ∧ Q.Adj (f 9) (f 8) ∧ Q.Adj (f 9) (f 7) ∧ Q.Adj (f 8) (f 7)
  have mem : e ∈ C := mem_filter.mpr ⟨mem_univ _,cover,ab,ac,bc⟩
  obtain ⟨f,hf,best⟩ := exists_max_image C (fun f => Ten.weight (Q.comap f)) ⟨e,mem⟩
  obtain ⟨onto,a,b,c⟩ := (mem_filter.mp hf).2
  let r (x : Fin n) := if h : x ∈ R then Classical.choose (onto x h) else 9
  refine ⟨f,r,?_,a,b,c,?_⟩
  · intro x hx
    rw [show r x = _ from dif_pos hx]
    exact Classical.choose_spec (onto x hx)
  · intro g surj ga gb gc
    apply best (f ∘ g)
    refine mem_filter.mpr ⟨mem_univ _,?_,ga,gb,gc⟩
    intro x hx
    obtain ⟨i,hi⟩ := onto x hx
    obtain ⟨j,rfl⟩ := surj i
    exact ⟨j,hi⟩

private theorem index_ten {a b c : Fin n} (R : Finset (Fin n))
    (size : R.card ≤ 10) (tri : Q.IsNClique 3 {a,b,c}) (sub : ({a,b,c} : Finset (Fin n)) ⊆ R) :
    ∃ (e : Ten.V → Fin n), (∀ x ∈ R, ∃ i, e i = x) ∧ e 9 = a ∧ e 8 = b ∧ e 7 = c := by
  let U := R \ {a,b,c}
  have us : U.card = R.card - 3 := by
    unfold U
    rw [card_sdiff_of_subset sub,tri.2]
  let e (i : Ten.V) := if i.val = 9 then a else if i.val = 8 then b else if i.val = 7 then c
    else if h : i.val < U.card then (U.equivFin.symm ⟨i.val,h⟩).val else a
  refine ⟨e,?_,rfl,rfl,rfl⟩
  intro x hx
  by_cases h : x ∈ ({a,b,c} : Finset (Fin n))
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨9,rfl⟩
    · exact ⟨8,rfl⟩
    · exact ⟨7,rfl⟩
  let j := U.equivFin ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
  refine ⟨⟨j.val,by have := j.isLt; omega⟩,?_⟩
  have lt : j.val < 7 := by have := j.isLt; omega
  simp [e,show j.val ≠ 9 by omega,show j.val ≠ 8 by omega,show j.val ≠ 7 by omega]
  simp [j]



theorem obstruction (core : Critical G Q) (P : Finset (Fin n))
    (rc : P.card = 10) (sub : Ten.rem Q v ⊆ P) :
    ∃ f : Ten.V → Fin n, Function.Injective f ∧
      univ.image f = P ∧ Obstruction (Q.comap f) := by
  have size := le_of_eq rc
  let R := active Q \ insert v (Q.neighborFinset v)
  have miss {x y z} (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (vx : Q.Adj v x) (vy : Q.Adj v y) (vz : Q.Adj v z) : False :=
    no_adj_on_common_pair core.four xy vx.symm vy.symm zx.symm yz vz
  have tri : ∃ T, T ⊆ R ∧ Q.IsNClique 3 T := by
    by_contra h
    apply core.no
    apply good_after_one core.four v (fun z => decide (Q.Adj v z))
    intro a b c av bv cv ab bc ca p q
    have e : Q.Adj v a ↔ Q.Adj v b := by simpa using p
    have f : Q.Adj v b ↔ Q.Adj v c := by simpa using q
    by_cases va : Q.Adj v a
    · exact miss ab bc ca va (e.mp va) (f.mp (e.mp va))
    have vb := mt e.mpr va
    have vc := mt f.mpr vb
    refine h ⟨{a,b,c},?_,is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩⟩
    simp [R,insert_subset_iff,active_of_adj ca,active_of_adj ab,active_of_adj bc,av,bv,cv,va,vb,vc]
  obtain ⟨T,st,ht⟩ := tri
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp ht
  obtain ⟨e,onto,ea,eb,ec⟩ := index_ten P size ht (st.trans sub)
  obtain ⟨f,r,right,u,z,w,best⟩ := choose_ten_order (Q:=Q) P e onto
    (by rwa [ea,eb]) (by rwa [ea,ec]) (by rwa [eb,ec])
  have image : P = univ.image f := by
    apply eq_of_subset_of_card_le
    · exact fun y hy => mem_image.mpr ⟨r y,mem_univ _,right y hy⟩
    · exact card_image_le.trans (by simp [rc,Ten.V])
  have inj : Set.InjOn f (↑(univ : Finset Ten.V)) := card_image_iff.mp (by rw [←image,rc]; simp [Ten.V])
  refine ⟨f,fun _ _ eq => inj (mem_univ _) (mem_univ _) eq,image.symm,?_⟩
  refine (Ten.canonical_sound Ten.plan Ten.plan_valid (pullback_ten core.four f) best u z w).resolve_left ?_
  rintro ⟨p,hp⟩
  apply core.no
  refine good_of_ten core.four R v (by simp [R]) ?_ ?_ f r (fun x hx => right x (sub hx)) p hp
  · intro x hx adj
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr adj))
  · intro x y z hx hy hz xy yz zx
    by_contra! none
    have near {i j} (ne : i ≠ v) (adj : Q.Adj j i) (out : i ∉ R) : Q.Adj v i := by
      by_contra h
      exact out (mem_sdiff.mpr ⟨active_of_adj adj,by simp [ne,h]⟩)
    exact miss xy yz zx (near none.1 zx hx)
      (near none.2.1 xy hy) (near none.2.2 yz hz)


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




theorem internal (core : Critical G Q) (hv : v ∈ active Q)
    (small : (active Q).card ≤ Q.degree v + 11) :
    54 ≤ ∑ x ∈ Ten.rem Q v, ((Ten.rem Q v).filter (Q.Adj x)).card := by
  let R := Ten.rem Q v
  let g (x) := (R.filter (Q.Adj x)).card
  have upper := core.degree_add_ten v
  have ss : insert v (Q.neighborFinset v) ⊆ active Q :=
    insert_subset hv (fun x h => active_of_adj ((Q.mem_neighborFinset _ _).mp h))
  have size : R.card = (active Q).card - (Q.degree v + 1) := by
    unfold R Ten.rem
    rw [card_sdiff_of_subset ss,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree]
  have out : v ∉ R := by simp [R,Ten.rem]
  let P := if R.card = 10 then R else insert v R
  have rc : P.card = 10 := by
    unfold P
    split
    · assumption
    · rw [card_insert_of_notMem out]
      omega
  have sub : R ⊆ P := by unfold P; split; exact Subset.rfl; exact subset_insert _ _
  have psub : P ⊆ insert v R := by unfold P; split; exact subset_insert _ _; exact Subset.rfl
  have miss {x} (hx : x ∈ P) : ¬ Q.Adj v x := by
    rcases mem_insert.mp (psub hx) with rfl|t
    · exact Q.loopless.irrefl _
    exact fun e => (mem_sdiff.mp t).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr e))
  obtain ⟨f,inj,im,ob⟩ := obstruction core P rc sub
  have each (i : Ten.V) : (Q.comap f).degree i + bonus (Q.comap f) i ≤ g (f i) + 1 := by
    have le : (Q.comap f).degree i ≤ g (f i) := by
      rw [← card_neighborFinset_eq_degree,← card_image_of_injective _ inj]
      apply card_le_card
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have ij : Q.Adj (f i) (f j) := ((Q.comap f).mem_neighborFinset _ _).mp hj
      have here (k) : f k ∈ P := im ▸ mem_image_of_mem _ (mem_univ k)
      exact mem_filter.mpr ⟨(mem_insert.mp (psub (here j))).resolve_left
        (fun e => miss (here i) (e ▸ ij.symm)),ij⟩
    unfold bonus
    split <;> omega
  have up := ob.total.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← sum_image (fun _ _ _ _ h => inj h),im] at up
  have eq : ∑ x ∈ P, g x = ∑ x ∈ R, g x := by
    unfold P
    split
    · rfl
    rw [sum_insert out,show g v = 0 from card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun x hx => miss (sub (mem_filter.mp hx).1) (mem_filter.mp hx).2)),zero_add]
  rw [eq] at up
  change 54 ≤ ∑ x ∈ R, g x
  omega

theorem high_total (core : Critical G Q) (hv : v ∈ active Q)
    (small : (active Q).card ≤ Q.degree v + 11) :
    54 + 12 * Q.degree v ≤ 2 * Q.edgeFinset.card := by
  let R := Ten.rem Q v
  let L := Q.neighborFinset v
  have band := internal core hv small
  have low := sum_le_sum (s := L) (f := fun _ => 3)
    (g := fun x => (R.filter (Q.Adj x)).card) (fun _ h => outside_three core h)
  rw [sum_const,smul_eq_mul,sum_induced_cross_contacts_comm] at low
  have both (x) : (R.filter (Q.Adj x)).card + (L.filter (Q.Adj x)).card ≤ Q.degree x := by
    have sep : Disjoint (R.filter (Q.Adj x)) (L.filter (Q.Adj x)) :=
      disjoint_left.mpr fun _ hr hl => (mem_sdiff.mp (mem_filter.mp hr).1).2
        (mem_insert_of_mem (mem_filter.mp hl).1)
    rw [←card_union_of_disjoint sep,←card_neighborFinset_eq_degree]
    exact card_le_card (union_subset (fun y hy => (Q.mem_neighborFinset _ _).mpr
      (mem_filter.mp hy).2) (fun y hy => (Q.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2))
  have sum := sum_le_sum (s := R) (fun x _ => both x)
  rw [sum_add_distrib] at sum
  have rest : L ⊆ active Q := fun x h => active_of_adj ((Q.mem_neighborFinset _ _).mp h)
  have light := sum_le_sum (s := L) (f := fun _ => 8) (g := fun x => Q.degree x)
    (fun x hx => core.positive x (rest hx))
  rw [sum_const,smul_eq_mul] at light
  have total := sum_sdiff (f := fun x => Q.degree x) (insert_subset hv rest)
  rw [sum_degree_active,sum_insert (Q.notMem_neighborFinset_self v)] at total
  have card : L.card = Q.degree v := Q.card_neighborFinset_eq_degree _
  change ∑ x ∈ R, Q.degree x + (Q.degree v + ∑ x ∈ L, Q.degree x) = _ at total
  change 54 ≤ ∑ x ∈ R, (R.filter (Q.Adj x)).card at band
  omega

#print axioms high_total
end Erdos151.Order67.G11Core.Excess
