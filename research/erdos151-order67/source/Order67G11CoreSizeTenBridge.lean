import Order67G11CoreSizeTenSound
import Order67G11CoreSizeTenCross

/-! Apply the packed checker at each heavy vertex of a twenty-vertex core.
The extra position, when required, is the root itself. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Ten
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem triangle_miss_ten (h4 : Q.CliqueFree 4) {x a b c : Fin n}
    (ab : Q.Adj a b) (bc : Q.Adj b c) (ca : Q.Adj c a)
    (xa : Q.Adj x a) (xb : Q.Adj x b) (xc : Q.Adj x c) : False :=
  no_adj_on_common_pair h4 ab xa.symm xb.symm ca.symm bc xc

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

theorem good_of_ten (h4 : Q.CliqueFree 4)
    (R : Finset (Fin n)) (v : Fin n) (vr : v ∉ R) (miss : ∀ x ∈ R, ¬ Q.Adj v x)
    (rest : ∀ x y z, x ∉ R → y ∉ R → z ∉ R → Q.Adj x y → Q.Adj y z → Q.Adj z x →
      x = v ∨ y = v ∨ z = v)
    (e : Ten.V → Fin n) (r : Fin n → Ten.V) (right : ∀ x ∈ R, e (r x) = x)
    (w : Nat) (val : Valid (Q.comap e) w) :
    ∃ co, GoodEdgeColoring Q co := by
  let p (x : Fin n) := e (src w (r x))
  let across (x y : Fin n) := !(decide (Q.Adj x (p x) ∧ Q.Adj (p x) y))
  let co (x y : Fin n) :=
    if x ∈ R then (if y ∈ R then red w (r x) (r y) else across x y)
    else if y ∈ R then across y x else decide (x = v ∨ y = v)
  have inside {x y} (hx : x ∈ R) (hy : y ∈ R) (xy : Q.Adj x y) :
      (Q.comap e).Adj (r x) (r y) := by
    change Q.Adj (e (r x)) (e (r y))
    rwa [right x hx,right y hy]
  have two {x y z} (hx : x ∈ R) (hy : y ∈ R)
      (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (a : red w (r x) (r y) = across y z) (b : across y z = across x z) : False := by
    cases col : red w (r x) (r y) with
    | true =>
      simp only [red,Bool.or_eq_true,beq_iff_eq] at col
      rcases col with h | h
      · have eq : p x = y := (congrArg e h).trans (right _ hy)
        have t : across x z = false := by simp [across,eq,xy,yz]
        rw [red,h,beq_self_eq_true,Bool.true_or,b,t] at a
        contradiction
      · have eq : p y = x := (congrArg e h).trans (right _ hx)
        have t : across y z = false := by simp [across,eq,xy.symm,zx.symm]
        rw [red,h,beq_self_eq_true,Bool.or_true,t] at a
        contradiction
    | false =>
      have hX : Q.Adj x (p x) ∧ Q.Adj (p x) z := by
        simpa [across] using ((a.trans b).symm.trans col)
      have hY : Q.Adj y (p y) ∧ Q.Adj (p y) z := by
        simpa [across] using (a.symm.trans col)
      have h {v} (hv : v ∈ R) (adj : Q.Adj v (p v)) : src w (r v) ≠ r v :=
        fun eq => adj.ne ((congrArg e eq).trans (right _ hv)).symm
      rcases val.heads _ _ (inside hx hy xy) (h hx hX.1) (h hy hY.1) col with eq|u|u
      · have hp : p x = p y := congrArg e eq
        exact triangle_miss_ten h4 xy yz zx hX.1.symm (hp.symm ▸ hY.1.symm) hX.2
      · change Q.Adj (e (r x)) (p y) at u
        rw [right _ hx] at u
        exact triangle_miss_ten h4 xy yz zx u.symm hY.1.symm hY.2
      · change Q.Adj (e (r y)) (p x) at u
        rw [right _ hy] at u
        exact triangle_miss_ten h4 xy yz zx hX.1.symm u.symm hX.2
  have one {x y z} (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (a : across x y = false) (b : across x z = false) : False := by
    simp [across] at a b
    exact triangle_miss_ten h4 xy yz zx a.1.symm a.2 b.2
  refine ⟨co,?_,?_⟩
  · intro x y
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [co,hx,hy]
    · exact red_comm _ _ _
    · exact Bool.or_comm _ _
  · rintro x y z xy yz zx ⟨a,b⟩
    have root {y z} (vy : Q.Adj v y) (vz : Q.Adj v z) :
        co v y = true ∧ co y z = false ∧ co z v = true := by
      have yy : y ∉ R := fun h => miss y h vy
      have zz : z ∉ R := fun h => miss z h vz
      simp [co,vr,yy,zz,vy.ne.symm,vz.ne.symm]
    by_cases xv : x=v
    · subst x
      obtain ⟨p,q,_⟩ := root xy zx.symm
      simp [p,q] at a
    by_cases yv : y=v
    · subst y
      obtain ⟨p,q,_⟩ := root yz xy.symm
      simp [p,q] at b
    by_cases zv : z=v
    · subst z
      obtain ⟨p,q,_⟩ := root zx yz.symm
      simp [p,q] at a b
      exact Bool.noConfusion (a.symm.trans b)
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> by_cases hz : z ∈ R <;>
      simp only [co,hx,hy,hz,if_true,if_false,xv,yv,zv,false_or,decide_false] at a b
    · exact val.triangle _ _ _ (inside hx hy xy) (inside hy hz yz) (inside hz hx zx) ⟨a,b⟩
    · exact two hx hy xy yz zx a b
    · exact two hz hx zx xy yz (a.trans b).symm a
    · exact one xy yz zx a b.symm
    · exact two hy hz yz zx xy b (a.trans b).symm
    · exact one yz zx xy b (a.trans b)
    · exact one zx xy yz (a.trans b).symm a.symm
    · exact zv (((rest _ _ _ hx hy hz xy yz zx).resolve_left xv).resolve_left yv)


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


theorem Critical.size_of_ten (core : Critical G Q) (t : Ten.Plan)
    (ok : Ten.valid initial loops t = true) : 21 ≤ (active Q).card := by
  by_contra! tiny
  have order : (active Q).card = 20 := by have := core.twenty; omega
  apply Ten.impossible core order
  intro v d
  have rc := pad_card core order d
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
  obtain ⟨e,onto,ea,eb,ec⟩ := index_ten (pad Q v) size ht (st.trans (rem_pad Q v))
  obtain ⟨f,r,right,u,z,w,best⟩ := choose_ten_order (Q:=Q) (pad Q v) e onto
    (by rwa [ea,eb]) (by rwa [ea,ec]) (by rwa [eb,ec])
  have image : pad Q v = univ.image f := by
    apply eq_of_subset_of_card_le
    · exact fun y hy => mem_image.mpr ⟨r y,mem_univ _,right y hy⟩
    · exact card_image_le.trans (by simp [rc,Ten.V])
  have inj : Set.InjOn f (↑(univ : Finset Ten.V)) := card_image_iff.mp (by rw [←image,rc]; simp [Ten.V])
  refine ⟨f,fun _ _ eq => inj (mem_univ _) (mem_univ _) eq,image.symm,?_⟩
  refine (Ten.canonical_sound t ok (pullback_ten core.four f) best u z w).resolve_left ?_
  rintro ⟨p,hp⟩
  apply core.no
  refine good_of_ten core.four R v (by simp [R]) ?_ ?_ f r (fun x hx => right x (rem_pad Q v hx)) p hp
  · intro x hx adj
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr adj))
  · intro x y z hx hy hz xy yz zx
    by_contra! none
    have near {i j} (ne : i ≠ v) (adj : Q.Adj j i) (out : i ∉ R) : Q.Adj v i := by
      by_contra h
      exact out (mem_sdiff.mpr ⟨active_of_adj adj,by simp [ne,h]⟩)
    exact miss xy yz zx (near none.1 zx hx)
      (near none.2.1 xy hy) (near none.2.2 yz hz)

#print axioms Critical.size_of_ten
end Erdos151.Order67.G11Core
