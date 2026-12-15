import Order67G11CoreSizeSound
import Order67G11CoreSize

/-! Convert a finite orientation into a good edge colouring when the
rest of the graph is triangle-free. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Orient
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem triangle_miss (h4 : Q.CliqueFree 4) {x a b c : Fin n}
    (ab : Q.Adj a b) (bc : Q.Adj b c) (ca : Q.Adj c a)
    (xa : Q.Adj x a) (xb : Q.Adj x b) (xc : Q.Adj x c) : False :=
  no_adj_on_common_pair h4 ab xa.symm xb.symm ca.symm bc xc

private theorem pullback_free (h4 : Q.CliqueFree 4) (e : Fin m → Fin n) :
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

theorem good_of_oriented_remainder (h4 : Q.CliqueFree 4)
    (R : Finset (Fin n)) (v : Fin n) (vr : v ∉ R) (miss : ∀ x ∈ R, ¬ Q.Adj v x)
    (rest : ∀ x y z, x ∉ R → y ∉ R → z ∉ R → Q.Adj x y → Q.Adj y z → Q.Adj z x →
      x = v ∨ y = v ∨ z = v)
    (e : Fin m → Fin n) (r : Fin n → Fin m) (right : ∀ x ∈ R, e (r x) = x)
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
        exact triangle_miss h4 xy yz zx hX.1.symm (hp.symm ▸ hY.1.symm) hX.2
      · change Q.Adj (e (r x)) (p y) at u
        rw [right _ hx] at u
        exact triangle_miss h4 xy yz zx u.symm hY.1.symm hY.2
      · change Q.Adj (e (r y)) (p x) at u
        rw [right _ hy] at u
        exact triangle_miss h4 xy yz zx hX.1.symm u.symm hX.2
  have one {x y z} (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (a : across x y = false) (b : across x z = false) : False := by
    simp [across] at a b
    exact triangle_miss h4 xy yz zx a.1.symm a.2 b.2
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

#print axioms good_of_oriented_remainder

private theorem index_remainder [NeZero m] (hm : 3 ≤ m) {a b c : Fin n}
    (R : Finset (Fin n)) (size : R.card ≤ m) (tri : Q.IsNClique 3 {a,b,c})
    (sub : ({a,b,c} : Finset (Fin n)) ⊆ R) :
    ∃ (e : Fin m → Fin n) (r : Fin n → Fin m),
      (∀ x ∈ R, e (r x) = x) ∧ e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  let U := R \ {a,b,c}
  have us : U.card = R.card - 3 := by
    unfold U
    rw [card_sdiff_of_subset sub,tri.2]
  let e (i : Fin m) := if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if h : i.val-3 < U.card then (U.equivFin.symm ⟨i.val-3,h⟩).val else a
  have ea : e 0 = a := by simp [e]
  have eb : e 1 = b := by
    have ee : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
    simp only [e,ee]
    simp
  have ec : e 2 = c := by
    have ee : (2 : Fin m).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < m)
    simp only [e,ee]
    simp
  have surj (x : Fin n) (hx : x ∈ R) : ∃ i, e i = x := by
    by_cases h : x ∈ ({a,b,c} : Finset (Fin n))
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨_,ea⟩
      · exact ⟨_,eb⟩
      · exact ⟨_,ec⟩
    let j := U.equivFin ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
    refine ⟨⟨j.val+3,by have := j.isLt; omega⟩,?_⟩
    simp [e,j]
  let r (x : Fin n) := if h : x ∈ R then Classical.choose (surj x h) else 0
  exact ⟨e,r,fun x hx => by rw [show r x = _ from dif_pos hx]; exact Classical.choose_spec (surj x hx),
    ea,eb,ec⟩

theorem Critical.size_of_tree [NeZero m] (core : Critical G Q)
    (large : 3 ≤ m) (small : m ≤ 8) (t : Tree m) (ok : check (initial m) 0 t = true)
    (v : Fin n) : Q.degree v + (m+2) ≤ (active Q).card := by
  by_cases hv : v ∈ active Q
  case neg =>
    have := core.order
    simp [active] at hv
    omega
  by_contra! tiny
  let R := active Q \ insert v (Q.neighborFinset v)
  have sub : insert v (Q.neighborFinset v) ⊆ active Q :=
    insert_subset hv (fun z hz => active_of_adj ((Q.mem_neighborFinset _ _).mp hz))
  have size : R.card ≤ m := by
    unfold R
    rw [card_sdiff_of_subset sub,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree]
    omega
  have tri : ∃ T, T ⊆ R ∧ Q.IsNClique 3 T := by
    by_contra h
    apply core.no
    apply good_after_one core.four v (fun z => decide (Q.Adj v z))
    intro a b c av bv cv ab bc ca p q
    have e : Q.Adj v a ↔ Q.Adj v b := by simpa using p
    have f : Q.Adj v b ↔ Q.Adj v c := by simpa using q
    by_cases va : Q.Adj v a
    · exact triangle_miss core.four ab bc ca va (e.mp va) (f.mp (e.mp va))
    have vb := mt e.mpr va
    have vc := mt f.mpr vb
    refine h ⟨{a,b,c},?_,is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩⟩
    simp [R,insert_subset_iff,active_of_adj ca,active_of_adj ab,active_of_adj bc,av,bv,cv,va,vb,vc]
  obtain ⟨T,st,ht⟩ := tri
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp ht
  obtain ⟨e,r,right,ea,eb,ec⟩ := index_remainder large R size ht st
  obtain ⟨w,hw⟩ := initial_sound small (pullback_free core.four e) t ok
    (by change Q.Adj (e 0) (e 1); rwa [ea,eb])
    (by change Q.Adj (e 0) (e 2); rwa [ea,ec])
    (by change Q.Adj (e 1) (e 2); rwa [eb,ec])
  apply core.no
  refine good_of_oriented_remainder core.four R v (by simp [R]) ?_ ?_ e r right w hw
  · intro x hx adj
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr adj))
  · intro x y z hx hy hz xy yz zx
    by_contra! miss
    have near {i j} (ne : i ≠ v) (adj : Q.Adj j i) (out : i ∉ R) : Q.Adj v i := by
      by_contra h
      exact out (mem_sdiff.mpr ⟨active_of_adj adj,by simp [ne,h]⟩)
    exact triangle_miss core.four xy yz zx (near miss.1 zx hx)
      (near miss.2.1 xy hy) (near miss.2.2 yz hz)

#print axioms Critical.size_of_tree
end Erdos151.Order67.G11Core
