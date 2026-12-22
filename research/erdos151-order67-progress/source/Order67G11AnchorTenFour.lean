import Order67G11PureAnchorSupport

/-! Any five vertices in a graph with no four-clique contain
four vertices inducing a triangle-free graph. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z a b c u v : Fin 67}

private theorem no_triangle_four {a b u v : Fin 67}
    (au : ¬ G.Adj a u) (bv : ¬ G.Adj b v) : TriangleFree G {a,b,u,v} := by
  rintro i hi j hj k hk ⟨ij,ik,jk⟩
  have part (w) (hw : w ∈ ({a,b,u,v} : Finset (Fin 67))) :
      w ∈ ({a,u} : Finset (Fin 67)) ∨ w ∈ ({b,v} : Finset (Fin 67)) := by
    simp only [mem_insert,mem_singleton] at hw ⊢
    tauto
  have inside {a b p q} (ne : ¬ G.Adj a b) (e : G.Adj p q)
      (p' : p ∈ ({a,b} : Finset (Fin 67))) (q' : q ∈ ({a,b} : Finset (Fin 67))) : False := by
    simp only [mem_insert,mem_singleton] at p' q'
    rcases p' with rfl|rfl <;> rcases q' with rfl|rfl
    · exact e.ne rfl
    · exact ne e
    · exact ne e.symm
    exact e.ne rfl
  rcases part i hi with p|p
  · exact inside bv jk ((part j hj).resolve_left (inside au ij p))
      ((part k hk).resolve_left (inside au ik p))
  exact inside au jk ((part j hj).resolve_right (inside bv ij p))
    ((part k hk).resolve_right (inside bv ik p))

private theorem miss_four (h4 : G.CliqueFree 4)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (u : Fin 67) :
    ∃ i ∈ ({a,b,c} : Finset (Fin 67)), ¬ G.Adj i u := by
  by_contra! all
  exact h4 _ ((G.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩).insert (a:=u)
    (fun i hi => (all i hi).symm))

theorem five_four (h4 : G.CliqueFree 4) {T : Finset (Fin 67)} (big : 5 ≤ T.card) :
    ∃ F ⊆ T, 4 ≤ F.card ∧ TriangleFree G F := by
  by_contra! bad
  have tri := bad T Subset.rfl (by omega)
  unfold TriangleFree at tri
  push Not at tri
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := tri
  let D : Finset (Fin 67) := {a,b,c}
  have ds : D ⊆ T := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have ne := ab.ne
  have ne' := ac.ne
  have ne'' := bc.ne
  have num : D.card = 3 := by simp [D,ne,ne',ne'']
  have rem := card_sdiff_add_card_eq_card ds
  obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp (show 1 < (T \ D).card by omega)
  obtain ⟨ut,ud⟩ := mem_sdiff.mp hu
  obtain ⟨vt,vd⟩ := mem_sdiff.mp hv
  obtain ⟨i,hi,iu⟩ := miss_four h4 ab ac bc u
  obtain ⟨j,hj,jv⟩ := miss_four h4 ab ac bc v
  have diff {k} (hk : k ∈ D) : k ≠ u ∧ k ≠ v :=
    ⟨fun eq => ud (eq ▸ hk),fun eq => vd (eq ▸ hk)⟩
  have force (k) (hk : k ∈ D) (ik : i ≠ k) : G.Adj k v := by
    by_contra kv
    obtain ⟨x1,x2⟩ := diff hi
    obtain ⟨x3,x4⟩ := diff hk
    exact bad {i,k,u,v} (insert_subset (ds hi) (insert_subset (ds hk)
      (insert_subset ut (singleton_subset_iff.mpr vt)))) (by simp [ik,x1,x2,x3,x4,uv])
      (no_triangle_four iu kv)
  have ij : i = j := Classical.byContradiction fun h => jv (force j hj h)
  have iv : ¬ G.Adj i v := ij.symm ▸ jv
  have fu (k) (hk : k ∈ D) (ik : i ≠ k) : G.Adj k u := by
    by_contra ku
    obtain ⟨x1,x2⟩ := diff hi
    obtain ⟨x3,x4⟩ := diff hk
    exact bad {k,i,u,v} (insert_subset (ds hk) (insert_subset (ds hi)
      (insert_subset ut (singleton_subset_iff.mpr vt)))) (by simp [ik.symm,x1,x2,x3,x4,uv])
      (no_triangle_four ku iv)
  have rest := card_erase_of_mem (show i ∈ D from hi)
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp (show 1 < (D.erase i).card by omega)
  obtain ⟨pi,pd⟩ := mem_erase.mp hp
  obtain ⟨qi,qd⟩ := mem_erase.mp hq
  have edge : G.Adj u v := by
    by_contra no
    obtain ⟨x1,x2⟩ := diff hi
    obtain ⟨x3,x4⟩ := diff pd
    have free : TriangleFree G {i,p,u,v} := by
      rintro l hl m hm n hn ⟨lm,ln,mn⟩
      have out (s t) (hs : s ∈ ({i,p,u,v} : Finset (Fin 67))) (ht : t ∈ ({i,p,u,v} : Finset (Fin 67)))
          (e : G.Adj s t) : s = p ∨ t = p := by
        simp only [mem_insert,mem_singleton] at hs ht
        rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact (e.ne rfl).elim |
            exact (iu e).elim | exact (iv e).elim | exact (no e).elim |
            exact (iu e.symm).elim | exact (iv e.symm).elim | exact (no e.symm).elim
      rcases out l m hl hm lm with lp|mp
      · exact (out m n hm hn mn).elim (fun mp => lm.ne (lp.trans mp.symm))
          (fun np => ln.ne (lp.trans np.symm))
      exact (out l n hl hn ln).elim (fun lp => lm.ne (lp.trans mp.symm))
        (fun np => mn.ne (mp.trans np.symm))
    exact bad _ (insert_subset (ds hi) (insert_subset (ds pd)
      (insert_subset ut (singleton_subset_iff.mpr vt)))) (by simp [pi.symm,x1,x2,x3,x4,uv]) free
  have adj := (G.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩).isClique pd qd pq
  apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨adj,fu _ pd pi.symm,fu _ qd qi.symm⟩).insert
    (a:=v) ?_)
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact (force _ pd pi.symm).symm
  · exact (force _ qd qi.symm).symm
  exact edge.symm

#print axioms five_four
end Erdos151.Order67.G11.PureAnchor.Ten
