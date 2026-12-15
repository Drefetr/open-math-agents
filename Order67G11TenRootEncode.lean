import Order67G11TenRootFrames
import Order67G11TenRootTests
import Order67G11ZeroPhysical

/-! Numbering the vertices of a projection. The free-triple and
repeated-support conditions are verified before calling any scan. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G11Core ZeroCover
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin 67)} {x u v w : Fin 67}
    {D B U : Finset (Fin 67)}

private theorem not_bare_reverse {a b : Fin 67} (nab : ¬ Bare G a b) : ¬ Bare G b a :=
  fun e => nab ⟨e.1.symm,fun ⟨c,ca,cb⟩ => e.2 ⟨c,cb,ca⟩⟩

theorem Projection.triple_support (V : Projection G x D B U) (R : Root G x)
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (free : ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w))
    (au : ¬ Bare G u v) (bu : ¬ Bare G u w) (cu : ¬ Bare G v w) :
    (G.Adj u v ∧ (∃ y ∈ D, u ∈ J G x y ∧ v ∈ J G x y)) ∨
    (G.Adj u w ∧ (∃ y ∈ D, u ∈ J G x y ∧ w ∈ J G x y)) ∨
    (G.Adj v w ∧ (∃ y ∈ D, v ∈ J G x y ∧ w ∈ J G x y)) := by
  have card : ({u,v,w} : Finset (Fin 67)).card = 3 := by simp [uv,uw,vw]
  have sub : ({u,v,w} : Finset (Fin 67)) ⊆ U := by simp [insert_subset_iff,hu,hv,hw]
  have tf : TriangleFree G {u,v,w} := by
    intro a ha b hb c hc tri
    have cl := G.is3Clique_triple_iff.mpr tri
    have eq : ({a,b,c} : Finset (Fin 67)) = {u,v,w} := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,ha,hb,hc]) (by rw [card,cl.card_eq])
    rw [eq] at cl
    exact free (G.is3Clique_triple_iff.mp cl)
  have marked : ∀ a ∈ ({u,v,w} : Finset (Fin 67)), ∀ b ∈ ({u,v,w} : Finset (Fin 67)), ¬ Bare G a b := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact fun h => h.1.ne rfl
    · exact au
    · exact bu
    · exact not_bare_reverse au
    · exact fun h => h.1.ne rfl
    · exact cu
    · exact not_bare_reverse bu
    · exact not_bare_reverse cu
    · exact fun h => h.1.ne rfl
  obtain ⟨y,hy,a,ha,b,hb,e,ay,by'⟩ :=
    V.triple R sub card ⟨tf,marked⟩
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (e.ne rfl).elim
  · exact .inl ⟨e,y,hy,ay,by'⟩
  · exact .inr (.inl ⟨e,y,hy,ay,by'⟩)
  · exact .inl ⟨e.symm,y,hy,by',ay⟩
  · exact (e.ne rfl).elim
  · exact .inr (.inr ⟨e,y,hy,ay,by'⟩)
  · exact .inr (.inl ⟨e.symm,y,hy,by',ay⟩)
  · exact .inr (.inr ⟨e.symm,y,hy,by',ay⟩)
  · exact (e.ne rfl).elim


noncomputable def encoded (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (D B : Finset (Fin 67)) (p : Fin n ↪ Fin 67) : Data n :=
  ⟨D, fun y i => decide (p i ∈ J G x y), projected G x B⟩

theorem supporting (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (D B : Finset (Fin 67)) (p : Fin n ↪ Fin 67) (i j : Fin n) :
    ((encoded G x D B p).supports (i,j)).Nonempty ↔
      ∃ a ∈ D, p i ∈ J G x a ∧ p j ∈ J G x a := by
  simp only [Finset.Nonempty,Data.supports_iff,encoded,decide_eq_true_eq]

private theorem nonbare {p : Fin n ↪ Fin 67} {i j : Fin n}
    (ok : allowed (drawn G p) i j = true) : ¬ Bare G (p i) (p j) := by
  intro e
  rw [allowed, (drawn_iff _ _ _ _).mpr e.1] at ok
  simp only [Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,drawn_iff] at ok
  obtain ⟨k,_,ik,jk⟩ := ok
  exact e.2 ⟨_,ik.symm,jk.symm⟩

private theorem tiny {p : Fin n ↪ Fin 67} {y : Fin 67} {U : List (Fin n)}
    (hy : y ∈ D) (sub : U ⊆ (encoded G x D B p).nodes y)
    (unique : ∀ e ∈ edges (drawn G p), within U e = true →
      ((encoded G x D B p).supports e).card ≤ 1)
    {a : Fin 67} (ha : a ∈ D.erase y)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U)
    (ij : G.Adj (p i) (p j)) (ai : p i ∈ J G x a) (aj : p j ∈ J G x a)
    (le : i < j) : False := by
  have edge : (i,j) ∈ edges (drawn G p) := by
    simp only [edges,Excess.pairs,List.mem_filter,List.mem_flatMap,List.mem_map,drawn_iff]
    exact ⟨⟨j,List.mem_finRange _,i,⟨List.mem_finRange _,decide_eq_true le⟩,rfl⟩,ij⟩
  have one := unique (i,j) edge (by simp [within,hi,hj])
  have two : 1 < ((encoded G x D B p).supports (i,j)).card := by
    refine one_lt_card.mpr ⟨a,?_,y,?_,(mem_erase.mp ha).1⟩
    · exact (Data.supports_iff _ _ _).mpr
        ⟨(mem_erase.mp ha).2,decide_eq_true ai,decide_eq_true aj⟩
    · exact (Data.supports_iff _ _ _).mpr
        ⟨hy,(Data.nodes_iff _ _ _).mp (sub hi),(Data.nodes_iff _ _ _).mp (sub hj)⟩
  exact Nat.not_lt_of_ge one two

theorem Projection.valid (V : Projection G x D B U) (R : Root G x)
    (p : Fin n ↪ Fin 67) (hz : ∀ i, p i ∈ U) :
    (encoded G x D B p).Valid (drawn G p) := by
  have mem {i y} (h : i ∈ (encoded G x D B p).nodes y) : p i ∈ J G x y :=
    of_decide_eq_true ((Data.nodes_iff _ _ _).mp h)
  constructor
  · intro y _
    change projected G x B y ≤ 3
    unfold projected
    omega
  · intro y _
    by_contra! tri
    simp only [Bool.not_eq_false,triangle,List.any_eq_true,Bool.and_eq_true,drawn_iff] at tri
    obtain ⟨i,hi,j,hj,ij,k,hk,ik,jk⟩ := tri
    exact free_J G x y R.h4 _ (mem hi) _ (mem hj) _ (mem hk) ⟨ij,ik,jk⟩
  · intro y hy U nodup sub unique
    by_contra! bad
    let T := U.toFinset.map p
    have subT : T ⊆ J G x y := by
      intro z h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem (sub (List.mem_toFinset.mp hi))
    have size : projected G x B y + 1 ≤ T.card := by
      rw [show T.card = U.length by simp [T,List.toFinset_card_of_nodup nodup]]
      exact bad
    obtain ⟨a,ha,u,hu,v,hv,uv,au,av⟩ := V.repeat_hit R hy (show T ⊆ _ by
      intro z h; obtain ⟨i,hi,rfl⟩ := mem_map.mp h; exact hz i) subT size
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    have ii := List.mem_toFinset.mp hi
    have jj := List.mem_toFinset.mp hj
    rcases lt_or_gt_of_ne (show i ≠ j from fun eq => uv.ne (congrArg p eq)) with lt | gt
    · exact tiny hy sub unique ha ii jj uv au av lt
    · exact tiny hy sub unique ha jj ii uv.symm av au gt
  · intro i j k h
    simp only [needs,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨ij,ik⟩,jk⟩,no⟩,a⟩,b⟩ := h
    have missing : ¬ G.Adj (p j) (p k) := fun e => by
      rw [(drawn_iff _ _ _ _).mpr e] at no
      contradiction
    have hit := V.triple_support R (hz i) (hz j) (hz k)
      (p.injective.ne ij) (p.injective.ne ik) (p.injective.ne jk)
      (fun tri => missing tri.2.2) (nonbare a) (nonbare b) (fun e => missing e.1)
    simp only [drawn_iff,supporting]
    exact hit.imp_right fun h => h.resolve_right fun e => missing e.1


#print axioms Projection.valid
end Erdos151.Order67.G11.PureAnchor.Ten
