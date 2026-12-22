import Order67G11ZeroApply
import Order67G11PureWedge
import Order67G11CoreExcessSound

/-! Apply the local checker to the graph induced on the zero-contact
outsiders. A repeated edge is counted using two *different* anchors. -/
namespace Erdos151.Order67.G11.ZeroCover
open Finset SimpleGraph G11Core PureAnchor
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin 67)} {x : Fin 67}

noncomputable def drawn (G : SimpleGraph (Fin 67)) (p : Fin n ↪ Fin 67) : Link n :=
  Excess.rel (G.comap p)

theorem drawn_iff (G : SimpleGraph (Fin 67)) (p : Fin n ↪ Fin 67) (i j : Fin n) :
    drawn G p i j = true ↔ G.Adj (p i) (p j) := by
  unfold drawn Excess.rel
  exact decide_eq_true_iff

noncomputable def physical (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (p : Fin n ↪ Fin 67) : Data n :=
  ⟨S G x, fun y i => decide (p i ∈ J G x y), m G x⟩

theorem supporting (G : SimpleGraph (Fin 67)) (x : Fin 67)
    (p : Fin n ↪ Fin 67) (i j : Fin n) :
    ((physical G x p).supports (i,j)).Nonempty ↔
      ∃ a ∈ S G x, p i ∈ J G x a ∧ p j ∈ J G x a := by
  simp only [Finset.Nonempty,Data.supports_iff,physical,decide_eq_true_eq]

private theorem nonbare {p : Fin n ↪ Fin 67} {i j : Fin n}
    (ok : allowed (drawn G p) i j = true) : ¬ Bare G (p i) (p j) := by
  intro e
  rw [allowed, (drawn_iff _ _ _ _).mpr e.1] at ok
  simp only [Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,drawn_iff] at ok
  obtain ⟨k,_,ik,jk⟩ := ok
  exact e.2 ⟨_,ik.symm,jk.symm⟩

private theorem tiny {p : Fin n ↪ Fin 67} {y : Fin 67} {U : List (Fin n)}
    (hy : y ∈ S G x) (sub : U ⊆ (physical G x p).nodes y)
    (unique : ∀ e ∈ edges (drawn G p), within U e = true →
      ((physical G x p).supports e).card ≤ 1)
    {a : Fin 67} (ha : a ∈ (S G x).erase y)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U)
    (ij : G.Adj (p i) (p j)) (ai : p i ∈ J G x a) (aj : p j ∈ J G x a)
    (le : i < j) : False := by
  have edge : (i,j) ∈ edges (drawn G p) := by
    simp only [edges,Excess.pairs,List.mem_filter,List.mem_flatMap,List.mem_map,drawn_iff]
    exact ⟨⟨j,List.mem_finRange _,i,⟨List.mem_finRange _,decide_eq_true le⟩,rfl⟩,ij⟩
  have one := unique (i,j) edge (by simp [within,hi,hj])
  have two : 1 < ((physical G x p).supports (i,j)).card := by
    refine one_lt_card.mpr ⟨a,?_,y,?_,(mem_erase.mp ha).1⟩
    · exact (Data.supports_iff _ _ _).mpr
        ⟨(mem_erase.mp ha).2,decide_eq_true ai,decide_eq_true aj⟩
    · exact (Data.supports_iff _ _ _).mpr
        ⟨hy,(Data.nodes_iff _ _ _).mp (sub hi),(Data.nodes_iff _ _ _).mp (sub hj)⟩
  exact Nat.not_lt_of_ge one two

theorem valid (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (p : Fin n ↪ Fin 67) (hz : ∀ i, p i ∈ Z G x) :
    (physical G x p).Valid (drawn G p) := by
  have mem {i y} (h : i ∈ (physical G x p).nodes y) : p i ∈ J G x y :=
    of_decide_eq_true ((Data.nodes_iff _ _ _).mp h)
  constructor
  · intro y _
    change m G x y ≤ 3
    unfold m r
    omega
  · intro y _
    by_contra! tri
    simp only [Bool.not_eq_false,triangle,List.any_eq_true,Bool.and_eq_true,drawn_iff] at tri
    obtain ⟨i,hi,j,hj,ij,k,hk,ik,jk⟩ := tri
    exact free_J G x y h4 _ (mem hi) _ (mem hj) _ (mem hk) ⟨ij,ik,jk⟩
  · intro y hy U nodup sub unique
    by_contra! bad
    let T := U.toFinset.map p
    have subT : T ⊆ J G x y := by
      intro z h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem (sub (List.mem_toFinset.mp hi))
    have size : m G x y + 1 ≤ T.card := by
      rw [show T.card = U.length by simp [T,List.toFinset_card_of_nodup nodup]]
      exact bad
    obtain ⟨a,ha,u,hu,v,hv,uv,au,av⟩ := support_J h4 pure cap hy subT size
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
    have hit := Small.triple_support pure cap d (hz i) (hz j) (hz k)
      (p.injective.ne ij) (p.injective.ne ik) (p.injective.ne jk)
      (fun tri => missing tri.2.2) (nonbare a) (nonbare b) (fun e => missing e.1)
    simp only [drawn_iff,supporting]
    exact hit.imp_right fun h => h.resolve_right fun e => missing e.1

#print axioms valid
end Erdos151.Order67.G11.ZeroCover
