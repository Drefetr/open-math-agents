import Order67Generalisation11CoreOrderFourteen

/-! A pair of nonadjacent exceptions may share a palette label. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

theorem colourable_of_triangle_and_merged_pair {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    (a b c : Fin n) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (D : Finset (Fin n)) (hD : D.card≤3)
    (u v : Fin n) (hu : u∈D) (hv : v∈D) (hne : u≠v) (miss : ¬G.Adj u v)
    (covered : ∀ x, 0<G.degree x → x∉D →
      (G.Adj a x ∧ G.Adj b x) ∨ (G.Adj a x ∧ G.Adj c x) ∨ (G.Adj b x ∧ G.Adj c x)) :
    ∃ co, GoodEdgeColoring G co := by
  classical
  let R := D.erase v
  have size : R.card≤2 := by rw [show R=D.erase v from rfl,card_erase_of_mem hv]; omega
  let q (x : D) : R := if e : x.val=v then ⟨u,mem_erase.mpr ⟨hne,hu⟩⟩
    else ⟨x.val,mem_erase.mpr ⟨e,x.property⟩⟩
  let label : R ↪ Fin 2 := (Fintype.equivFinOfCardEq (by simp : Fintype.card R = R.card)).toEmbedding.trans (Fin.castLEEmb size)
  let name (x : D) := label (q x)
  let f (x : Fin n) : Fin 5 := if hx : x∈D then ⟨3+(name ⟨x,hx⟩).val,by have h := (name ⟨x,hx⟩).isLt; omega⟩
    else if G.Adj a x ∧ G.Adj b x then 0 else if G.Adj a x ∧ G.Adj c x then 1 else 2
  apply good_of_proper_five f
  intro x y hxy eq
  have exy := congrArg Fin.val eq
  have hxpos : 0<G.degree x := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y,(G.mem_neighborFinset _ _).mpr hxy⟩
  have hypos : 0<G.degree y := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  by_cases hx : x∈D <;> by_cases hy : y∈D
  · simp only [f,dif_pos hx,dif_pos hy,Nat.add_left_cancel_iff] at exy
    have e := congrArg Subtype.val (label.injective (show name ⟨x,hx⟩=name ⟨y,hy⟩ from Fin.ext exy))
    by_cases xv : x=v <;> by_cases yv : y=v <;> simp only [q,xv,yv,dif_pos,dif_neg] at e
    · exact hxy.ne (xv.trans yv.symm)
    · have uy : u=y := e
      exact miss (by rw [uy,←xv]; exact hxy.symm)
    · have xu : x=u := e
      exact miss (by rw [←xu,←yv]; exact hxy)
    · exact hxy.ne e
  · simp only [f,dif_pos hx,dif_neg hy] at exy
    split_ifs at exy <;> simp at exy <;> omega
  · simp only [f,dif_neg hx,dif_pos hy] at exy
    split_ifs at exy <;> simp at exy <;> omega
  · have hX := covered x hxpos hx
    have hY := covered y hypos hy
    have z0 (t : Fin n) (ht : t∉D) (h : G.Adj a t ∧ G.Adj b t) : f t=0 := by
      dsimp only [f]
      rw [dif_neg ht,if_pos h]
    have z1 (t : Fin n) (ht : t∉D) (ab : ¬(G.Adj a t ∧ G.Adj b t)) (ac : G.Adj a t ∧ G.Adj c t) : f t=1 := by
      dsimp only [f]
      rw [dif_neg ht,if_neg ab,if_pos ac]
    have z2 (t : Fin n) (ht : t∉D) (ab : ¬(G.Adj a t ∧ G.Adj b t)) (ac : ¬(G.Adj a t ∧ G.Adj c t)) : f t=2 := by
      dsimp only [f]
      rw [dif_neg ht,if_neg ab,if_neg ac]
    by_cases abx : G.Adj a x ∧ G.Adj b x
    · by_cases aby : G.Adj a y ∧ G.Adj b y
      · exact no_adj_on_common_pair hG hab abx.1 abx.2 aby.1 aby.2 hxy
      · by_cases acy : G.Adj a y ∧ G.Adj c y
        · rw [z0 x hx abx,z1 y hy aby acy] at eq
          exact (by decide : (0 : Fin 5) ≠ 1) eq
        · rw [z0 x hx abx,z2 y hy aby acy] at eq
          exact (by decide : (0 : Fin 5) ≠ 2) eq
    · by_cases aby : G.Adj a y ∧ G.Adj b y
      · by_cases acx : G.Adj a x ∧ G.Adj c x
        · rw [z1 x hx abx acx,z0 y hy aby] at eq
          exact (by decide : (1 : Fin 5) ≠ 0) eq
        · rw [z2 x hx abx acx,z0 y hy aby] at eq
          exact (by decide : (2 : Fin 5) ≠ 0) eq
      · by_cases acx : G.Adj a x ∧ G.Adj c x
        · by_cases acy : G.Adj a y ∧ G.Adj c y
          · exact no_adj_on_common_pair hG hac acx.1 acx.2 acy.1 acy.2 hxy
          · rw [z1 x hx abx acx,z2 y hy aby acy] at eq
            exact (by decide : (1 : Fin 5) ≠ 2) eq
        · by_cases acy : G.Adj a y ∧ G.Adj c y
          · rw [z2 x hx abx acx,z1 y hy aby acy] at eq
            exact (by decide : (2 : Fin 5) ≠ 1) eq
          · have bcx := (hX.resolve_left abx).resolve_left acx
            have bcy := (hY.resolve_left aby).resolve_left acy
            exact no_adj_on_common_pair hG hbc bcx.1 bcx.2 bcy.1 bcy.2 hxy

private theorem core_sum_row {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (∑ x ∈ active G, if G.Adj a x then 1 else 0) = G.degree a := by
  classical
  have h : (active G).filter (G.Adj a) = G.neighborFinset a := by
    ext x
    simp only [mem_filter,G.mem_neighborFinset,and_iff_right_iff_imp]
    exact active_of_adj
  rw [←card_filter,h,G.card_neighborFinset_eq_degree]

theorem link_misses_form_clique {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hR : ¬ ∃ co, GoodEdgeColoring G co) (h8 : ∀ v, 0<G.degree v → 8≤G.degree v)
    (small : (active G).card≤14) (a b c : Fin n) (ha : 9≤G.degree a)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (u v : Fin n) (au : G.Adj a u) (av : G.Adj a v) (ne : u≠v)
    (bu : ¬G.Adj b u) (cu : ¬G.Adj c u) (bv : ¬G.Adj b v) (cv : ¬G.Adj c v) : G.Adj u v := by
  classical
  by_contra miss
  have hdeg (v : Fin n) (hm : v∈active G) := h8 v (mem_filter.mp hm).2
  have hb := hdeg b (active_of_adj hab)
  have hc := hdeg c (active_of_adj hac)
  let hit (v x : Fin n) : Nat := if G.Adj v x then 1 else 0
  let k (x : Fin n) := hit a x+hit b x+hit c x
  have forb (x : Fin n) (ax : G.Adj a x) (bx : G.Adj b x) : ¬G.Adj c x :=
    no_adj_on_common_pair hG hab hac hbc ax bx
  have total : (∑ x ∈ active G,k x)=G.degree a+G.degree b+G.degree c := by
    simp only [k,hit,sum_add_distrib,core_sum_row]
  let D := (active G).filter fun x => k x≤1
  have point (x : Fin n) : k x + (if k x≤1 then 1 else 0) ≤ 2 := by
    by_cases ax : G.Adj a x <;> by_cases bx : G.Adj b x <;> by_cases cx : G.Adj c x <;>
      first | exact False.elim (forb x ax bx cx) | simp [k,hit,ax,bx,cx]
  have bound := sum_le_sum (s:=active G) (fun x _ => point x)
  have hd : D.card ≤ 3 := by
    simp only [sum_add_distrib,total,←card_filter,sum_const,smul_eq_mul] at bound
    change ((active G).filter fun x => k x ≤ 1).card ≤ 3
    omega
  apply hR
  have hu : u∈D := mem_filter.mpr ⟨active_of_adj au,by simp [k,hit,au,bu,cu]⟩
  have hv : v∈D := mem_filter.mpr ⟨active_of_adj av,by simp [k,hit,av,bv,cv]⟩
  apply colourable_of_triangle_and_merged_pair hG a b c hab hac hbc D hd u v hu hv ne miss
  intro x pos hx
  have hm : x∈active G := mem_filter.mpr ⟨mem_univ _,pos⟩
  have hk : ¬ k x≤1 := fun h => hx (mem_filter.mpr ⟨hm,h⟩)
  by_cases ax : G.Adj a x <;> by_cases bx : G.Adj b x <;> by_cases cx : G.Adj c x <;>
    simp [ax,bx,cx] <;> simp [k,hit,ax,bx,cx] at hk


#print axioms colourable_of_triangle_and_merged_pair
#print axioms link_misses_form_clique
end Erdos151.Order67.G11Core
