import order67_lean.pathrank.Restoration

/-! Spend one additional homogeneous row equating the two path
coordinates. After extending the signs, these edges have a common
colour. A global interchange then respects the prescribed blue path. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q H : Host} {v x y z : V}

private theorem same_path (p : PathCore Q H v x y z) {c : Paint}
    (g : Good H c) (same : c x y = c y z) : False := by
  have uniform (i j) (hi : pathSet x y z i) (hj : pathSet x y z j) (e : H.adj i j) :
      c i j = c x y := by
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · exact (H.loopless _ e).elim
    · rfl
    · exact (p.xz e).elim
    · exact g.1 _ _
    · exact (H.loopless _ e).elim
    · exact same.symm
    · exact (p.xz (H.symm e)).elim
    · exact (g.1 _ _).trans same.symm
    exact (H.loopless _ e).elim
  apply p.fails
  cases h : c x y
  · have flip : Good H (fun i j => !(c i j)) := by
      refine ⟨fun i j => congrArg Bool.not (g.1 i j),?_⟩
      intro i j l ij jl li bad
      exact g.2 i j l ij jl li (by simpa using bad)
    exact ⟨_,flip,fun i j hi hj e => by simp [uniform i j hi hj e,h]⟩
  exact ⟨_,g,fun i j hi hj e => (uniform i j hi hj e).trans h⟩

theorem folded22 (p : PathCore Q H v x y z) (k : K4Free Q) :
    edges H ≤ triangles H + 1 := by
  apply Int.le_of_not_gt
  intro fail
  let rows := none :: (triangleList H).map some
  let eq : Option Index3 → Exterior41.Vector → Int
    | none => fun f => value f x y - value f y z
    | some i => equation i
  have linear : ∀ i, homogeneous (eq i) := by
    rintro (_|i)
    · intro a b f g
      simp only [eq,value,combine,Int.mul_sub,Int.mul_add]
      omega
    exact equation_linear i
  have more : (rows.length : Int) < dimension (edgeMask H) := by
    rw [edge_total] at fail
    simp only [rows,List.length_cons,List.length_map,Int.natCast_add,Int.natCast_one,list_size]
    exact fail
  obtain ⟨f,hf,⟨u,w,ne⟩,sol⟩ := kernel rows (edgeMask H) eq linear more
  have join : value f x y - value f y z = 0 := sol none (List.mem_cons_self ..)
  have solution : ∀ i ∈ triangleList H, equation i f = 0 := by
    intro i hi
    exact sol (some i) (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
  have uw : edgeMask H u w := Classical.byContradiction fun no => ne (hf u w no)
  have wu : f w u = 0 := hf _ _ (fun h => Nat.lt_irrefl _ (Nat.lt_trans uw.2 h.2))
  let s := fun i j => encode (value f i j)
  have symm : SymmetricSign s := fun i j => by simp only [s,value,Int.add_comm]
  have mixed : Mixed H s := by
    intro i j l t
    have := all_triangles solution t
    simp only [Has,s,negative,positive]
    omega
  have proper : ¬ Sub H (unsigned H s symm) := by
    intro rev
    have zero : s u w = none := (rev uw.1).2
    by_cases lt : f u w < 0
    · have h : s u w = some false := (negative _).mpr (by unfold value; omega)
      rw [zero] at h
      cases h
    have h : s u w = some true := (positive _).mpr (by unfold value; omega)
    rw [zero] at h
    cases h
  obtain ⟨c,g,b⟩ := (p.critical k).minimal (unsigned H s symm) (fun _ _ e => e.1) proper
  apply same_path p (extend_good symm mixed g)
  have same : s x y = s y z := congrArg encode (show value f x y = value f y z by omega)
  unfold extend
  cases zxy : s x y with
  | some b => simp [← same,zxy]
  | none =>
    have zyz := same.symm.trans zxy
    have left := b x y (.inl rfl) (.inr (.inl rfl)) ⟨p.xy,zxy⟩
    have right := b y z (.inr (.inl rfl)) (.inr (.inr rfl)) ⟨p.yz,zyz⟩
    rw [zyz,left,right]

end Erdos151.Order67.Master
