import order67_lean.master.PathRules

/-! A failed path prescription needs at least seventeen supported
vertices. Choose a pivot adjacent to its first endpoint but missing
its middle, then apply one of the two seven-slot certificates. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {w x y z : V}

private theorem pivot_exists (k : K4Free H) (ok : Colourable H)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z)
    (ne : x ≠ z) (no : ¬ Blue H (pathSet x y z)) :
    ∃ w, H.adj w x ∧ ¬ H.adj w y ∧ ¬ pathSet x y z w := by
  obtain ⟨c,g⟩ := ok
  apply Classical.byContradiction
  intro bad
  have star (i) (ix : H.adj i x) (ne : i ≠ y) : H.adj i y :=
    Classical.byContradiction fun miss => bad ⟨i,ix,miss,by
      rintro (rfl|rfl|rfl)
      · exact H.loopless _ ix
      · exact ne rfl
      · exact xz (H.symm ix)⟩
  let b := fun i => if i = y then c y z else !c y z
  let f : Paint := fun i j => if i = x then b j else if j = x then b i else c i j
  have sym (i j) : f i j = f j i := by
    by_cases a : i = x <;> by_cases d : j = x <;> simp [f,a,d,g.1 i j]
  have centre (i j) (xi : H.adj x i) (ij : H.adj i j) (jx : H.adj j x)
      (r : f x i = f i j) (s : f i j = f j x) : False := by
    have e : b i = b j := by rw [sym j x] at s; simpa [f] using r.trans s
    by_cases a : i = y <;> by_cases d : j = y
    · exact H.loopless _ (a.trans d.symm ▸ H.symm ij)
    · simp [b,a,d] at e
    · simp [b,a,d] at e
    exact k x y i j xy xi (H.symm jx) ⟨H.symm (star i (H.symm xi) a),ij,star j jx d⟩
  have good : Good H f := by
    refine ⟨sym,?_⟩
    rintro i j l ij jl li ⟨r,s⟩
    by_cases a : i = x
    · subst i; exact centre _ _ ij jl li r s
    by_cases d : j = x
    · subst j; exact centre _ _ jl li ij s (r.trans s).symm
    by_cases u : l = x
    · subst l; exact centre _ _ li ij jl (r.trans s).symm r
    exact g.2 i j l ij jl li (by simpa [f,a,d,u] using And.intro r s)
  have ny : y ≠ x := fun eq => H.loopless _ (eq ▸ xy)
  have nz : z ≠ x := ne.symm
  have equal : f x y = f y z := by simp [f,b,ny,nz]
  apply no
  apply (PathCore.blue_iff_red xy yz xz).mpr
  cases e : f y z
  · exact ⟨_,good,equal.trans e,e⟩
  refine ⟨fun i j => !f i j,⟨fun i j => congrArg Bool.not (sym i j),?_⟩,
    by simp [equal,e],by simp [e]⟩
  rintro i j l ij jl li ⟨r,s⟩
  exact good.2 _ _ _ ij jl li ⟨by simpa using r,by simpa using s⟩


theorem seven_place (k : K4Free H) (wx : H.adj w x) (wy : ¬ H.adj w y)
    (off : ¬ pathSet x y z w) (yz : H.adj y z) (xz : ¬ H.adj x z)
    (small : count (residual H w) ≤ 7) :
    RowPlacement H w x y z := by
  have ry : residual H w y :=
    ⟨⟨z,yz⟩,fun e => off (.inr (.inl e.symm)),wy⟩
  by_cases wz : H.adj w z
  · obtain ⟨h,r,nil⟩ := Heads.nohead k small ry
    exact r.placement k (by simp [stitch,wx,wy,wz,headCross,nil])
  have rz : residual H w z :=
    ⟨⟨y,H.symm yz⟩,fun e => off (.inr (.inr e.symm)),wz⟩
  obtain ⟨h,r,m⟩ := Heads.force k small ry rz yz
  have none : ¬∃ j, h y j ∧ H.adj j x :=
    fun ⟨j,q,e⟩ => xz (H.symm (r.unique y j z q m ▸ e))
  exact r.placement k (by simp [stitch,wx,wy,wz,headCross,headColour,m,none])

theorem path_sixteen (crit : Failure.Critical H (pathSet x y z))
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z) :
    17 ≤ order H := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨w,wx,wy,off⟩ := pivot_exists crit.four crit.colour xy yz xz ne crit.bad
  have supp : support H w := ⟨x,wx⟩
  have := crit.eight ⟨supp,off⟩
  have sz := residual_size supp
  have p := seven_place crit.four wx wy off yz xz (by omega)
  exact crit.bad (p.blue crit.four xy yz xz)

end Erdos151.Order67.Master
