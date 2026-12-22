import Order67G11Star
import Order67G11RemovalStep

/-! Stars in the original graph. A spoke belongs to at least two
triangles exactly when it is the centre spoke. No star can lie in
the support of a critical subgraph. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {x y z : Fin n} {R : Finset (Fin n)}


def thick (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b

theorem thick_symm : thick G x y ↔ thick G y x := by
  unfold thick
  grind

def starAt (G : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  4 ≤ G.degree x - bareDegree G x ∧ ∃ z,
    (∀ y, G.Adj x y → (thick G x y ↔ y = z)) ∧
    ∀ y w, G.Adj x y → G.Adj x w → G.Adj y w → y = z ∨ w = z

noncomputable def stars (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (starAt G)

theorem mem_stars : x ∈ stars G ↔ starAt G x := by simp [stars]

theorem stars_of_shared (X : SharedRoot G x s)
    (big : 4 ≤ G.degree x - bareDegree G x)
    (star : X.I.card + 1 = G.degree x - bareDegree G x) :
    x ∈ stars G := by
  obtain ⟨v,hv,sub,_⟩ := star_centre G x X star
  have near : X.I ⊆ markedNbrs G x :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,X.selected y hy⟩
  have out : v ∉ X.I :=
    fun h => (mem_filter.mp (sub h)).2.1.ne rfl
  have eq : insert v X.I = markedNbrs G x :=
    eq_of_subset_of_card_le (insert_subset hv near) (by
      rw [card_insert_of_notMem out,← degree_sub_bare,star])
  have cover (y w : Fin n) (xy : G.Adj x y) (xw : G.Adj x w) (yw : G.Adj y w) :
      y = v ∨ w = v := by
    have bound (u a) (xu : G.Adj x u) (xa : G.Adj x a) (ua : G.Adj u a) (ne : u ≠ v) :
        u ∈ X.I := by
      have m : u ∈ markedNbrs G x :=
        mem_filter.mpr ⟨mem_univ _,xu,fun e => e.2 ⟨a,xa.symm,ua.symm⟩⟩
      rw [← eq] at m
      exact (mem_insert.mp m).resolve_left ne
    by_contra! bad
    have h := bound y w xy xw yw bad.1
    have j := bound w y xw xy yw.symm bad.2
    rw [X.image_eq] at h j
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    obtain ⟨l,hl,rfl⟩ := mem_map.mp j
    exact X.ind hi hl (fun e => yw.ne (congrArg X.e e)) (X.sub yw)
  refine mem_stars.mpr ⟨big,v,?_,cover⟩
  intro y xy
  constructor
  · rintro ⟨a,b,ne,xa,ya,xb,yb⟩
    have := cover y a xy xa ya
    have := cover y b xy xb yb
    grind
  rintro rfl
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < X.I.card by omega)
  exact ⟨a,b,ne,(X.selected a ha).1,(mem_filter.mp (sub ha)).2.1,
    (X.selected b hb).1,(mem_filter.mp (sub hb)).2.1⟩

theorem thick_split (hx : x ∈ stars G)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    thick G x y ↔ ¬thick G x z := by
  obtain ⟨_,w,eq,cover⟩ := mem_stars.mp hx
  rw [eq y xy,eq z xz]
  have := cover y z xy xz yz
  exact ⟨fun a b => yz.ne (a.trans b.symm),fun h => this.resolve_right h⟩

theorem stars_live_disjoint (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    Disjoint (stars G) (live G R) := by
  apply Finset.disjoint_left.mpr
  intro x hx hv
  obtain ⟨Q,c,_,av⟩ := mem_live.mp hv
  obtain ⟨_,z,eq,_⟩ := mem_stars.mp hx
  have sub : Q.neighborFinset x ⊆ {z} := by
    intro y hy
    have a := (Q.mem_neighborFinset _ _).mp hy
    obtain ⟨u,v,ne,xu,yu,xv,yv⟩ := c.triangles _ _ a
    exact mem_singleton.mpr ((eq y (c.sub a).1).mp
      ⟨u,v,ne,(c.sub xu).1,(c.sub yu).1,(c.sub xv).1,(c.sub yv).1⟩)
  have h := card_le_card sub
  rw [card_singleton,card_neighborFinset_eq_degree] at h
  have := c.positive x av
  omega

noncomputable def starWidth (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  ∑ x ∈ stars G, insideMarked G R x

theorem starWidth_erase (hx : x ∈ live G R) (sub : stars G ⊆ R) :
    starWidth G R + 8 ≤ starWidth G (R.erase x) + insideMarked G R x := by
  let M := markedGraph (labelOriginal G)
  have h (y) (hy : y ∈ stars G) : insideMarked G R y =
      insideMarked G (R.erase x) y + if M.Adj x y then 1 else 0 := by
    unfold insideMarked
    rw [card_filter,card_filter,← add_sum_erase _ _ (live_subset G R hx)]
    by_cases a : M.Adj x y
    · rw [if_pos a,if_pos a.symm,add_comm]
    · rw [if_neg a,if_neg (fun e => a e.symm),add_comm]
  have eq := sum_congr (rfl : stars G = stars G) h
  rw [sum_add_distrib,← card_filter] at eq
  have sep := stars_live_disjoint G R
  have count : insideMarked G (stars G) x + insideMarked G (live G R) x ≤ insideMarked G R x := by
    have t := insideMarked_mono G (union_subset sub (live_subset G R)) x
    unfold insideMarked at *
    rw [filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))] at t
    exact t
  have := live_degree hx
  unfold starWidth
  change _ = _ + insideMarked G (stars G) x at eq
  rw [eq]
  omega

#print axioms stars_of_shared
#print axioms starWidth_erase
end Erdos151.Order67.G11Core
