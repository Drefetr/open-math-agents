import Order67G11ActiveFourForced
import Order67G11ActiveFourBridge
import Order67G11LivePool
import Order67G11RootSums

/-! Transport the degree-four witnesses in a saturated, eight-vertex
root link back to the same critical subgraph. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds G11 G12
open scoped Classical

variable {n s : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

theorem Critical.degree_four_pair (core : Critical G Q) (hv : v ∈ active Q)
    (X : SharedRoot G v s) (h : G.degree v - bareDegree G v = 8) (k : X.I.card = 4) :
    ∃ x y : Q.neighborSet v, x ≠ y ∧
      4 ≤ (Q.induce (Q.neighborSet v)).degree x ∧ 4 ≤ (Q.induce (Q.neighborSet v)).degree y := by
  have q8 : Q.degree v = 8 := le_antisymm ((core.degree_le v).trans_eq h) (core.positive _ hv)
  have eq : Q.neighborFinset v = markedNbrs G v := by
    apply eq_of_subset_of_card_le
    · exact fun _ hy => mem_filter.mpr ⟨mem_univ _,core.sub ((Q.mem_neighborFinset _ _).mp hy)⟩
    rw [card_neighborFinset_eq_degree,q8,← degree_sub_bare,h]
  let W := Fin (markedDegree (labelOriginal G) v)
  have size : Fintype.card W = 8 := (Fintype.card_fin _).trans ((marked_degree_eq G v).trans h)
  let f : W → Q.neighborSet v := fun i => ⟨X.e i,(Q.mem_neighborFinset _ _).mp (by
    rw [eq]; exact mem_filter.mpr ⟨mem_univ _,(X.row _).mpr ⟨i,rfl⟩⟩)⟩
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := (X.row z.val).mp (core.sub z.property)
    exact ⟨i,Subtype.ext hi⟩
  let L := Q.comap X.e
  let J := Q.induce (Q.neighborSet v)
  let g : L ≃g J := {
    toEquiv := Equiv.ofBijective f ⟨fun _ _ e => X.e.injective (congrArg Subtype.val e),onto⟩
    map_rel_iff' := Iff.rfl }
  have bad : ¬DegreeEight.NearBipartite L := by
    rintro ⟨c,a,b,p⟩
    apply core.not_near hv
    refine ⟨fun i => c (g.symm i),g a,g b,?_⟩
    intro x y xy same
    have e := p _ _ (g.symm.map_adj_iff.mpr xy) same
    rcases e with ⟨u,t⟩|⟨u,t⟩
    · exact Or.inl ⟨by rw [← u,g.apply_symm_apply],by rw [← t,g.apply_symm_apply]⟩
    · exact Or.inr ⟨by rw [← u,g.apply_symm_apply],by rw [← t,g.apply_symm_apply]⟩
  have two (a : W) : ∃ b c, b ≠ c ∧ L.Adj a b ∧ L.Adj a c := by
    obtain ⟨b,c,ne,vb,ab,vc,ac⟩ := core.triangles _ _ (f a).property
    obtain ⟨i,hi⟩ := (X.row b).mp (core.sub vb)
    obtain ⟨j,hj⟩ := (X.row c).mp (core.sub vc)
    refine ⟨i,j,fun e => ne (hi.symm.trans ((congrArg X.e e).trans hj)),?_,?_⟩
    · change Q.Adj (X.e a) (X.e i)
      rw [hi]; exact ab
    · change Q.Adj (X.e a) (X.e j)
      rw [hj]; exact ac
  have ind : X.A.card = 4 := by rw [X.image_eq,card_map] at k; exact k
  have sub : L ≤ X.F := fun _ _ a => X.sub (core.sub a).1
  obtain ⟨x,y,ne,dx,dy⟩ := forced_four size X.tri
    (diameter_two_of_maximal X.tri X.sat) X.ind X.mx ind sub bad two
  exact ⟨g x,g y,fun e => ne (g.injective e),(g.degree_eq x).symm ▸ dx,(g.degree_eq y).symm ▸ dy⟩

theorem Critical.two_high_neighbours (core : Critical G Q) (hv : v ∈ active Q)
    (X : SharedRoot G v s) (h : G.degree v - bareDegree G v = 8) (k : X.I.card = 4) :
    ∃ y z, y ≠ z ∧ Q.Adj v y ∧ Q.Adj v z ∧
      9 ≤ G.degree y - bareDegree G y ∧ 9 ≤ G.degree z - bareDegree G z := by
  obtain ⟨x,y,ne,dx,dy⟩ := core.degree_four_pair hv X h k
  have q8 : Q.degree v = 8 := le_antisymm ((core.degree_le v).trans_eq h) (core.positive _ hv)
  exact ⟨x.val,y.val,fun e => ne (Subtype.ext e),x.property,y.property,
    core.link_heavy q8 x dx,core.link_heavy q8 y dy⟩

theorem live_four_mass (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s) :
    2*((live G univ).filter (fun v => G.degree v - bareDegree G v = 8 ∧ (X v).I.card = 4)).card ≤
      poolMass G := by
  let A := (live G univ).filter fun v => G.degree v - bareDegree G v = 8 ∧ (X v).I.card = 4
  let B := (live G univ).filter fun v => 9 ≤ G.degree v - bareDegree G v
  have pay (v) (hv : v ∈ A) : 2 ≤ insideMarked G B v := by
    obtain ⟨m,h,k⟩ := mem_filter.mp hv
    obtain ⟨Q,core,sub,av⟩ := mem_live.mp m
    obtain ⟨y,z,ne,vy,vz,hy,hz⟩ := core.two_high_neighbours av (X v) h k
    have b (w) (vw : Q.Adj v w) (hw : 9 ≤ G.degree w - bareDegree G w) :
        w ∈ B.filter ((markedGraph (labelOriginal G)).Adj v) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨core.live sub (active_of_adj vw),hw⟩,core.sub vw⟩
    exact one_lt_card.mpr ⟨y,b _ vy hy,z,b _ vz hz,ne⟩
  have bound (v) (_ : v ∈ B) : insideMarked G A v ≤ G.degree v - bareDegree G v := by
    rw [← insideMarked_univ]
    exact insideMarked_mono G (subset_univ A) v
  have h := sum_le_sum pay
  rw [insideMarked_cross,sum_const,smul_eq_mul,mul_comm] at h
  unfold poolMass
  rw [← sum_filter]
  exact h.trans (sum_le_sum bound)

#print axioms Critical.two_high_neighbours
#print axioms live_four_mass
end Erdos151.Order67.G11Core
