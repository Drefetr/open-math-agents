import Order67G11TriangleSevenPairs

/-! Partition the eight low vertices as two isolated edges and a square.
Each of the three components has two choices of independent side. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}


theorem nb_ind (tri : G.CliqueFree 3) : G.IsIndepSet (nb G W x) := by
  intro y hy z hz _ yz
  exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_nb.mp hy).2,(mem_nb.mp hz).2,yz⟩)

variable (R : Child G W)
include R

theorem pair_only (hx : x ∈ P G W) (hy : y ∈ P G W) (xy : G.Adj x y)
    {z} (hz : z ∈ P G W) (xz : G.Adj x z) : z = y := by
  have one : (nb G (P G W) x).card = 1 := (paired R hx).1
  have eq : ({y} : Finset (Fin n)) = nb G (P G W) x := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_nb.mpr ⟨hy,xy⟩)) (by rw [one,card_singleton])
  exact mem_singleton.mp (eq.symm ▸ (mem_nb.mpr ⟨hz,xz⟩ : z ∈ nb G (P G W) x))

theorem two_pairs :
    ∃ X Y : Bool → Fin n, (∀ a, X a ∈ P G W) ∧ (∀ b, Y b ∈ P G W) ∧
      G.Adj (X false) (X true) ∧ G.Adj (Y false) (Y true) ∧
      ∀ a b, X a ≠ Y b ∧ ¬G.Adj (X a) (Y b) := by
  have p := (count_pairs R).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P G W).card by omega)
  obtain ⟨y,hy,xy⟩ := dg_pos.mp (show 0 < dg G (P G W) x by rw [(paired R hx).1]; decide)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P G W \ {x,y}).card by
    rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)),p]
    simp [xy.ne])
  rw [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
  obtain ⟨w,hw,zw⟩ := dg_pos.mp (show 0 < dg G (P G W) z by rw [(paired R hz.1).1]; decide)
  have miss {u} (hu : u ∈ P G W) (ux : u ≠ x) (uy : u ≠ y) :
      (x ≠ u ∧ ¬G.Adj x u) ∧ (y ≠ u ∧ ¬G.Adj y u) :=
    ⟨⟨ux.symm,fun e => uy (pair_only R hx hy xy hu e)⟩,
      ⟨uy.symm,fun e => ux (pair_only R hy hx xy.symm hu e)⟩⟩
  have zz := miss hz.1 hz.2.1 hz.2.2
  have ww := miss hw (by rintro rfl; exact zz.1.2 zw.symm) (by rintro rfl; exact zz.2.2 zw.symm)
  refine ⟨(fun b => if b then y else x),(fun b => if b then w else z),
    ?_,?_,xy,zw,?_⟩
  · rintro (_|_) <;> assumption
  · rintro (_|_) <;> first | exact hz.1 | exact hw
  · rintro (_|_) (_|_)
    exact zz.1
    exact ww.1
    exact zz.2
    exact ww.2

theorem square_degree (hx : x ∈ C G W) :
    dg G (C G W) x = 2 ∧ dg G (H G W) x = 1 := by
  have dx := (other R hx).1
  obtain ⟨y,hy,xy⟩ := dg_pos.mp (show 0 < dg G (C G W) x by omega)
  have dy := (other R hy).1
  have a := adj_bound (W := C G W) R.tri xy
  have e := (count_pairs R).2
  have d := (mem_cls.mp (c_sub hx)).2
  have f : dg G W x = dg G (L G W) x + dg G (H G W) x := dg_decompose cls_sub
  have g : dg G (L G W) x = dg G (P G W) x + dg G (C G W) x := dg_decompose p_sub
  have b : dg G (P G W) x = 0 := by
    by_contra h
    obtain ⟨z,hz,xz⟩ := dg_pos.mp (Nat.pos_of_ne_zero h)
    exact (mem_sdiff.mp hx).2 (mates R hz (c_sub hx) xz.symm)
  omega

theorem square_sides :
    ∃ Z : Bool → Finset (Fin n),
      (∀ c, Z c ⊆ C G W ∧ (Z c).card = 2 ∧ G.IsIndepSet (Z c)) ∧
      ∀ u ∈ Z false, ∀ v ∈ Z true, G.Adj u v := by
  have c := (count_pairs R).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C G W).card by omega)
  obtain ⟨y,hy,xy⟩ := dg_pos.mp (show 0 < dg G (C G W) x by rw [(square_degree R hx).1]; decide)
  refine ⟨fun b => if b then nb G (C G W) y else nb G (C G W) x,?_,?_⟩
  · rintro (_|_)
    · exact ⟨sub_nb,(square_degree R hx).1,nb_ind R.tri⟩
    · exact ⟨sub_nb,(square_degree R hy).1,nb_ind R.tri⟩
  intro u hu v hv
  change u ∈ nb G (C G W) x at hu
  change v ∈ nb G (C G W) y at hv
  have eq : nb G (C G W) u = C G W \ nb G (C G W) x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_sdiff.mpr ⟨sub_nb hz,fun ht => disjoint_left.mp (adj_disj R.tri (mem_nb.mp hu).2) ht hz⟩
    · rw [card_sdiff_of_subset sub_nb,c]
      change 4 - dg G (C G W) x ≤ dg G (C G W) u
      rw [(square_degree R hx).1,(square_degree R (sub_nb hu)).1]
  have vm : v ∈ nb G (C G W) u := by
    rw [eq]
    exact mem_sdiff.mpr ⟨sub_nb hv,fun h => disjoint_left.mp (adj_disj R.tri xy) h hv⟩
  exact (mem_nb.mp vm).2

theorem high_arcs : arcs G (H G W) (H G W) = 46 := by
  have a := arcs_split (G := G) (A := L G W) (W := W) cls_sub
  have b : arcs G (L G W) W = 24 := by
    unfold arcs
    rw [sum_congr rfl (fun i hi => (mem_cls.mp hi).2),sum_const,smul_eq_mul,(counts22 R).2.1]
  have e : arcs G (L G W) W = arcs G (L G W) (L G W) + arcs G (L G W) (H G W) := by
    unfold arcs
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => dg_decompose cls_sub)
  have l : arcs G (L G W) (H G W) = 12 := by
    have dis : Disjoint (P G W) (C G W) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have ex := arcs_union (G := G) (W := H G W) dis
    rw [C,union_sdiff_of_subset p_sub] at ex
    rw [ex]
    change arcs G (P G W) (H G W) + arcs G (C G W) (H G W) = 12
    unfold arcs
    rw [sum_congr (rfl : P G W = P G W) (fun i hi => (paired R hi).2),
      sum_congr (rfl : C G W = C G W) (fun i hi => (square_degree R hi).2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,(count_pairs R).1,(count_pairs R).2]
  change arcs G W W + _ = _ + arcs G (H G W) (H G W) at a
  rw [R.sum] at a
  omega

#print axioms high_arcs

end Erdos151.Order67.G11.TriangleSeven
