import Order67G11LeafCount

/-! Add the comparison counts over the retained graph. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n}


variable (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

theorem surviving_count (sub : quiet G ⊆ R) :
    (keptLeaves G R).card = (surviving G (Function.Embedding.subtype (· ∈ R))).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  have d (x : R) : insideMarked G R x.val = ((nonbareGraph G e).neighborFinset x).card := by
    let M := markedGraph (labelOriginal G)
    have a (y : R) : M.Adj x.val y.val ↔ (nonbareGraph G e).Adj x y := by
      rw [show M = nonbareGraph G (Function.Embedding.refl _) from marked_original_eq_nonbare G]
      rfl
    have eq : ((nonbareGraph G e).neighborFinset x).map e = R.filter (M.Adj x.val) := by
      ext y
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨z.property,(a z).mpr ((mem_neighborFinset _ _ _).mp hz)⟩
      intro h
      obtain ⟨hy,hm⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨y,hy⟩,(mem_neighborFinset _ _ _).mpr ((a _).mp hm),rfl⟩
    exact (congrArg card eq).symm.trans (card_map e)
  suffices h : (surviving G e).map e = keptLeaves G R from
    (congrArg card h).symm.trans (card_map e)
  ext y
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    obtain ⟨hl,hi⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hl,hi.trans_eq (d z).symm⟩
  intro h
  obtain ⟨hl,hi⟩ := mem_filter.mp h
  let z : R := ⟨y,sub (mem_union_right _ hl)⟩
  exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hl,hi.trans_eq (d z)⟩,rfl⟩

theorem leaf_count (c : R → R → Bool) (sym : ∀ a b, c a b = c b a)
    (sub : quiet G ⊆ R) (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c) :
    let e := Function.Embedding.subtype (· ∈ R)
    6*((P.comparison true sym).edgeFinset.card + (P.comparison false sym).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + leafWidth G R ≤
      12*(G.comap e).edgeFinset.card + 9*(stars G).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  have tot := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun b _ => P.paid_pair sym a b))
  simp only [sum_add_distrib,← mul_sum,bit_sum] at tot
  have hs : (∑ a : R, ∑ b : R, spoke G (e a) (e b)) = starWidth G R :=
    (subtype_pair R (spoke G)).trans (spoke_sum G R (fun _ h => sub (mem_union_left _ h)))
  have hc : (∑ a : R, ∑ b : R, central G (e a) (e b)) ≤ (stars G).card :=
    (subtype_pair R (central G)).trans_le (central_sum G R)
  have hf : (∑ a : R, ∑ b : R, central G (e b) (e a)) ≤ (stars G).card := by
    rw [sum_comm]
    exact hc
  have hp : (∑ a, ∑ b, P.point b a) = P.A.card := by
    rw [sum_comm]
    exact P.point_sum
  have count := LeafPlan.nearStar_sum (G:=G) (e:=e)
  have reps := P.size
  have dir := P.point_sum
  dsimp only
  unfold leafWidth
  rw [surviving_count G R sub]
  unfold e at hs hc hf count
  omega

#print axioms leaf_count
end Erdos151.Order67.G11Core
