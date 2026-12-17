import Order67G11LeafLedger
/-! Record the leaves with no retained spoke. Among untouched leaves
these form an independent set, so the chosen maximum family bounds them. -/
namespace Erdos151.Order67.G11.Frontier.Transfer.Third
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n} {c : V → V → Bool}

noncomputable def lost (P : LeafPlan G e c) (keep : Bool) :=
  (surviving G e).filter fun x => ∀ y, (nonbareGraph G e).Adj x y → P.dye keep x y ≠ keep

theorem lost_le (P : LeafPlan G e c) (h : GoodEdgeColoring (nonbareGraph G e) c)
    (mx : ∀ B, B ⊆ untouched G e → (nonbareGraph G e).IsIndepSet B → B.card ≤ P.A.card)
    (keep : Bool) :
    (lost P keep).card + (untouched G e).card ≤ P.A.card + (surviving G e).card := by
  have ind : (nonbareGraph G e).IsIndepSet (lost P keep) := by
    intro x hx y hy _ xy
    obtain ⟨sx,fx⟩ := mem_filter.mp hx
    have fy := (mem_filter.mp hy).2
    obtain ⟨a,b,xa,xb,ab,sz⟩ := leaf_triangle G e x sx
    obtain ⟨z,xz,yz⟩ : ∃ z, (nonbareGraph G e).Adj x z ∧ (nonbareGraph G e).Adj y z := by
      by_cases eq : y = a
      · subst y; exact ⟨b,xb,ab⟩
      have eq' : y = b := by
        have all : ({y,a,b} : Finset V) ⊆ (nonbareGraph G e).neighborFinset x := by
          intro u hu
          simp only [mem_insert,mem_singleton] at hu
          rw [mem_neighborFinset]
          rcases hu with rfl|rfl|rfl <;> assumption
        have num := (card_le_card all).trans_eq sz
        by_contra ne
        simp [eq,ne,ab.ne] at num
      subst y; exact ⟨a,xa,ab.symm⟩
    have good := P.dye_good h keep
    apply good.2 x y z xy yz xz.symm
    have A := fx y xy
    have B := fy z yz
    have C := fx z xz
    rw [good.1 z x]
    exact (by decide : ∀ a b c d : Bool, a ≠ d → b ≠ d → c ≠ d → a = b ∧ b = c) _ _ _ _ A B C
  have upper := mx (lost P keep ∩ untouched G e) inter_subset_right
    (ind.mono fun _ hu => (mem_inter.mp hu).1)
  have all := card_le_card (show lost P keep ∪ untouched G e ⊆ surviving G e from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have := card_union_add_card_inter (lost P keep) (untouched G e)
  omega

variable (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
theorem count (c : R → R → Bool) (sym : ∀ a b, c a b = c b a)
    (sub : quiet G ⊆ R) (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c)
    (h : GoodEdgeColoring (nonbareGraph G (Function.Embedding.subtype (· ∈ R))) c)
    (mx : ∀ B, B ⊆ untouched G (Function.Embedding.subtype (· ∈ R)) →
      (nonbareGraph G (Function.Embedding.subtype (· ∈ R))).IsIndepSet B → B.card ≤ P.A.card)
    (keep : Bool) :
    let e := Function.Embedding.subtype (· ∈ R)
    ∃ δ, 6*((P.comparison true sym).edgeFinset.card + (P.comparison false sym).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + leafWidth G R + δ ≤
      12*(G.comap e).edgeFinset.card + 9*(stars G).card ∧
      3*(lost P keep).card ≤ (leaves G).card + 2*δ := by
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
  have loss := lost_le P h mx keep
  have all := card_le_card (show keptLeaves G R ⊆ leaves G from filter_subset _ _)
  rw [surviving_count G R sub] at all
  let N := ∑ x, ∑ y, LeafPlan.nearStar G e x y
  refine ⟨6*P.A.card + 3*N - 2*(surviving G e).card,?_⟩
  unfold leafWidth
  rw [surviving_count G R sub]
  unfold N e at *
  omega


#print axioms count
end Erdos151.Order67.G11.Frontier.Transfer.Third
