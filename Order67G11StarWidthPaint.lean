import Order67G11StarWidthBase

/-! Recolour all spokes at stars simultaneously. Both comparisons
retain the centre spokes and discard all other star spokes. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {x y z : Fin n} {R : Finset (Fin n)}


variable {V : Type} (G : SimpleGraph (Fin n)) (e : V ↪ Fin n)
    (c : V → V → Bool) (sym : ∀ a b, c a b = c b a)

noncomputable def paint (keep : Bool) (a b : V) : Bool :=
  if e a ∈ stars G ∨ e b ∈ stars G then
    if thick G (e a) (e b) then keep else !keep
  else c a b

theorem paint_symm (keep : Bool) (a b : V) (sym : ∀ u v, c u v = c v u) :
    paint G e c keep a b = paint G e c keep b a := by
  unfold paint
  simp only [or_comm,thick_symm (x := e a) (y := e b),sym a b]

theorem paint_good (hc : GoodEdgeColoring (nonbareGraph G e) c) (keep : Bool) :
    GoodEdgeColoring (nonbareGraph G e) (paint G e c keep) := by
  have h (a b) := paint_symm G e c keep a b hc.1
  have sep (a b d) (ha : e a ∈ stars G) (ab : G.Adj (e a) (e b))
      (ad : G.Adj (e a) (e d)) (bd : G.Adj (e b) (e d)) :
      paint G e c keep a b ≠ paint G e c keep a d := by
    simp only [paint,ha,true_or,if_true,thick_split ha ab ad bd]
    cases keep <;> split_ifs <;> simp_all
  refine ⟨h,?_⟩
  rintro a b d ab bd da ⟨f,g⟩
  by_cases ha : e a ∈ stars G
  · exact sep a b d ha ab.1 da.1.symm bd.1 (f.trans (g.trans (h d a)))
  by_cases hb : e b ∈ stars G
  · exact sep b d a hb bd.1 ab.1.symm da.1 (f.symm.trans (h a b))
  by_cases hd : e d ∈ stars G
  · exact sep d a b hd da.1 bd.1.symm ab.1 (g.symm.trans (h b d))
  simp only [paint,ha,hb,hd,or_self,if_false] at f g
  exact hc.2 _ _ _ ab bd da ⟨f,g⟩

noncomputable def painted (keep : Bool) (sym : ∀ u v, c u v = c v u) :=
  comparisonGraph G e (paint G e c keep) (fun a b => paint_symm G e c keep a b sym) keep

noncomputable def spoke (x y : Fin n) :=
  if x ∈ stars G ∧ (markedGraph (labelOriginal G)).Adj x y then 1 else 0

noncomputable def central (x y : Fin n) :=
  if x ∈ stars G ∧ G.Adj x y ∧ thick G x y then 1 else 0

theorem central_sum (R : Finset (Fin n)) :
    (∑ x ∈ R, ∑ y ∈ R, central G x y) ≤ (stars G).card := by
  refine le_trans ?_ (card_le_card (show R.filter (· ∈ stars G) ⊆ stars G from
    fun _ h => (mem_filter.mp h).2))
  rw [card_filter]
  refine sum_le_sum (fun x hx => ?_)
  by_cases h : x ∈ stars G
  · obtain ⟨_,z,eq,_⟩ := mem_stars.mp h
    rw [if_pos h]
    unfold central
    rw [← card_filter,← card_singleton z]
    exact card_le_card fun y hy =>
      mem_singleton.mpr ((eq y (mem_filter.mp hy).2.2.1).mp (mem_filter.mp hy).2.2.2)
  simp [central,h]

theorem spoke_sum (R : Finset (Fin n)) (sub : stars G ⊆ R) :
    ∑ x ∈ R, ∑ y ∈ R, spoke G x y = starWidth G R := by
  unfold starWidth
  symm
  calc
    _ = ∑ x ∈ stars G, ∑ y ∈ R, spoke G x y := by
      refine sum_congr rfl (fun x hx => ?_)
      simp only [insideMarked,card_filter,spoke,hx,true_and]
    _ = _ := sum_subset sub (by intro x hx no; simp [spoke,no])

noncomputable def bit (J : SimpleGraph V) (a b : V) : Nat := if J.Adj a b then 1 else 0

include sym in
theorem paint_pair (u v : V) :
    bit (painted G e c true sym) u v + bit (painted G e c false sym) u v +
        bit (nonbareGraph G e) u v + spoke G (e u) (e v) ≤
      2*bit (G.comap e) u v + 2*central G (e u) (e v) + central G (e v) (e u) := by
  have eq : (markedGraph (labelOriginal G)).Adj (e u) (e v) ↔
      (nonbareGraph G e).Adj u v := by
    rw [marked_original_eq_nonbare]
    rfl
  have adj : (G.comap e).Adj u v ↔ G.Adj (e u) (e v) := Iff.rfl
  have j (b : Bool) : (painted G e c b sym).Adj u v ↔
      ambientBare G (e u) (e v) ∨ (nonbareGraph G e).Adj u v ∧ paint G e c b u v = b := Iff.rfl
  simp only [bit,spoke,central,eq,adj,j,paint,thick_symm (x := e v) (y := e u),
    show G.Adj (e v) (e u) ↔ G.Adj (e u) (e v) from ⟨fun h => h.symm,fun h => h.symm⟩]
  by_cases m : (nonbareGraph G e).Adj u v
  · have nb : ¬ambientBare G (e u) (e v) := fun a => a.2 m.2
    simp only [m,m.1,nb,true_and,false_or,and_true]
    cases h : c u v <;> by_cases a : e u ∈ stars G <;> by_cases b : e v ∈ stars G <;>
      by_cases t : thick G (e u) (e v) <;> simp [a,b,t]
  simp only [m,false_and,and_false,or_false,if_false]
  by_cases h : ambientBare G (e u) (e v)
  · simp [h,h.1]; omega
  simp [h]

theorem bit_sum [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] :
    (∑ a, ∑ b, bit J a b) = 2 * J.edgeFinset.card := by
  rw [← J.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← card_neighborFinset_eq_degree]
  have eq : univ.filter (J.Adj a) = J.neighborFinset a := by ext b; simp
  rw [← eq,card_filter]
  refine sum_congr rfl (fun b _ => ?_)
  by_cases h : J.Adj a b <;> simp [bit,h]

theorem subtype_pair (R : Finset (Fin n)) (f : Fin n → Fin n → Nat) :
    (∑ a : R, ∑ b : R, f a b) = ∑ a ∈ R, ∑ b ∈ R, f a b := by
  have aux (g : Fin n → Nat) : (∑ a : R, g a) = ∑ a ∈ R, g a :=
    sum_attach R g
  simp_rw [aux (f _)]
  exact aux (fun a => ∑ b ∈ R, f a b)

theorem painted_count (R : Finset (Fin n)) (c : R → R → Bool) (sym : ∀ u v, c u v = c v u)
    (sub : stars G ⊆ R) :
    let e := Function.Embedding.subtype (· ∈ R)
    2*((painted G e c true sym).edgeFinset.card + (painted G e c false sym).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + starWidth G R ≤
      4*(G.comap e).edgeFinset.card + 3*(stars G).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  have tot := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun b _ => paint_pair G e c sym a b))
  simp only [sum_add_distrib,← mul_sum,bit_sum] at tot
  have hs : (∑ a : R, ∑ b : R, spoke G (e a) (e b)) = starWidth G R :=
    (subtype_pair R (spoke G)).trans (spoke_sum G R sub)
  have hc : (∑ a : R, ∑ b : R, central G (e a) (e b)) ≤ (stars G).card :=
    (subtype_pair R (central G)).trans_le (central_sum G R)
  have hf : (∑ a : R, ∑ b : R, central G (e b) (e a)) ≤ (stars G).card := by
    rw [sum_comm]
    exact hc
  dsimp only
  change 2*((painted G e c true sym).edgeFinset.card + (painted G e c false sym).edgeFinset.card +
    (nonbareGraph G e).edgeFinset.card) + starWidth G R ≤ 4*(G.comap e).edgeFinset.card + 3*(stars G).card
  simp only [← hs]
  omega

#print axioms painted_count
#print axioms paint_pair
#print axioms paint_good
end Erdos151.Order67.G11Core
