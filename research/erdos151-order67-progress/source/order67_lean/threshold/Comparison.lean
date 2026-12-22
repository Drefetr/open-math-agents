import Order67Reduction
import order67_lean.adapters.Host

/-! Both colours give triangle-free comparisons. For a restriction along f the
marked edges and the excluded bare pairs still refer to the ambient host G. -/

namespace Erdos151.Order67.Threshold

open Finset SimpleGraph Erdos151.RootedColoring

variable {n : ℕ} {V : Type*} {G : SimpleGraph (Fin n)} {f : V → Fin n}
  {M : SimpleGraph V} {c : V → V → Bool}

/-- On the full host take f = id. A common neighbour need not be in the image of f. -/
def Marks (G : SimpleGraph (Fin n)) (f : V → Fin n) (M : SimpleGraph V) : Prop :=
  ∀ x y, M.Adj x y ↔ G.Adj (f x) (f y) ∧ ¬ Bare G (f x) (f y)

/-- A good colouring on the original ambient marks. -/
abbrev Colourable (G : SimpleGraph (Fin n)) : Prop :=
  Adapters.Colourable (Adapters.Marks G)

theorem inherited_marks {W : Type} (G : SimpleGraph (Fin n)) (e : W ↪ Fin n) :
    Marks G e (Residual.nonbareGraph G e) := by
  intro i j
  rw [← Adapters.inherited_eq]
  exact Reduction.marked_iff (G := Adapters.ofSimple G) (x := e i) (y := e j)

/-- Only marked pairs require symmetry. A bare pair never consults the colouring. -/
def kept (G : SimpleGraph (Fin n)) (f : V → Fin n) (M : SimpleGraph V)
    (c : V → V → Bool) (sym : ∀ x y, M.Adj x y → c x y = c y x) (b : Bool) :
    SimpleGraph V where
  Adj x y := Bare G (f x) (f y) ∨ (M.Adj x y ∧ c x y = b)
  symm.symm := by
    rintro x y (h | ⟨e, he⟩)
    · exact Or.inl ⟨h.1.symm, fun ⟨w, hy, hx⟩ => h.2 ⟨w, hx, hy⟩⟩
    · exact Or.inr ⟨e.symm, (sym x y e).symm.trans he⟩
  loopless.irrefl := by
    rintro x (h | h)
    · exact G.irrefl h.1
    · exact M.irrefl h.1

/-- With a total symmetric colouring this agrees with the existing residual graph. -/
theorem kept_eq (G : SimpleGraph (Fin n)) (e : V ↪ Fin n) (c : V → V → Bool)
    (hs : ∀ x y, c x y = c y x) (b : Bool) :
    kept G e (Residual.nonbareGraph G e) c (fun x y _ => hs x y) b =
      Residual.comparisonGraph G e c hs b :=
  SimpleGraph.ext (funext fun x => funext fun y =>
    propext (or_congr (Adapters.ambientBare_iff G (e x) (e y)) Iff.rfl))

theorem triangle_mark (labels : Marks G f M) {x y z : V}
    (xy : G.Adj (f x) (f y)) (yz : G.Adj (f y) (f z)) (zx : G.Adj (f z) (f x)) :
    M.Adj x y :=
  (labels x y).mpr ⟨xy, fun h => h.2 ⟨f z, zx, yz.symm⟩⟩

variable (labels : Marks G f M) (good : GoodEdgeColoring M c)
  (sym : ∀ x y, M.Adj x y → c x y = c y x) (b : Bool)

include labels in
theorem kept_sub {x y : V} (e : (kept G f M c sym b).Adj x y) :
    G.Adj (f x) (f y) :=
  e.elim (fun h => h.1) (fun h => ((labels x y).mp h.1).1)

include labels good in
theorem kept_triangle_free : (kept G f M c sym b).CliqueFree 3 := by
  classical
  intro T hT
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hT
  have mark {i j k : V} (a : (kept G f M c sym b).Adj i j)
      (d : (kept G f M c sym b).Adj j k) (e : (kept G f M c sym b).Adj k i) :
      M.Adj i j ∧ c i j = b := by
    have h := triangle_mark labels (kept_sub labels sym b a)
      (kept_sub labels sym b d) (kept_sub labels sym b e)
    exact Or.resolve_left a ((labels i j).mp h).2
  have p := mark xy yz xz.symm
  have q := mark yz xz.symm xy
  have r := mark xz.symm xy yz
  exact good.2 x y z p.1 q.1 r.1 ⟨p.2.trans q.2.symm, q.2.trans r.2.symm⟩

include labels good in
theorem kept_safe (T : Finset V) (hi : (kept G f M c sym b).IsIndepSet T) :
    Safe G (T.image f) := by
  have opp {i j : V} (hi' : i ∈ T) (hj : j ∈ T) (e : M.Adj i j) : c i j = !b := by
    have ne : c i j ≠ b := fun h => hi hi' hj e.ne (Or.inr ⟨e, h⟩)
    exact Bool.eq_not_of_ne ne
  constructor
  · intro a ha d hd e he t
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    have p := triangle_mark labels t.1 t.2.2 t.2.1.symm
    have q := triangle_mark labels t.2.2 t.2.1.symm t.1
    have r := triangle_mark labels t.2.1.symm t.1 t.2.2
    exact good.2 x y z p q r ⟨(opp hx hy p).trans (opp hy hz q).symm,
      (opp hy hz q).trans (opp hz hx r).symm⟩
  · intro a ha d hd bare
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    exact hi hx hy (fun h => bare.1.ne (congrArg f h)) (Or.inl bare)

/-- Either choice of b suffices. No cap, degree bound or K₄ hypothesis is used. -/
theorem compare (G : SimpleGraph (Fin n)) (hc : Colourable G) (b : Bool) :
    ∃ J : SimpleGraph (Fin n), J.CliqueFree 3 ∧
      ∀ T : Finset (Fin n), J.IsIndepSet T → Safe G T := by
  obtain ⟨c, hg⟩ := hc
  let M := Adapters.Marks G
  have hm : Marks G id M := inherited_marks G (Function.Embedding.refl _)
  have hs : ∀ x y, M.Adj x y → c x y = c y x := fun x y _ => hg.1 x y
  refine ⟨kept G id M c hs b, kept_triangle_free hm hg hs b, ?_⟩
  intro T hi
  simpa only [Finset.image_id] using kept_safe hm hg hs b T hi

end Erdos151.Order67.Threshold
