import Order67G11CoreDiamondPorts

/-! Extend a colouring one vertex at a time. The same exterior labels
remain fixed throughout, including vertices incident to multiple spokes. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {x y z w : Fin n} {O : Fin n → Prop}

theorem okCycle {a b c : Bool} (h : ok a b c = true) : ok c a b = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem okTail {a b c : Bool} (h : ok a b c = true) : ok a c b = true := by
  exact okSwap (okCycle h)

def Partial (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (c : Fin n → Fin n → Bool) :=
  (∀ u v, c u v = c v u) ∧
  ∀ u v w, O u → O v → O w → Q.Adj u v → Q.Adj v w → Q.Adj w u →
    ok (c u v) (c v w) (c w u) = true

def grow (x : Fin n) (O : Fin n → Prop) (v) := v = x ∨ O v

def add (x : Fin n) (f : Fin n → Bool) (c : Fin n → Fin n → Bool) (a b : Fin n) :=
  if a = x then f b else if b = x then f a else c a b

def put (x : Fin n) (p : Bool) (f : Fin n → Bool) (u : Fin n) :=
  if u = x then p else f u

def Pair (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (x y : Fin n)
    (f g : Fin n → Bool) (r : Bool) :=
  ∀ t, O t → Q.Adj x t → Q.Adj y t → ok r (f t) (g t) = true

variable {c : Fin n → Fin n → Bool} {f g : Fin n → Bool} {p q r : Bool}

theorem growPartial (good : Partial Q O c) (fan : Fan Q O x c f) :
    Partial Q (grow x O) (add x f c) := by
  have sym (a b) : add x f c a b = add x f c b a := by
    by_cases e : a = x <;> by_cases d : b = x <;> simp [add,e,d,good.1 a b]
  refine ⟨sym,?_⟩
  have front {u v} (ou : grow x O u) (ov : grow x O v) (xu : Q.Adj x u)
      (uv : Q.Adj u v) (vx : Q.Adj v x) :
      ok (add x f c x u) (add x f c u v) (add x f c v x) = true := by
    have h := fan u v (ou.resolve_left xu.ne.symm) (ov.resolve_left vx.ne) xu vx.symm uv
    simpa [add,xu.ne.symm,vx.ne] using okTail h
  intro u v w ou ov ow uv vw wu
  by_cases ux : u = x
  · subst u; exact front ov ow uv vw wu
  by_cases vx : v = x
  · subst v; exact okCycle (front ow ou vw wu uv)
  by_cases wx : w = x
  · subst w; exact okCycle (okCycle (front ou ov wu uv vw))
  simpa [add,ux,vx,wx] using good.2 u v w (ou.resolve_left ux) (ov.resolve_left vx)
    (ow.resolve_left wx) uv vw wu

theorem growFan (fan : Fan Q O y c g) (pair : Pair Q O x y f g r) :
    Fan Q (grow x O) y (add x f c) (put x r g) := by
  intro u v ou ov yu yv uv
  by_cases ux : u = x
  · subst u
    simpa [add,put,uv.ne.symm] using okTail (pair v (ov.resolve_left uv.ne.symm) uv yv)
  by_cases vx : v = x
  · subst v
    simpa [add,put,ux] using okSwap (okTail (pair u (ou.resolve_left ux) uv.symm yu))
  simpa [add,put,ux,vx] using fan u v (ou.resolve_left ux) (ov.resolve_left vx) yu yv uv

theorem growPair (pair : Pair Q O y z f g r) (triangle : ok r p q = true) :
    Pair Q (grow x O) y z (put x p f) (put x q g) r := by
  intro u ou yu zu
  by_cases ux : u = x
  · simp [put,ux,triangle]
  simpa [put,ux] using pair u (ou.resolve_left ux) yu zu

theorem skipFan (fan : Fan Q O w c g) (miss : ¬Q.Adj z w) :
    Fan Q (grow z O) w (add z f c) g := by
  intro u v ou ov wu wv uv
  have uz : u ≠ z := fun e => miss (e ▸ wu.symm)
  have vz : v ≠ z := fun e => miss (e ▸ wv.symm)
  simpa [add,uz,vz] using fan u v (ou.resolve_left uz) (ov.resolve_left vz) wu wv uv

theorem applyPair {u v i j : Nat}
    (tt : Tracks (common Q O x y) g i u) (tx : Tracks (common Q O y x) f j v)
    (lo : ok p (bit u i) (bit v j) = true)
    (hi : ok p (bit u (i+1)) (bit v (j+1)) = true) : Pair Q O y x f g p := by
  intro t ot yt xt
  have a := tt t (mem_filter.mpr ⟨mem_univ _,ot,xt,yt⟩)
  have b := tx t (mem_filter.mpr ⟨mem_univ _,ot,yt,xt⟩)
  rw [common_swap Q O y x] at b
  rw [a,b]
  unfold slot
  split
  · exact okTail lo
  · exact okTail hi

theorem assemble {h k : Fin n → Bool} {a b : Bool}
    (good : Partial Q O c) (xf : Fan Q O x c f) (yg : Fan Q O y c g)
    (zh : Fan Q O z c h) (wk : Fan Q O w c k)
    (xy : Pair Q O x y f g r)
    (xz : Pair Q O x z f h p) (yz : Pair Q O y z g h q) (triz : ok p q r = true)
    (xw : Pair Q O x w f k a) (yw : Pair Q O y w g k b) (triw : ok a b r = true)
    (miss : ¬Q.Adj z w) :
    ∃ co, Partial Q (grow w (grow z (grow y (grow x O)))) co := by
  have xy' := growPartial (growPartial good xf) (growFan yg xy)
  have z' := growFan (growFan zh xz) (growPair yz (okCycle (okCycle triz)))
  have w' := growFan (growFan wk xw) (growPair yw (okCycle (okCycle triw)))
  exact ⟨_,growPartial (growPartial xy' z') (skipFan w' miss)⟩

#print axioms assemble
end Erdos151.Order67.G11Core.Diamond
