import order67_lean.exterior41.Contacts

/-! The fixed comparison on the selected exterior. Edges are tested
against the marks of G, even if no triangle survives in Y. -/

namespace Erdos151.Order67.Exterior41
open Reduction

def Independent (F : Host) (S : Set67) : Prop :=
  ∀ x y, S x → S y → ¬ F.adj x y

def comparison (G : Host) (Y : Set67) (c : Paint) (good : Good (inherited G Y) c) : Host where
  adj x y := Y x ∧ Y y ∧ (Bare G x y ∨ (marked G).adj x y ∧ c x y = true)
  symm := by
    rintro x y ⟨hx,hy,b|⟨m,col⟩⟩
    · exact ⟨hy,hx,.inl ⟨G.symm b.1,fun ⟨z,a,d⟩ => b.2 ⟨z,d,a⟩⟩⟩
    · exact ⟨hy,hx,.inr ⟨(marked G).symm m,(good.1 y x).trans col⟩⟩
  loopless := fun i h => G.loopless i (h.2.2.elim (fun b => b.1) (fun m => m.1.1))

structure ComparisonOK (G : Host) (Y : Set67) (F : Host) : Prop where
  triangleFree : ∀ i j k, ¬ Tri F i j k
  safe : ∀ S, (∀ x, S x → Y x) → Independent F S → Safe G S

variable {G : Host} {Y : Set67} {c : Paint}

theorem comparison_ok (good : Good (inherited G Y) c) :
    ComparisonOK G Y (comparison G Y c good) := by
  let F := comparison G Y c good
  have sub : Sub F G := fun _ _ h => h.2.2.elim (fun b => b.1) (fun m => m.1.1)
  have col (x y z) (t : Tri F x y z) : c x y = true :=
    (t.1.2.2.resolve_left (fun b => b.2 (t.mono sub).mark.2)).2
  have edge (x y z) (t : Tri F x y z) : (inherited G Y).adj x y :=
    ⟨(t.mono sub).mark,t.1.1,t.1.2.1⟩
  constructor
  · intro x y z t
    exact good.2 x y z (edge x y z t) (edge y z x t.rotate) (edge z x y t.rotate.rotate)
      ⟨(col x y z t).trans (col y z x t.rotate).symm,
       (col y z x t.rotate).trans (col z x y t.rotate.rotate).symm⟩
  · intro S incl ind
    have bad (x y) (hx : S x) (hy : S y) (e : (marked G).adj x y) : c x y = false := by
      cases h : c x y
      · rfl
      · exact (ind x y hx hy ⟨incl x hx,incl y hy,.inr ⟨e,h⟩⟩).elim
    constructor
    · intro x hx y hy z hz t
      exact good.2 x y z ⟨t.mark,incl x hx,incl y hy⟩
        ⟨t.rotate.mark,incl y hy,incl z hz⟩ ⟨t.rotate.rotate.mark,incl z hz,incl x hx⟩
        ⟨(bad x y hx hy t.mark).trans (bad y z hy hz t.rotate.mark).symm,
         (bad y z hy hz t.rotate.mark).trans (bad z x hz hx t.rotate.rotate.mark).symm⟩
    · exact fun x hx y hy b => ind x y hx hy ⟨incl x hx,incl y hy,.inl b⟩

/-- A consists of the d−i anchors still to be adjoined. U is independent
in the comparison on W and the i private groups. The hypotheses on the
crossing edges are exactly the three consequences of selecting singles. -/
theorem private_independence {F : Host} {A U : Set67}
    (cap : Cap G) (ok : ComparisonOK G Y F)
    (anchors : Safe G A) (dis : ∀ x, A x → ¬ Y x) (sub : ∀ x, U x → Y x)
    (ind : Independent F U)
    (markedOnly : ∀ x y, A x → U y → G.adj x y → (marked G).adj x y)
    (single : ∀ x y z, A x → A y → U z → G.adj x z → G.adj y z → x = y)
    (chosen : ∀ x, A x → Independent G (fun y => U y ∧ G.adj x y)) :
    count A + count U ≤ 13 := by
  have ext := ok.safe U sub ind
  have two (i j k) (a : A i) (b : A j) (u : U k) (t : Tri G i j k) : False := by
    have eq := single i j k a b u (G.symm t.2.2) t.2.1
    exact G.loopless j (eq ▸ t.1)
  have oneA (i j k) (a : A i) (b : U j) (u : U k) (t : Tri G i j k) : False :=
    chosen i a j k ⟨b,t.1⟩ ⟨u,G.symm t.2.2⟩ t.2.1
  apply Nat.le_trans (count_disjoint_le (S := A) (T := U) (U := fun x => A x ∨ U x)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun x a u => dis x a (sub x u)))
  apply cap
  constructor
  · rintro i (a|a) j (b|b) k (u|u) t
    · exact anchors.1 _ a _ b _ u t
    · exact two i j k a b u t
    · exact two k i j u a b t.rotate.rotate
    · exact oneA i j k a b u t
    · exact two j k i b u a t.rotate
    · exact oneA j k i b u a t.rotate
    · exact oneA k i j u a b t.rotate.rotate
    · exact ext.1 _ a _ b _ u t
  · rintro i (a|a) j (b|b) e
    · exact anchors.2 _ a _ b e
    · exact e.2 (markedOnly i j a b e.1).2
    · exact e.2 ((marked G).symm (markedOnly j i b a (G.symm e.1))).2
    · exact ext.2 _ a _ b e

end Erdos151.Order67.Exterior41
