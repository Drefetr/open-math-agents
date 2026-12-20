import order67_lean.private41.Singles

/-! Every retained anchor sees only its own chosen marks. Keep the safety
proof as well as the numerical consequence for use in the two choices. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {G F : Host} {A Y U I : Set67} {J : V → Set67}

theorem Pick.remaining (p : Pick G A Y J) (sub : ∀ x, I x → A x)
    (incl : ∀ y, U y → zone (baseSet G A Y J) I (bareGroup G A Y) y)
    {x y : V} (ax : A x) (nx : ¬ I x) (uy : U y) (e : G.adj x y) : J x y := by
  rcases incl y uy with (z|⟨i,ai,j⟩)|⟨i,h,b⟩
  · exact (Nat.ne_of_gt (hit_pos ax e) z.2).elim
  · have m := p.sub i ai y j
    exact (same_anchor ai ax m.2.1 m.2.2.1 e) ▸ j
  · exact (nx (same_anchor (sub i h) ax b.2.1 b.2.2.1 e ▸ h)).elim

private theorem union_safe (anc : Safe G A) (ext : Safe G U)
    (marks : ∀ x y, A x → U y → G.adj x y → (marked G).adj x y)
    (single : ∀ x y z, A x → A y → U z → G.adj x z → G.adj y z → x = y)
    (ind : ∀ x, A x → Independent G (fun y => U y ∧ G.adj x y)) :
    Safe G (fun x => A x ∨ U x) := by
  have two (x y z) (a : A x) (b : A y) (s : U z) (t : Tri G x y z) : False :=
    G.loopless y (single x y z a b s (G.symm t.2.2) t.2.1 ▸ t.1)
  have oneA (x y z) (a : A x) (b : U y) (s : U z) (t : Tri G x y z) : False :=
    ind x a y z ⟨b,t.1⟩ ⟨s,G.symm t.2.2⟩ t.2.1
  constructor
  · rintro x (a|a) y (b|b) z (c|c) t
    · exact anc.1 _ a _ b _ c t
    · exact two x y z a b c t
    · exact two z x y c a b t.rotate.rotate
    · exact oneA x y z a b c t
    · exact two y z x b c a t.rotate
    · exact oneA y z x b c a t.rotate
    · exact oneA z x y c a b t.rotate.rotate
    · exact ext.1 _ a _ b _ c t
  · rintro x (a|a) y (b|b) e
    · exact anc.2 _ a _ b e
    · exact e.2 (marks _ _ a b e.1).2
    · exact e.2 ((marked G).symm (marks _ _ b a (G.symm e.1))).2
    · exact ext.2 _ a _ b e

theorem Pick.extend (p : Pick G A Y J) (cap : Cap G) (ok : ComparisonOK G Y F)
    (safe : Safe G A) (dis : ∀ x, A x → ¬ Y x) (sub : ∀ x, I x → A x)
    (incl : ∀ y, U y → zone (baseSet G A Y J) I (bareGroup G A Y) y)
    (ind : Independent F U) :
    count A + count U ≤ 13 + count I ∧
    (∀ y, U y → Y y) ∧ Safe G (fun x => (A x ∧ ¬ I x) ∨ U x) := by
  let R := fun x => A x ∧ ¬ I x
  have s : Safe G R := ⟨fun _ a _ b _ c => safe.1 _ a.1 _ b.1 _ c.1,
    fun _ a _ b => safe.2 _ a.1 _ b.1⟩
  have intoY (y) (hy : U y) : Y y := by
    rcases incl y hy with (z|⟨i,a,j⟩)|⟨_,_,b⟩
    · exact z.1
    · exact (p.sub i a y j).1
    · exact b.1
  have keepJ (x y) (a : R x) (u : U y) (e : G.adj x y) : J x y :=
    p.remaining sub incl a.1 a.2 u e
  have marks (x y) (a : R x) (u : U y) (e : G.adj x y) :=
    (p.sub x a.1 y (keepJ x y a u e)).2.2
  have single (x y z) (a : R x) (b : R y) (u : U z) (e : G.adj x z) (f : G.adj y z) :=
    same_anchor a.1 b.1 (p.sub x a.1 z (keepJ x z a u e)).2.1 e f
  have chosen (x) (a : R x) : Independent G (fun y => U y ∧ G.adj x y) :=
    fun y z h k => p.ind x a.1 y z (keepJ x y a h.1 h.2) (keepJ x z a k.1 k.2)
  have small := private_independence cap ok s (fun x a => dis x a.1) intoY ind
    marks single chosen
  have cover := count_cover_le (U := A) (S := I) (T := R)
    (fun x h => (Classical.em (I x)).imp_right (fun n => ⟨h,n⟩))
  exact ⟨by omega,intoY,union_safe s (ok.safe U intoY ind) marks single chosen⟩

/-- The same set and the same comparison work for all subfamilies, with
no condition on the size of Y. The comparison used here must lie in G. -/
theorem Pick.family (p : Pick G A Y J) (cap : Cap G) (ok : ComparisonOK G Y F)
    (fg : Sub F G) (safe : Safe G A) (dis : ∀ x, A x → ¬ Y x)
    (room : ∀ x, A x → into G Y x ≤ 5) :
    Family F A (baseSet G A Y J) (bareGroup G A Y) ∧
    Augment G F Y A (baseSet G A Y J) (bareGroup G A Y) := by
  refine ⟨⟨ok.triangleFree,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro x y a b (z|⟨i,ai,j⟩)
    · exact Nat.zero_ne_one (z.2.symm.trans b.2.1)
    · have m := p.sub i ai y j
      have eq := same_anchor ai a b.2.1 m.2.2.1 b.2.2.1
      subst i
      exact b.2.2.2 m.2.2.2
  · exact fun _ _ _ a a' b b' => same_anchor a a' b.2.1 b.2.2.1 b'.2.2.1
  · exact fun x _ y z b c e => b.2.2.2 ⟨z,G.symm c.2.2.1,G.symm (fg e)⟩
  · intro x ax
    have := group_counts G A Y x
    have := room x ax
    omega
  · exact fun _ sub _ incl ind => (p.extend cap ok safe dis sub incl ind).1
  · exact fun _ sub _ incl ind => (p.extend cap ok safe dis sub incl ind).2

theorem compare_sub {c : Paint} (good : Good (inherited G Y) c) :
    Sub (comparison G Y c good) G :=
  fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1)

end Erdos151.Order67.Private41
