import order67_lean.r13survival.Light

/-! Projection onto shared outside neighbours, the two-end test, and
simultaneous recolouring of two stars in a deleted triangle. All families
in a test use a single fixed exterior colouring. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

namespace Endpoint
abbrev Word := V → Bool

def pair (x y : V) : Set67 := fun i => i = x ∨ i = y
def triple (x y z : V) : Set67 := fun i => i = x ∨ i = y ∨ i = z

/-- A legal full star only checks triangles with one vertex in S. -/
def Star (Q : Host) (S : Set67) (c : Paint) (x : V) (f : Word) : Prop :=
  ∀ i j, ¬ S i → ¬ S j → Q.adj x i → Q.adj x j → Q.adj i j →
    ¬ (f i = c i j ∧ c i j = f j)

/-- A string is specified only on positions shared with another corner.
Its other coordinates have no effect. -/
def Family (Q : Host) (S : Set67) (c : Paint) (x : V) (a : Word) : Prop :=
  ∃ f, Star Q S c x f ∧
    ∀ y, S y → y ≠ x → ∀ i, ¬ S i → Q.adj x i → Q.adj y i → f i = a i

def Allowed (Q : Host) (S : Set67) (x y : V) (a b : Word) (t : Bool) : Prop :=
  ∀ i, ¬ S i → Q.adj x i → Q.adj y i → ¬ (a i = t ∧ b i = t)

/-- In particular none of the projected families used in a test is empty. -/
def Fixed (Q : Host) (S : Set67) (c : Paint) : Prop :=
  Good (cut Q (fun i => ¬ S i)) c ∧ ∀ x, S x → Family Q S c x (c x)

variable {Q : Host} {S : Set67} {x y z : V} {c : Paint} {a b f g : Word} {t : Bool}

theorem ne (e : Q.adj x y) : x ≠ y := fun h => Q.loopless _ (h ▸ e)

theorem fixed (m : Minimal Q) (e : Q.adj x y) (hx : S x) (hy : S y) :
    ∃ c, Fixed Q S c := by
  obtain ⟨c,good⟩ := m.2 (withoutEdge Q x y) (fun _ _ h => h.1)
    (fun sub => (sub e).2 (.inl ⟨rfl,rfl⟩))
  have edge {i j} (ij : Q.adj i j) (out : ¬ S j) : (withoutEdge Q x y).adj i j := by
    refine ⟨ij,?_⟩
    rintro (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact out hy
    · exact out hx
  refine ⟨c,⟨good.1,fun i j k ij jk ki => good.2 i j k
    (edge ij.1 ij.2.2) (edge jk.1 jk.2.2) (edge ki.1 ki.2.2)⟩,?_⟩
  intro u _
  refine ⟨c u,?_,fun _ _ _ _ _ _ _ => rfl⟩
  rintro i j hi hj ui uj ij ⟨p,q⟩
  exact good.2 u i j (edge ui hi) (edge ij hj) ((withoutEdge Q x y).symm (edge uj hj))
    ⟨p,q.trans (good.1 u j)⟩

/-- Two independent legal stars can be restored together whenever
their joining edge has an allowed colour. -/
theorem restore_pair (e : Q.adj x y) (old : Good (cut Q (fun i => ¬ pair x y i)) c)
    (xf : Star Q (pair x y) c x f) (yg : Star Q (pair x y) c y g)
    (ok : Allowed Q (pair x y) x y f g t) :
    ∃ d, Good Q d ∧ d x y = t ∧
      (∀ i, ¬ pair x y i → d x i = f i ∧ d y i = g i) ∧
      ∀ i j, ¬ pair x y i → ¬ pair x y j → d i j = c i j := by
  have sub : Sub (minus (minus Q x) y) (cut Q (fun i => ¬ pair x y i)) :=
    fun _ _ h => ⟨h.1.1,fun p => p.elim h.1.2.1 h.2.1,fun p => p.elim h.1.2.2 h.2.2⟩
  have prior : Good (minus (minus Q x) y) c :=
    ⟨old.1,fun i j k ij jk ki => old.2 i j k (sub ij) (sub jk) (sub ki)⟩
  obtain ⟨d,good,spoke,away⟩ := colour_star prior g (by
    intro i j yi yj ij
    exact yg i j (fun p => p.elim ij.2.1 (ne yi.1).symm)
      (fun p => p.elim ij.2.2 (ne yj.1).symm) yi.1 yj.1 ij.1)
  let h (i : V) := if i = y then t else f i
  have xx (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j) :
      ¬ (h i = d i j ∧ d i j = h j) := by
    rintro ⟨p,q⟩
    by_cases iy : i = y
    · subst i
      have jy := (ne ij).symm
      simp only [h,if_pos rfl,if_neg jy,spoke j jy] at p q
      exact ok j (fun r => r.elim (ne xj).symm jy) xj ij ⟨q.symm.trans p.symm,p.symm⟩
    by_cases jy : j = y
    · subst j
      rw [good.1 i y,spoke i iy] at p q
      simp only [h,if_neg iy,if_pos rfl] at p q
      exact ok i (fun r => r.elim (ne xi).symm iy) xi (Q.symm ij) ⟨p.trans q,q⟩
    simp only [h,if_neg iy,if_neg jy,away i j iy jy] at p q
    exact xf i j (fun r => r.elim (ne xi).symm iy)
      (fun r => r.elim (ne xj).symm jy) xi xj ij ⟨p,q⟩
  obtain ⟨d',good',spoke',away'⟩ := colour_star good h xx
  refine ⟨d',good',by rw [spoke' y (ne e).symm]; simp [h],?_,?_⟩
  · intro i out
    have ix : i ≠ x := fun p => out (.inl p)
    have iy : i ≠ y := fun p => out (.inr p)
    rw [spoke' i ix,away' _ _ (ne e).symm ix,spoke i iy]
    exact ⟨if_neg iy,rfl⟩
  · intro i j hi hj
    exact (away' i j (fun p => hi (.inl p)) (fun p => hj (.inl p))).trans
      (away i j (fun p => hi (.inr p)) (fun p => hj (.inr p)))

end Endpoint
open Endpoint

def EndpointTest (Q : Host) : Prop :=
  ∀ x y, Q.adj x y → ∃ c, Fixed Q (pair x y) c ∧
    ∀ a b, Family Q (pair x y) c x a → Family Q (pair x y) c y b →
      ∀ t : Bool, ∃ i, Q.adj x i ∧ Q.adj y i ∧ a i = t ∧ b i = t

/-- Every pair of projected words shares both a zero and a one. -/
theorem endpoint (m : Minimal Q) : EndpointTest Q := by
  intro x y e
  obtain ⟨c,old⟩ := fixed m e (S := pair x y) (.inl rfl) (.inr rfl)
  refine ⟨c,old,?_⟩
  rintro a b ⟨f,xf,pa⟩ ⟨g,yg,pb⟩ t
  apply Classical.byContradiction
  intro none
  obtain ⟨d,good,_⟩ := restore_pair e old.1 xf yg (t := t) (by
    rintro i out xi yi ⟨p,q⟩
    exact none ⟨i,xi,yi,(pa y (.inr rfl) (ne e).symm i out xi yi).symm.trans p,
      (pb x (.inl rfl) (ne e) i out yi xi).symm.trans q⟩)
  exact m.1 ⟨d,good⟩

namespace Endpoint

variable {Q : Host} {x y z : V} {c : Paint} {a b : Word} {t : Bool}

/-- The pair pattern on xy and the spokes shared with the omitted root z.
Every edge away from the two changed stars and z stays fixed. -/
def Pattern (Q : Host) (x y z : V) (c d : Paint) (a b : Word) (t : Bool) : Prop :=
  d x y = t ∧
  (∀ i, ¬ triple x y z i → Q.adj x i → Q.adj z i → d x i = a i) ∧
  (∀ i, ¬ triple x y z i → Q.adj y i → Q.adj z i → d y i = b i) ∧
  ∀ i j, ¬ triple x y z i → ¬ triple x y z j → d i j = c i j

theorem off {i : V} (out : ¬ pair x y i) (iz : i ≠ z) : ¬ triple x y z i :=
  fun h => h.elim (fun e => out (.inl e)) (fun e => e.elim (fun p => out (.inr p)) iz)

theorem smaller {i : V} (out : ¬ triple x y z i) : ¬ pair x y i :=
  fun h => out (h.imp_right Or.inl)

theorem recolour (tri : Tri Q x y z)
    (old : Good (cut Q (fun i => ¬ triple x y z i)) c)
    (fa : Family Q (triple x y z) c x a) (fb : Family Q (triple x y z) c y b)
    (ok : Allowed Q (triple x y z) x y a b t) :
    ∃ d, Good (minus Q z) d ∧ Pattern Q x y z c d a b t := by
  obtain ⟨f,xf,pa⟩ := fa
  obtain ⟨g,yg,pb⟩ := fb
  have edge : (minus Q z).adj x y := ⟨tri.1,(ne tri.2.2).symm,ne tri.2.1⟩
  have sub : Sub (cut (minus Q z) (fun i => ¬ pair x y i))
      (cut Q (fun i => ¬ triple x y z i)) :=
    fun _ _ h => ⟨h.1.1,off h.2.1 h.1.2.1,off h.2.2 h.1.2.2⟩
  have prior : Good (cut (minus Q z) (fun i => ¬ pair x y i)) c :=
    ⟨old.1,fun i j k ij jk ki => old.2 i j k (sub ij) (sub jk) (sub ki)⟩
  have left : Star (minus Q z) (pair x y) c x f :=
    fun i j hi hj xi xj ij =>
      xf i j (off hi ij.2.1) (off hj ij.2.2) xi.1 xj.1 ij.1
  have right : Star (minus Q z) (pair x y) c y g :=
    fun i j hi hj yi yj ij =>
      yg i j (off hi ij.2.1) (off hj ij.2.2) yi.1 yj.1 ij.1
  obtain ⟨d,good,xy,spoke,away⟩ := restore_pair edge prior left right (t := t) (by
    rintro i hi xi yi ⟨p,q⟩
    have out := off hi xi.2.2
    exact ok i out xi.1 yi.1
      ⟨(pa y (.inr (.inl rfl)) (ne tri.1).symm i out xi.1 yi.1).symm.trans p,
       (pb x (.inl rfl) (ne tri.1) i out yi.1 xi.1).symm.trans q⟩)
  refine ⟨d,good,xy,?_,?_,fun i j hi hj => away i j (smaller hi) (smaller hj)⟩
  · intro i hi xi zi
    exact (spoke i (smaller hi)).1.trans (pa z (.inr (.inr rfl)) (ne tri.2.2) i hi xi zi)
  · intro i hi yi zi
    exact (spoke i (smaller hi)).2.trans (pb z (.inr (.inr rfl)) (ne tri.2.1).symm i hi yi zi)

end Endpoint

/-- At every actual deletion the old pattern is included. Every pattern
obtained with the same exterior and independent projections is again an
actual deletion, so the same statement applies after arbitrarily many steps. -/
def RecolourTest (Q : Host) : Prop :=
  ∀ x y z, Tri Q x y z → ∀ c, Good (minus Q z) c →
    Family Q (triple x y z) c x (c x) ∧ Family Q (triple x y z) c y (c y) ∧
    Allowed Q (triple x y z) x y (c x) (c y) (c x y) ∧
    ∀ a b t, Family Q (triple x y z) c x a → Family Q (triple x y z) c y b →
      Allowed Q (triple x y z) x y a b t →
        ∃ d, Good (minus Q z) d ∧ Pattern Q x y z c d a b t

theorem recolour_test (Q : Host) : RecolourTest Q := by
  intro x y z tri c good
  have iz (i) (hi : ¬ triple x y z i) : i ≠ z := fun p => hi (.inr (.inr p))
  have prior : Good (cut Q (fun i => ¬ triple x y z i)) c :=
    ⟨good.1,fun i j k ij jk ki => good.2 i j k ⟨ij.1,iz i ij.2.1,iz j ij.2.2⟩
      ⟨jk.1,iz j jk.2.1,iz k jk.2.2⟩ ⟨ki.1,iz k ki.2.1,iz i ki.2.2⟩⟩
  have fam (u) (uz : u ≠ z) : Family Q (triple x y z) c u (c u) := by
    refine ⟨c u,?_,fun _ _ _ _ _ _ _ => rfl⟩
    rintro i j hi hj ui uj ij ⟨p,q⟩
    exact good.2 u i j ⟨ui,uz,iz i hi⟩ ⟨ij,iz i hi,iz j hj⟩ ⟨Q.symm uj,iz j hj,uz⟩
      ⟨p,q.trans (good.1 u j)⟩
  have xz := (ne tri.2.2).symm
  have yz := ne tri.2.1
  refine ⟨fam x xz,fam y yz,?_,fun _ _ _ => recolour tri prior⟩
  rintro i hi xi yi ⟨a,b⟩
  exact good.2 x y i ⟨tri.1,xz,yz⟩ ⟨yi,yz,iz i hi⟩ ⟨Q.symm xi,iz i hi,xz⟩
    ⟨b.symm,b.trans (a.symm.trans (good.1 x i))⟩

/-- For every independent choice from the three projected families,
a choice of allowed colours for the three edges can only be monochromatic. -/
def TriangleTest (Q : Host) : Prop :=
  ∀ x y z, Tri Q x y z → ∃ c, Fixed Q (triple x y z) c ∧
    ∀ a b h, Family Q (triple x y z) c x a → Family Q (triple x y z) c y b →
      Family Q (triple x y z) c z h → ∀ t u v,
        Allowed Q (triple x y z) x y a b t → Allowed Q (triple x y z) y z b h u →
        Allowed Q (triple x y z) z x h a v → t = u ∧ u = v

theorem triangle_test (m : Minimal Q) : TriangleTest Q := by
  intro x y z tri
  obtain ⟨c,old⟩ := fixed m tri.1 (S := triple x y z) (.inl rfl) (.inr (.inl rfl))
  refine ⟨c,old,?_⟩
  rintro a b h fa fb ⟨f,zf,ph⟩ t u v ab bh ha
  obtain ⟨d,good,xy,xa,yb,away⟩ := recolour tri old.1 fa fb ab
  let k (i : V) := if i = x then v else if i = y then u else f i
  have kx : k x = v := by simp [k]
  have ky : k y = u := by simp [k,(ne tri.1).symm]
  have kk (i) (hi : ¬ pair x y i) : k i = f i := by
    have ix : i ≠ x := fun p => hi (.inl p)
    have iy : i ≠ y := fun p => hi (.inr p)
    simp [k,ix,iy]
  have side (i j) (p : pair x y i) (q : ¬ pair x y j) (zj : Q.adj z j) (ij : Q.adj i j)
      (a' : k i = d i j) (b' : d i j = k j) : False := by
    have out := off q (ne zj).symm
    rw [kk j q] at b'
    rcases p with pi|pi <;> subst i
    · rw [kx] at a'
      exact ha j out zj ij
        ⟨(ph x (.inl rfl) (ne tri.2.2).symm j out zj ij).symm.trans (a'.trans b').symm,
         (xa j out ij zj).symm.trans a'.symm⟩
    · rw [ky] at a'
      exact bh j out ij zj
        ⟨(yb j out ij zj).symm.trans a'.symm,
         (ph y (.inr (.inl rfl)) (ne tri.2.1) j out zj ij).symm.trans (a'.trans b').symm⟩
  obtain ⟨i,j,zi,zj,ij,p,q⟩ := blocked m.1 good k
  by_cases pi : pair x y i
  · by_cases pj : pair x y j
    · rcases pi with ixy|ixy <;> rcases pj with jxy|jxy <;> subst i <;> subst j
      · exact (Q.loopless _ ij).elim
      · rw [kx,xy] at p
        rw [ky,xy] at q
        exact ⟨q,(p.trans q).symm⟩
      · rw [good.1 y x,xy] at p q
        rw [ky] at p
        rw [kx] at q
        exact ⟨p.symm,p.trans q⟩
      · exact (Q.loopless _ ij).elim
    · exact (side i j pi pj zj ij p q).elim
  by_cases pj : pair x y j
  · exact (side j i pj pi zi (Q.symm ij) (q.symm.trans (good.1 i j))
      ((good.1 j i).trans p.symm)).elim
  have oi := off pi (ne zi).symm
  have oj := off pj (ne zj).symm
  rw [away i j oi oj] at p q
  rw [kk i pi] at p
  rw [kk j pj] at q
  exact (zf i j oi oj zi zj ij ⟨p,q⟩).elim

end Erdos151.Order67.R13
