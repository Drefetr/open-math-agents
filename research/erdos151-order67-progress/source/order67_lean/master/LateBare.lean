import order67_lean.master.LatePlan

/-! A common endpoint of all bare edges leaves a fourteen-core. Three
triangle-free sevens with disjoint eligible parts force three distinct
bare spokes. This avoids searching over all extension rows. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27 Weighted27.Region

def independent (r : Rows) (m : Nat) : Bool :=
  (List.range 14).all fun i => !(m.testBit i) || (m &&& row r i == 0)

def challenge (r : Rows) (p q : Nat) :=
  pop q == 7 && free r q && independent r (q &&& p)

def test (r : Rows) (x y z : Nat) : Bool :=
  let p := base r (List.range 14)
  challenge r p x && challenge r p y && challenge r p z &&
    ((x &&& y) &&& p == 0) && ((y &&& z) &&& p == 0) && ((z &&& x) &&& p == 0)

def HasTests (r : Rows) := ∃ x y z, test r x y z = true

variable {G : Host} {D Z : Set67} {r : Rows} {a : Panel G D r} {v : V} {m p q : Nat}

theorem independent_ne (h : independent r m = true) {i j : Pos} (x : bit m i) (y : bit m j) :
    ¬ G.adj (a.f i) (a.f j) := by
  intro e
  have ok := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  unfold bit at x
  simp only [x,Bool.not_true,Bool.false_or,beq_iff_eq] at ok
  exact bit_zero j (ok ▸ (bit_and m (row r i.val) j).mpr ⟨y,(a.adj i j).mp e⟩)

theorem apart {i j : Pos} (h : (m &&& q) &&& p = 0)
    (x : bit (m &&& p) i) (y : bit (q &&& p) j) :
    a.f i ≠ a.f j := by
  intro eq
  cases a.inj i j eq
  have f := (bit_and _ _ _).mp x
  have g := (bit_and _ _ _).mp y
  exact bit_zero _ (h ▸ (bit_and (m &&& q) p i).mpr ⟨(bit_and _ _ _).mpr ⟨f.1,g.1⟩,f.2⟩)

structure Spoke (G : Host) (Z D : Set67) (v : V) : Prop where
  k : K4Free G
  cap : SafeCap G Z 7
  top : Z v
  out : ¬ D v
  sub : ∀ i, D i → Z i
  free : BareFree G D

theorem Spoke.hit (s : Spoke G Z D v) (a : Panel G D r)
    (h : challenge r (base r (List.range 14)) q = true) :
    ∃ i, bit (q &&& base r (List.range 14)) i ∧ Bare G v (a.f i) := by
  simp only [challenge,Bool.and_eq_true,beq_iff_eq] at h
  let U := a.set q
  have e : ¬ U v := fun b => s.out (a.sub q _ b)
  have reaches (i) (x : bit q i) (vi : G.adj v (a.f i)) :
      bit (q &&& base r (List.range 14)) i := by
    have f := incr s.out (G.symm vi)
    have u : into G (add D v) (a.f i) ≤ into G Z (a.f i) :=
      count_mono fun j t => ⟨t.1.elim (s.sub j) (fun d => d.symm ▸ s.top),t.2⟩
    have y := positionCap s.k s.cap (a.f i)
    rw [a.degree] at f
    exact (bit_and _ _ _).mpr ⟨x,base_mem (by omega) (List.mem_range.mpr i.isLt)⟩
  apply Classical.byContradiction
  intro no
  have inc (i) (x : U i) : Z i := s.sub i (a.sub q i x)
  have st : Safe G U := ⟨fun i x j y k z => a.tf h.1.2 i j k x y z,
    fun _ x _ y => s.free _ _ (a.sub q _ x) (a.sub q _ y)⟩
  have free' : BareFree G (add U v) := by
    rintro i j (x|rfl) (y|rfl) b
    · exact st.2 _ x _ y b
    · obtain ⟨l,t,rfl⟩ := x
      have b' : Bare G j (a.f l) := ⟨G.symm b.1,fun ⟨w,c,d⟩ => b.2 ⟨w,d,c⟩⟩
      exact no ⟨l,reaches l t b'.1,b'⟩
    · obtain ⟨l,t,rfl⟩ := y
      exact no ⟨l,reaches l t b.1,b⟩
    exact G.loopless _ b.1
  have full : Safe G (add U v) := by
    apply extend free' (.inr rfl) (fun _ c => .inl c) st
    rintro _ _ ⟨i,x,rfl⟩ ⟨j,y,rfl⟩ vi vj
    exact independent_ne (a := a) h.2 (reaches i x vi) (reaches j y vj)
  have hi := s.cap _ (fun i t => t.elim (inc i) (fun d => d.symm ▸ s.top)) full
  rw [added e,show count U = 7 from (a.number q).trans h.1.1] at hi
  omega

theorem reverse {x : V} (b : Bare G v x) : Bare G x v :=
  ⟨G.symm b.1,fun ⟨w,c,d⟩ => b.2 ⟨w,d,c⟩⟩

theorem Spoke.excluded (s : Spoke G Z D v) (a : Panel G D r)
    (h : HasTests r) (few : edges (barePart G Z) ≤ 2) : False := by
  obtain ⟨x,y,z,h⟩ := h
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,xy⟩,yz⟩,zx⟩ := h
  obtain ⟨i,xi,bi⟩ := s.hit a hx
  obtain ⟨j,yj,bj⟩ := s.hit a hy
  obtain ⟨k,zk,bk⟩ := s.hit a hz
  have ij := apart (a := a) xy xi yj
  have jk := apart (a := a) yz yj zk
  have ki := apart (a := a) zx zk xi
  have vi : v ≠ a.f i := fun e => G.loopless _ (e ▸ bi.1)
  have vj : v ≠ a.f j := fun e => G.loopless _ (e ▸ bj.1)
  have one := erase_less (s.sub _ (a.mem i)) s.top (reverse bi)
  have two := erase_less (Z := erase Z (a.f i)) ⟨s.sub _ (a.mem j),ij.symm⟩
    ⟨s.top,vi⟩ (reverse bj)
  have three := erase_less (Z := erase (erase Z (a.f i)) (a.f j))
    ⟨⟨s.sub _ (a.mem k),ki⟩,jk.symm⟩ ⟨⟨s.top,vi⟩,vj⟩ (reverse bk)
  unfold edges at *
  omega

end Erdos151.Order67.Master.Region14
