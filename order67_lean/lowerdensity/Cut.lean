import order67_lean.lower33.Lower33

/-! The critical cut bound uses only minimality and K₄-freeness.
Enumerate each crossing edge once, oriented from S to its complement.
The conflicts among them form a triangle-free graph, so for at most
seven edges we can split with at most one monochromatic conflict. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41
open scoped Classical

namespace Crossing
variable {G R : Host} {S : Set67}

noncomputable def positions (R : Host) (S : Set67) : List (V × V) :=
  collect fun x => collect fun y =>
    if S x ∧ ¬ S y ∧ R.adj x y then [(x,y)] else []

theorem length (R : Host) (S : Set67) :
    ((positions R S).length : Int) = mass R S (complement S) := by
  unfold positions mass into
  simp only [collect_length,← indicator,take_out]
  refine total_congr fun x => total_congr fun y => ?_
  by_cases h : S x <;> by_cases i : S y <;> simp [complement,keep,h,i]
  split <;> simp

theorem mem {x y : V} : (x,y) ∈ positions R S ↔ S x ∧ ¬ S y ∧ R.adj x y := by
  unfold positions collect
  constructor
  · intro h
    obtain ⟨i,_,s⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,t⟩ := List.mem_flatMap.mp s
    split at t
    · simp only [List.mem_singleton,Prod.mk.injEq] at t
      obtain ⟨rfl,rfl⟩ := t
      assumption
    · contradiction
  · intro h
    refine List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,?_⟩⟩
    rw [if_pos h]
    exact List.mem_cons_self ..

def conflict (R : Host) : Graph (V × V) where
  adj e f := e.1 = f.1 ∧ R.adj e.2 f.2 ∨ e.2 = f.2 ∧ R.adj e.1 f.1
  symm := by
    rintro e f (⟨a,h⟩|⟨a,h⟩)
    · exact .inl ⟨a.symm,R.symm h⟩
    · exact .inr ⟨a.symm,R.symm h⟩
  loopless := by
    rintro e (⟨_,h⟩|⟨_,h⟩) <;> exact R.loopless _ h

private theorem free (k : K4Free R) (e f g : V × V)
    (he : R.adj e.1 e.2) (hf : R.adj f.1 f.2) (hg : R.adj g.1 g.2)
    (ef : (conflict R).adj e f) (eg : (conflict R).adj e g)
    (fg : (conflict R).adj f g) : False := by
  have ne {x y} (a : R.adj x y) : x ≠ y := fun h => R.loopless y (h ▸ a)
  rcases ef with ⟨a,p⟩|⟨a,p⟩ <;> rcases eg with ⟨b,q⟩|⟨b,q⟩ <;> rcases fg with ⟨c,r⟩|⟨c,r⟩
  · exact k _ _ _ _ he (a.symm ▸ hf) (b.symm ▸ hg) ⟨p,r,R.symm q⟩
  · exact ne r (a.symm.trans b)
  · exact ne q (a.trans c)
  · exact ne p (b.trans c.symm)
  · exact ne p (b.trans c.symm)
  · exact ne q (a.trans c)
  · exact ne r (a.symm.trans b)
  · exact k _ _ _ _ (R.symm he) (a.symm ▸ R.symm hf) (b.symm ▸ R.symm hg) ⟨p,r,R.symm q⟩

/-- Flip a one-exception split if its exceptional edge would block extension. -/
private theorem orient {n} {H : Graph (Fin n)} {c : Fin n → Fin n → Bool}
    (sym : ∀ i j, c i j = c j i) (s : WitnessCore.Split H (fun _ => True)) :
    ∃ d : Fin n → Bool, ∀ i j, H.adj i j → ¬ (d i = c i j ∧ c i j = d j) := by
  obtain ⟨b,one⟩ := s
  by_cases h : ∃ i j, H.adj i j ∧ b i = c i j ∧ c i j = b j
  · obtain ⟨i,j,ij,u,v⟩ := h
    refine ⟨fun i => !(b i),?_⟩
    rintro x y xy ⟨p,q⟩
    have eq : b x = b y := by simpa using p.trans q
    rcases one trivial trivial xy eq trivial trivial ij (u.trans v) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have bad : (!b x) = b x := p.trans u.symm
      cases e : b x <;> simp [e] at bad
    · have bad : (!b x) = b x := p.trans ((sym x y).trans v)
      cases e : b x <;> simp [e] at bad
  · exact ⟨b,fun i j ij bad => h ⟨i,j,ij,bad⟩⟩

def label (c : Paint) (e f : V × V) :=
  if e.1 = f.1 then c e.2 f.2 else c e.1 f.1

theorem extend (k : K4Free R) (small : mass R S (complement S) < 8)
    (c : Paint) (sym : ∀ x y, c x y = c y x) :
    ∃ d : V × V → Bool, ∀ e f, e ∈ positions R S → f ∈ positions R S →
      (conflict R).adj e f → ¬ (d e = label c e f ∧ label c e f = d f) := by
  let L := positions R S
  let H := pull (conflict R) L.get
  have sm : count (fun _ : Fin L.length => True) ≤ 7 := by
    rw [count_all]
    change (positions R S).length ≤ 7
    have := length R S
    omega
  have tf : WitnessCore.TriangleFreeOn H (fun _ => True) := by
    have edge (i : Fin L.length) : R.adj (L.get i).1 (L.get i).2 :=
      (mem.mp (L.get_mem i)).2.2
    intro i j l _ _ _ t
    exact free k _ _ _ (edge i) (edge j) (edge l) t.1 (H.symm t.2.2) t.2.1
  have lsym (e f : V × V) : label c e f = label c f e := by
    by_cases h : e.1 = f.1
    · simp only [label,if_pos h,if_pos h.symm,sym e.2 f.2]
    · simp only [label,if_neg h,if_neg (Ne.symm h),sym e.1 f.1]
  obtain ⟨a,ok⟩ := orient (fun i j => lsym (L.get i) (L.get j))
    (WitnessCore.split_of_le_seven tf sm)
  let ix (e) (h : e ∈ L) := Classical.choose (List.mem_iff_get.mp h)
  have atix (e) (h : e ∈ L) : L.get (ix e h) = e := Classical.choose_spec (List.mem_iff_get.mp h)
  refine ⟨fun e => if h : e ∈ L then a (ix e h) else false,?_⟩
  intro e f he hf ef
  have adj : H.adj (ix e he) (ix f hf) := by
    change (conflict R).adj (L.get _) (L.get _)
    rw [atix e he,atix f hf]
    exact ef
  change e ∈ L at he
  change f ∈ L at hf
  simp only [dif_pos he,dif_pos hf]
  simpa only [atix] using ok _ _ adj

private theorem shore (m : Minimal R) (b : ∃ x, support R x ∧ ¬ S x) :
    Colourable (cut R S) := by
  obtain ⟨x,⟨_,e⟩,h⟩ := b
  exact m.2 _ (fun _ _ a => a.1) (fun sub => h (sub e).2.1)

/-- Extend two arbitrary shore colourings. Empty cuts are included. -/
theorem join (k : K4Free R) (small : mass R S (complement S) < 8)
    (a : Colourable (cut R S)) (b : Colourable (cut R (complement S))) :
    Colourable R := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  let c : Paint := fun x y => if S x ∧ S y then l x y else r x y
  have cs (x y) : c x y = c y x := by
    by_cases h : S x <;> by_cases i : S y <;> simp [c,h,i,hl.1 x y,hr.1 x y]
  obtain ⟨d,hd⟩ := extend k small c cs
  let f : Paint := fun x y =>
    if S x then (if S y then c x y else d (x,y))
    else if S y then d (y,x) else c x y
  have fs (x y) : f x y = f y x := by
    by_cases h : S x <;> by_cases i : S y <;> simp [f,h,i,cs x y]
  have left (x y z) (xy : R.adj x y) (yz : R.adj y z) (zx : R.adj z x)
      (hx : S x) (hy : ¬ S y) (hz : ¬ S z) :
      ¬ (f x y = f y z ∧ f y z = f z x) := by
    simpa only [f,if_pos hx,if_neg hy,if_neg hz,label,if_true] using
      hd (x,y) (x,z) (mem.mpr ⟨hx,hy,xy⟩) (mem.mpr ⟨hx,hz,R.symm zx⟩) (.inl ⟨rfl,yz⟩)
  have right (x y z) (xy : R.adj x y) (yz : R.adj y z) (zx : R.adj z x)
      (hx : ¬ S x) (hy : S y) (hz : S z) :
      ¬ (f x y = f y z ∧ f y z = f z x) := by
    have ne : y ≠ z := fun h => R.loopless z (h ▸ yz)
    simpa only [f,if_neg hx,if_pos hy,if_pos hz,label,if_neg ne] using
      hd (y,x) (z,x) (mem.mpr ⟨hy,hx,R.symm xy⟩) (mem.mpr ⟨hz,hx,zx⟩) (.inr ⟨rfl,yz⟩)
  refine ⟨f,fs,?_⟩
  rintro x y z xy yz zx ⟨p,q⟩
  have t := (p.trans q).symm
  by_cases hx : S x <;> by_cases hy : S y <;> by_cases hz : S z
  · apply hl.2 x y z ⟨xy,hx,hy⟩ ⟨yz,hy,hz⟩ ⟨zx,hz,hx⟩
    simpa [f,c,hx,hy,hz] using And.intro p q
  · exact right z x y zx xy yz hz hx hy ⟨t,p⟩
  · exact right y z x yz zx xy hy hz hx ⟨q,t⟩
  · exact left x y z xy yz zx hx hy hz ⟨p,q⟩
  · exact right x y z xy yz zx hx hy hz ⟨p,q⟩
  · exact left y z x yz zx xy hy hz hx ⟨q,t⟩
  · exact left z x y zx xy yz hz hx hy ⟨t,p⟩
  · apply hr.2 x y z ⟨xy,hx,hy⟩ ⟨yz,hy,hz⟩ ⟨zx,hz,hx⟩
    simpa [f,c,hx,hy,hz] using And.intro p q

end Crossing

/-- Both shores need only contain a supported vertex. Isolates can lie anywhere. -/
theorem cutEight {G R : Host} (k : K4Free G) (w : Witness G R) (S : Set67)
    (a : ∃ x, support R x ∧ S x) (b : ∃ x, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) := by
  obtain ⟨x,hx,s⟩ := a
  exact Int.le_of_not_gt fun small => w.2.1
    (Crossing.join (k.mono (w.1.trans (marked_sub G))) small
      (Crossing.shore w.2 b) (Crossing.shore w.2 ⟨x,hx,fun h => h s⟩))

end Erdos151.Order67.LowerDensity
