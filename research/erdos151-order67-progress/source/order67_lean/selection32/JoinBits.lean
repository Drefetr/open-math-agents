import order67_lean.selection32.Conflict

/-! Glue active, crossing and exterior bits on surviving vertices. -/
namespace Erdos151.Order67.Selection32.Conflict
open Reduction Exterior41
open scoped Classical

variable {G : Host} {x : V} {a b : Paint}

noncomputable def join (G : Host) (a b t : Paint) (i j : V) : Bool :=
  if active G i then
    if active G j then a i j else t i j
  else
    if active G j then t j i else b i j

private theorem mixed {Y : Set67} {t : Paint}
    (ha : Good (inherited G (fun i => active G i ∧ Y i)) a)
    (hb : Good (inherited G (outside G)) b)
    (left : ∀ u v w, Cross G u v → Cross G u w → G.adj v w →
      ¬ (t u v = b v w ∧ b v w = t u w))
    (right : ∀ u v w, Cross G v u → Cross G w u → G.adj v w →
      ¬ (t v u = a v w ∧ a v w = t w u)) :
    Good (inherited G Y) (join G a b t) := by
    constructor
    · intro i j
      by_cases ai : active G i <;> by_cases aj : active G j <;>
        simp [join,ai,aj,ha.1,hb.1]
    intro i j k ij jk ki
    have hi (e : active G i) : active G i ∧ Y i := ⟨e,ij.2.1⟩
    have hj (e : active G j) : active G j ∧ Y j := ⟨e,jk.2.1⟩
    have hk (e : active G k) : active G k ∧ Y k := ⟨e,ki.2.1⟩
    by_cases ai : active G i <;> by_cases aj : active G j <;>
        by_cases ak : active G k <;> simp only [join,ai,aj,ak,if_true,if_false]
    · exact ha.2 i j k ⟨ij.1,hi ai,hj aj⟩ ⟨jk.1,hj aj,hk ak⟩ ⟨ki.1,hk ak,hi ai⟩
    · rintro ⟨r,s⟩
      exact right k i j ⟨ai,ak,(marked G).symm ki.1⟩ ⟨aj,ak,jk.1⟩ ij.1.1
        ⟨(r.trans s).symm,r⟩
    · rintro ⟨r,s⟩
      exact right j k i ⟨ak,aj,(marked G).symm jk.1⟩ ⟨ai,aj,ij.1⟩ ki.1.1
        ⟨s,(r.trans s).symm⟩
    · exact left i j k ⟨ai,aj,ij.1⟩ ⟨ai,ak,(marked G).symm ki.1⟩ jk.1.1
    · exact right i j k ⟨aj,ai,(marked G).symm ij.1⟩ ⟨ak,ai,ki.1⟩ jk.1.1
    · rintro ⟨r,s⟩
      exact left j k i ⟨aj,ak,jk.1⟩ ⟨aj,ai,(marked G).symm ij.1⟩ ki.1.1
        ⟨s,(r.trans s).symm⟩
    · rintro ⟨r,s⟩
      exact left k i j ⟨ak,ai,ki.1⟩ ⟨ak,aj,(marked G).symm jk.1⟩ ij.1.1
        ⟨(r.trans s).symm,r⟩
    · exact hb.2 i j k ⟨ij.1,ai,aj⟩ ⟨jk.1,aj,ak⟩ ⟨ki.1,ak,ai⟩

theorem joint_good {Y : Set67}
    (d : Labels (Cross G)) (ha : Good (inherited G (fun i => active G i ∧ Y i)) a)
    (hb : Good (inherited G (outside G)) b) (p : V → Bool)
    (valid : ∀ i j, d.L i → d.L j → (graph d).adj i j →
      ¬ (p i = chord d a b i j ∧ chord d a b i j = p j)) :
    Good (inherited G Y) (join G a b (fun i j => p (d.tag i j))) := by
  apply mixed (Y := Y) (t := fun i j => p (d.tag i j)) ha hb
  · intro u v w uv uw vw
    obtain ⟨hv,lv,rv⟩ := d.hit u v uv
    obtain ⟨hw,lw,rw⟩ := d.hit u w uw
    have conflict : (graph d).adj (d.tag u v) (d.tag u w) :=
      .inl ⟨lv.trans lw.symm,by simpa [rv,rw] using vw⟩
    simpa [chord,lv,lw,rv,rw] using valid _ _ hv hw conflict
  · intro u v w vu wu vw
    obtain ⟨hv,lv,rv⟩ := d.hit v u vu
    obtain ⟨hw,lw,rw⟩ := d.hit w u wu
    have ne : v ≠ w := fun eq => G.loopless w (eq ▸ vw)
    have conflict : (graph d).adj (d.tag v u) (d.tag w u) :=
      .inr ⟨rv.trans rw.symm,by simpa [lv,lw] using vw⟩
    simpa [chord,lv,lw,ne] using valid _ _ hv hw conflict

/-- Edges absent after the deletion still receive bits. Their values
are irrelevant to Good and their cost is removed in crossed. -/
theorem joined (_k : K4Free G) (_cap : Cap G) (_hx : fives G x)
    (d : Labels (Cross G)) (ha : Good (inherited G (inner G x)) a)
    (hb : Good (inherited G (outside G)) b) (p : V → Bool)
    (valid : ∀ i j, d.L i → d.L j → (graph d).adj i j →
      ¬ (p i = chord d a b i j ∧ chord d a b i j = p j)) :
    ∃ j : Joined G x a b, ∀ u v, Cross G u v → j.bits u v = p (d.tag u v) := by
  have valid := joint_good (Y := remaining x) d ha hb p valid
  refine ⟨⟨_,valid,?_,?_⟩,?_⟩
  · intro i j e
    simp [join,e.2.1.1,e.2.2.1]
  · intro i j e
    have ni : ¬ active G i := e.2.1
    have nj : ¬ active G j := e.2.2
    simp [join,ni,nj]
  · intro i j e
    have nj : ¬ active G j := e.2.1
    simp [join,e.1,nj]

end Erdos151.Order67.Selection32.Conflict
