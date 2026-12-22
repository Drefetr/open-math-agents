import order67_lean.master.HeavyCover38

/-! When the loss count is tight, the link is a union of blocks
of size at most four. A block meets the rest of the link only at
its heavy vertex and admits a proper two-colouring. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41
open Price20 (heavy)
open scoped Classical
open private WitnessCore.three from order67_lean.witness.SmallLink
variable {Q : Host} {x : V} {T : V → Set67}

theorem Cover.split (p : Cover Q x T) (k : K4Free Q) (m : Minimal Q)
    (top : degree Q x ≤ 12) (pos : 0 < count (heavy Q x))
    (few : count (heavy Q x) ≤ 7)
    (lim : (count (heavy Q x):Int)*((degree Q x:Int)-8) ≤ degree Q x) : False := by
  have unique := (p.counts k m top pos).2 lim
  have pick (i) : ∃ v, Q.adj x i → T v i := by
    by_cases xi : Q.adj x i
    · obtain ⟨v,h⟩ := p.all k m top pos _ xi
      exact ⟨v,fun _ => h⟩
    exact ⟨x,fun e => (xi e).elim⟩
  let f (i) := Classical.choose (pick i)
  have chosen (i) (xi : Q.adj x i) : T (f i) i := Classical.choose_spec (pick i) xi
  have root (i) (xi : Q.adj x i) : heavy Q x (f i) := (p.sub _ _ (chosen i xi)).1
  have fixed (i) (hi : heavy Q x i) : f i = i := unique _ _ _ (chosen i hi.1) (p.start i hi)
  have same (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j) (li : degree Q i = 8) :
      f j = f i := unique _ _ _ (p.move _ _ _ (chosen j xj) xi (Q.symm ij) li) (chosen i xi)
  have near (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (li : degree Q i = 8) : T (f i) j := same i j xi xj ij li ▸ chosen j xj
  have apart (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (li : degree Q i = 8) (ni : ¬ Q.adj (f i) i) (nj : ¬ Q.adj (f i) j) : False := by
    let v := f i
    have hv : heavy Q x v := root _ xi
    have ti := chosen i xi
    have tj := near _ _ xi xj ij li
    have lj : degree Q j = 8 := by
      by_contra big
      have eq := unique _ _ _ tj (p.start _ ⟨xj,big⟩)
      exact ni (eq.symm ▸ Q.symm ij)
    let S := fun z => T v z ∧ z ≠ v
    have lt : count S < count (T v) := count_lt (fun _ h => h.1) (p.start v hv) (fun e => e.2 rfl)
    have sz := p.cap _ hv
    have si : S i := ⟨ti,fun eq => hv.2 ((congrArg (degree Q) eq).symm.trans li)⟩
    have sj : S j := ⟨tj,fun eq => ni (show Q.adj v i from eq ▸ Q.symm ij)⟩
    obtain ⟨w,xw,iw,wj⟩ := extra m xi j
    have sw : S w := ⟨near _ _ xi xw iw li,fun eq => ni (show Q.adj v i from eq ▸ Q.symm iw)⟩
    obtain ⟨z,xz,jz,zi⟩ := extra m xj i
    have tz : T (f i) z := same i j xi xj ij li ▸ near _ _ xj xz jz lj
    have sz' : S z := ⟨tz,fun eq => nj (show Q.adj v j from eq ▸ Q.symm jz)⟩
    have three := WitnessCore.three si sj sw (distinct ij) (distinct iw) wj.symm
    rcases (three.2 (by omega) z sz').resolve_left zi with zj|zw
    · exact distinct jz zj.symm
    subst z
    exact k x i j w xi xj xw ⟨ij,jz,Q.symm iw⟩
  have tf : WitnessCore.TriangleFreeOn Q (heavy Q x) :=
    fun i j z hi hj hz => k x i j z hi.1 hj.1 hz.1
  obtain ⟨b,ok⟩ := WitnessCore.split_of_le_seven tf few
  let c (i) := if Q.adj (f i) i then !(b (f i)) else b (f i)
  have admiss (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (eq : c i = c j) (li : degree Q i = 8) : False := by
    unfold c at eq
    rw [same i j xi xj ij li] at eq
    by_cases vi : Q.adj (f i) i <;> by_cases vj : Q.adj (f i) j
    · exact k x (f i) i j (root _ xi).1 xi xj ⟨vi,ij,Q.symm vj⟩
    · simp [vi,vj] at eq
    · simp [vi,vj] at eq
    exact apart i j xi xj ij li vi vj
  have pair (i j) (xi : Q.adj x i) (xj : Q.adj x j) (ij : Q.adj i j) (eq : c i = c j) :
      heavy Q x i ∧ heavy Q x j ∧ b i = b j := by
    have hi : heavy Q x i := ⟨xi,admiss _ _ xi xj ij eq⟩
    have hj : heavy Q x j := ⟨xj,admiss _ _ xj xi (Q.symm ij) eq.symm⟩
    exact ⟨hi,hj,by simpa [c,fixed _ hi,fixed _ hj,Q.loopless] using eq⟩
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by
    have h : count (heavy Q x) ≤ degree Q x := count_mono fun _ t => t.1
    omega)
  apply WitnessCore.no_split m sx
  refine ⟨c,?_⟩
  intro i j u w xi xj ij e xu xw uw g
  obtain ⟨hi,hj,b₁⟩ := pair _ _ xi xj ij e
  obtain ⟨hu,hw,b₂⟩ := pair _ _ xu xw uw g
  exact ok hi hj ij b₁ hu hw uw b₂

end Erdos151.Order67.Master.LargeStar
