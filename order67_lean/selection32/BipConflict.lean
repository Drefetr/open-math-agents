import order67_lean.selection32.Covering
import order67_lean.selection32.Conflict

/-! The bipartite exterior-conflict case by cuts. A five-cycle through
an exterior conflict would have to consist entirely of exterior conflicts.
In the absence of such a cycle a cut with a single interior edge can move
that edge to either adjacent edge. Seven positions suffice for this step. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Link
variable {H : Host} {L : Set67} {p : V → Bool} {i j : V}

/-- Prohibit every closed five-walk starting with ij. -/
def NoFive (H : Host) (L : Set67) (i j : V) : Prop :=
  ∀ x y z, L x → L y → L z → H.adj i x → H.adj x y → H.adj y z → H.adj j z → False

theorem NoFive.symm (h : NoFive H L i j) : NoFive H L j i :=
  fun x y z hx hy hz jx xy yz iz =>
    h z y x hz hy hx iz (H.symm yz) (H.symm xy) jx

/-- Starting at i there is a two-step path through the opposite side to
another true vertex with a further neighbour outside both arms. Otherwise
the whole two-step neighbourhood switches across the cut. -/
theorem Defect.path (d : Defect H L p i j) (tf : TriangleFreeOn H L)
    (nb : ¬ Bip H L) (no : NoFive H L i j) :
    ∃ x y z, Arm H L p i x ∧ L y ∧ p y = true ∧ y ≠ i ∧ y ≠ j ∧ H.adj x y ∧
      L z ∧ p z = false ∧ ¬ H.adj i z ∧ ¬ H.adj j z := by
  let A := fun u => ∃ x, Arm H L p i x ∧ H.adj x u
  let B := Arm H L p i
  have ai : A i := by
    obtain ⟨x,hx,px,ix⟩ := d.arm nb
    exact ⟨x,⟨hx,px,ix⟩,H.symm ix⟩
  have nj : ¬ A j := by
    rintro ⟨x,hx,xj⟩
    exact tf i x j d.left hx.1 d.right ⟨hx.2.2,xj,H.symm d.edge⟩
  have cross : ∃ y z, L y ∧ p y = true ∧ A y ∧ L z ∧ p z = false ∧ H.adj y z ∧ ¬ B z := by
    apply Classical.byContradiction
    intro bad
    let q := fun x => if p x then decide (¬ A x) else decide (B x)
    have opp (y z) (hy : L y) (hz : L z) (py : p y = true) (pz : p z = false)
        (yz : H.adj y z) : q y ≠ q z := by
      have same : A y ↔ B z :=
        ⟨fun h => Classical.byContradiction fun b => bad ⟨y,z,hy,py,h,hz,pz,yz,b⟩,
          fun h => ⟨z,h,H.symm yz⟩⟩
      simp [q,py,pz,same]
    apply nb
    refine ⟨q,?_⟩
    intro y z hy hz yz
    by_cases eq : p y = p z
    · rcases d.unique y z hy hz yz eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [q,d.pi',d.pj',ai,nj]
    cases py : p y <;> cases pz : p z
    · exact (eq (py.trans pz.symm)).elim
    · exact Ne.symm (opp z y hz hy pz py (H.symm yz))
    · exact opp y z hy hz py pz yz
    · exact (eq (py.trans pz.symm)).elim
  obtain ⟨y,z,hy,py,ay,hz,pz,yz,miss⟩ := cross
  have yj : y ≠ j := fun e => nj (e ▸ ay)
  obtain ⟨x,hx,xy⟩ := ay
  have iz : ¬ H.adj i z := fun e => miss ⟨hz,pz,e⟩
  exact ⟨x,y,z,hx,hy,py,fun e => iz (e ▸ yz),yj,xy,hz,pz,iz,
    no x y z hx.1 hy hz hx.2.2 xy yz⟩

private theorem two_less {Y : Set67} {u v : V} (hu : Y u) (hv : Y v) (ne : u ≠ v)
    {P : Set67} (sub : ∀ t, P t → Y t) (a : ¬ P u) (b : ¬ P v) :
    count P + 2 ≤ count Y := by
  have lt1 : count P < count (fun t => Y t ∧ t ≠ v) :=
    count_lt (fun x h => ⟨sub _ h,fun e => b (e ▸ h)⟩) ⟨hu,ne⟩ a
  have lt2 : count (fun t => Y t ∧ t ≠ v) < count Y :=
    count_lt (fun _ h => h.1) hv (fun h => h.2 rfl)
  omega

/-- No five-cycle forces two *different* internal positions besides i,j.
The two arms and the further neighbour then exhaust the opposite side. -/
theorem Defect.thin (d : Defect H L p i j) (tf : TriangleFreeOn H L)
    (nb : ¬ Bip H L) (no : NoFive H L i j) (seven : count L ≤ 7) :
    count (Arm H L p i) ≤ 1 := by
  obtain ⟨x,y,z,hx,hy,py,yi,yj,xy,hz,pz,iz,jz⟩ := d.path tf nb no
  obtain ⟨u,v,_,hu,hv,pv,vj,vi,uv,_⟩ := d.symm.path tf nb no.symm
  have diff : y ≠ v := by
    rintro rfl
    exact no x y u hx.1 hy hu.1 hx.2.2 xy (H.symm uv) hu.2.2
  let A := fun t => L t ∧ p t = true
  let P := fun t => A t ∧ t ≠ i ∧ t ≠ j
  have atLeast : 2 ≤ count P := by
    apply Classical.byContradiction
    intro few
    exact diff (one (by omega : count P ≤ 1) ⟨⟨hy,py⟩,yi,yj⟩ ⟨⟨hv,pv⟩,vi,vj⟩)
  have trueSide : count P + 2 ≤ size L p :=
    two_less (u := i) (v := j) ⟨d.left,d.pi'⟩ ⟨d.right,d.pj'⟩
      (fun e => H.loopless j (e ▸ d.edge)) (fun _ h => h.1)
      (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
  have falseSide : count (Arm H L p i) + 2 ≤ size L (flip p) :=
    two_less (u := u) (v := z) ⟨hu.1,by simp [flip,hu.2.1]⟩ ⟨hz,by simp [flip,pz]⟩
      (fun e => jz (e ▸ hu.2.2)) (fun _ h => ⟨h.1,by simp [flip,h.2.1]⟩)
      (fun h => tf i j u d.left d.right hu.1 ⟨d.edge,hu.2.2,H.symm h.2.2⟩)
      (fun h => iz h.2.2)
  have := partition L p
  omega

def Exceptional (H : Host) (L : Set67) (i j : V) : Prop :=
  ∃ p, Defect H L p i j

/-- Either a bipartition of a distinguished subgraph extends to a cut
with all but one edge, or some distinguished edge lies on a five-cycle. -/
theorem exceptional_edge {O : Host} (tf : TriangleFreeOn H L) (seven : count L ≤ 7)
    (nb : ¬ Bip H L) (bip : Bip O L)
    (no : ∀ i j, L i → L j → O.adj i j → NoFive H L i j) :
    ∃ i j, Exceptional H L i j ∧ ¬ O.adj i j := by
  apply Classical.byContradiction
  intro all
  have sub (i j) (h : Exceptional H L i j) : O.adj i j :=
    Classical.byContradiction fun miss => all ⟨i,j,h,miss⟩
  let R := fun i => ∃ j, Exceptional H L i j
  have closed (x y) (hx : L x) (hy : L y) (xy : H.adj x y) (rx : R x) :
      Exceptional H L x y := by
    obtain ⟨j,p,d⟩ := rx
    have few := d.thin tf nb (no x j hx d.right (sub x j ⟨p,d⟩)) seven
    cases py : p y
    · obtain ⟨z,dz⟩ := d.turn nb few
      have arm : Arm H L p x z := by
        have e := dz.pj'
        have ne : z ≠ x := fun h => H.loopless x (h ▸ dz.edge)
        exact ⟨dz.right,by simpa [move,ne] using e,dz.edge⟩
      have yz := one few (x := y) (y := z) ⟨hy,py,xy⟩ arm
      exact ⟨_,yz.symm ▸ dz⟩
    · rcases d.unique _ _ hx hy xy (d.pi'.trans py.symm) with h|h
      · exact ⟨p,h.2.symm ▸ d⟩
      · exact (H.loopless x (h.2 ▸ xy)).elim
  obtain ⟨g,proper⟩ := bip
  obtain ⟨p,i,j,d⟩ := defect tf seven nb
  apply nb
  refine ⟨fun x => if R x then g x else p x,?_⟩
  intro x y hx hy xy
  by_cases rx : R x
  · have edge := closed x y hx hy xy rx
    have ry : R y := by obtain ⟨q,dq⟩ := edge; exact ⟨x,q,dq.symm⟩
    simpa only [if_pos rx,if_pos ry] using proper _ _ hx hy (sub _ _ edge)
  · have ry : ¬ R y := by
      intro ry
      obtain ⟨q,dq⟩ := closed y x hy hx (H.symm xy) ry
      exact rx ⟨y,q,dq.symm⟩
    simp only [if_neg rx,if_neg ry]
    intro eq
    rcases d.unique _ _ hx hy xy eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rx ⟨_,_,d⟩
    · exact rx ⟨_,_,d.symm⟩

end Link

namespace Conflict
variable {G : Host} {d : Labels (Cross G)}

/-- A conflict pentagon is confined to one coordinate. With both coordinates
changing, the counts must be two and three. Two consecutive changes in the
latter coordinate then give a triangle of conflicts. -/
theorem no_five (k : K4Free G) (bip : Link.Bip (outer d) d.L)
    (i j : V) (hi : d.L i) (hj : d.L j) (ij : (outer d).adj i j) :
    Link.NoFive (graph d) d.L i j := by
  intro x y z hx hy hz ix xy yz jz
  have tf := triangleFree k d
  have diag (a b c) (ha : d.L a) (hb : d.L b) (hc : d.L c)
      (ab : (graph d).adj a b) (bc : (graph d).adj b c) :
      ¬ ((d.left c = d.left a ∧ G.adj (d.right c) (d.right a)) ∨
        (d.right c = d.right a ∧ G.adj (d.left c) (d.left a))) :=
    fun ca => tf a b c ha hb hc ⟨ab,bc,ca⟩
  have d1 := diag i j z hi hj hz (.inl ij) jz
  have d2 := diag j z y hj hz hy jz ((graph d).symm yz)
  have d3 := diag z y x hz hy hx ((graph d).symm yz) ((graph d).symm xy)
  have d4 := diag y x i hy hx hi ((graph d).symm xy) ((graph d).symm ix)
  have d5 := diag x i j hx hi hj ((graph d).symm ix) (.inl ij)
  have a := ij.1
  have b := ij.2
  rcases ix with e1|e1 <;> rcases xy with e2|e2 <;>
    rcases yz with e3|e3 <;> rcases jz with e4|e4
  · obtain ⟨q,g⟩ := bip
    have r1 := g i j hi hj ij
    have r2 := g i x hi hx e1
    have r3 := g x y hx hy e2
    have r4 := g y z hy hz e3
    have r5 := g j z hj hz e4
    have five : ∀ u v w t s : Bool, u ≠ v → u ≠ w → w ≠ t → t ≠ s → v ≠ s → False :=
      by intro u v w t s; cases u <;> cases v <;> cases w <;> cases t <;> cases s <;> simp
    exact five _ _ _ _ _ r1 r2 r3 r4 r5
  · have e := a.symm.trans (e1.1.trans (e2.1.trans e3.1))
    exact G.loopless _ (e ▸ e4.2)
  · have e := (e1.1.trans e2.1).symm.trans (a.trans e4.1)
    exact G.loopless _ (e ▸ e3.2)
  · exact d4 (.inl ⟨e1.1.trans e2.1,(e4.1.trans e3.1.symm) ▸ b⟩)
  · have e := e1.1.symm.trans (a.trans (e4.1.trans e3.1.symm))
    exact G.loopless _ (e ▸ e2.2)
  · exact d5 (.inl ⟨a.symm.trans e1.1,by rw [e4.1,e2.1]; exact G.symm e3.2⟩)
  · exact d1 (.inl ⟨(a.trans e4.1).symm,(e2.1.trans e3.1) ▸ G.symm e1.2⟩)
  · exact d2 (.inr ⟨e3.1.trans e4.1.symm,(e1.1.symm.trans a) ▸ G.symm e2.2⟩)
  · have e := (a.trans e4.1).trans (e2.1.trans e3.1).symm
    exact G.loopless _ (e ▸ e1.2)
  · exact d3 (.inl ⟨e2.1.trans e3.1,by rw [← e1.1,← e4.1]; exact b⟩)
  · exact d1 (.inl ⟨(a.trans e4.1).symm,by rw [← e3.1,e1.1]; exact G.symm e2.2⟩)
  · exact d2 (.inr ⟨e3.1.trans e4.1.symm,by rw [← e2.1,← a]; exact G.symm e1.2⟩)
  · exact d1 (.inl ⟨(a.trans e4.1).symm,(e1.1.trans e2.1).symm ▸ G.symm e3.2⟩)
  · exact d4 (.inr ⟨e1.1.trans e2.1,by rw [a,e3.1]; exact e4.2⟩)
  · exact d3 (.inr ⟨e2.1.trans e3.1,(a.trans e4.1) ▸ G.symm e1.2⟩)
  · have e := e1.1.trans (e2.1.trans (e3.1.trans e4.1.symm))
    exact G.loopless _ (e ▸ b)

/-- Orient once for a fixed active paint, allowing every exterior paint.
In particular a fresh choice of active bits after a restriction still
costs exactly one copy of each surviving crossing in the pair. -/
theorem bip_assignment (k : K4Free G) (seven : count d.L ≤ 7)
    (bip : Link.Bip (outer d) d.L) (a : Paint) (sym : ∀ i j, a i j = a j i) :
    ∃ q : V → Bool, ∀ x y, d.L x → d.L y → (graph d).adj x y → q x = q y →
      d.left x ≠ d.left y ∧ q x ≠ a (d.left x) (d.left y) := by
  by_cases h : Link.Bip (graph d) d.L
  · obtain ⟨q,g⟩ := h
    exact ⟨q,fun x y hx hy xy e => (g _ _ hx hy xy e).elim⟩
  obtain ⟨i,j,⟨p,D⟩,inner⟩ :=
    Link.exceptional_edge (triangleFree k d) seven h bip (no_five k bip)
  have diff : d.left i ≠ d.left j := by
    intro eq
    rcases D.edge with e|e
    · exact inner e
    · exact G.loopless _ (eq ▸ e.2)
  let t := a (d.left i) (d.left j)
  let q := fun x => if p x then !t else t
  refine ⟨q,?_⟩
  intro x y hx hy xy eq
  have same : p x = p y := by
    cases px : p x <;> cases py : p y <;> cases ht : t <;> simp [q,px,py,ht] at eq ⊢
  rcases D.unique x y hx hy xy same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨diff,by simp [q,D.pi',t]⟩
  · exact ⟨Ne.symm diff,by simp [q,D.pj',t,sym (d.left x) (d.left y)]⟩

theorem bip_pair (k : K4Free G) (seven : count d.L ≤ 7)
    (bip : Link.Bip (outer d) d.L) (a b : Paint) (sym : ∀ i j, a i j = a j i) :
    ∃ p : V → Bool,
      (∀ i j, d.L i → d.L j → (graph d).adj i j →
        ¬ (p i = chord d a b i j ∧ chord d a b i j = p j)) ∧
      (∀ i j, d.L i → d.L j → (graph d).adj i j →
        ¬ ((!p i) = chord d (fun u v => !a u v) b i j ∧
          chord d (fun u v => !a u v) b i j = (!p j))) := by
  obtain ⟨q,h⟩ := bip_assignment k seven bip a sym
  refine ⟨q,?_,?_⟩
  · rintro x y hx hy xy ⟨e,f⟩
    obtain ⟨diff,miss⟩ := h x y hx hy xy (e.trans f)
    exact miss (by simpa [chord,diff] using e)
  · rintro x y hx hy xy ⟨e,f⟩
    obtain ⟨diff,miss⟩ := h x y hx hy xy (by simpa using e.trans f)
    exact miss (by simpa [chord,diff] using e)

end Conflict
end Erdos151.Order67.Selection32
