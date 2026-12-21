import order67_lean.master.Drops22
import order67_lean.master.Price20
import Batteries.Tactic.OpenPrivate

/-! Losses from a deleted link position. A surviving light neighbour
has to retain every edge. An eight-centre in a critical failure needs
at least two nonlight neighbours by the free diamond test. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41 Price20
open scoped Classical
open private WitnessCore.three from order67_lean.witness.SmallLink
variable {Q H : Host} {x v : V} {X : Set67}

theorem distinct {u v : V} (h : Q.adj u v) : u ≠ v := fun e => Q.loopless _ (e ▸ h)

theorem extra (m : Minimal Q) (e : Q.adj x v) (b : V) :
    ∃ i, Q.adj x i ∧ Q.adj v i ∧ i ≠ b := by
  obtain ⟨i,j,ne,xi,vi,xj,vj⟩ := m.two_triangles e
  by_cases h : i = b
  · exact ⟨j,xj,vj,fun q => ne (h.trans q.symm)⟩
  exact ⟨i,xi,vi,h⟩

private theorem twoHeavy (p : Failure.Critical H X) (hx : Failure.free H X x)
    (d : degree H x = 8) (fr : ∀ i, H.adj x i → Failure.free H X i)
    (few : ∀ i j, H.adj x i → H.adj x j → degree H i ≠ 8 → degree H j ≠ 8 → i = j) :
    False := by
  have need (i) (xi : H.adj x i) (di : degree H i = 8) :
      ∃ j, H.adj x j ∧ H.adj i j ∧ degree H j ≠ 8 := by
    obtain ⟨j,z,ne,xj,ij,xz,iz⟩ := p.two hx.2 xi
    by_cases hj : degree H j = 8
    · by_cases hz : degree H z = 8
      · exact (PrescribedDiamond.impossible p hx (fr i xi) (fr j xj) (fr z xz)
          d di hj hz xi xj xz ij iz ne).elim
      exact ⟨z,xz,iz,hz⟩
    exact ⟨j,xj,ij,hj⟩
  have light (i j) (xi : H.adj x i) (xj : H.adj x j) (ij : H.adj i j) :
      degree H i = 8 ∨ degree H j = 8 := by
    by_cases a : degree H i = 8
    · exact .inl a
    exact .inr (Classical.byContradiction fun b => distinct ij (few _ _ xi xj a b))
  obtain ⟨i,xi⟩ := hx.1
  obtain ⟨j,_,_,xj,ij,_⟩ := p.two hx.2 xi
  obtain ⟨u,xu,du⟩ : ∃ u, H.adj x u ∧ degree H u = 8 := by
    rcases light i j xi xj ij with a|b
    · exact ⟨i,xi,a⟩
    exact ⟨j,xj,b⟩
  obtain ⟨w,xw,uw,dw⟩ := need u xu du
  obtain ⟨a,b,ne,xa,ua,xb,ub⟩ := p.two hx.2 xu
  obtain ⟨z,xz,uz,nw⟩ : ∃ z, H.adj x z ∧ H.adj u z ∧ z ≠ w := by
    by_cases e : a = w
    · exact ⟨b,xb,ub,fun q => ne (e.trans q.symm)⟩
    exact ⟨a,xa,ua,e⟩
  have dz : degree H z = 8 := Classical.byContradiction fun h => nw (few _ _ xz xw h dw)
  obtain ⟨t,xt,zt,dt⟩ := need z xz dz
  have := few _ _ xt xw dt dw
  subst t
  exact p.four x u z w xu xz xw ⟨uz,zt,H.symm uw⟩

def gone (Q H : Host) (x i : V) := Q.adj x i ∧ ¬ support H i

theorem light_loss (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    {i j : V} (hi : gone Q H x i) (xj : Q.adj x j) (ij : Q.adj i j)
    (dj : degree Q j = 8) : gone Q H x j := by
  refine ⟨xj,fun sj => ?_⟩
  have low := p.eight (show Failure.free H (prescribed Q x v) j from ⟨sj,fun h => h.2.2 xj⟩)
  have lt : degree H j < degree Q j := count_lt (fun _ e => (sub e).1) (Q.symm ij)
    (fun e => hi.2 ⟨_,H.symm e⟩)
  omega

theorem size_loss (sub : Sub H (minus Q v)) (x : V) :
    count (gone Q H x) + degree H x ≤ degree Q x :=
  count_disjoint_le (fun _ e => e.1) (fun _ e => (sub e).1)
    (fun _ e t => e.2 ⟨_,H.symm t⟩)

theorem initial (e : Q.adj x v) (sub : Sub H (minus Q v)) : gone Q H x v :=
  ⟨e,fun ⟨_,t⟩ => (sub t).2.1 rfl⟩

theorem no_centre (_e : Q.adj x v) (sub : Sub H (minus Q v))
    (p : Failure.Critical H (prescribed Q x v))
    (few : ∀ i j, heavy Q x i → heavy Q x j → i ≠ v → j ≠ v → i = j)
    (loss : degree Q x ≤ count (gone Q H x) + 8) : ¬ support H x := by
  intro sx
  have hx : Failure.free H (prescribed Q x v) x := ⟨sx, fun h => h.2.1 rfl⟩
  have dx := p.eight hx
  have := size_loss sub x
  have fr (i) (xi : H.adj x i) : Failure.free H (prescribed Q x v) i :=
    ⟨⟨_,H.symm xi⟩,fun a => a.2.2 (sub xi).1⟩
  have hit (i) (xi : H.adj x i) (di : degree H i ≠ 8) : heavy Q x i := by
    have := p.eight (fr i xi)
    have := degree_mono (sub.trans (cut_sub ..)) i
    exact ⟨(sub xi).1,by omega⟩
  exact twoHeavy p hx (by omega) fr fun i j xi xj di dj =>
    few i j (hit i xi di) (hit j xj dj) (sub xi).2.2 (sub xj).2.2

theorem no_one (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v)
    (top : degree Q x ≤ 12)
    (none : ∀ i, heavy Q x i → i = v)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v)) :
    ¬ support H x := by
  have g := initial e sub
  have step (i j) (gi : gone Q H x i) (xj : Q.adj x j) (ij : Q.adj i j) : gone Q H x j := by
    by_cases l : degree Q j = 8
    · exact light_loss sub p gi xj ij l
    exact (none j ⟨xj,l⟩).symm ▸ g
  obtain ⟨i,j,ij,xi,vi,xj,vj⟩ := m.two_triangles e
  have gi := step _ _ g xi vi
  have gj := step _ _ g xj vj
  obtain ⟨t,xt,it,tv⟩ := extra m xi v
  have gt := step _ _ gi xt it
  have tj : t ≠ j := by
    intro a
    subst t
    exact k x v i j e xi xj ⟨vi,it,Q.symm vj⟩
  have gt3 := WitnessCore.three g gi gj (distinct vi) (distinct vj) ij
  have more : 4 ≤ count (gone Q H x) := by
    by_contra low
    exact (gt3.2 (by omega) _ gt).elim tv (fun h => h.elim (distinct it).symm tj)
  apply no_centre e sub p _ (by omega)
  exact fun i _ hi _ ne _ => (ne (none i hi)).elim

theorem lost_three (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v)
    (few : ∀ i j, heavy Q x i → heavy Q x j → i ≠ v → j ≠ v → i = j)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v)) :
    3 ≤ count (gone Q H x) := by
  have g := initial e sub
  have step (i j) (gi : gone Q H x i) (xj : Q.adj x j) (ij : Q.adj i j)
      (_jv : j ≠ v) (keep : ¬ gone Q H x j) : heavy Q x j := by
    exact ⟨xj,fun d => keep (light_loss sub p gi xj ij d)⟩
  obtain ⟨i,j,ij,xi,vi,xj,vj⟩ := m.two_triangles e
  have one (u t) (xu : Q.adj x u) (vu : Q.adj v u) (xt : Q.adj x t)
      (vt : Q.adj v t) (ne : u ≠ t) (nt : ¬ gone Q H x t) :
      3 ≤ count (gone Q H x) := by
    have ht := step _ _ g xt vt (distinct vt).symm nt
    have gu := light_loss sub p g xu vu (Classical.byContradiction fun h =>
      ne (few _ _ ⟨xu,h⟩ ht (distinct vu).symm (distinct vt).symm))
    obtain ⟨r,xr,ur,rv⟩ := extra m xu v
    have gr := light_loss sub p gu xr ur (Classical.byContradiction fun h => by
      have rt := few _ _ ⟨xr,h⟩ ht rv (distinct vt).symm
      subst r
      exact k x v u t e xu xt ⟨vu,ur,Q.symm vt⟩)
    exact (WitnessCore.three g gu gr (distinct vu) rv.symm (distinct ur)).1
  by_cases ni : gone Q H x i
  · by_cases nj : gone Q H x j
    · exact (WitnessCore.three g ni nj (distinct vi) (distinct vj) ij).1
    exact one i j xi vi xj vj ij nj
  exact one j i xj vj xi vi ij.symm ni

end Erdos151.Order67.Master.LargeStar
