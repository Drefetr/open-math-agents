import order67_lean.master.Drops22

/-! Every nonempty isolated subset of a link of a minimal obstruction
has at least eight vertices. Delete the spokes only to this subset,
and apply the one-edge orientation argument within the subset. -/
namespace Erdos151.Order67.Master.Thirteen
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {x : V} {S : Set67}

private theorem orient {c : Paint} (sym : ∀ i j, c i j = c j i) (s : WitnessCore.Split Q S) :
    ∃ a : V → Bool, ∀ i j, S i → S j → Q.adj i j →
      ¬ (a i = c i j ∧ c i j = a j) := by
  obtain ⟨b,one⟩ := s
  by_cases conflict : ∃ i j, S i ∧ S j ∧ Q.adj i j ∧ b i = c i j ∧ c i j = b j
  · obtain ⟨i,j,vi,vj,ij,h,k⟩ := conflict
    refine ⟨fun x => !(b x), ?_⟩
    rintro x y vx vy xy ⟨p,q⟩
    have eq : b x = b y := by simpa using p.trans q
    rcases one vx vy xy eq vi vj ij (h.trans k) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have bad : (!b x) = b x := p.trans h.symm
      cases e : b x <;> simp [e] at bad
    · have bad : (!b x) = b x := p.trans ((sym x y).trans k)
      cases e : b x <;> simp [e] at bad
  exact ⟨b,fun i j vi vj ij bad => conflict ⟨i,j,vi,vj,ij,bad⟩⟩

theorem isolated_link (k : K4Free Q) (m : Minimal Q)
    (sub : ∀ i, S i → Q.adj x i)
    (cl : ∀ i j, S i → Q.adj x j → Q.adj i j → S j)
    (few : count S ≤ 7) (i : V) (si : S i) : False := by
  let H : Host := {
    adj := fun y z => Q.adj y z ∧ (y = x → ¬ S z) ∧ (z = x → ¬ S y)
    symm := fun e => ⟨Q.symm e.1,e.2.2,e.2.1⟩
    loopless := fun y e => Q.loopless y e.1 }
  obtain ⟨c,hc⟩ := m.2 H (fun _ _ e => e.1) (fun t => (t (sub i si)).2.1 rfl si)
  have tf : WitnessCore.TriangleFreeOn Q S :=
    fun i j l a b c => k x i j l (sub i a) (sub j b) (sub l c)
  obtain ⟨a,ok⟩ := orient hc.1 (WitnessCore.split_of_le_seven tf few)
  let t (i : V) := if S i then a i else c x i
  let b (y z : V) := if y = x then t z else if z = x then t y else c y z
  have keep (y z : V) (hy : y ≠ x) (hz : z ≠ x) : b y z = c y z := by
    simp [b,hy,hz]
  have bs (y z : V) : b y z = b z y := by
    by_cases hy : y = x <;> by_cases hz : z = x <;> simp [b,hy,hz,hc.1 y z]
  have centre (y z : V) (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (b x y = b y z ∧ b y z = b z x) := by
    have hy : y ≠ x := fun e => Q.loopless x (e ▸ xy)
    have hz : z ≠ x := fun e => Q.loopless x (e ▸ zx)
    rw [bs z x, keep y z hy hz]
    by_cases sy : S y
    · have sz := cl y z sy (Q.symm zx) yz
      simpa only [b,t,if_true,if_pos sy,if_pos sz] using ok y z sy sz yz
    have sz : ¬ S z := fun h => sy (cl z y h xy (Q.symm yz))
    have bad := hc.2 x y z ⟨xy,fun _ => sy,fun e => (hy e).elim⟩
      ⟨yz,fun e => (hy e).elim,fun e => (hz e).elim⟩ ⟨zx,fun e => (hz e).elim,fun _ => sz⟩
    simpa only [b,t,if_true,if_neg sy,if_neg sz,hc.1 z x] using bad
  apply m.1
  refine ⟨b,bs,?_⟩
  rintro y z l yz zl ly ⟨p,q⟩
  by_cases hy : y = x
  · subst y
    exact centre z l yz zl ly ⟨p,q⟩
  by_cases hz : z = x
  · subst z
    exact centre l y zl ly yz ⟨q,(p.trans q).symm⟩
  by_cases hl : l = x
  · subst l
    exact centre y z ly yz zl ⟨(p.trans q).symm,p⟩
  rw [keep y z hy hz, keep z l hz hl] at p
  rw [keep z l hz hl, keep l y hl hy] at q
  exact hc.2 y z l ⟨yz,fun e => (hy e).elim,fun e => (hz e).elim⟩
    ⟨zl,fun e => (hz e).elim,fun e => (hl e).elim⟩
    ⟨ly,fun e => (hl e).elim,fun e => (hy e).elim⟩ ⟨p,q⟩

end Erdos151.Order67.Master.Thirteen
