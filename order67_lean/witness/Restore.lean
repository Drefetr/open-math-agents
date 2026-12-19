import order67_lean.witness.Basic

/-! Extension at a single centre uses the colours on the remainder of Q.
No clique bound, degree bound or assumption about the ambient host enters. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction

variable {V : Type} {Q : Graph V} {v : V} {c : V → V → Bool}

/-- Keep the vertex set and remove all edges at the centre. -/
def withoutVertex (Q : Graph V) (v : V) : Graph V :=
  restrict Q (fun x => x ≠ v)

/-- Try the given orientation of the split first. If an internal edge would
make a monochromatic triangle, flip both parts. Uniqueness up to reversal
ensures the flip fixes every conflict with the old colouring. -/
private theorem orient (sym : ∀ x y, c x y = c y x) (s : Split Q (Q.adj v)) :
    ∃ a : V → Bool, ∀ x y, Q.adj v x → Q.adj v y → Q.adj x y →
      ¬ (a x = c x y ∧ c x y = a y) := by
  obtain ⟨b,one⟩ := s
  by_cases conflict : ∃ i j, Q.adj v i ∧ Q.adj v j ∧ Q.adj i j ∧
      b i = c i j ∧ c i j = b j
  · obtain ⟨i,j,vi,vj,ij,h,k⟩ := conflict
    refine ⟨fun x => !(b x), ?_⟩
    rintro x y vx vy xy ⟨p,q⟩
    have eq : b x = b y := by simpa using p.trans q
    rcases one vx vy xy eq vi vj ij (h.trans k) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have bad : (!b x) = b x := p.trans h.symm
      cases e : b x <;> simp [e] at bad
    · have bad : (!b x) = b x := p.trans ((sym x y).trans k)
      cases e : b x <;> simp [e] at bad
  · exact ⟨b,fun x y vx vy xy bad => conflict ⟨x,y,vx,vy,xy,bad⟩⟩

/-- The same good colouring is retained on every old edge. On triangles
through the centre the two spokes have the orientation chosen above. -/
theorem restore_vertex (hc : Good (withoutVertex Q v) c) (s : Split Q (Q.adj v)) :
    ∃ f, Good Q f ∧ ∀ i j, (withoutVertex Q v).adj i j → f i j = c i j := by
  classical
  obtain ⟨a,ok⟩ := orient hc.1 s
  let f (x y : V) := if x = v then a y else if y = v then a x else c x y
  have keep (x y : V) (hx : x ≠ v) (hy : y ≠ v) : f x y = c x y := by
    simp [f,hx,hy]
  have fs (x y : V) : f x y = f y x := by
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [f,hx,hy,hc.1 x y]
  have centre (x y : V) (vx : Q.adj v x) (xy : Q.adj x y) (yv : Q.adj y v) :
      ¬ (f v x = f x y ∧ f x y = f y v) := by
    have hx : x ≠ v := fun e => Q.loopless v (e ▸ vx)
    have hy : y ≠ v := fun e => Q.loopless v (e ▸ yv)
    rw [fs y v, keep x y hx hy]
    simpa only [f, if_true] using ok x y vx (Q.symm yv) xy
  refine ⟨f,⟨fs,?_⟩,fun i j e => keep i j e.2.1 e.2.2⟩
  rintro x y z xy yz zx ⟨p,q⟩
  by_cases hx : x = v
  · subst x
    exact centre y z xy yz zx ⟨p,q⟩
  by_cases hy : y = v
  · subst y
    exact centre z x yz zx xy ⟨q,(p.trans q).symm⟩
  by_cases hz : z = v
  · subst z
    exact centre x y zx xy yz ⟨(p.trans q).symm,p⟩
  rw [keep x y hx hy, keep y z hy hz] at p
  rw [keep y z hy hz, keep z x hz hx] at q
  exact hc.2 x y z ⟨xy,hx,hy⟩ ⟨yz,hy,hz⟩ ⟨zx,hz,hx⟩ ⟨p,q⟩

/-- Positive incidence makes the deletion proper. -/
theorem colourable_without_vertex (m : Minimal Q) (hv : support Q v) :
    Colourable (withoutVertex Q v) := by
  obtain ⟨y,vy⟩ := hv
  exact m.2 (withoutVertex Q v) (fun _ _ e => e.1) (fun le => (le vy).2.1 rfl)

/-- Restoration would contradict intrinsic noncolourability. -/
theorem no_split (m : Minimal Q) (hv : support Q v) : ¬ Split Q (Q.adj v) := by
  obtain ⟨c,hc⟩ := colourable_without_vertex m hv
  intro s
  obtain ⟨f,hf,_⟩ := restore_vertex hc s
  exact m.1 ⟨f,hf⟩

end Erdos151.Order67.WitnessCore
