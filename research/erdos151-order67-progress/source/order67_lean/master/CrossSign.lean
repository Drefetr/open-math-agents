import order67_lean.selection32.Conflict
import order67_lean.reduction.Signing

/-! Extend an exterior colouring to a partial signing by using the
crossing labels. A triangle with two active ends is either unsigned
or has opposite crossing signs. A triangle with one active end has
a crossing sign opposite its exterior edge. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Selection32 Selection32.Conflict
open scoped Classical

theorem outside_empty {G : Host} (stop : NoSigning G) (d : Labels (Cross G)) (b : Paint)
    (good : Good (inherited G (Selection32.outside G)) b) (p : V → Option Bool)
    (inside : ∀ i j, d.L i → d.L j → d.right i = d.right j →
      G.adj (d.left i) (d.left j) → p i = (p j).map Bool.not)
    (away : ∀ i j, d.L i → d.L j → d.left i = d.left j → G.adj (d.right i) (d.right j) →
      p i = some (!(b (d.right i) (d.right j))) ∨ p j = some (!(b (d.right i) (d.right j)))) :
    ∀ x y, Selection32.outside G x → Selection32.outside G y → ¬ (marked G).adj x y := by
  let s : Sign V := fun x y =>
    if (marked G).adj x y then
      if active G x then (if active G y then none else p (d.tag x y))
      else if active G y then p (d.tag y x) else some (b x y)
    else none
  let mix := fun x y z => Has s false x y z ↔ Has s true x y z
  have rot {x y z} (h : mix y z x) : mix x y z := by
    simpa only [mix,Has,or_assoc,or_left_comm,or_comm] using h
  have two {x y z} (t : Tri (marked G) x y z)
      (a : active G x) (u : active G y) (v : ¬ active G z) : mix x y z := by
    obtain ⟨i,l,r⟩ := d.hit x z ⟨a,v,(marked G).symm t.2.2⟩
    obtain ⟨j,l',r'⟩ := d.hit y z ⟨u,v,t.2.1⟩
    have q := inside _ _ i j (r.trans r'.symm) (by rw [l,l']; exact t.1.1)
    simp only [mix,Has,s,t.1,t.2.1,t.2.2,a,u,v,if_true,if_false,q]
    cases p (d.tag y z) with
    | none => simp
    | some c => cases c <;> simp
  have one {x y z} (t : Tri (marked G) x y z)
      (a : active G x) (u : ¬ active G y) (v : ¬ active G z) : mix x y z := by
    obtain ⟨i,l,r⟩ := d.hit x y ⟨a,u,t.1⟩
    obtain ⟨j,l',r'⟩ := d.hit x z ⟨a,v,(marked G).symm t.2.2⟩
    have q := away _ _ i j (l.trans l'.symm) (by rw [r,r']; exact t.2.1.1)
    rw [r,r'] at q
    simp only [mix,Has,s,t.1,t.2.1,t.2.2,a,u,v,if_true,if_false]
    rcases q with q|q <;> rw [q] <;> cases b y z <;> simp
  have valid : Mixed (marked G) s := by
    intro x y z t
    change mix x y z
    by_cases a : active G x
    · by_cases u : active G y
      · by_cases v : active G z
        · simp [mix,Has,s,a,u,v]
        exact two t a u v
      by_cases v : active G z
      · exact rot (rot (two t.rotate.rotate v a u))
      exact one t a u v
    by_cases u : active G y
    · by_cases v : active G z
      · exact rot (two t.rotate u v a)
      exact rot (one t.rotate u v a)
    by_cases v : active G z
    · exact rot (rot (one t.rotate.rotate v a u))
    have h := good.2 x y z ⟨t.1,a,u⟩ ⟨t.2.1,u,v⟩ ⟨t.2.2,v,a⟩
    simp only [mix,Has,s,t.1,t.2.1,t.2.2,a,u,v,if_true,if_false]
    revert h
    cases b x y <;> cases b y z <;> cases b z x <;> simp
  intro x y a u e
  change ¬ active G x at a
  change ¬ active G y at u
  apply stop s
  refine ⟨?_,?_,valid,⟨x,y,b x y,by simp [s,e,a,u]⟩⟩
  · intro i j
    have sym := propext (show (marked G).adj i j ↔ (marked G).adj j i from
      ⟨fun h => (marked G).symm h,fun h => (marked G).symm h⟩)
    by_cases l : active G i <;> by_cases r : active G j <;> simp [s,l,r,sym,good.1 i j]
  intro i j c h
  by_cases m : (marked G).adj i j
  · exact m
  simp [s,m] at h

end Erdos151.Order67.Master
