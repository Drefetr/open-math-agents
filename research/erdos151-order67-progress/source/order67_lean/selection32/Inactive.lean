import order67_lean.selection32.Insert
import order67_lean.selection32.Six

/-! A single, order-independent inactive start for all retained cases.
For seven positions a balanced split with one exceptional chord gives
two orientations one way and one the other, costing at most eleven. -/

namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Link

theorem xor_seven {G : Host} {Y : Set67} {c : Triple} (adm : Admissible G Y c)
    (one : UniqueCopy G Y c) (L : Set67) (sub : ∀ x, L x → Y x)
    (chord : ∀ x y, L x → L y → G.adj x y → (marked G).adj x y)
    (tf : WitnessCore.TriangleFreeOn G L) (n : count L = 7) :
    ∃ u, Legal G L c u ∧ copies L u ≤ 11 := by
  by_cases bip : Bip G L
  · obtain ⟨p,hp,sz⟩ := small_side bip
    refine ⟨fun _ => p,fun _ x y hx hy e h => hp x y hx hy e (h.1.trans h.2),?_⟩
    change size L p + size L p + size L p ≤ 11
    omega
  obtain ⟨p,i,j,d,hp,hf⟩ := balanced tf (by omega) bip
  let u : Spokes := fun k => if c k i j then Link.flip p else p
  have sym (k) := (adm k).1
  refine ⟨u,?_,?_⟩
  · intro k x y hx hy e
    by_cases h : c k i j = true
    · simp only [u,h,if_true]
      rintro ⟨a,b⟩
      have same : p x = p y := by simpa [Link.flip] using a.trans b
      rcases d.unique _ _ hx hy e same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [Link.flip,d.pi',h] at a
      · simp [Link.flip,d.pj',sym k x y,h] at a
    · simp only [u,h]
      rintro ⟨a,b⟩
      rcases d.unique _ _ hx hy e (a.trans b) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h (a.symm.trans d.pi')
      · exact h ((sym k y x).trans (a.symm.trans d.pj'))
  · have part := partition L p
    have exact1 := one i j ⟨chord i j d.left d.right d.edge,sub i d.left,sub j d.right⟩
    have cost (k) : used L u k = if c k i j then size L (Link.flip p) else size L p := by
      cases e : c k i j <;> simp [used,u,e,size]
    rw [copies,cost,cost,cost]
    cases a : c 0 i j <;> cases b : c 1 i j <;> cases f : c 2 i j <;>
      simp [a,b,f] at exact1 ⊢ <;> omega

/-- The stronger missing-colour property suffices for the zero-surplus
    improvement independently at every triangle-free inactive link. -/
theorem inactive_start {G : Host} {i0 : Nat} (k : K4Free G)
    (room : count (inactive G) ≤ i0) (sm : count (inactive G) ≤ 8) :
    ∃ c, Admissible G (inactive G) c ∧ Cover G (inactive G) c ∧
      UniqueCopy G (inactive G) c ∧ Bonus G i0 c := by
  by_cases six : i0 ≤ 6
  · obtain ⟨col,prop,miss⟩ := Small.shade k (Nat.le_trans room six)
    have proper : Proper G (inactive G) col := fun _ _ e => prop _ _ e.2.1 e.2.2 e.1.1
    obtain ⟨adm,cover,one⟩ := difference_exact proper
    refine ⟨difference col,adm,cover,one,?_⟩
    intro L sub _ tf _ _
    obtain ⟨a,off⟩ := miss L sub tf
    obtain ⟨u,ok,spr,cost⟩ := zero_spokes (G := G) (L := L) (col := col)
      (fun x y hx hy => prop x y (sub x hx) (sub y hy)) ⟨fun _ => a,off,fun _ _ _ _ _ => rfl⟩
    exact ⟨u,ok,fun _ => spr,by omega⟩
  obtain ⟨c,adm,cover,one⟩ := four_start (four_eight k sm)
  refine ⟨c,adm,cover,one,?_⟩
  intro L sub chords tf _ bonus
  have n := bonus.resolve_left six
  obtain ⟨u,ok,cost⟩ := xor_seven adm one L sub chords tf n
  exact ⟨u,ok,fun h => (by omega : False).elim,by simpa [n,qStep,six] using cost⟩

end Erdos151.Order67.Selection32
