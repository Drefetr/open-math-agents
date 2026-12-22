import order67_lean.master.LargeStar38

/-! If precisely three positions disappear, every remaining heavy
position must pay at least two losses when all others are light. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41
open Price20 (heavy)
open private WitnessCore.three from order67_lean.witness.SmallLink
variable {Q H : Host} {x v i : V}

private theorem two_missing (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (only : ∀ z, heavy Q x z → z ≠ v → z = i)
    (size : count (gone Q H x) = 3) :
    ∃ y z, y ≠ z ∧ gone Q H x y ∧ gone Q H x z ∧ Q.adj i y ∧ Q.adj i z := by
  have start := initial e sub
  have step (u t) (gu : gone Q H x u) (xt : Q.adj x t) (ut : Q.adj u t)
      (ne : t ≠ i) : gone Q H x t := by
    by_cases h : t = v
    · exact h.symm ▸ start
    exact light_loss sub p gu xt ut (Classical.byContradiction fun a => ne (only t ⟨xt,a⟩ h))
  by_cases all : ∀ u, gone Q H x u → Q.adj i u
  · obtain ⟨y,xy,vy,yi⟩ := extra m e i
    have gy := step _ _ start xy vy yi
    exact ⟨v,y,distinct vy,start,gy,all _ start,all _ gy⟩
  obtain ⟨u,gu,nu⟩ : ∃ u, gone Q H x u ∧ ¬ Q.adj i u := by
    by_contra bad
    exact all fun u h => Classical.byContradiction fun t => bad ⟨u,h,t⟩
  obtain ⟨y,z,yz,xy,uy,xz,uz⟩ := m.two_triangles gu.1
  have gy := step _ _ gu xy uy (fun h => nu (h ▸ Q.symm uy))
  have gz := step _ _ gu xz uz (fun h => nu (h ▸ Q.symm uz))
  have hit (a b) (ga : gone Q H x a) (gb : gone Q H x b)
      (ua : Q.adj u a) (ub : Q.adj u b) (ab : a ≠ b) : Q.adj i a := by
    obtain ⟨t,xt,at',tu⟩ := extra m ga.1 u
    have ti : t = i := by
      by_contra ne
      have gt := step _ _ ga xt at' ne
      have three := WitnessCore.three gu ga gb (distinct ua) (distinct ub) ab
      rcases (three.2 (by omega) t gt).resolve_left tu with ta|tb
      · exact distinct at' ta.symm
      subst t
      exact k x u a b gu.1 ga.1 gb.1 ⟨ua,at',Q.symm ub⟩
    exact ti ▸ Q.symm at'
  exact ⟨y,z,yz,gy,gz,hit y z gy gz uy uz yz,hit z y gz gy uz uy yz.symm⟩

theorem paid_two (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (only : ∀ z, heavy Q x z → z ≠ v → z = i)
    (size : count (gone Q H x) = 3) : degree H i + 2 ≤ degree Q i := by
  obtain ⟨y,z,ne,gy,gz,iy,iz⟩ := two_missing k m e sub p only size
  let A := fun t => Q.adj i t ∧ t ≠ y
  have low : degree H i < count A :=
    count_lt (fun _ h => ⟨(sub h).1,fun q => gy.2 (q ▸ (show support H _ from ⟨i,H.symm h⟩))⟩)
      ⟨iz,ne.symm⟩ (fun h => gz.2 ⟨i,H.symm h⟩)
  have hi : count A < degree Q i := count_lt (fun _ h => h.1) iy (fun a => a.2 rfl)
  omega

end Erdos151.Order67.Master.LargeStar
