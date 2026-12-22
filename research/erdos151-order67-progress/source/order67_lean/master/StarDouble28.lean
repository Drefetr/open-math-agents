import order67_lean.master.StarOutside28

/-! A degree-four vertex of the remainder cannot survive two adjacent
starts. The two prescribed subsets of its link are disjoint. If they
cover the link they give a cut. Otherwise a free neighbour has two
neighbours in the link, giving a cut that can be oriented for at least
one of the two prescriptions. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q F K L : Host} {X Y : Set67} {v i j : V}

private theorem restore_cut (s : support K v) (c : Failure.Critical K X)
    (sub : Sub K F) (b : V → Bool)
    (proper : ∀ x y, F.adj v x → F.adj v y → F.adj x y → b x ≠ b y)
    (fixed : ∀ x, F.adj v x → X x → b x = true) : False := by
  obtain ⟨u,e⟩ := s
  have old := c.minimal (minus K v) (cut_sub ..) (fun rev => (rev e).2.1 rfl)
  exact c.bad (Failure.restore_prescribed old b
    (fun x y a h t => proper x y (sub a) (sub h) (sub t)) (fun x h t => fixed x (sub t) h))

theorem separate_four (k : K4Free F) (d : degree F v ≤ 4)
    (a : Sub K F) (b : Sub L F) (c : Failure.Critical K X) (e : Failure.Critical L Y)
    (s : support K v) (t : support L v)
    (indX : ∀ x y, F.adj v x → F.adj v y → X x → X y → ¬ F.adj x y)
    (indY : ∀ x y, F.adj v x → F.adj v y → Y x → Y y → ¬ F.adj x y)
    (dis : ∀ x, F.adj v x → X x → ¬ Y x) : False := by
  by_cases free : ∃ u, F.adj v u ∧ ¬ X u ∧ ¬ Y u
  case neg =>
    have xy (x : V) (h : F.adj v x) (n : ¬ X x) : Y x :=
      Classical.byContradiction (fun p => free ⟨x,h,n,p⟩)
    apply restore_cut s c a (fun x => decide (X x)) _ (fun _ _ hx => decide_eq_true hx)
    intro x y vx vy edge eq
    have he : X x ↔ X y := by simpa using eq
    by_cases p : X x
    · exact indX x y vx vy p (he.mp p) edge
    exact indY x y vx vy (xy x vx p) (xy y vy (mt he.mpr p)) edge
  obtain ⟨u,vu,ux,uy⟩ := free
  have ku : K.adj v u := by
    by_contra h
    have lt : degree K v < degree F v := count_lt (fun _ q => a q) (v := u) vu h
    have := four c v s
    omega
  obtain ⟨r,w,rw,ur,vr,uw,vw⟩ := c.two ux (K.symm ku)
  let P := fun x => F.adj v x ∧ x ≠ u ∧ ¬ F.adj u x
  have one : count P ≤ 1 := by
    let A := fun x => x = r ∨ x = w
    let B := fun x => x = u ∨ A x
    have x : count (fun x => x = r) < count A :=
      count_lt (fun _ h => .inl h) (v := w) (.inr rfl) rw.symm
    rw [count_singleton] at x
    have y : count A < count B :=
      count_lt (fun _ h => .inr h) (v := u) (.inl rfl)
        (fun q => q.elim (fun h => K.loopless r (h ▸ ur)) (fun h => K.loopless w (h ▸ uw)))
    have z : count P + count B ≤ degree F v := by
      apply count_disjoint_le (fun _ h => h.1)
      · rintro _ (rfl|rfl|rfl)
        · exact vu
        · exact a vr
        exact a vw
      rintro _ h (rfl|rfl|rfl)
      · exact h.2.1 rfl
      · exact h.2.2 (a ur)
      exact h.2.2 (a uw)
    omega
  have cut : ∀ x y, F.adj v x → F.adj v y → F.adj x y →
      decide (F.adj u x) ≠ decide (F.adj u y) := by
    intro x y vx vy edge eq
    have he : F.adj u x ↔ F.adj u y := by simpa using eq
    by_cases p : F.adj u x
    · exact k v u x y vu vx vy ⟨p,edge,F.symm (he.mp p)⟩
    have q := mt he.mpr p
    have neq : x ≠ u := fun h => q (h ▸ edge)
    have neq' : y ≠ u := fun h => p (h ▸ F.symm edge)
    exact F.loopless y ((Exterior41.one one ⟨vx,neq,p⟩ ⟨vy,neq',q⟩) ▸ edge)
  by_cases first : ∀ x, F.adj v x → X x → F.adj u x
  · exact restore_cut s c a _ cut (fun x h p => decide_eq_true (first x h p))
  obtain ⟨x,h,g,r0⟩ := Classical.not_forall.mp first |>.imp fun _ z =>
    (Classical.not_imp.mp z).imp_right (fun p => Classical.not_imp.mp p)
  have px : P x := ⟨h,fun eq => ux (eq ▸ g),r0⟩
  apply restore_cut t e b _ cut
  intro y vy gy
  apply decide_eq_true
  by_contra no
  have py : P y := ⟨vy,fun eq => uy (eq ▸ gy),no⟩
  exact dis x h g ((Exterior41.one one py px) ▸ gy)

end Erdos151.Order67.Master.SmallStar
