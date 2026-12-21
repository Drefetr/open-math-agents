import order67_lean.master.Omit
import order67_lean.master.Signing

/-! Removing one marked neighbour of a mixed vertex of marked degree
five releases a spoke. If every surviving spoke were forced by a triangle,
following the forcing triangles would create a four-cycle in its link. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {S : Set67} {x : V} {c : Paint}

private theorem cover_five {P : Set67} {a b d e w : V} (sz : count P = 5)
    (ha : P a) (hb : P b) (hd : P d) (he : P e) (hw : P w)
    (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e)
    (wa : w ≠ a) (wb : w ≠ b) (wd : w ≠ d) (we : w ≠ e) :
    ∀ z, P z → z = a ∨ z = b ∨ z = d ∨ z = e ∨ z = w := by
  let U : Set67 := fun z => z = e ∨ z = w
  let T : Set67 := fun z => z = d ∨ U z
  let B : Set67 := fun z => z = b ∨ T z
  let A : Set67 := fun z => z = a ∨ B z
  have u : count (fun z => z = w) < count U :=
    count_lt (fun _ h => .inr h) (.inl rfl) we.symm
  rw [count_singleton] at u
  have t : count U < count T := count_lt (fun _ h => .inr h) (.inl rfl)
    (fun h => h.elim de wd.symm)
  have r : count T < count B := count_lt (fun _ h => .inr h) (.inl rfl)
    (fun h => h.elim bd (fun g => g.elim be wb.symm))
  have s : count B < count A := count_lt (fun _ h => .inr h) (.inl rfl)
    (fun h => h.elim ab (fun g => g.elim ad (fun j => j.elim ae wa.symm)))
  intro z hz
  apply Classical.byContradiction
  intro miss
  have le : count A < count P := by
    refine count_lt ?_ hz miss
    intro v hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
  omega

private theorem released (k : K4Free G) (stop : NoSigning G) (size : degree (marked G) x = 5)
    {w y : V} (hw : (marked G).adj x w) (missing : ¬ S w)
    (hy : (inherited G S).adj x y) (good : Good (inherited G S) c) :
    ∃ v, (inherited G S).adj x v ∧ ∀ z, Tri (inherited G S) x v z → c v z ≠ c z x := by
  let Q := inherited G S
  apply Classical.byContradiction
  intro none
  have step (v : V) (hv : Q.adj x v) : ∃ z, Q.adj x z ∧ Q.adj v z ∧
      c v z = c x z ∧ c x v ≠ c x z := by
    have force : ∃ z, Tri Q x v z ∧ c v z = c z x := by
      apply Classical.byContradiction
      intro h
      exact none ⟨v,hv,fun z t e => h ⟨z,t,e⟩⟩
    obtain ⟨z,t,e⟩ := force
    have ch := good.2 x v z t.1 t.2.1 t.2.2
    have cv : c v z = c x z := e.trans (good.1 _ _)
    exact ⟨z,Q.symm t.2.2,t.2.1,cv,fun f => ch ⟨f.trans cv.symm,e⟩⟩
  obtain ⟨b,hb,yb,cb,d1⟩ := step _ hy
  obtain ⟨d,hd,bd,cd,d2⟩ := step _ hb
  obtain ⟨e,he,de,ce,d3⟩ := step _ hd
  obtain ⟨a,ha,ea,ca,d4⟩ := step _ he
  have yd : y ≠ d := by
    rintro rfl
    rw [good.1] at cb
    exact d2 (cb.symm.trans cd)
  have be : b ≠ e := by
    rintro rfl
    rw [good.1] at cd
    exact d3 (cd.symm.trans ce)
  have ye : y ≠ e := by
    rintro rfl
    exact k x y b d hy.1.1 hb.1.1 hd.1.1 ⟨yb.1.1,bd.1.1,de.1.1⟩
  have away {z : V} (h : Q.adj x z) : w ≠ z := fun eq => missing (eq.symm ▸ h.2.2)
  have cover := cover_five (P := (marked G).adj x) size hy.1 hb.1 hd.1 he.1 hw
    (fun h => d1 (congrArg (c x) h)) yd ye (fun h => d2 (congrArg (c x) h)) be
    (fun h => d3 (congrArg (c x) h)) (away hy) (away hb) (away hd) (away he)
  have same : a = y := by
    rcases cover a ha.1 with h|h|h|h|h
    · exact h
    · subst a
      exact (k x b d e hb.1.1 hd.1.1 he.1.1 ⟨bd.1.1,de.1.1,ea.1.1⟩).elim
    · subst a
      rw [good.1] at ce
      exact (d4 (ce.symm.trans ca)).elim
    · exact (d4 (congrArg (c x) h.symm)).elim
    exact (away ha h.symm).elim
  subst a
  have split (q : V) (hq : G.adj x q)
      (ind : ∀ i j, (marked G).adj x i → (marked G).adj x j →
        ¬ G.adj q i → ¬ G.adj q j → ¬ G.adj i j) : False := by
    apply sign_link stop ⟨y,hy.1⟩ (fun i => decide (G.adj q i))
    intro i j hi hj ij
    by_cases u : G.adj q i <;> by_cases v : G.adj q j <;> simp [u,v]
    · exact (k x q i j hq hi.1 hj.1 ⟨u,ij,G.symm v⟩)
    exact ind i j hi hj u v ij
  have no : ¬ G.adj y d := fun h => k x y b d hy.1.1 hb.1.1 hd.1.1
    ⟨yb.1.1,bd.1.1,G.symm h⟩
  by_cases dw : G.adj d w
  · apply split d hd.1.1
    have small (z : V) (h : (marked G).adj x z) (m : ¬ G.adj d z) : z = y ∨ z = d := by
      rcases cover z h with rfl|rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact (m (G.symm bd.1.1)).elim
      · exact .inr rfl
      · exact (m de.1.1).elim
      exact (m dw).elim
    intro i j hi hj u v
    rcases small i hi u with rfl|rfl <;> rcases small j hj v with rfl|rfl
    all_goals first | exact G.loopless _ | exact no | exact fun h => no (G.symm h)
  apply split y hy.1.1
  have small (z : V) (h : (marked G).adj x z) (m : ¬ G.adj y z) : z = y ∨ z = d ∨ z = w := by
    rcases cover z h with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (m yb.1.1).elim
    · exact .inr (.inl rfl)
    · exact (m (G.symm ea.1.1)).elim
    exact .inr (.inr rfl)
  intro i j hi hj u v
  rcases small i hi u with rfl|rfl|rfl <;> rcases small j hj v with rfl|rfl|rfl
  all_goals first | exact G.loopless _ | exact u | exact v | exact dw | exact fun h => dw (G.symm h)
                   | exact fun h => u (G.symm h)

end Erdos151.Order67.Master.Cut31
