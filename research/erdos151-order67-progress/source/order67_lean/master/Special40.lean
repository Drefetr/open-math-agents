import order67_lean.master.DropBound

/-! A two-step comparison at T = 29, e = D = 40.
An initial vertex of excess at least three pays for any second positive
excess. When all excesses are at most two, use a nonadjacent pair. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

private theorem pick_pos {A : Set67} (h : 0 < count A) : ∃ x, A x := by
  apply Classical.byContradiction
  intro no
  have : count A = 0 := count_empty fun x hx => no ⟨x,hx⟩
  omega

private theorem separated (k : K4Free G) (A : Set67) (h : 4 ≤ count A) :
    ∃ x y, A x ∧ A y ∧ x ≠ y ∧ ¬ G.adj x y := by
  apply Classical.byContradiction
  intro no
  have edge (x y : V) (a : A x) (b : A y) (ne : x ≠ y) : G.adj x y :=
    Classical.byContradiction fun n => no ⟨x,y,a,b,ne,n⟩
  obtain ⟨x,hx⟩ := pick_pos (A := A) (by omega)
  have := size_step hx
  obtain ⟨y,Y⟩ := pick_pos (A := erase A x) (by omega)
  have := size_step Y
  obtain ⟨z,Z⟩ := pick_pos (A := erase (erase A x) y) (by omega)
  have := size_step Z
  obtain ⟨u,U⟩ := pick_pos (A := erase (erase (erase A x) y) z) (by omega)
  exact k u z y x (edge _ _ U.1.1.1 Z.1.1 U.2) (edge _ _ U.1.1.1 Y.1 U.1.2)
    (edge _ _ U.1.1.1 hx U.1.1.2)
    ⟨edge _ _ Z.1.1 Y.1 Z.2,edge _ _ Y.1 hx Y.2,G.symm (edge _ _ Z.1.1 hx Z.1.2)⟩

/-- With no degree above ten, at least eleven live vertices have degree
ten, so two such vertices are nonadjacent. -/
private theorem first40 (k : K4Free G) (t : count (live G P) = 29)
    (e : energy G P = 40) :
    ∃ x, live G P x ∧ (3 ≤ extra G P x ∨
      (extra G P x = 2 ∧ ∃ y, live G P y ∧ y ≠ x ∧ ¬ G.adj y x ∧ extra G P y = 2)) := by
  by_cases hi : ∃ x, live G P x ∧ 3 ≤ extra G P x
  · obtain ⟨x,hx,a⟩ := hi
    exact ⟨x,hx,.inl a⟩
  let A := fun v => live G P v ∧ extra G P v = 2
  have le : energy G P ≤ (count (live G P) : Int) + count A := by
    rw [energy_live k,← indicator,← indicator,← total_add]
    apply Exterior41.total_le
    intro v
    change keep (live G P v) (extra G P v) ≤ _
    by_cases h : live G P v
    · have lt : ¬ 3 ≤ extra G P v := fun a => hi ⟨v,h,a⟩
      by_cases a : extra G P v = 2 <;> simp [keep,A,h,a] <;> omega
    simp [keep,A,h]
  obtain ⟨y,x,⟨hy,qy⟩,⟨hx,qx⟩,ne,off⟩ := separated k A (by omega)
  exact ⟨x,hx,.inr ⟨qx,y,hy,ne,off,qy⟩⟩

private theorem no_slack40 (k : K4Free G) (cap : Cap G)
    (eq : liveDebt G P = energy G P) (hx : live G P x) : slackAt G P x = 0 := by
  have a : slackAt G P x ≤ liveDebt G P - energy G P := by
    have single := total_keep (fun v => v = x) (slackAt G P x)
    rw [count_singleton,Int.natCast_one,Int.one_mul] at single
    rw [← single,liveDebt,energy_live k,← total_sub]
    apply Exterior41.total_le
    intro v
    by_cases h : v = x
    · subst v
      simp [keep,hx,slackAt,extra]
    by_cases u : live G P v
    · have low := (slack_bounds k cap u).2.1
      unfold slackAt extra at low
      simp only [keep,h,u,if_true,if_false]
      omega
    simp [keep,h,u]
  have := (slack_bounds k cap hx).2.1
  omega

private theorem erase_bound40 (F : Host) (A : Set67) (x y : V) :
    into F A y ≤ into F (erase A x) y + 1 ∧
      (¬ F.adj y x → into F A y ≤ into F (erase A x) y) := by
  constructor
  · rw [← count_singleton x]
    apply count_cover_le
    intro v hv
    by_cases e : v = x
    · exact .inr e
    exact .inl ⟨⟨hv.1,e⟩,hv.2⟩
  · intro n
    exact count_mono fun _ h => ⟨⟨h.1,fun e => n (e ▸ h.2)⟩,h.2⟩

private theorem only40 (hx : live G P x)
    (eq : count (live G P) = count (live G (erase P x)) + 1) :
    live G (erase P x) = erase (live G P) x := by
  funext v
  apply propext
  constructor
  · intro h
    exact ⟨WitnessCore.live_mono (fun _ i => i.1) h,(WitnessCore.live_subset h).2⟩
  · intro h
    have size : count (discarded G P x) ≤ 1 := by have := discarded_size G P x; omega
    exact Classical.byContradiction fun n =>
      h.2 (one size (show discarded G P x v from ⟨h.1,n⟩) (discarded_self hx))

private theorem slack_after40 (k : K4Free G) (cap : Cap G)
    (eq : liveDebt G P = energy G P) (hx : live G P x)
    (one : count (live G P) = count (live G (erase P x)) + 1)
    {y : V} (hy : live G (erase P x) y) : slackAt G (erase P x) y ≤ 1 := by
  have z := no_slack40 k cap eq (show live G P y from WitnessCore.live_mono (fun _ e => e.1) hy)
  obtain ⟨a,b⟩ := erase_bound40 (Trim.bare G) P x y
  obtain ⟨c,d⟩ := erase_bound40 (marked G) (live G P) x y
  unfold slackAt extra at z ⊢
  rw [only40 hx one]
  by_cases h : (marked G).adj y x
  · have := b (fun edge => edge.2 h.2)
    omega
  have := d h
  omega

private theorem live_floor40 (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) :
    27 ≤ count (live G P) ∧ 18 ≤ energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  exact ⟨Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s)),
    Int.le_trans (ex Q w) (energy_contains k w s)⟩

private theorem positive40 (k : K4Free G) (e : 18 ≤ energy G P) :
    ∃ y, live G P y ∧ 1 ≤ extra G P y := by
  apply Classical.byContradiction
  intro none
  have hi : energy G P ≤ 0 := by
    rw [energy_live k,← total_zero]
    apply Exterior41.total_le
    intro v
    by_cases h : live G P v
    · have no : ¬ 1 ≤ extra G P v := fun a => none ⟨v,h,a⟩
      unfold extra at no
      rw [keep,if_pos h]
      omega
    simp [keep,h]
  omega

/-- At 27 survivors every choice terminates. At 28 survivors, a second
nonterminal deletion would leave 27 and pay the exact one-vertex drop. -/
private theorem second40 (k : K4Free G) (cap : Cap G) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (t : count (live G P) = 29) (e : energy G P = 40) (d : liveDebt G P = 40)
    (hx : live G P x) (first : 3 ≤ extra G P x ∨
      (extra G P x = 2 ∧ ∃ y, live G P y ∧ y ≠ x ∧ ¬ G.adj y x ∧ extra G P y = 2))
    (bad : ¬ Colourable (inherited G (erase P x))) :
    ∃ y, live G (erase P x) y ∧ slackAt G (erase P x) y ≤ 1 ∧
      Colourable (inherited G (erase (erase P x) y)) := by
  obtain ⟨lo,low⟩ := live_floor40 k fl ex bad
  have dec := shrink hx
  by_cases two : count (live G (erase P x)) = 27
  · obtain ⟨y,hy,_,_,_,avg⟩ := choose_live k cap bad
    have pay := debt_step k cap hx
    have top := (slack_bounds k cap hx)
    unfold slackAt at top
    rw [two] at avg
    refine ⟨y,hy,by omega,?_⟩
    apply Classical.byContradiction
    intro child
    have := (live_floor40 k fl ex child).1
    have := shrink hy
    omega
  have one : count (live G P) = count (live G (erase P x)) + 1 := by omega
  have force : ∃ y, live G (erase P x) y ∧ 4 ≤ extra G P x + extra G (erase P x) y := by
    rcases first with hi|⟨eq,y,hy,ne,off,q⟩
    · obtain ⟨y,hy,v⟩ := positive40 k low
      exact ⟨y,hy,by omega⟩
    refine ⟨y,by rw [only40 hx one]; exact ⟨hy,ne⟩,?_⟩
    have le := (erase_bound40 (marked G) (live G P) x y).2 (fun h => off h.1)
    unfold extra at q eq ⊢
    rw [only40 hx one]
    omega
  obtain ⟨y,hy,h⟩ := force
  refine ⟨y,hy,slack_after40 k cap (by omega) hx one hy,?_⟩
  apply Classical.byContradiction
  intro child
  obtain ⟨final,lb⟩ := live_floor40 k fl ex child
  have := shrink hy
  have := energy_drop_one k hx one
  have := energy_drop_one k hy (by omega)
  omega

private theorem payment40 (k : K4Free G) (cap : Cap G) (hx : live G P x) :
    residual G (erase P x) + 26 - 2 * slackAt G P x ≤ residual G P := by
  have := (slack_bounds k cap hx).2.2
  obtain ⟨_,_,_⟩ := pay_step k hx
  unfold payAt slackAt extra at *
  omega

/-- The exact H29 exception allows a two-deletion terminal comparison
on the original marked and bare labels. -/
theorem special40 (k : K4Free G) (cap : Cap G) (_bad : ¬ Colourable (marked G))
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (t : supportSize G = 29) (e : exc (J G) = 40) (d : debt G = 40) :
    ∃ (j : Nat) (S : Set67), Colourable (inherited G S) ∧ count S + j = 67 ∧
      1 ≤ j ∧ j ≤ 2 ∧ residual G S + 36 * (j : Int) - 22 ≤ residual G (fun _ => True) := by
  let U : Set67 := fun _ => True
  have size : count U = 67 := count_all _
  have n : count (live G U) = 29 := by unfold U; rw [WitnessCore.live_all]; exact t
  have energy0 : energy G U = 40 := by unfold energy U; rw [WitnessCore.live_all]; exact e
  have debt0 : liveDebt G U = 40 := by unfold U; rw [debt_root]; exact d
  obtain ⟨x,hx,choice⟩ := first40 k n energy0
  have pay := payment40 k cap hx
  have z := no_slack40 k cap (by omega) hx
  have len := size_step (WitnessCore.live_subset hx)
  by_cases c : Colourable (inherited G (erase U x))
  · refine ⟨1,_,c,by omega,by decide,by decide,?_⟩
    change _ ≤ residual G U
    omega
  obtain ⟨y,hy,sl,good⟩ := second40 k cap fl ex n energy0 debt0 hx choice c
  have := payment40 k cap hy
  have := size_step (WitnessCore.live_subset hy)
  refine ⟨2,_,good,by omega,by decide,by decide,?_⟩
  change _ ≤ residual G U
  omega

end Erdos151.Order67.Master
