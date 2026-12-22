import order67_lean.witness.Core

/-! An individual spanning witness and a single inherited restriction.
No upper bound on the number of highs enters here. -/

namespace Erdos151.Order67.Exterior41
open Reduction

abbrev V := Fin 67
abbrev Host := Graph V
abbrev Set67 := V → Prop
abbrev Paint := V → V → Bool

abbrev support (Q : Host) : Set67 := WitnessCore.support Q
noncomputable def order (Q : Host) : Nat := count (support Q)
def high (G : Host) (x : V) : Prop := 6 ≤ bareDegree G x
def outside (Q : Host) (x : V) : Prop := ¬ support Q x
def lowIn (G : Host) (Y : Set67) (x : V) : Prop := Y x ∧ ¬ high G x
def MinEight (Q : Host) : Prop := ∀ x, support Q x → 8 ≤ degree Q x

abbrev cut (Q : Host) (Y : Set67) : Host := WitnessCore.restrict Q Y
abbrev inherited (G : Host) (Y : Set67) : Host := WitnessCore.inherited G Y

variable {G Q : Host} {Y : Set67}

theorem minimum (h4 : K4Free G) (w : Witness G Q) : MinEight Q :=
  fun _ hv => WitnessCore.witness_degree h4 w hv

theorem outside_high (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (x : V) (hx : high G x) : outside Q x := by
  intro mem
  have := WitnessCore.lowSupport h4 cap Q w x mem
  unfold high at hx
  omega

theorem order_add_high (h4 : K4Free G) (cap : Cap G) (w : Witness G Q) :
    order Q + highCount G ≤ 67 :=
  WitnessCore.add_highCount_of_witness (WitnessCore.lowSupport h4 cap) w (Nat.le_refl _)

theorem nine (w : Witness G Q) (eight : MinEight Q) : 9 ≤ order Q := by
  have edge : ∃ x y, Q.adj x y := by
    apply Classical.byContradiction
    intro none
    exact w.2.1 ⟨fun _ _ => false,fun _ _ => rfl,
      fun i j _ e => (none ⟨i,j,e⟩).elim⟩
  obtain ⟨x,hx⟩ := edge
  have a := count_disjoint_le (S := Q.adj x) (T := fun i => i = x) (U := support Q)
    (fun _ e => ⟨x,Q.symm e⟩) (fun _ e => e.symm ▸ hx)
    (fun _ e eq => Q.loopless x (eq ▸ e))
  rw [count_singleton] at a
  exact Nat.le_trans (Nat.add_le_add_right (eight x hx) 1) a

theorem small_colourable (h4 : K4Free G) (cap : Cap G)
    (room : ∀ R, Witness G R → count (lowIn G Y) < order R) :
    Colourable (inherited G Y) := by
  apply WitnessCore.colourable_of_few_lows (q := count (lowIn G Y) + 1)
    h4 cap (fun R w => room R w)
  apply Nat.lt_succ_of_le
  apply count_mono
  exact fun _ h => ⟨h.1,fun hi => Nat.not_lt_of_ge h.2 hi⟩

theorem outside_count (Q : Host) : count (outside Q) + order Q = 67 := by
  have a := count_disjoint_le (S := outside Q) (T := support Q) (U := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
  have b := count_cover_le (S := outside Q) (T := support Q) (U := fun _ => True)
    (fun x _ => (Classical.em (support Q x)).symm)
  rw [count_all] at a b
  exact Nat.le_antisymm a b

theorem select {P : Set67} {k : Nat} (hk : k ≤ count P) :
    ∃ A : Set67, (∀ x, A x → P x) ∧ count A = k := by
  induction k with
  | zero => exact ⟨fun _ => False,fun _ h => h.elim,count_empty (fun _ h => h)⟩
  | succ k ih =>
    obtain ⟨A,sub,eq⟩ := ih (by omega)
    have fresh : ∃ v, P v ∧ ¬ A v := by
      apply Classical.byContradiction
      intro no
      have := count_mono (S := P) (T := A) (fun v hv =>
        Classical.byContradiction fun ha => no ⟨v,hv,ha⟩)
      omega
    obtain ⟨v,pv,av⟩ := fresh
    let B := fun x => A x ∨ x = v
    refine ⟨B,fun x h => h.elim (sub x) (fun e => e.symm ▸ pv),?_⟩
    have a := count_lt (S := A) (T := B) (fun _ h => .inl h) (.inr rfl : B v) av
    have b := count_cover_le (U := B) (S := A) (T := fun x => x = v) (fun _ h => h)
    rw [count_singleton] at b
    omega

/-- The two counts are exact, including when there are more than 41 highs. -/
theorem choose41 (out : ∀ x, high G x → outside Q x) (small : order Q ≤ 26) :
    ∃ Y : Set67, (∀ x, Y x → outside Q x) ∧ count Y = 41 ∧
      count (fun x => Y x ∧ high G x) = min 41 (highCount G) ∧
      count (lowIn G Y) = 41 - highCount G := by
  have total := outside_count Q
  have cover := count_cover_le (U := outside Q) (S := high G) (T := lowIn G (outside Q))
    (fun x hx => (Classical.em (high G x)).imp_right fun hn => ⟨hx,hn⟩)
  change count (outside Q) ≤ highCount G + _ at cover
  obtain ⟨A,a,na⟩ := select (P := high G) (k := min 41 (highCount G)) (Nat.min_le_right ..)
  obtain ⟨B,b,nb⟩ := select (P := lowIn G (outside Q)) (k := 41 - highCount G) (by omega)
  let Y := fun x => A x ∨ B x
  have lo := count_disjoint_le (U := Y) (S := A) (T := B)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun x ha hb => (b x hb).2 (a x ha))
  have hi := count_cover_le (U := Y) (S := A) (T := B) (fun _ h => h)
  have ea : (fun x => Y x ∧ high G x) = A := by
    funext x
    exact propext ⟨fun h => h.1.resolve_right (fun hb => (b x hb).2 h.2),
      fun h => ⟨.inl h,a x h⟩⟩
  have eb : lowIn G Y = B := by
    funext x
    exact propext ⟨fun h => h.1.resolve_left (fun ha => h.2 (a x ha)),
      fun h => ⟨.inr h,(b x h).2⟩⟩
  exact ⟨Y,fun x h => h.elim (fun ha => out x (a x ha)) (fun hb => (b x hb).1),
    by omega,by rw [ea,na],by rw [eb,nb]⟩

/-- Only a positive gap against the selected low count is needed. -/
def Room (G : Host) : Prop := ∀ R, Witness G R → 41 - highCount G < order R

theorem room_of_16 (h : 26 ≤ highCount G) (floor : ∀ R, Witness G R → 16 ≤ order R) :
    Room G := by
  intro R w
  have := floor R w
  omega

theorem room_of_33 (h4 : K4Free G) (h : 33 ≤ highCount G) :
    Room G := by
  intro R w
  have := nine w (minimum h4 w)
  omega

theorem exterior (h4 : K4Free G) (cap : Cap G)
    (room : Room G) (w : Witness G Q) (small : order Q ≤ 26) :
    ∃ Y : Set67, (∀ x, Y x → outside Q x) ∧ count Y = 41 ∧
      count (lowIn G Y) = 41 - highCount G ∧ Colourable (inherited G Y) := by
  obtain ⟨Y,sub,n,_,l⟩ := choose41 (outside_high h4 cap w) small
  exact ⟨Y,sub,n,l,small_colourable h4 cap (fun R wr => l.symm ▸ room R wr)⟩

theorem exterior15 (h4 : K4Free G) (cap : Cap G)
    (h : 26 ≤ highCount G) (floor : ∀ R, Witness G R → 16 ≤ order R)
    (w : Witness G Q) (small : order Q ≤ 26) :
    ∃ Y : Set67, (∀ x, Y x → outside Q x) ∧ count Y = 41 ∧
      count (lowIn G Y) ≤ 15 ∧ Colourable (inherited G Y) := by
  obtain ⟨Y,s,n,l,c⟩ := exterior h4 cap (room_of_16 h floor) w small
  exact ⟨Y,s,n,by omega,c⟩

end Erdos151.Order67.Exterior41
