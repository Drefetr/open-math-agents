import order67_lean.integration.Room30
import order67_lean.selection32.Outer
import order67_lean.livedeletion.LiveDeletion
import order67_lean.histogram27.Regions

/-! Entry at 26 highs without a separate lower bound of 16 on witness
order. A minimum-edge choice of 15 vertices out of 26 contains no witness. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41
open LiveDeletion (erase)
variable {G Q R : Host} {P B C : Set67}

def Lightest (G : Host) (P B : Set67) : Prop :=
  ∀ D : Set67, (∀ i, D i → P i) → count D = 15 →
    (mass G B B).toNat ≤ (mass G D D).toNat

/-- Replace x by y. Only incidences with the other fourteen vertices count. -/
theorem exchange (sub : ∀ i, B i → P i) (size : count B = 15) (m : Lightest G P B)
    {x y : V} (hx : B x) (py : P y) (off : ¬ B y) :
    into G B x ≤ into G (erase B x) y := by
  let D := fun i => erase B x i ∨ i = y
  have dy : D y := .inr rfl
  have eq : erase D y = erase B x := by
    funext i
    exact propext ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨.inl h,fun e => off (e ▸ h.1)⟩⟩
  have n := LiveDeletion.size_step dy
  rw [eq] at n
  have := LiveDeletion.size_step hx
  have le := m D (fun i h => h.elim (fun a => sub i a.1) (fun e => e.symm ▸ py)) (by omega)
  have u : mass G B B = mass G (erase B x) (erase B x) + 2*(into G B x : Int) :=
    Selection32.Outer.mass_add G hx
  have v : mass G D D = mass G (erase D y) (erase D y) + 2*(into G D y : Int) :=
    Selection32.Outer.mass_add G dy
  rw [eq] at v
  have remove : into G D y ≤ into G (erase B x) y := by
    rw [← eq]
    exact count_mono fun i h => ⟨⟨h.1,fun e => G.loopless y (e ▸ h.2)⟩,h.2⟩
  have nonneg : 0 ≤ mass G D D := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro i
    unfold keep
    split <;> omega
  omega

/-- Every unused vertex sees at least nine selected vertices if a witness
is present. First force eight contacts, then exchange a witness neighbour. -/
theorem outside_load (k : K4Free G) (sub : ∀ i, B i → P i) (size : count B = 15)
    (m : Lightest G P B) (w : Witness G R) (inside : WitnessCore.Supported R B)
    {y : V} (py : P y) (off : ¬ B y) :
    (order R : Int) - 6 ≤ into G (support R) y := by
  have atLeast (x : V) (hx : support R x) : 8 ≤ into G (erase B x) y := by
    apply Nat.le_trans _ (exchange sub size m (inside x hx) py off)
    exact Nat.le_trans (minimum k w x hx)
      (count_mono fun i e => ⟨inside i ⟨x,R.symm e⟩,marked_sub G (w.1 e)⟩)
  let D := fun i => B i ∧ ¬ support R i
  have pop : order R + count D ≤ count B :=
    count_disjoint_le inside (fun _ h => h.1) (fun _ h a => a.2 h)
  have upper : into G B y ≤ into G (support R) y + count D := by
    apply count_cover_le
    intro i h
    by_cases r : support R i
    · exact .inl ⟨r,h.2⟩
    exact .inr ⟨h.1,r⟩
  obtain ⟨x,hx⟩ := WitnessCore.support_nonempty w.2
  have base : 8 ≤ into G B y := Nat.le_trans (atLeast x hx)
    (count_mono fun _ e => ⟨e.1.1,e.2⟩)
  have := twelve_of_witness k w
  obtain ⟨z,hz,yz⟩ := Weighted27.Region.hit_of_positive
    (show 0 < into G (support R) y by omega)
  have lt : into G (erase B z) y < into G B y :=
    Weighted27.Region.into_erase (inside z hz) yz
  have := atLeast z hz
  omega

/-- A witness with r vertices sends at most 5r edges out. The eleven
unused candidates require at least 11(r−6), already too many for r ≥ 12. -/
theorem lightest_free (k : K4Free G) (cap : Cap G) (sub : ∀ i, B i → P i)
    (size : count B = 15) (m : Lightest G P B)
    (avail : ∀ i, C i → P i ∧ ¬ B i) (n : count C = 11)
    (w : Witness G R) (inside : WitnessCore.Supported R B) : False := by
  have upper : mass G (support R) C ≤ (order R : Int)*5 := by
    unfold order
    rw [← total_keep]
    apply Exterior41.total_le
    intro x
    by_cases hx : support R x
    · have a : degree R x + into G C x ≤ degree G x :=
        count_disjoint_le (fun _ e => marked_sub G (w.1 e)) (fun _ e => e.2)
          (fun i e h => (avail i h.1).2 (inside i ⟨x,R.symm e⟩))
      have := degree_le k cap x
      have := minimum k w x hx
      simp only [keep,if_pos hx]
      omega
    simp [keep,hx]
  have lower : (count C : Int)*((order R : Int)-6) ≤ mass G C (support R) := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro y
    by_cases h : C y
    · simp only [keep,if_pos h]
      exact outside_load k sub size m w inside (avail y h).1 (avail y h).2
    simp [keep,h]
  rw [n,mass_symm] at lower
  have := twelve_of_witness k w
  omega

/-- A small witness leaves at least 52 exterior vertices. Reserve 26 highs
and minimise the edge count on 15 of the others. -/
theorem small_exterior (k : K4Free G) (cap : Cap G) (highs : 26 ≤ highCount G)
    (w : Witness G Q) (small : order Q ≤ 15) :
    ∃ Y : Set67, (∀ i, Y i → outside Q i) ∧ count Y = 41 ∧ Colourable (inherited G Y) := by
  obtain ⟨A,a,na⟩ := Exterior41.select (P := high G) (k := 26) highs
  let X := fun i => outside Q i ∧ ¬ A i
  have avail : count (outside Q) ≤ count A + count X :=
    count_cover_le fun i h => (Classical.em (A i)).imp_right fun f => ⟨h,f⟩
  have := outside_count Q
  obtain ⟨Z,z,nz⟩ := Exterior41.select (P := X) (k := 15) (by omega)
  obtain ⟨B,⟨sub,size⟩,minim⟩ := minimise (fun B : Set67 => (mass G B B).toNat)
    (fun B => (∀ i, B i → X i) ∧ count B = 15) Z ⟨z,nz⟩
  have m : Lightest G X B :=
    fun D d nd => Nat.le_of_not_lt (minim D ⟨d,nd⟩)
  let free : Set67 := fun i => X i ∧ ¬ B i
  have left : count X ≤ count B + count free :=
    count_cover_le fun i h => (Classical.em (B i)).imp_right fun f => ⟨h,f⟩
  obtain ⟨C,c,n⟩ := Exterior41.select (P := free) (k := 11) (by omega)
  let Y := fun i => A i ∨ B i
  have lo : count A + count B ≤ count Y :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) (fun i h t => (sub i t).2 h)
  have hi : count Y ≤ count A + count B := count_cover_le (fun _ h => h)
  refine ⟨Y,fun i h => h.elim (fun p => outside_high k cap w i (a i p))
    (fun q => (sub i q).1),by omega,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨R,wr,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  apply lightest_free k cap sub size m c n wr
  intro i hx
  exact (s i hx).resolve_left fun ha =>
    Nat.not_lt_of_ge (WitnessCore.lowSupport k cap R wr i hx) (a i ha)

/-- The existing catalogue rules out any witness too small for the old
exterior selection. This supplies room to use the original transfer. -/
theorem room26 {rows : Catalogue} (k : K4Free G) (cap : Cap G)
    (highs : 26 ≤ highCount G) (data : Inputs G rows) : Room G := by
  intro Q w
  apply Nat.lt_of_not_ge
  intro miss
  have small : order Q ≤ 15 := by omega
  obtain ⟨Y,sub,n,c,good⟩ := small_exterior k cap highs w small
  have size : order Q ≤ 26 := by omega
  have caps : AllCaps Q := fun v hv =>
    root_caps k cap w (minimum k w) sub hv
      (data.privateGroups Q w size Y c sub n good (comparison_ok good) v hv (anchor_safe k w v))
  have starts := loss_budget (k.mono (w.1.trans (marked_sub G))) w.2 caps size
    (data.failure Q w size caps)
  have := twelve_of_witness k w
  exact score_contradiction (by omega : 0 < order Q) (triangle_rank w.2)
    (data.survival Q w size caps starts) data.prices

end Erdos151.Order67.Master
