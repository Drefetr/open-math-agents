import order67_lean.master.MixedPrice
import order67_lean.master.MixedSh

/-! All highs are pure. Outside them, the 32 active vertices have no
degree shortfall and the last vertex has five marked neighbours. -/
namespace Erdos151.Order67.Master.MixedPrice
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
noncomputable section
variable {G : Host}

def low (G : Host) (v : V) : Nat := Reduction.bareDegree G v - Selection.t G v

def weight (G : Host) (v : V) : Int := (degree G v : Int) + Reduction.bareDegree G v

def shape (d b p : Nat) : Prop :=
  p ≤ b ∧ b ≤ 13 ∧ (if b ≤ 5 then d = 13 ∨ (0 < b ∧ d = b+5)
    else d = b ∧ (11 ≤ b → p+b ≤ 17))

structure Model (G : Host) : Prop where
  size : supportSize G = 32
  hi : Reduction.highCount G = 34
  debt : Reduction.debt G = 23
  card : count (Selection.inactive G) = 1
  mod4 : Selection.width G % 4 = 0
  small : Selection.width G ≤ 1742
  typeOf : ∀ v, shape (degree G v) (Reduction.bareDegree G v) (low G v)
  live : ∀ v, active G v ↔ ¬ high G v ∧ degree G v = 13
  root : ∀ v, high G v →
    floor (degree G v) (low G v) + 2 * neighbours (Selection.bareNet G) (weight G) v ≤
      Selection.width G
  privateRow : ∀ v, 11 ≤ Reduction.bareDegree G v →
    demand (Reduction.bareDegree G v) (low G v) ≤
      neighbours (Selection.bareNet G) (fun u => charge (Reduction.bareDegree G v) (low G u)) v

theorem t_le (G : Host) (v : V) : Selection.t G v ≤ Reduction.bareDegree G v :=
  count_mono fun _ h => h.2

theorem clip_row (f : Facts G) (h : Reduction.highCount G = 34) (pr : PureRows G)
    (v : V) (pure : degree G v = Reduction.bareDegree G v) (large : 11 ≤ Reduction.bareDegree G v) :
    demand (Reduction.bareDegree G v) (low G v) ≤
      neighbours (Selection.bareNet G) (fun u => charge (Reduction.bareDegree G v) (low G u)) v := by
  let B := Selection.bareNet G
  have eq : neighbours B (fun u => charge (Reduction.bareDegree G v) (low G u)) v =
      neighbours B (fun u => ((Reduction.bareDegree G u : Int) - highBare G u) +
        (14 - (Reduction.bareDegree G v : Int))) v - privateDeficit G v := by
    unfold neighbours privateDeficit
    rw [← total_sub]
    apply total_congr
    intro u
    have := t_le G u
    simp only [B,Selection.bareNet,keep,Initial34.ht,charge,low]
    split <;> omega
  rw [eq,neighbours_add,neighbours_const]
  have vb : degree B v = Reduction.bareDegree G v := rfl
  have z := pr v pure large
  have a := z.base
  have vb' := degree_le f.free f.cap v
  have s := t_le G v
  have ht := Initial34.ht G v
  have c : privateContact G v = 4 * (33 - (highBare G v : Int)) +
      2 * neighbours B (fun u => (Reduction.bareDegree G u : Int) - highBare G u) v := by
    rw [privateContact,h,← neighbours_mul]
    rw [show ((34:Nat) : Int) - (highBare G v : Int) - 1 = 33 - (highBare G v : Int) by omega]
    rfl
  rw [c] at a
  rw [vb]
  unfold demand low
  rcases (show Reduction.bareDegree G v = 11 ∨ Reduction.bareDegree G v = 12 ∨ Reduction.bareDegree G v = 13 by omega) with b|b|b
  · have := z.zero11 b
    rw [b] at a ⊢
    simp only [if_true]
    omega
  · have := z.zero12 b
    rw [b] at a ⊢
    simp only [show ¬ (12 : Nat) = 11 by decide,if_false,if_true]
    omega
  · have := z.zero13 b
    rw [b] at a ⊢
    simp only [show ¬ (13 : Nat) = 11 by decide,show ¬ (13 : Nat) = 12 by decide,if_false]
    omega

theorem build (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (tight : exc (J G) = 18) (dd : debt G = 23) (five : crossing G = 5) (sz : supportSize G = 32)
    (x : V) (hx : Selection.inactive G x) (dx : degree (marked G) x = 5)
    (others : ∀ v, ¬ active G v → v ≠ x → degree G v = Reduction.bareDegree G v) :
    Model G := by
  have k := f.free
  have cap := f.cap
  have sat (v : V) (a : active G v) : degree G v = 13 := by
    have := crossing_identity k
    have := debt_identity G
    have sf : shortfall G (active G) = 0 := by omega
    have zero := Weighted27.Ramsey.pointwise_zero (f := fun u => keep (active G u)
      (13 - (degree G u : Int))) (by
        intro i
        have := degree_le k cap i
        unfold keep; split <;> omega) sf v
    rw [keep,if_pos a] at zero
    omega
  have pure (v) (y : high G v) : degree G v = Reduction.bareDegree G v :=
    others v (fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y)
      (fun e => hx.2 (e ▸ y))
  have one (v) (lv : ¬ high G v) (a : ¬ active G v) : v = x := by
    apply Classical.byContradiction
    intro ne
    apply lv
    unfold high
    rw [← others v a ne]
    exact degree_ge k cap done v
  have top : Selection.width G ≤ 1742 := by
    have sum : Exterior41.total (fun _ => 26) = 1742 := by decide +kernel
    rw [← sum]
    apply Exterior41.total_le
    intro v
    have := degree_split G v
    have := degree_le k cap v
    omega
  have md : Selection.width G % 4 = 0 := by
    have := ambient_width G
    have := twice_edges G
    have := marked_cut_size k stop (by omega)
    omega
  obtain ⟨r,L,ret,sl⟩ := completedLinks k
  have pr := (contact_inputs small_census k cap stop done (L := L) ⟨ret,sl⟩).pure
  have := Across.inactive_count k cap
  refine ⟨sz,h,dd,by omega,md,top,?_,?_,
    fun v y => mixed_sh f l sz h tight tables (pure v y) y,
    fun v b => clip_row f h pr v (pure v (show 6 ≤ Reduction.bareDegree G v by omega)) b⟩
  · intro v
    have := degree_split G v
    have := degree_le k cap v
    refine ⟨Nat.sub_le ..,by omega,?_⟩
    split
    · rename_i lv
      by_cases a : active G v
      · exact .inl (sat v a)
      have eq := one v (fun s => Nat.not_lt_of_ge lv s) a
      have lowx := degree_ge k cap done v
      have x5 := eq.symm ▸ dx
      exact .inr ⟨by omega,by omega⟩
    · rename_i b
      have pv := pure v (show 6 ≤ Reduction.bareDegree G v by omega)
      refine ⟨pv,?_⟩
      intro le
      rw [low,← Initial34.ht]
      have bound := Anchors.eleven k cap (ret v) (by omega)
      rcases (show Reduction.bareDegree G v = 11 ∨ Reduction.bareDegree G v = 12 ∨ Reduction.bareDegree G v = 13 by omega)
        with b11|b12|b13
      · omega
      · have z : highBare G v ≠ 6 := noPure k cap v (pv.trans b12) b12
        omega
      · have := fourLow k cap stop v pv b13
        omega
  · intro v
    constructor
    · exact fun a => ⟨fun e => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) e, sat v a⟩
    rintro ⟨lv,full⟩
    apply Classical.byContradiction
    intro off
    have eq := one v lv off
    subst v
    have hxlow : ¬ 6 ≤ Reduction.bareDegree G x := hx.2
    have := degree_split G x
    omega

end
end Erdos151.Order67.Master.MixedPrice
