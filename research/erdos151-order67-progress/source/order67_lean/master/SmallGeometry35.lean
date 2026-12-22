import order67_lean.master.SmallSlope35

/-! A small crossing and one inactive low force all high vertices
to be pure. The low vertices lose at least 28 units of width. -/
namespace Erdos151.Order67.Master.Small35
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
noncomputable section
variable {G : Host}

def shape (d b p : Nat) : Prop :=
  p ≤ b ∧ b ≤ 13 ∧ (if b ≤ 5 then 6 ≤ d ∧ d ≤ 13
    else d = b ∧ (11 ≤ b → p+b ≤ 17))

def missingBare (G : Host) (v : V) : Int :=
  keep (¬ high G v) (5 - (Reduction.bareDegree G v : Int))

def missingDegree (G : Host) (v : V) : Int :=
  keep (¬ high G v) (13 - (degree G v : Int))

structure Model (G : Host) (j : Nat) : Prop where
  hi : Reduction.highCount G = 35
  debt : minDebt j ≤ Exterior41.total (missingBare G)
  drop : 1 ≤ Exterior41.total (missingDegree G)
  small : Selection.width G ≤ 1486
  typeOf : ∀ v, shape (degree G v) (Reduction.bareDegree G v) (low G v)
  root : ∀ v, high G v →
    floor j (degree G v) (low G v) + 2 * neighbours (Selection.bareNet G) (weight G) v ≤
      Selection.width G
  slope : ∀ v, Reduction.bareDegree G v = 12 → j ≤ low G v →
    76 * neighbours (Selection.bareNet G) (weight G) v +
      24 * neighbours (Selection.bareNet G) (debit G) v ≤ delta (Selection.width G) (low G v)
  privateRow : ∀ v, 11 ≤ Reduction.bareDegree G v →
    demand (Reduction.bareDegree G v) (low G v) ≤
      neighbours (Selection.bareNet G) (fun u => charge (Reduction.bareDegree G v) (low G u)) v

theorem build {j : Nat} (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 35)
    (sz : supportSize G = 31) (ex : band j (exc (J G)))
    (few : crossing G ≤ 7) : Model G j := by
  have k := f.free
  have cap := f.cap
  have card : count (Selection.inactive G) = 1 := by
    have := Across.inactive_count k cap
    omega
  have pure (v) (y : high G v) : degree G v = Reduction.bareDegree G v := by
    apply Classical.byContradiction
    intro bad
    have hit : exposed G v := by
      refine ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y,
        WitnessCore.support_iff_degree_pos.mpr ?_⟩
      have := degree_split G v
      omega
    have extra : count (Selection.inactive G) + count (fun u => u = v) ≤ count (exposed G) := by
      refine count_disjoint_le ?_ (fun _ e => e.symm ▸ hit) (fun _ i e => i.2 (e.symm ▸ y))
      intro u i
      have a : ¬ 6 ≤ Reduction.bareDegree G u := i.2
      have := degree_ge k cap done u
      have := degree_split G u
      exact ⟨i.1,WitnessCore.support_iff_degree_pos.mpr (by omega)⟩
    rw [count_singleton] at extra
    have := (exterior_mass k stop few).1
    omega
  obtain ⟨r,L,ret,sl⟩ := completedLinks k
  have pr := (contact_inputs small_census k cap stop done (L := L) ⟨ret,sl⟩).pure
  have d : exc (J G) + crossing G ≤ debt G := by
    rw [← crossing_identity k]
    exact full_le_debt k cap
  have lost : debt G ≤ Exterior41.total (missingBare G) := by
    rw [debt_eq]
    apply total_le
    intro v
    by_cases a : active G v
    · have lo : ¬ high G v := fun y => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y
      simp [missingBare,keep,a,lo]
    simp only [missingBare,keep,if_neg a]
    unfold high
    split <;> omega
  have dropped : 8-crossing G ≤ Exterior41.total (missingDegree G) := by
    have bound : Exterior41.total (fun u => keep (Selection.inactive G u) (8-crossing G)) ≤
        Exterior41.total (missingDegree G) := by
      apply total_le
      intro v
      have := degree_le k cap v
      by_cases a : Selection.inactive G v
      · have b : ¬ 6 ≤ Reduction.bareDegree G v := a.2
        have cnt : Exterior41.total (fun u => keep (u = v) (degree (marked G) v : Int)) ≤
            Exterior41.total (fun u => keep (¬ active G u) (degree (marked G) u : Int)) := by
          apply total_le
          intro u
          by_cases e : u = v
          · subst u
            simp [keep,a.1]
          simp only [keep,if_neg e]
          split <;> omega
        rw [total_keep,count_singleton,marked_exterior k stop few] at cnt
        have := degree_split G v
        simp only [missingDegree,keep,if_pos a,if_pos (show ¬ high G v from b)]
        omega
      simp only [missingDegree,keep,if_neg a]
      split <;> omega
    rw [total_keep,card] at bound
    omega
  have top : Exterior41.total (fun y => keep (lows G y) (weight G y)) ≤ 548 := by
    have sum : Exterior41.total (fun y => keep (lows G y) (weight G y)) +
        Exterior41.total (missingBare G) + Exterior41.total (missingDegree G) =
        (count (lows G) : Int) * 18 := by
      rw [← total_add,← total_add,← total_keep]
      apply total_congr
      intro v
      unfold lows weight missingBare missingDegree keep
      split <;> omega
    rw [size h] at sum
    unfold band at ex
    omega
  have c := small_cut_bounds k cap stop done few
  refine ⟨h,?_,by omega,?_,?_,fun v hv => root_le f l tables h sz ex pure hv,
    fun v b hit => slope_le f l tables h sz ex pure top b hit,fun v b =>
      clip_row f h pr v (pure v (show 6 ≤ Reduction.bareDegree G v by omega)) b⟩
  · unfold band at ex
    unfold minDebt
    split <;> omega
  · have upper : Selection.width G ≤ Exterior41.total (fun v => 18 + keep (high G v) 8) := by
      apply total_le
      intro v
      have := degree_le k cap v
      have := degree_split G v
      unfold keep high
      split <;> omega
    have base : Exterior41.total (fun _ => 18) = 67 * 18 := by
      simpa [keep,count_all] using total_keep (fun _ => True) 18
    change count (high G) = 35 at h
    rw [total_add,base,total_keep,h] at upper
    omega
  · intro v
    have := degree_split G v
    have := degree_le k cap v
    refine ⟨Nat.sub_le ..,by omega,?_⟩
    split
    · exact ⟨degree_ge k cap done v,degree_le k cap v⟩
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
end
end Erdos151.Order67.Master.Small35
