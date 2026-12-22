import Order67ThirteenHighTwelveEightTenLocator
import Order67ThirteenHighTwelveEightTenComponentWidth

/-! Conversion between the profile-indexed matching budget and the finite
component-width sum used by the graph-side theorem. -/

namespace Erdos151.Order67.RankTwelveCrossing

open Finset

open Erdos151.Order67

def eightTenOrdinaryWidth (len : Nat) (cyc : Bool) : Nat :=
  if cyc then len / 2 else (len + 1) / 2

def eightTenCentralWidth (len : Nat) (cyc : Bool) (offset : Nat) : Nat :=
  if cyc then len / 2 else (offset + 1) / 2 + (len - offset) / 2

def eightTenOrdinaryMatch (len : Nat) (cyc : Bool) : Nat :=
  if cyc then (len + 1) / 2 else len / 2

def eightTenCentralMatch (len : Nat) (cyc : Bool) (offset : Nat) : Nat :=
  if cyc then (len - 1) / 2 else offset / 2 + (len - offset - 1) / 2

def eightTenOrdinaryWidthSum : EightTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail => eightTenOrdinaryWidth len cyc + eightTenOrdinaryWidthSum tail

def eightTenWidthSumFrom (target offset : Nat) : EightTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail =>
      if target = 0 then
        eightTenCentralWidth len cyc offset + eightTenOrdinaryWidthSum tail
      else
        eightTenOrdinaryWidth len cyc + eightTenWidthSumFrom (target-1) offset tail

def eightTenProfileComponentAt : Nat → EightTenComponentProfile → Option (Nat × Bool)
  | _, [] => none
  | 0, c::_ => some c
  | n+1, _::tail => eightTenProfileComponentAt n tail

theorem eightTenOrdinaryMatch_width (len : Nat) (cyc : Bool) :
    len - eightTenOrdinaryMatch len cyc = eightTenOrdinaryWidth len cyc := by
  by_cases h : cyc = true <;> simp [eightTenOrdinaryMatch,eightTenOrdinaryWidth,h] <;> omega

theorem eightTenCentralMatch_width (len offset : Nat) (cyc : Bool) (hOffset : offset < len) :
    len - 1 - eightTenCentralMatch len cyc offset = eightTenCentralWidth len cyc offset := by
  by_cases h : cyc = true <;> simp [eightTenCentralMatch,eightTenCentralWidth,h] <;> omega

theorem eightTenCentralMatch_le (len offset : Nat) (cyc : Bool) (hOffset : offset < len) :
    eightTenCentralMatch len cyc offset ≤ len-1 := by
  unfold eightTenCentralMatch
  by_cases h : cyc = true <;> simp [h] <;> omega

theorem eightTenOrdinaryMatching_le (P : EightTenComponentProfile) :
    eightTenOrdinaryMatchingCount P ≤ eightTenComponentVertexCount P := by
  induction P with
  | nil => simp [eightTenOrdinaryMatchingCount,eightTenComponentVertexCount]
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      simp only [eightTenOrdinaryMatchingCount,eightTenComponentVertexCount,List.map_cons,List.sum_cons]
      have h : eightTenOrdinaryMatch len cyc ≤ len := by
        unfold eightTenOrdinaryMatch
        split <;> omega
      change eightTenOrdinaryMatch len cyc + eightTenOrdinaryMatchingCount tail ≤
        len + eightTenComponentVertexCount tail
      exact Nat.add_le_add h ih

theorem eightTenOrdinaryMatching_width (P : EightTenComponentProfile) :
    eightTenComponentVertexCount P - eightTenOrdinaryMatchingCount P =
      eightTenOrdinaryWidthSum P := by
  induction P with
  | nil => simp [eightTenOrdinaryMatchingCount,eightTenComponentVertexCount,eightTenOrdinaryWidthSum]
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      simp only [eightTenOrdinaryMatchingCount,eightTenComponentVertexCount,List.map_cons,List.sum_cons,
        eightTenOrdinaryWidthSum]
      have hmatch : len - eightTenOrdinaryMatch len cyc = eightTenOrdinaryWidth len cyc :=
        eightTenOrdinaryMatch_width len cyc
      have hmle : eightTenOrdinaryMatch len cyc ≤ len := by
        unfold eightTenOrdinaryMatch
        split <;> omega
      have htaille : eightTenOrdinaryMatchingCount tail ≤ eightTenComponentVertexCount tail :=
        eightTenOrdinaryMatching_le tail
      change len + eightTenComponentVertexCount tail -
          (eightTenOrdinaryMatch len cyc + eightTenOrdinaryMatchingCount tail) =
        eightTenOrdinaryWidth len cyc + eightTenOrdinaryWidthSum tail
      calc
        _ = (len - eightTenOrdinaryMatch len cyc) +
            (eightTenComponentVertexCount tail - eightTenOrdinaryMatchingCount tail) := by omega
        _ = eightTenOrdinaryWidth len cyc + eightTenOrdinaryWidthSum tail := by rw [hmatch, ih]

theorem eightTenOrdinaryWidthSum_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool) :
    eightTenOrdinaryWidthSum (List.ofFn fun c : Fin k => (size c,cycle c)) =
      ∑ c : Fin k, eightTenOrdinaryWidth (size c) (cycle c) := by
  induction k with
  | zero => simp [eightTenOrdinaryWidthSum]
  | succ k ih =>
      simp [eightTenOrdinaryWidthSum,List.ofFn_succ,Fin.sum_univ_succ,ih]

theorem eightTenProfileComponentAt_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (c : Fin k) :
    eightTenProfileComponentAt c.val (List.ofFn fun j : Fin k => (size j,cycle j)) =
      some (size c,cycle c) := by
  induction k with
  | zero => exact c.elim0
  | succ k ih =>
      refine Fin.cases ?_ (fun a => ?_) c
      · simp [eightTenProfileComponentAt,List.ofFn_succ]
      · let size' : Fin k → Nat := fun j => size j.succ
        let cycle' : Fin k → Bool := fun j => cycle j.succ
        simpa [eightTenProfileComponentAt,List.ofFn_succ,size',cycle',Fin.val_succ] using
          ih size' cycle' a

theorem eightTenMatchingCount_le_of_nth {P : EightTenComponentProfile} {target offset len : Nat}
    {cyc : Bool} (hValid : eightTenComponentProfileValid P)
    (hNth : eightTenProfileComponentAt target P = some (len,cyc)) (hOffset : offset < len) :
    eightTenMatchingCountFrom target offset P ≤ eightTenComponentVertexCount P - 1 := by
  induction P generalizing target len cyc offset with
  | nil => simp [eightTenProfileComponentAt] at hNth
  | cons head tail ih =>
      obtain ⟨headLen,headCycle⟩ := head
      have hTailValid : eightTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      cases target with
      | zero =>
          simp only [eightTenProfileComponentAt] at hNth
          have hh : (headLen,headCycle) = (len,cyc) := Option.some.inj hNth
          cases hh
          simp only [eightTenMatchingCountFrom,eightTenComponentVertexCount,List.map_cons,List.sum_cons]
          have hCentralLe := eightTenCentralMatch_le len offset cyc hOffset
          have hOrdLe := eightTenOrdinaryMatching_le tail
          simp only [if_true]
          change eightTenCentralMatch len cyc offset + eightTenOrdinaryMatchingCount tail ≤
            len + eightTenComponentVertexCount tail - 1
          have hsum := Nat.add_le_add hCentralLe hOrdLe
          have hEq : (len-1) + eightTenComponentVertexCount tail =
              len + eightTenComponentVertexCount tail - 1 := by omega
          rw [← hEq]
          exact hsum
      | succ target =>
          have hTailNth : eightTenProfileComponentAt target tail = some (len,cyc) := by
            simpa [eightTenProfileComponentAt] using hNth
          have hTailCountPos : 0 < eightTenComponentVertexCount tail := by
            cases tail with
            | nil => simp [eightTenProfileComponentAt] at hTailNth
            | cons c rest =>
                obtain ⟨l,cflag⟩ := c
                have hp := hTailValid (l,cflag) (by simp)
                simp [eightTenComponentVertexCount]
                omega
          have hTail := ih hTailValid hTailNth hOffset
          have hHeadLe : eightTenOrdinaryMatch headLen headCycle ≤ headLen := by
            unfold eightTenOrdinaryMatch
            split <;> omega
          simp only [eightTenMatchingCountFrom,eightTenComponentVertexCount,List.map_cons,List.sum_cons]
          have hTargetNe : target+1 ≠ 0 := by omega
          simp only [if_neg hTargetNe,Nat.succ_sub_one]
          have hsum := Nat.add_le_add hHeadLe hTail
          have hEq : headLen + (eightTenComponentVertexCount tail - 1) =
              headLen + eightTenComponentVertexCount tail - 1 := by omega
          change eightTenOrdinaryMatch headLen headCycle +
              eightTenMatchingCountFrom target offset tail ≤
            headLen + eightTenComponentVertexCount tail - 1
          rw [← hEq]
          exact hsum

theorem eightTenMatchingWidth_of_nth {P : EightTenComponentProfile} {target offset len : Nat}
    {cyc : Bool} (hValid : eightTenComponentProfileValid P)
    (hNth : eightTenProfileComponentAt target P = some (len,cyc)) (hOffset : offset < len) :
    eightTenComponentVertexCount P - 1 - eightTenMatchingCountFrom target offset P =
      eightTenWidthSumFrom target offset P := by
  induction P generalizing target len cyc offset with
  | nil => simp [eightTenProfileComponentAt] at hNth
  | cons head tail ih =>
      obtain ⟨headLen,headCycle⟩ := head
      have hTailValid : eightTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      cases target with
      | zero =>
          simp only [eightTenProfileComponentAt] at hNth
          have hh : (headLen,headCycle) = (len,cyc) := Option.some.inj hNth
          cases hh
          simp only [eightTenComponentVertexCount,List.map_cons,List.sum_cons,
            eightTenMatchingCountFrom,eightTenWidthSumFrom]
          have hCentral := eightTenCentralMatch_width len offset cyc hOffset
          have hCentralLe := eightTenCentralMatch_le len offset cyc hOffset
          have hOrdLe := eightTenOrdinaryMatching_le tail
          have hOrdWidth := eightTenOrdinaryMatching_width tail
          simp only [if_true]
          change len + eightTenComponentVertexCount tail - 1 -
              (eightTenCentralMatch len cyc offset + eightTenOrdinaryMatchingCount tail) =
            eightTenCentralWidth len cyc offset + eightTenOrdinaryWidthSum tail
          calc
            _ = (len - 1 - eightTenCentralMatch len cyc offset) +
                (eightTenComponentVertexCount tail - eightTenOrdinaryMatchingCount tail) := by omega
            _ = eightTenCentralWidth len cyc offset + eightTenOrdinaryWidthSum tail := by
              rw [hCentral,hOrdWidth]
      | succ target =>
          have hTailNth : eightTenProfileComponentAt target tail = some (len,cyc) := by
            simpa [eightTenProfileComponentAt] using hNth
          have hTailNe : tail ≠ [] := by
            cases tail with
            | nil => simp [eightTenProfileComponentAt] at hTailNth
            | cons c rest => simp
          have hTailCountPos : 0 < eightTenComponentVertexCount tail := by
            cases tail with
            | nil => contradiction
            | cons c rest =>
                obtain ⟨l,cflag⟩ := c
                have hp := hTailValid (l,cflag) (by simp)
                simp [eightTenComponentVertexCount]
                omega
          have hTail := ih hTailValid hTailNth hOffset
          have hHeadWidth := eightTenOrdinaryMatch_width headLen headCycle
          have hHeadMatchLe : eightTenOrdinaryMatch headLen headCycle ≤ headLen := by
            unfold eightTenOrdinaryMatch
            split <;> omega
          have hTailMatchLe : eightTenMatchingCountFrom target offset tail ≤
              eightTenComponentVertexCount tail - 1 := by
            exact eightTenMatchingCount_le_of_nth hTailValid hTailNth hOffset
          simp only [eightTenComponentVertexCount,List.map_cons,List.sum_cons,
            eightTenMatchingCountFrom,eightTenWidthSumFrom]
          have hTargetNe : target+1 ≠ 0 := by omega
          simp only [if_neg hTargetNe,Nat.succ_sub_one]
          change headLen + eightTenComponentVertexCount tail - 1 -
              (eightTenOrdinaryMatch headLen headCycle + eightTenMatchingCountFrom target offset tail) =
            eightTenOrdinaryWidth headLen headCycle + eightTenWidthSumFrom target offset tail
          calc
            _ = (headLen - eightTenOrdinaryMatch headLen headCycle) +
                (eightTenComponentVertexCount tail - 1 - eightTenMatchingCountFrom target offset tail) := by omega
            _ = eightTenOrdinaryWidth headLen headCycle + eightTenWidthSumFrom target offset tail := by
              rw [hHeadWidth,hTail]

theorem eightTenWidthSumFrom_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (p : Σ c : Fin k, Fin (size c)) :
    eightTenWidthSumFrom p.1.val p.2.val (List.ofFn fun c : Fin k => (size c,cycle c)) =
      ∑ c : Fin k, componentWidthCap size cycle p c := by
  induction k with
  | zero => exact p.1.elim0
  | succ k ih =>
      rcases p with ⟨c,i⟩
      revert i
      refine Fin.cases ?_ (fun a => ?_) c
      · intro i
        simp [eightTenWidthSumFrom,List.ofFn_succ,Fin.sum_univ_succ,
          componentWidthCap,eightTenCentralWidth]
        rw [eightTenOrdinaryWidthSum_ofFn]
        simp [eightTenOrdinaryWidth]
      · intro i
        let size' : Fin k → Nat := fun j => size j.succ
        let cycle' : Fin k → Bool := fun j => cycle j.succ
        have h := ih size' cycle' ⟨a,i⟩
        simp [eightTenWidthSumFrom,List.ofFn_succ,Fin.sum_univ_succ,
          componentWidthCap,eightTenOrdinaryWidth,eightTenWidthSumFrom,
          size',cycle',Fin.val_succ,h,Fin.succ_ne_zero]
        all_goals
          have hne : (0 : Fin (k+1)) ≠ a.succ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp at hv
          simp [componentWidthCap,eightTenOrdinaryWidth,hne]

theorem eightTenAlphaAt_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (hTotal : (∑ c : Fin k, size c) = 8)
    (hPos : ∀ c, 0 < size c) (hCycle : ∀ c, cycle c = true → 4 ≤ size c)
    (p : Σ c : Fin k, Fin (size c)) :
    eightTenAlphaAt (List.ofFn fun c : Fin k => (size c,cycle c))
        (finSigmaFinEquiv (n := size) p).val =
      ∑ c : Fin k, componentWidthCap size cycle p c := by
  let profile : EightTenComponentProfile := List.ofFn fun c : Fin k => (size c,cycle c)
  let flat := (finSigmaFinEquiv (n := size) p).val
  have hCount : eightTenComponentVertexCount profile = 8 := by
    simp [profile,eightTenComponentVertexCount,List.map_ofFn,List.sum_ofFn,hTotal]
  have hValid : eightTenComponentProfileValid profile := by
    intro x hx
    have hRange : x ∈ Set.range (fun c : Fin k => (size c,cycle c)) :=
      (List.mem_ofFn' _ _).mp hx
    obtain ⟨c,hc⟩ := hRange
    subst x
    exact ⟨hPos c,hCycle c⟩
  have hLoc := eight_ten_locate_sigma_label size cycle p.1 p.2 0
  have hPosition : eightTenComponentLocate profile flat =
      some ⟨p.1.val,size p.1,cycle p.1,p.2.val⟩ := by
    simpa [profile,flat,eightTenComponentLocate] using hLoc
  have hNth := eightTenProfileComponentAt_ofFn size cycle p.1
  have hMatch := eightTenMatchingWidth_of_nth hValid hNth p.2.isLt
  have hAlpha : eightTenAlphaAt profile flat =
      7 - eightTenMatchingCountFrom p.1.val p.2.val profile := by
    change 7 - eightTenMatchingCountAt profile flat = _
    rw [eightTenMatchingCountAt,hPosition]
  have hSub : 7 - eightTenMatchingCountFrom p.1.val p.2.val profile =
      eightTenComponentVertexCount profile - 1 - eightTenMatchingCountFrom p.1.val p.2.val profile := by
    norm_num [hCount]
  rw [show eightTenAlphaAt (List.ofFn fun c : Fin k => (size c,cycle c)) flat =
      eightTenAlphaAt profile flat by rfl, hAlpha, hSub, hMatch,
    eightTenWidthSumFrom_ofFn]

theorem eightTenListRangeSum_eq_finsetRangeSum (f : Nat → Nat) (n : Nat) :
    (List.map f (List.range n)).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.sum_range_succ,Finset.sum_range_succ,ih]

def eightTenApplyFin8 (f : Fin 8 → Nat) (i : Nat) : Nat :=
  if h : i < 8 then f ⟨i,h⟩ else 0

theorem eightTenListRangeSum_eq_finSum (f : Fin 8 → Nat) :
    (List.map (eightTenApplyFin8 f) (List.range 8)).sum = ∑ i : Fin 8, f i := by
  calc
    _ = ∑ i ∈ Finset.range 8, eightTenApplyFin8 f i := eightTenListRangeSum_eq_finsetRangeSum _ _
    _ = ∑ i : Fin 8, f i := by
      symm
      simpa [eightTenApplyFin8] using (Fin.sum_univ_eq_sum_range
        (fun i => eightTenApplyFin8 f i) 8)

theorem eightTenListFoldlMax_le {xs : List Nat} {start bound : Nat}
    (hxs : ∀ x ∈ xs, x ≤ bound) (hstart : start ≤ bound) :
    xs.foldl max start ≤ bound := by
  induction xs generalizing start with
  | nil => simpa using hstart
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have htail : ∀ y ∈ xs, y ≤ bound := by
        intro y hy
        exact hxs y (by simp [hy])
      simpa only [List.foldl_cons] using ih htail (max_le_iff.mpr ⟨hstart,hx⟩)

theorem eightTenDeficitValues_sum_fin (P : EightTenComponentProfile) :
    (eightTenDeficitValues P).sum = ∑ i : Fin 8, eightTenDeficitAt P i.val := by
  unfold eightTenDeficitValues
  calc
    _ = ∑ i ∈ Finset.range 8, eightTenDeficitAt P i :=
      eightTenListRangeSum_eq_finsetRangeSum _ _
    _ = ∑ i : Fin 8, eightTenDeficitAt P i.val := by
      symm
      simpa using (Fin.sum_univ_eq_sum_range (eightTenDeficitAt P) 8)

theorem eightTenNumericallyFeasible_of_fin_budget (P : EightTenComponentProfile)
    (d : Fin 8 → Nat)
    (hEq : ∀ v, d v = eightTenDeficitAt P v.val)
    (hPoint : ∀ v, d v ≤ 2)
    (hBudget : ∀ u, 32 + (∑ v : Fin 8, d v) + 2 * d u ≤ 45) :
    eightTenNumericallyFeasible P = true := by
  let values := eightTenDeficitValues P
  have hValues : values = List.map (eightTenApplyFin8 d) (List.range 8) := by
    simp only [values,eightTenDeficitValues]
    apply List.map_congr_left
    intro i hi
    have hlt : i < 8 := List.mem_range.mp hi
    simp [eightTenApplyFin8,hlt]
    exact (hEq ⟨i,hlt⟩).symm
  have hSum : values.sum = ∑ v : Fin 8, d v := by
    rw [hValues]
    exact eightTenListRangeSum_eq_finSum d
  have hPointRange : ∀ i ∈ List.range 8, eightTenApplyFin8 d i ≤ 2 := by
    intro i hi
    simp [eightTenApplyFin8,List.mem_range.mp hi,hPoint]
  have hAll : values.all (fun x => decide (x ≤ 2)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    rw [hValues] at hx
    obtain ⟨i,hi,hx⟩ := List.mem_map.mp hx
    subst x
    simpa using hPointRange i hi
  have hCap : ∀ v : Fin 8, d v ≤ (45 - (32 + ∑ u : Fin 8, d u)) / 2 := by
    intro v
    have hv := hBudget v
    omega
  have hMax : values.foldl max 0 ≤ (45 - (32 + ∑ u : Fin 8, d u)) / 2 := by
    rw [hValues]
    apply eightTenListFoldlMax_le
    · intro x hx
      obtain ⟨i,hi,hx⟩ := List.mem_map.mp hx
      subst x
      simpa [eightTenApplyFin8,List.mem_range.mp hi] using hCap ⟨i,List.mem_range.mp hi⟩
    · exact Nat.zero_le _
  have hBudgetMax : 32 + values.sum ≤ 45 - 2 * (values.foldl max 0) := by
    rw [hSum]
    have hBase : 32 + (∑ u : Fin 8, d u) ≤ 45 := by
      have hb := hBudget 0
      omega
    have hRounding : 2 * ((45 - (32 + ∑ u : Fin 8, d u)) / 2) ≤
        45 - (32 + ∑ u : Fin 8, d u) := by omega
    omega
  unfold eightTenNumericallyFeasible
  have hBudgetBool : decide (32 + values.sum ≤ 45 - 2 * values.foldl max 0) = true :=
    by simp [hBudgetMax]
  change ((eightTenDeficitStats P).2.2 &&
      decide (32 + (eightTenDeficitStats P).1 ≤ 45 - 2 * (eightTenDeficitStats P).2.1)) = true
  change (values.all (fun x => decide (x ≤ 2)) &&
      decide (32 + values.sum ≤ 45 - 2 * values.foldl max 0)) = true
  rw [hAll,hBudgetBool]
  rfl

end Erdos151.Order67.RankTwelveCrossing
