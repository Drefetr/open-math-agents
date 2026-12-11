import Order67ThirteenHighTwelveSevenSpokeComponentEnumeration
import Order67ThirteenHighTwelveEightTenLocator
import Order67ThirteenHighTwelveEightTenComponentWidth

/-! Conversion between the profile-indexed matching budget and the finite
component-width sum used by the graph-side theorem. -/

namespace Erdos151.Order67.RankTwelveCrossing

open Finset

open Erdos151.Order67

def sevenTenOrdinaryWidth (len : Nat) (cyc : Bool) : Nat :=
  if cyc then len / 2 else (len + 1) / 2

def sevenTenCentralWidth (len : Nat) (cyc : Bool) (offset : Nat) : Nat :=
  if cyc then len / 2 else (offset + 1) / 2 + (len - offset) / 2

def sevenTenOrdinaryMatch (len : Nat) (cyc : Bool) : Nat :=
  if cyc then (len + 1) / 2 else len / 2

def sevenTenCentralMatch (len : Nat) (cyc : Bool) (offset : Nat) : Nat :=
  if cyc then (len - 1) / 2 else offset / 2 + (len - offset - 1) / 2

def sevenTenOrdinaryWidthSum : SevenTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail => sevenTenOrdinaryWidth len cyc + sevenTenOrdinaryWidthSum tail

def sevenTenWidthSumFrom (target offset : Nat) : SevenTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail =>
      if target = 0 then
        sevenTenCentralWidth len cyc offset + sevenTenOrdinaryWidthSum tail
      else
        sevenTenOrdinaryWidth len cyc + sevenTenWidthSumFrom (target-1) offset tail

def sevenTenProfileComponentAt : Nat → SevenTenComponentProfile → Option (Nat × Bool)
  | _, [] => none
  | 0, c::_ => some c
  | n+1, _::tail => sevenTenProfileComponentAt n tail

theorem sevenTenOrdinaryMatch_width (len : Nat) (cyc : Bool) :
    len - sevenTenOrdinaryMatch len cyc = sevenTenOrdinaryWidth len cyc := by
  by_cases h : cyc = true <;> simp [sevenTenOrdinaryMatch,sevenTenOrdinaryWidth,h] <;> omega

theorem sevenTenCentralMatch_width (len offset : Nat) (cyc : Bool) (hOffset : offset < len) :
    len - 1 - sevenTenCentralMatch len cyc offset = sevenTenCentralWidth len cyc offset := by
  by_cases h : cyc = true <;> simp [sevenTenCentralMatch,sevenTenCentralWidth,h] <;> omega

theorem sevenTenCentralMatch_le (len offset : Nat) (cyc : Bool) (hOffset : offset < len) :
    sevenTenCentralMatch len cyc offset ≤ len-1 := by
  unfold sevenTenCentralMatch
  by_cases h : cyc = true <;> simp [h] <;> omega

theorem sevenTenOrdinaryMatching_le (P : SevenTenComponentProfile) :
    sevenTenOrdinaryMatchingCount P ≤ sevenTenComponentVertexCount P := by
  induction P with
  | nil => simp [sevenTenOrdinaryMatchingCount,sevenTenComponentVertexCount]
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      simp only [sevenTenOrdinaryMatchingCount,sevenTenComponentVertexCount,List.map_cons,List.sum_cons]
      have h : sevenTenOrdinaryMatch len cyc ≤ len := by
        unfold sevenTenOrdinaryMatch
        split <;> omega
      change sevenTenOrdinaryMatch len cyc + sevenTenOrdinaryMatchingCount tail ≤
        len + sevenTenComponentVertexCount tail
      exact Nat.add_le_add h ih

theorem sevenTenOrdinaryMatching_width (P : SevenTenComponentProfile) :
    sevenTenComponentVertexCount P - sevenTenOrdinaryMatchingCount P =
      sevenTenOrdinaryWidthSum P := by
  induction P with
  | nil => simp [sevenTenOrdinaryMatchingCount,sevenTenComponentVertexCount,sevenTenOrdinaryWidthSum]
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      simp only [sevenTenOrdinaryMatchingCount,sevenTenComponentVertexCount,List.map_cons,List.sum_cons,
        sevenTenOrdinaryWidthSum]
      have hmatch : len - sevenTenOrdinaryMatch len cyc = sevenTenOrdinaryWidth len cyc :=
        sevenTenOrdinaryMatch_width len cyc
      have hmle : sevenTenOrdinaryMatch len cyc ≤ len := by
        unfold sevenTenOrdinaryMatch
        split <;> omega
      have htaille : sevenTenOrdinaryMatchingCount tail ≤ sevenTenComponentVertexCount tail :=
        sevenTenOrdinaryMatching_le tail
      change len + sevenTenComponentVertexCount tail -
          (sevenTenOrdinaryMatch len cyc + sevenTenOrdinaryMatchingCount tail) =
        sevenTenOrdinaryWidth len cyc + sevenTenOrdinaryWidthSum tail
      calc
        _ = (len - sevenTenOrdinaryMatch len cyc) +
            (sevenTenComponentVertexCount tail - sevenTenOrdinaryMatchingCount tail) := by omega
        _ = sevenTenOrdinaryWidth len cyc + sevenTenOrdinaryWidthSum tail := by rw [hmatch, ih]

theorem sevenTenOrdinaryWidthSum_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool) :
    sevenTenOrdinaryWidthSum (List.ofFn fun c : Fin k => (size c,cycle c)) =
      ∑ c : Fin k, sevenTenOrdinaryWidth (size c) (cycle c) := by
  induction k with
  | zero => simp [sevenTenOrdinaryWidthSum]
  | succ k ih =>
      simp [sevenTenOrdinaryWidthSum,List.ofFn_succ,Fin.sum_univ_succ,ih]

theorem sevenTenProfileComponentAt_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (c : Fin k) :
    sevenTenProfileComponentAt c.val (List.ofFn fun j : Fin k => (size j,cycle j)) =
      some (size c,cycle c) := by
  induction k with
  | zero => exact c.elim0
  | succ k ih =>
      refine Fin.cases ?_ (fun a => ?_) c
      · simp [sevenTenProfileComponentAt,List.ofFn_succ]
      · let size' : Fin k → Nat := fun j => size j.succ
        let cycle' : Fin k → Bool := fun j => cycle j.succ
        simpa [sevenTenProfileComponentAt,List.ofFn_succ,size',cycle',Fin.val_succ] using
          ih size' cycle' a

theorem sevenTenMatchingCount_le_of_nth {P : SevenTenComponentProfile} {target offset len : Nat}
    {cyc : Bool} (hValid : sevenTenComponentProfileValid P)
    (hNth : sevenTenProfileComponentAt target P = some (len,cyc)) (hOffset : offset < len) :
    sevenTenMatchingCountFrom target offset P ≤ sevenTenComponentVertexCount P - 1 := by
  induction P generalizing target len cyc offset with
  | nil => simp [sevenTenProfileComponentAt] at hNth
  | cons head tail ih =>
      obtain ⟨headLen,headCycle⟩ := head
      have hTailValid : sevenTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      cases target with
      | zero =>
          simp only [sevenTenProfileComponentAt] at hNth
          have hh : (headLen,headCycle) = (len,cyc) := Option.some.inj hNth
          cases hh
          simp only [sevenTenMatchingCountFrom,sevenTenComponentVertexCount,List.map_cons,List.sum_cons]
          have hCentralLe := sevenTenCentralMatch_le len offset cyc hOffset
          have hOrdLe := sevenTenOrdinaryMatching_le tail
          simp only [if_true]
          change sevenTenCentralMatch len cyc offset + sevenTenOrdinaryMatchingCount tail ≤
            len + sevenTenComponentVertexCount tail - 1
          have hsum := Nat.add_le_add hCentralLe hOrdLe
          have hEq : (len-1) + sevenTenComponentVertexCount tail =
              len + sevenTenComponentVertexCount tail - 1 := by omega
          rw [← hEq]
          exact hsum
      | succ target =>
          have hTailNth : sevenTenProfileComponentAt target tail = some (len,cyc) := by
            simpa [sevenTenProfileComponentAt] using hNth
          have hTailCountPos : 0 < sevenTenComponentVertexCount tail := by
            cases tail with
            | nil => simp [sevenTenProfileComponentAt] at hTailNth
            | cons c rest =>
                obtain ⟨l,cflag⟩ := c
                have hp := hTailValid (l,cflag) (by simp)
                simp [sevenTenComponentVertexCount]
                omega
          have hTail := ih hTailValid hTailNth hOffset
          have hHeadLe : sevenTenOrdinaryMatch headLen headCycle ≤ headLen := by
            unfold sevenTenOrdinaryMatch
            split <;> omega
          simp only [sevenTenMatchingCountFrom,sevenTenComponentVertexCount,List.map_cons,List.sum_cons]
          have hTargetNe : target+1 ≠ 0 := by omega
          simp only [if_neg hTargetNe,Nat.succ_sub_one]
          have hsum := Nat.add_le_add hHeadLe hTail
          have hEq : headLen + (sevenTenComponentVertexCount tail - 1) =
              headLen + sevenTenComponentVertexCount tail - 1 := by omega
          change sevenTenOrdinaryMatch headLen headCycle +
              sevenTenMatchingCountFrom target offset tail ≤
            headLen + sevenTenComponentVertexCount tail - 1
          rw [← hEq]
          exact hsum

theorem sevenTenMatchingWidth_of_nth {P : SevenTenComponentProfile} {target offset len : Nat}
    {cyc : Bool} (hValid : sevenTenComponentProfileValid P)
    (hNth : sevenTenProfileComponentAt target P = some (len,cyc)) (hOffset : offset < len) :
    sevenTenComponentVertexCount P - 1 - sevenTenMatchingCountFrom target offset P =
      sevenTenWidthSumFrom target offset P := by
  induction P generalizing target len cyc offset with
  | nil => simp [sevenTenProfileComponentAt] at hNth
  | cons head tail ih =>
      obtain ⟨headLen,headCycle⟩ := head
      have hTailValid : sevenTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      cases target with
      | zero =>
          simp only [sevenTenProfileComponentAt] at hNth
          have hh : (headLen,headCycle) = (len,cyc) := Option.some.inj hNth
          cases hh
          simp only [sevenTenComponentVertexCount,List.map_cons,List.sum_cons,
            sevenTenMatchingCountFrom,sevenTenWidthSumFrom]
          have hCentral := sevenTenCentralMatch_width len offset cyc hOffset
          have hCentralLe := sevenTenCentralMatch_le len offset cyc hOffset
          have hOrdLe := sevenTenOrdinaryMatching_le tail
          have hOrdWidth := sevenTenOrdinaryMatching_width tail
          simp only [if_true]
          change len + sevenTenComponentVertexCount tail - 1 -
              (sevenTenCentralMatch len cyc offset + sevenTenOrdinaryMatchingCount tail) =
            sevenTenCentralWidth len cyc offset + sevenTenOrdinaryWidthSum tail
          calc
            _ = (len - 1 - sevenTenCentralMatch len cyc offset) +
                (sevenTenComponentVertexCount tail - sevenTenOrdinaryMatchingCount tail) := by omega
            _ = sevenTenCentralWidth len cyc offset + sevenTenOrdinaryWidthSum tail := by
              rw [hCentral,hOrdWidth]
      | succ target =>
          have hTailNth : sevenTenProfileComponentAt target tail = some (len,cyc) := by
            simpa [sevenTenProfileComponentAt] using hNth
          have hTailNe : tail ≠ [] := by
            cases tail with
            | nil => simp [sevenTenProfileComponentAt] at hTailNth
            | cons c rest => simp
          have hTailCountPos : 0 < sevenTenComponentVertexCount tail := by
            cases tail with
            | nil => contradiction
            | cons c rest =>
                obtain ⟨l,cflag⟩ := c
                have hp := hTailValid (l,cflag) (by simp)
                simp [sevenTenComponentVertexCount]
                omega
          have hTail := ih hTailValid hTailNth hOffset
          have hHeadWidth := sevenTenOrdinaryMatch_width headLen headCycle
          have hHeadMatchLe : sevenTenOrdinaryMatch headLen headCycle ≤ headLen := by
            unfold sevenTenOrdinaryMatch
            split <;> omega
          have hTailMatchLe : sevenTenMatchingCountFrom target offset tail ≤
              sevenTenComponentVertexCount tail - 1 := by
            exact sevenTenMatchingCount_le_of_nth hTailValid hTailNth hOffset
          simp only [sevenTenComponentVertexCount,List.map_cons,List.sum_cons,
            sevenTenMatchingCountFrom,sevenTenWidthSumFrom]
          have hTargetNe : target+1 ≠ 0 := by omega
          simp only [if_neg hTargetNe,Nat.succ_sub_one]
          change headLen + sevenTenComponentVertexCount tail - 1 -
              (sevenTenOrdinaryMatch headLen headCycle + sevenTenMatchingCountFrom target offset tail) =
            sevenTenOrdinaryWidth headLen headCycle + sevenTenWidthSumFrom target offset tail
          calc
            _ = (headLen - sevenTenOrdinaryMatch headLen headCycle) +
                (sevenTenComponentVertexCount tail - 1 - sevenTenMatchingCountFrom target offset tail) := by omega
            _ = sevenTenOrdinaryWidth headLen headCycle + sevenTenWidthSumFrom target offset tail := by
              rw [hHeadWidth,hTail]

theorem sevenTenWidthSumFrom_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (p : Σ c : Fin k, Fin (size c)) :
    sevenTenWidthSumFrom p.1.val p.2.val (List.ofFn fun c : Fin k => (size c,cycle c)) =
      ∑ c : Fin k, componentWidthCap size cycle p c := by
  induction k with
  | zero => exact p.1.elim0
  | succ k ih =>
      rcases p with ⟨c,i⟩
      revert i
      refine Fin.cases ?_ (fun a => ?_) c
      · intro i
        simp [sevenTenWidthSumFrom,List.ofFn_succ,Fin.sum_univ_succ,
          componentWidthCap,sevenTenCentralWidth]
        rw [sevenTenOrdinaryWidthSum_ofFn]
        simp [sevenTenOrdinaryWidth]
      · intro i
        let size' : Fin k → Nat := fun j => size j.succ
        let cycle' : Fin k → Bool := fun j => cycle j.succ
        have h := ih size' cycle' ⟨a,i⟩
        simp [sevenTenWidthSumFrom,List.ofFn_succ,Fin.sum_univ_succ,
          componentWidthCap,sevenTenOrdinaryWidth,sevenTenWidthSumFrom,
          size',cycle',Fin.val_succ,h,Fin.succ_ne_zero]
        all_goals
          have hne : (0 : Fin (k+1)) ≠ a.succ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp at hv
          simp [componentWidthCap,sevenTenOrdinaryWidth,hne]

theorem sevenTenAlphaAt_ofFn {k : Nat} (size : Fin k → Nat) (cycle : Fin k → Bool)
    (hTotal : (∑ c : Fin k, size c) = 7)
    (hPos : ∀ c, 0 < size c) (hCycle : ∀ c, cycle c = true → 4 ≤ size c)
    (p : Σ c : Fin k, Fin (size c)) :
    sevenTenAlphaAt (List.ofFn fun c : Fin k => (size c,cycle c))
        (finSigmaFinEquiv (n := size) p).val =
      ∑ c : Fin k, componentWidthCap size cycle p c := by
  let profile : SevenTenComponentProfile := List.ofFn fun c : Fin k => (size c,cycle c)
  let flat := (finSigmaFinEquiv (n := size) p).val
  have hCount : sevenTenComponentVertexCount profile = 7 := by
    simp [profile,sevenTenComponentVertexCount,List.map_ofFn,List.sum_ofFn,hTotal]
  have hValid : sevenTenComponentProfileValid profile := by
    intro x hx
    have hRange : x ∈ Set.range (fun c : Fin k => (size c,cycle c)) :=
      (List.mem_ofFn' _ _).mp hx
    obtain ⟨c,hc⟩ := hRange
    subst x
    exact ⟨hPos c,hCycle c⟩
  have hLoc := eight_ten_locate_sigma_label size cycle p.1 p.2 0
  have hPosition : sevenTenComponentLocate profile flat =
      some ⟨p.1.val,size p.1,cycle p.1,p.2.val⟩ := by
    simpa [profile,flat,sevenTenComponentLocate,eightTenComponentLocate] using hLoc
  have hNth := sevenTenProfileComponentAt_ofFn size cycle p.1
  have hMatch := sevenTenMatchingWidth_of_nth hValid hNth p.2.isLt
  have hAlpha : sevenTenAlphaAt profile flat =
      6 - sevenTenMatchingCountFrom p.1.val p.2.val profile := by
    change 6 - sevenTenMatchingCountAt profile flat = _
    rw [sevenTenMatchingCountAt,hPosition]
  have hSub : 6 - sevenTenMatchingCountFrom p.1.val p.2.val profile =
      sevenTenComponentVertexCount profile - 1 - sevenTenMatchingCountFrom p.1.val p.2.val profile := by
    norm_num [hCount]
  rw [show sevenTenAlphaAt (List.ofFn fun c : Fin k => (size c,cycle c)) flat =
      sevenTenAlphaAt profile flat by rfl, hAlpha, hSub, hMatch,
    sevenTenWidthSumFrom_ofFn]

theorem sevenTenListRangeSum_eq_finsetRangeSum (f : Nat → Nat) (n : Nat) :
    (List.map f (List.range n)).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.sum_range_succ,Finset.sum_range_succ,ih]

def sevenTenApplyFin7 (f : Fin 7 → Nat) (i : Nat) : Nat :=
  if h : i < 7 then f ⟨i,h⟩ else 0

theorem sevenTenListRangeSum_eq_finSum (f : Fin 7 → Nat) :
    (List.map (sevenTenApplyFin7 f) (List.range 7)).sum = ∑ i : Fin 7, f i := by
  calc
    _ = ∑ i ∈ Finset.range 7, sevenTenApplyFin7 f i := sevenTenListRangeSum_eq_finsetRangeSum _ _
    _ = ∑ i : Fin 7, f i := by
      symm
      simpa [sevenTenApplyFin7] using (Fin.sum_univ_eq_sum_range
        (fun i => sevenTenApplyFin7 f i) 7)

theorem sevenTenListFoldlMax_le {xs : List Nat} {start bound : Nat}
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

theorem sevenTenDeficitValues_sum_fin (P : SevenTenComponentProfile) :
    (sevenTenDeficitValues P).sum = ∑ i : Fin 7, sevenTenDeficitAt P i.val := by
  unfold sevenTenDeficitValues
  calc
    _ = ∑ i ∈ Finset.range 7, sevenTenDeficitAt P i :=
      sevenTenListRangeSum_eq_finsetRangeSum _ _
    _ = ∑ i : Fin 7, sevenTenDeficitAt P i.val := by
      symm
      simpa using (Fin.sum_univ_eq_sum_range (sevenTenDeficitAt P) 7)

theorem sevenTenNumericallyFeasible_of_fin_budget (P : SevenTenComponentProfile)
    (d : Fin 7 → Nat)
    (hEq : ∀ v, d v = sevenTenDeficitAt P v.val)
    (hPoint : ∀ v, d v ≤ 2)
    (hBudget : ∀ u, 28 + (∑ v : Fin 7, d v) + 2 * d u ≤ 45) :
    sevenTenNumericallyFeasible P = true := by
  let values := sevenTenDeficitValues P
  have hValues : values = List.map (sevenTenApplyFin7 d) (List.range 7) := by
    simp only [values,sevenTenDeficitValues]
    apply List.map_congr_left
    intro i hi
    have hlt : i < 7 := List.mem_range.mp hi
    simp [sevenTenApplyFin7,hlt]
    exact (hEq ⟨i,hlt⟩).symm
  have hSum : values.sum = ∑ v : Fin 7, d v := by
    rw [hValues]
    exact sevenTenListRangeSum_eq_finSum d
  have hPointRange : ∀ i ∈ List.range 7, sevenTenApplyFin7 d i ≤ 2 := by
    intro i hi
    simp [sevenTenApplyFin7,List.mem_range.mp hi,hPoint]
  have hAll : values.all (fun x => decide (x ≤ 2)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    rw [hValues] at hx
    obtain ⟨i,hi,hx⟩ := List.mem_map.mp hx
    subst x
    simpa using hPointRange i hi
  have hCap : ∀ v : Fin 7, d v ≤ (45 - (28 + ∑ u : Fin 7, d u)) / 2 := by
    intro v
    have hv := hBudget v
    omega
  have hMax : values.foldl max 0 ≤ (45 - (28 + ∑ u : Fin 7, d u)) / 2 := by
    rw [hValues]
    apply sevenTenListFoldlMax_le
    · intro x hx
      obtain ⟨i,hi,hx⟩ := List.mem_map.mp hx
      subst x
      simpa [sevenTenApplyFin7,List.mem_range.mp hi] using hCap ⟨i,List.mem_range.mp hi⟩
    · exact Nat.zero_le _
  have hBudgetMax : 28 + values.sum ≤ 45 - 2 * (values.foldl max 0) := by
    rw [hSum]
    have hBase : 28 + (∑ u : Fin 7, d u) ≤ 45 := by
      have hb := hBudget 0
      omega
    have hRounding : 2 * ((45 - (28 + ∑ u : Fin 7, d u)) / 2) ≤
        45 - (28 + ∑ u : Fin 7, d u) := by omega
    omega
  unfold sevenTenNumericallyFeasible
  have hBudgetBool : decide (28 + values.sum ≤ 45 - 2 * values.foldl max 0) = true :=
    by simp [hBudgetMax]
  change ((sevenTenDeficitStats P).2.2 &&
      decide (28 + (sevenTenDeficitStats P).1 ≤ 45 - 2 * (sevenTenDeficitStats P).2.1)) = true
  change (values.all (fun x => decide (x ≤ 2)) &&
      decide (28 + values.sum ≤ 45 - 2 * values.foldl max 0)) = true
  rw [hAll,hBudgetBool]
  rfl

end Erdos151.Order67.RankTwelveCrossing
