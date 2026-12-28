import NestedState

/-! Project the maximum active degree to one or two closed excess
    intervals, then check a finite cover of the remaining count. -/
namespace Erdos151.Cap21.Nested

def clip (s q d : ℕ) (p : ℕ) (h : ℤ) : ℤ :=
  if (p = 0 ∨ limit (p-1) < q) ∧ s+p ≤ 20+q then
    min h (ceiling s d 0 q 0 p) else h

def roof (s q d : ℕ) :=
  (List.range 6).foldr (clip s q d) ((s:ℤ)*((q:ℤ)-8))

theorem roof_bound {s k : ℕ} {t : State} (v : Possible s k t) :
    t.E ≤ roof s t.q t.d := by
  have h (l : List ℕ) (ok : ∀ p ∈ l, p ≤ 5) :
      t.E ≤ l.foldr (clip s t.q t.d) ((s:ℤ)*((t.q:ℤ)-8)) := by
    induction l with
    | nil => exact v.high
    | cons p l ih =>
      have b := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
      rw [List.foldr_cons,clip]
      split
      · rename_i a
        exact le_min b (v.small p (ok p (by simp)) a.1 a.2)
      exact b
  exact h _ (fun p hp => Nat.le_of_lt_succ (List.mem_range.mp hp))

def box (s k q u w : ℕ) (l h : ℤ) (rs : List Region) : Bool :=
  rs.any fun r => decide (r.s = s ∧ r.k = k ∧ q ≤ r.q ∧ r.bot ≤ u ∧ w ≤ r.top ∧
    r.lo ≤ l ∧ h ≤ r.hi)

def strip (s k q : ℕ) (l h : ℤ) (rs : List Region) : Bool :=
  let a := 2*(h/2)
  decide (a < l) || box s k q 0 173 l a rs ||
    (box s k q 0 63 l a rs && box s k q 64 84 l a rs &&
     box s k q 85 105 l a rs && box s k q 106 126 l a rs &&
     box s k q 127 147 l a rs && box s k q 148 173 l a rs)

theorem strip_sound {s k : ℕ} {t : State} (v : Possible s k t)
    {l h : ℤ} {rs : List Region} (low : l ≤ t.E) (high : t.E ≤ h) (ok : strip s k t.q l h rs) :
    ∃ r ∈ rs, r.matches s k t := by
  have a := v.parity
  have b := v.u173
  have use (u w) (hu : u ≤ t.u) (hw : t.u ≤ w)
      (yes : box s k t.q u w l (2*(h/2)) rs) : ∃ r ∈ rs, r.matches s k t := by
    obtain ⟨r,hr,hb⟩ := List.any_eq_true.mp yes
    obtain ⟨e,f,g,i,j,p,q⟩ := of_decide_eq_true hb
    exact ⟨r,hr,Or.inr e,f.le,g,i.trans hu,hw.trans j,p.trans low,by omega⟩
  simp only [strip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (no|yes)|⟨⟨⟨⟨⟨a,b1⟩,c⟩,d⟩,e⟩,f⟩
  · omega
  · exact use _ _ (Nat.zero_le _) b yes
  by_cases c1 : t.u ≤ 63
  · exact use _ _ (by omega) c1 a
  by_cases c2 : t.u ≤ 84
  · exact use _ _ (by omega) c2 b1
  by_cases c3 : t.u ≤ 105
  · exact use _ _ (by omega) c3 c
  by_cases c4 : t.u ≤ 126
  · exact use _ _ (by omega) c4 d
  by_cases c5 : t.u ≤ 147
  · exact use _ _ (by omega) c5 e
  exact use _ _ (by omega) b f

def testOne (s k q d : ℕ) (rs : List Region) : Bool :=
  let h := roof s q d
  let p := 21+q-s
  if 1 ≤ p ∧ p ≤ 3 ∧ s+p = 21+q then
    strip s k q (base179 k) (min h (ceiling s d 0 q 0 p)) rs &&
      (decide ((20-(p:ℤ))*((q:ℤ)-8) < 8*q) ||
        strip s k q (max (base179 k) (176+2*(q:ℤ)+16*((q:ℤ)-p)+16-8*s)) h rs)
  else strip s k q (base179 k) h rs

def testRegions (s k : ℕ) (rs : List Region) : Bool :=
  (List.range 22).all fun q => decide (q < 9) ||
    (List.range 22).all fun d => decide (d < q) || testOne s k q d rs

theorem region_sound {s k : ℕ} {t : State} (v : Possible s k t)
    {rs : List Region} (ok : testRegions s k rs) : ∃ r ∈ rs, r.matches s k t := by
  have h := List.all_eq_true.mp ok t.q (List.mem_range.mpr (Nat.lt_succ_of_le (v.qd.trans v.d21)))
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge v.q9,false_or] at h
  have j := List.all_eq_true.mp h t.d (List.mem_range.mpr (Nat.lt_succ_of_le v.d21))
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge v.qd,false_or,testOne] at j
  have top := roof_bound v
  split at j
  · rename_i e
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at j
    rcases v.equal _ e.1 e.2.1 e.2.2 with a|⟨a,b⟩
    · exact strip_sound v v.low (le_min top a) j.1
    exact strip_sound v (max_le v.low (sub_le_iff_le_add.mpr b)) top (j.2.resolve_left (not_lt_of_ge a))
  exact strip_sound v v.low top j

#print axioms region_sound
end Erdos151.Cap21.Nested
