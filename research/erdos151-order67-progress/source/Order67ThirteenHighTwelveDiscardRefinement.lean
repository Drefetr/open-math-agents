import Order67ThirteenHighTwelveDiscardPlanRows

/-! A mark-discard table can be reused when grades fall away from its actual probes. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

def UsesDiscardRoot (t : DiscardTable) (i : Fin 13) : Prop :=
  i.val=0 ∨ t.pure.testBit i=true ∨ ∃ c ∈ t.columns, i=c.1

instance (t : DiscardTable) (i : Fin 13) : Decidable (UsesDiscardRoot t i) := by
  unfold UsesDiscardRoot
  infer_instance

def DiscardRefinement (p q : Profile) (t : DiscardTable) : Prop :=
  q.rows=p.rows ∧ (∀ i : Fin 13, q.b i≤p.b i) ∧ ∀ i : Fin 13, UsesDiscardRoot t i → q.b i=p.b i

instance (p q : Profile) (t : DiscardTable) : Decidable (DiscardRefinement p q t) := by
  unfold DiscardRefinement
  infer_instance

private theorem sum_below_monotone (n : Nat) {f g : Nat → Nat} (h : ∀ i<n, f i≤g i) :
    sumBelow f n≤sumBelow g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self _))

private theorem raw_budget_monotone_score {w d t score score' spent b extra n excess : Nat}
    (hle : score≤score') (hw : rawRowBudget w d t score spent b extra n excess=true) :
    rawRowBudget w d t score' spent b extra n excess=true := by
  unfold rawRowBudget at *
  simp only [decide_eq_true_eq] at *
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.trans (Nat.add_le_add_left hle _)⟩

theorem raw_row_under_grade_caps {p q : Profile} (hRows : q.rows=p.rows) (hGrade : ∀ i : Fin 13, q.b i≤p.b i)
    {s i b extra n excess : Nat} (hw : rawRowAt q s i b extra n excess=true) :
    rawRowAt p s i b extra n excess=true := by
  have hs : probeScore q s≤probeScore p s := by
    apply sum_below_monotone
    intro j hj
    split
    next => exact Nat.sub_le_sub_right (hGrade ⟨j,hj⟩) _
    next => exact Nat.le_refl _
  have hx : probeExcess q s=probeExcess p s := by simp only [probeExcess,hRows]
  rw [rawRowAt,hRows,hx] at hw
  exact raw_budget_monotone_score hs hw

theorem discard_scan_intro {p : Profile} {t : DiscardTable} {s : Nat}
    (rules : independent p.rows s=true → ∀ i : Fin 13, s.testBit i=false → ∀ n : Nat, 9≤n → n≤12 →
      (t.pure.testBit i=true → rawRowAt p s i (p.b i) 1 n 0=false) ∧
      (rawRowAt p s i (p.b i) 0 n 0=true →
        (∀ c ∈ t.columns, i=c.1 → s &&& c.2=c.2 ∧ rawRowAt p s i (p.b i) 0 n 1=false) ∧
        (i.val=0 → ∃ a ∈ t.plans, s=a.s ∧ n=a.n ∧ rawRowAt p s i (p.b i) 0 n (a.slack+1)=false))) :
    discardScanAt p t s=true := by
  unfold discardScanAt
  by_cases hInd : independent p.rows s=true
  · simp only [hInd,Bool.not_true,Bool.false_eq_true,ite_false]
    apply List.all_eq_true.mpr
    intro i _
    by_cases hOut : s.testBit i=false
    · simp only [hOut,Bool.false_eq_true,ite_false]
      apply List.all_eq_true.mpr
      intro j hj
      let n := 9+j
      have hj4 := List.mem_range.mp hj
      have hh := rules hInd i hOut n (by dsimp [n]; omega) (by dsimp [n]; omega)
      change ((!t.pure.testBit i || !rawRowAt p s i (p.b i) 1 n 0) &&
        (!rawRowAt p s i (p.b i) 0 n 0 || _))=true
      apply Bool.and_eq_true_iff.mpr
      constructor
      · by_cases hp : t.pure.testBit i=true
        · simp [hp,hh.1 hp]
        · simp [Bool.eq_false_iff.mpr hp]
      · by_cases hb : rawRowAt p s i (p.b i) 0 n 0=true
        · simp only [hb,Bool.not_true,Bool.false_or,Bool.and_eq_true]
          constructor
          · apply List.all_eq_true.mpr
            intro c hc
            by_cases he : i=c.1
            · obtain ⟨hBits,hNo⟩ := (hh.2 hb).1 c hc he
              change (!decide (i=c.1) || (decide (s &&& c.2=c.2) && !rawRowAt p s i (p.b i) 0 n 1))=true
              simp only [he,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
              exact ⟨hBits,he ▸ hNo⟩
            · simp [he]
          · by_cases he : i.val=0
            · obtain ⟨a,ha,hS,hN,hNo⟩ := (hh.2 hb).2 he
              simp only [he,decide_true,Bool.not_true,Bool.false_or]
              apply List.any_eq_true.mpr
              refine ⟨a,ha,?_⟩
              rw [he] at hNo
              change (decide (s=a.s ∧ n=a.n) && !rawRowAt p s 0 (p.b i) 0 n (a.slack+1))=true
              exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hS,hN⟩,by simp only [hNo,Bool.not_false]⟩
            · simp [he]
        · simp [Bool.eq_false_iff.mpr hb]
    · have hh : s.testBit i=true := by cases he : s.testBit i <;> simp_all
      simp [hh]
  · simp [Bool.eq_false_iff.mpr hInd]

theorem discard_interval_refines {p q : Profile} {t : DiscardTable} {lo hi : Nat}
    (h : DiscardRefinement p q t) (hp : DiscardInterval p t lo hi) : DiscardInterval q t lo hi := by
  intro s hLo hHi
  apply discard_scan_intro
  intro hInd i ho n h9 h12
  have hAt := discard_scan_consume i (hp s hLo hHi) (h.1 ▸ hInd) ho h9 h12
  have lift (use : UsesDiscardRoot t i) (extra ex : Nat) (hw : rawRowAt q s i (q.b i) extra n ex=true) :
      rawRowAt p s i (p.b i) extra n ex=true := by
    rw [← h.2.2 i use]
    exact raw_row_under_grade_caps h.1 h.2.1 hw
  have reject (use : UsesDiscardRoot t i) (extra ex : Nat) (hn : rawRowAt p s i (p.b i) extra n ex=false) :
      rawRowAt q s i (q.b i) extra n ex=false := by
    apply Bool.eq_false_iff.mpr
    intro hw
    have he := lift use extra ex hw
    rw [hn] at he
    contradiction
  constructor
  · intro hPure
    exact reject (Or.inr (Or.inl hPure)) _ _ (hAt.1 hPure)
  · intro hb
    constructor
    · intro c hc he
      have use : UsesDiscardRoot t i := Or.inr (Or.inr ⟨c,hc,he⟩)
      obtain ⟨hMask,hNo⟩ := (hAt.2 (lift use _ _ hb)).1 c hc he
      exact ⟨hMask,reject use _ _ hNo⟩
    · intro hZero
      have use : UsesDiscardRoot t i := Or.inl hZero
      obtain ⟨a,ha,hs,hn,hNo⟩ := (hAt.2 (lift use _ _ hb)).2 hZero
      exact ⟨a,ha,hs,hn,reject use _ _ hNo⟩

theorem discard_static_refines {p q : Profile} {t : DiscardTable}
    (h : DiscardRefinement p q t) (hp : DiscardStatic p t) : DiscardStatic q t := by
  obtain ⟨hb,hd,hPure,hCols,hPlans⟩ := hp
  refine ⟨(h.2.2 0 (Or.inl rfl)).trans hb,?_,?_,?_,?_⟩
  · simpa only [Profile.d,h.1] using hd
  · intro i hi
    rw [h.2.2 i (Or.inr (Or.inl hi))]
    exact hPure i hi
  · intro c hc
    rw [h.2.2 c.1 (Or.inr (Or.inr ⟨c,hc,rfl⟩))]
    exact hCols c hc
  · simpa only [h.1] using hPlans

#print axioms discard_static_refines
#print axioms raw_row_under_grade_caps
#print axioms discard_scan_intro
#print axioms discard_interval_refines
end Erdos151.Order67.RankTwelveProfile
