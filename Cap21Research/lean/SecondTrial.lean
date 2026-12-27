import TrialInterface
import SecondProfile177

/-! Recover the first two ordered states directly from a deletion series.
    Only the bare degree can fall by at most one at the second step.
    Loss of live marked neighbours can propagate through an entire layer. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.PriceCheck.Paired.Live.Second
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T P : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

theorem Series.pre_subset (s : Series C q β G T z D P k p) {i : Fin n}
    (hi : i ∈ P \ T) : D i ⊆ P := by
  induction s with
  | stop => simp at hi
  | @step P l x b _ _ eq _ ih =>
    by_cases h : i = x
    · rw [h,eq]
    exact (ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,(mem_sdiff.mp hi).1⟩,
      (mem_sdiff.mp hi).2⟩)).trans (erase_subset ..)

namespace Trial

def state (t : Trial n) (y : Fin n) : State := ⟨t.row y,t.e y,t.B y⟩

def ordered (t : Trial n) (x y : Fin n) : Prop :=
  x ∈ t.pre ∧ y ∈ t.pre ∧ y ≠ x ∧
  t.e x = (t.row x).excess ∧ t.B x = (t.row x).b ∧
  (∀ i, (t.row i).live = true → initial (t.row i) ≤ initial (t.row x)) ∧
  (t.state y).compatible (t.row x) ∧
  ∀ i ∈ t.pre, i ≠ x → (t.state i).score ≤ (t.state y).score

private theorem initial_live (i : Fin n) :
    (cutRow G i).live = true ↔ i ∈ liveSet G univ := by
  rw [root_live,mem_activeSet]
  exact decide_eq_true_iff

private theorem at_root (i : Fin n) (h : i ∈ liveSet G univ) :
    extraAt G univ i = (cutRow G i).excess ∧
    into (bare G) univ i = (cutRow G i).b := by
  rw [CutRow.excess,if_pos ((initial_live i).mpr h),extraAt,root_live,into_card,into_card]
  exact ⟨rfl,rfl⟩

private theorem drop_bare (x y : Fin n) (hy : y ∈ liveSet G univ) :
    (cutRow G y).b ≤ into (bare G) (univ.erase x) y + 1 ∧
    (cutRow G y).b ≤ into (bare G) (univ.erase x) y + (cutRow G x).a := by
  rw [← (at_root y hy).2,into,← sum_erase_add _ _ (mem_univ x)]
  have eq : ((cutRow G x).a:ℤ) = into (bare G) (activeSet G) x := by rw [into_card]; rfl
  rw [eq,into,into]
  refine ⟨add_le_add_right (by unfold incidence; split <;> decide) _,add_le_add_right ?_ _⟩
  rw [← sum_erase_add _ _ (mem_inter.mp (live_in_active hy)).2]
  have h : 0 ≤ ∑ i ∈ (activeSet G).erase y, incidence (bare G) x i :=
    sum_nonneg (fun i _ => by unfold incidence; split <;> decide)
  have eq' : incidence (bare G) y x = incidence (bare G) x y := by
    by_cases h : (bare G).Adj y x
    · simp [incidence,h,h.symm]
    · have hn : ¬(bare G).Adj x y := fun e => h e.symm
      simp [incidence,h,hn]
  omega

private theorem score_eq (C : ℕ) (P : Finset (Fin n)) (i : Fin n) :
    adaptiveScore C G P i = 2*((C:ℤ)-8) -
      (3*extraAt G P i + 2*into (bare G) P i) := by
  unfold adaptiveScore gapAt shortfall deficit extraAt
  ring

theorem ordered_record (s : Series C q β G T z D univ k p) (two : 2 ≤ k)
    (d : Bool → Fin n → ℕ) : ∃ x y, (record G T z D d).ordered x y := by
  cases s with
  | stop => omega
  | @step _ _ x _ hx least eq next =>
    have lx : x ∈ liveSet G univ := mem_filter.mpr ⟨hx.mem,hx⟩
    have pre : x ∈ univ \ T :=
      mem_sdiff.mpr ⟨hx.mem,fun g => (mem_erase.mp (next.last.1 g)).1 rfl⟩
    have first (i) (hi : i ∈ liveSet G univ) : initial (cutRow G i) ≤ initial (cutRow G x) := by
      have h := least i hi
      rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2,
        (at_root i hi).1,(at_root i hi).2] at h
      unfold initial
      omega
    have remaining {i} (hi : i ∈ univ \ T) (ne : i ≠ x) :
        D i ⊆ univ.erase x ∧ i ∈ liveSet G (univ.erase x) := by
      have mem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,(mem_sdiff.mp hi).1⟩,(mem_sdiff.mp hi).2⟩
      have sub := next.pre_subset mem
      have live := (next.pre mem).2.1
      exact ⟨sub,liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩)⟩
    cases next with
    | stop => omega
    | @step _ _ y _ hy best eq' rest =>
      have ly : y ∈ liveSet G univ :=
        liveSet_subset (erase_subset ..) (mem_filter.mpr ⟨hy.mem,hy⟩)
      have inpre : y ∈ univ \ T :=
        mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_erase.mp (rest.last.1 h)).1 rfl⟩
      refine ⟨x,y,pre,inpre,(mem_erase.mp hy.mem).1,?_,?_,
        fun i h => first i ((initial_live i).mp h),?_,?_⟩
      · simp only [record,eq]; exact (at_root x lx).1
      · simp only [record,eq]; exact (at_root x lx).2
      · obtain ⟨a,b⟩ := drop_bare x y ly
        simp only [record,state,State.compatible,State.score,eq']
        refine ⟨a,b,?_⟩
        have h := (least y ly).trans (score_mono (erase_subset x univ) C G y)
        rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2] at h
        unfold initial
        omega
      · intro i hi ne
        obtain ⟨sub,live⟩ := remaining hi ne
        have h := (best i live).trans (score_mono sub C G i)
        rw [score_eq,score_eq] at h
        simp only [record,state,State.score,eq']
        omega

#print axioms ordered_record
end Trial
end
end Erdos151.Adaptive
