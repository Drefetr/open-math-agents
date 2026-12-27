import SecondTrial
import ThirdProfile177

/-! Recover the ordered triple from the actual selection process.
    The mutual bare edge, if present, is unavailable for either contact
    with the third vertex. The marked degree can fall by more than one. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.PriceCheck.Paired.Live.Second
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T P : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

namespace Trial
open Erdos151.PriceCheck.Paired.Live.Third (compatible)

def triple (t : Trial n) (x y u : Fin n) :=
  t.ordered x y ∧ u ∈ t.pre ∧ u ≠ x ∧ u ≠ y ∧
    compatible (t.row x) (t.state y) (t.state u) ∧
    ∀ i ∈ t.pre, i ≠ x → i ≠ y → (t.state i).score ≤ (t.state u).score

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

private theorem swap_bare (x y : Fin n) :
    incidence (bare G) x y = incidence (bare G) y x := by
  by_cases h : (bare G).Adj x y
  · simp [incidence,h,h.symm]
  · have hn : ¬(bare G).Adj y x := fun e => h e.symm
    simp [incidence,h,hn]

private theorem capacity (x y u : Fin n) (hy : y ∈ liveSet G univ)
    (hu : u ∈ liveSet G univ) (ne : u ≠ y) :
    incidence (bare G) u x ≤
      min 1 ((cutRow G x).a - incidence (bare G) x y) := by
  have eq : ((cutRow G x).a:ℤ) = into (bare G) (activeSet G) x := by rw [into_card]; rfl
  rw [eq,swap_bare,into,← sum_erase_add _ _ (mem_inter.mp (live_in_active hy)).2,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne,(mem_inter.mp (live_in_active hu)).2⟩)]
  have h : 0 ≤ ∑ j ∈ ((activeSet G).erase y).erase u, incidence (bare G) x j :=
    sum_nonneg (fun i _ => by unfold incidence; split <;> decide)
  exact le_min (by unfold incidence; split <;> decide) (by omega)

private theorem third_bare (x y u : Fin n) (hx : x ∈ liveSet G univ)
    (hy : y ∈ liveSet G univ) (hu : u ∈ liveSet G univ) (yx : y ≠ x)
    (ux : u ≠ x) (uy : u ≠ y) :
    let used := ((cutRow G y).b:ℤ) - into (bare G) (univ.erase x) y
    (cutRow G u).b ≤ into (bare G) ((univ.erase x).erase y) u +
      min 1 ((cutRow G x).a-used) + min 1 ((cutRow G y).a-used) := by
  have first := capacity x y u hy hu uy
  have second := capacity y x u hx hu ux
  have same := swap_bare (G:=G) x y
  have loss (x i : Fin n) (P : Finset (Fin n)) (h : x ∈ P) :
      into (bare G) P i = into (bare G) (P.erase x) i + incidence (bare G) i x :=
    (sum_erase_add _ _ h).symm
  dsimp only
  rw [← (at_root y hy).2,← (at_root u hu).2,loss x y _ (mem_univ _),
    loss x u _ (mem_univ _),loss y u _ (mem_erase.mpr ⟨yx,mem_univ _⟩)]
  omega

theorem triple_record (s : Series C q β G T z D univ k p) (three : 3 ≤ k)
    (d : Bool → Fin n → ℕ) : ∃ x y u, (record G T z D d).triple x y u := by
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
      have top (i) (hi : i ∈ univ \ T) (ne : i ≠ x) :
          ((record G T z D d).state i).score ≤ ((record G T z D d).state y).score := by
        obtain ⟨sub,live⟩ := remaining hi ne
        have h := (best i live).trans (score_mono sub C G i)
        rw [score_eq,score_eq] at h
        simp only [record,state,State.score,eq']
        omega
      have yx := (mem_erase.mp hy.mem).1
      have prior : (record G T z D d).ordered x y := by
        refine ⟨pre,inpre,yx,?_,?_,fun i h => first i ((initial_live i).mp h),?_,top⟩
        · simp only [record,eq]; exact (at_root x lx).1
        · simp only [record,eq]; exact (at_root x lx).2
        · obtain ⟨a,b⟩ := drop_bare x y ly
          simp only [record,state,State.compatible,State.score,eq']
          refine ⟨a,b,?_⟩
          have h := (least y ly).trans (score_mono (erase_subset x univ) C G y)
          rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2] at h
          unfold initial
          omega
      have after {i} (hi : i ∈ univ \ T) (nx : i ≠ x) (ny : i ≠ y) :
          D i ⊆ (univ.erase x).erase y ∧ i ∈ liveSet G ((univ.erase x).erase y) := by
        have mem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ny,mem_erase.mpr ⟨nx,(mem_sdiff.mp hi).1⟩⟩,
          (mem_sdiff.mp hi).2⟩
        have sub := rest.pre_subset mem
        have live := (rest.pre mem).2.1
        exact ⟨sub,liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩)⟩
      cases rest with
      | stop => omega
      | @step _ _ u _ hu min3 eq3 tail =>
        obtain ⟨uy,hm⟩ := mem_erase.mp hu.mem
        have ux := (mem_erase.mp hm).1
        have lu : u ∈ liveSet G univ := liveSet_subset (subset_univ _) (mem_filter.mpr ⟨hu.mem,hu⟩)
        have pu : u ∈ univ \ T :=
          mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_erase.mp (tail.last.1 h)).1 rfl⟩
        refine ⟨x,y,u,prior,pu,ux,uy,⟨top u pu ux,?_⟩,?_⟩
        · simp only [record,state,eq',eq3]
          exact third_bare x y u lx ly lu yx ux uy
        · intro i hi nx ny
          obtain ⟨sub,live⟩ := after hi nx ny
          have h := (min3 i live).trans (score_mono sub C G i)
          rw [score_eq,score_eq] at h
          simp only [record,state,State.score,eq3]
          omega

#print axioms triple_record
end Trial
end
end Erdos151.Adaptive
