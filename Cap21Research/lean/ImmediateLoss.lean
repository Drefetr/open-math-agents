import SecondTrial
import SevenTrial

/-! Subset capacities at an arbitrary preliminary deletion. All heights
    here use the unshifted score. The shift cancels in the difference. -/
namespace Erdos151.Adaptive.Immediate
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

def need (initial h : ℤ) : ℤ := max 0 ((initial-h+2)/3)

/-- A selected subset pays by column. The other columns can contribute
    at most one unit per row. This works for any subset of roots. -/
theorem subset_capacity {α : Type} {R Y S : Finset α} {edge : α → α → ℤ}
    {r miss cap : α → ℤ} (sub : S ⊆ R)
    (bit : ∀ y x, 0 ≤ edge y x ∧ edge y x ≤ 1)
    (nonneg : ∀ y ∈ Y, 0 ≤ miss y)
    (demand : ∀ y ∈ Y, r y ≤ miss y + ∑ x ∈ R, edge y x)
    (supply : ∀ x ∈ R, ∑ y ∈ Y, edge y x ≤ cap x) :
    (∑ y ∈ Y, max 0 (r y - R.card + S.card)) ≤
      (∑ y ∈ Y, miss y) + ∑ x ∈ S, cap x := by
  have row (y) (hy : y ∈ Y) :
      max 0 (r y - R.card + S.card) ≤ miss y + ∑ x ∈ S, edge y x := by
    refine max_le (add_nonneg (nonneg _ hy) (sum_nonneg fun x _ => (bit y x).1)) ?_
    have a := demand y hy
    rw [← sum_sdiff sub] at a
    have b : (∑ x ∈ R \ S, edge y x) ≤ ∑ _x ∈ R \ S, (1:ℤ) :=
      sum_le_sum fun x _ => (bit y x).2
    simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub] at b
    have := card_le_card sub
    omega
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,sum_comm (s := Y) (t := S)]
  exact add_le_add le_rfl (sum_le_sum fun x hx => supply x (sub hx))

noncomputable section
variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P T : Finset (Fin n)} {i x y z : Fin n} {D : Fin n → Finset (Fin n)}

private theorem pending (s : Series C q β G T z D P k p) (hy : y ∈ P \ T.erase z) :
    D y ⊆ P ∧ y ∈ liveSet G P := by
  have sub : D y ⊆ P := by
    by_cases eq : y = z
    · rw [eq,s.last.2.2.2.2]
      exact s.last.1
    exact s.pre_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun a =>
      (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,a⟩)⟩)
  have live := (s.chosen hy).2
  exact ⟨sub,liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩)⟩

private theorem stage (s : Series C q β G T z D P k p) (hi : i ∈ P \ T) :
    (∃ l b, Series C q β G T z D (D i) l b) ∧
    ∀ x ∈ P \ D i, D i ⊆ D x := by
  induction s with
  | stop => simp at hi
  | @step Q l a b ha least eq next ih =>
    by_cases same : i = a
    · subst i
      rw [eq]
      exact ⟨⟨_,_,.step ha least eq next⟩,by simp⟩
    obtain ⟨u,v⟩ := ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨same,(mem_sdiff.mp hi).1⟩,(mem_sdiff.mp hi).2⟩)
    refine ⟨u,?_⟩
    intro j hj
    by_cases hit : j = a
    · rw [hit,eq]
      exact (next.pre_subset (mem_sdiff.mpr ⟨mem_erase.mpr ⟨same,(mem_sdiff.mp hi).1⟩,
        (mem_sdiff.mp hi).2⟩)).trans (erase_subset ..)
    exact v j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hit,(mem_sdiff.mp hj).1⟩,(mem_sdiff.mp hj).2⟩)

private def link (G : SimpleGraph (Fin n)) (y x : Fin n) : ℤ :=
  incidence (markedGraph G) y x + incidence (bare G) y x

private theorem binary (y x : Fin n) : 0 ≤ link G y x ∧ link G y x ≤ 1 := by
  unfold link incidence
  split <;> split
  · rename_i a b
    exact (b.2 a.2).elim
  all_goals decide

private theorem positive (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (y : Fin n) :
    0 ≤ missed G P y :=
  sub_nonneg.mpr (into_mono _ live_in_active y)

/-- The marked neighbours that have disappeared from the live set but
    are still present at this step are survivors. They are still present,
    and still nonlive, when y itself is deleted. -/
private theorem persist (s : Series C q β G T z D P k p) (hy : y ∈ P \ T.erase z) :
    missed G P y ≤ missed G (D y) y := by
  have loss (Q) : missed G Q y =
      into (markedGraph G) ((Q ∩ activeSet G) \ liveSet G Q) y := by
    rw [missed,sub_eq_iff_eq_add]
    exact (sum_sdiff live_in_active).symm
  rw [loss,loss]
  apply into_mono
  intro a ha
  obtain ⟨act,off⟩ := mem_sdiff.mp ha
  obtain ⟨inP,on⟩ := mem_inter.mp act
  have keep : a ∈ T.erase z := by
    by_contra bad
    exact off (pending s (mem_sdiff.mpr ⟨inP,bad⟩)).2
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(s.chosen hy).1 (mem_erase.mp keep).2,on⟩,
    fun live => off (liveSet_subset (pending s hy).1 live)⟩

private def height (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  3*extraAt G P x + 2*into (bare G) P x

private theorem demand (s : Series C q β G T z D P k p)
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P i ≤ adaptiveScore C G P y)
    (hy : y ∈ P \ T.erase z) :
    need (Trial.initial (cutRow G y)) (height G P i) ≤
      missed G (D y) y + ∑ x ∈ univ \ P, link G y x := by
  have live := (pending s hy).2
  have on : (cutRow G y).live = true := by
    have h := liveSet_subset (subset_univ _) live
    rw [root_live,mem_activeSet] at h
    exact decide_eq_true h
  have score (x) : adaptiveScore C G P x = 2*((C:ℤ)-8) - height G P x := by
    unfold adaptiveScore gapAt shortfall deficit height extraAt
    ring
  have order := least y live
  rw [score,score] at order
  have base : Trial.initial (cutRow G y) =
      3*(into (markedGraph G) (activeSet G) y - 8) + 2*into (bare G) univ y := by
    rw [Trial.initial,CutRow.excess,if_pos on,into_card,into_card]
    rfl
  have marked : into (markedGraph G) (activeSet G) y ≤
      into (markedGraph G) (univ \ P) y + into (markedGraph G) (P ∩ activeSet G) y := by
    have sub : P ∩ activeSet G ⊆ activeSet G := inter_subset_right
    conv_lhs => rw [show into (markedGraph G) (activeSet G) y =
        into (markedGraph G) (activeSet G \ (P ∩ activeSet G)) y +
          into (markedGraph G) (P ∩ activeSet G) y from (sum_sdiff sub).symm]
    refine add_le_add (into_mono _ ?_ _) le_rfl
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,fun e =>
      (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨e,(mem_sdiff.mp ha).1⟩)⟩
  have bareSum : into (bare G) (univ \ P) y + into (bare G) P y = into (bare G) univ y :=
    sum_sdiff (subset_univ _)
  have barePos : 0 ≤ into (bare G) (univ \ P) y :=
    sum_nonneg fun _ _ => by unfold incidence; split <;> decide
  have loss := persist s hy
  refine max_le (add_nonneg (positive ..) (sum_nonneg fun x _ => (binary y x).1)) ?_
  simp only [link,sum_add_distrib,base]
  change _ ≤ missed G (D y) y + (into (markedGraph G) (univ \ P) y + into (bare G) (univ \ P) y)
  unfold height extraAt at order ⊢
  unfold missed at loss ⊢
  omega

open Erdos151.PriceCheck.Paired.Live.Second

/-- Remaining degree in the initial support, counting only live marked
    neighbours and removing bare neighbours exterior to the support. -/
def capacity (v : State) : ℤ := 8 + v.e + v.B - v.x.h

private theorem supply (s : Series C q β G T z D univ k p)
    {l b} (suffix : Series C q β G T z D P l b)
    (past : ∀ x ∈ univ \ P, P ⊆ D x) (hx : x ∈ univ \ P) :
    (∑ y ∈ P \ T.erase z, link G y x) ≤
      capacity ⟨cutRow G x,extraAt G (D x) x,into (bare G) (D x) x⟩ := by
  have sub : P \ T.erase z ⊆ liveSet G (D x) :=
    fun _ hy => liveSet_subset (past x hx) (pending suffix hy).2
  have outside := s.inactiveRemain.trans ((erase_subset z T).trans (suffix.last.1.trans (past x hx)))
  have he : into (bare G) (D x ∩ activeSet G) x + (cutRow G x).h = into (bare G) (D x) x := by
    rw [row_h,show D x ∩ activeSet G = D x \ (activeSet G)ᶜ by ext; simp]
    rw [show ((degTo (bare G) (activeSet G)ᶜ x) : ℤ) = into (bare G) (activeSet G)ᶜ x by rw [into_card]; rfl]
    exact sum_sdiff outside
  have swap (Q : SimpleGraph (Fin n)) (y : Fin n) :
      incidence Q y x = incidence Q x y := by simp only [incidence,Q.adj_comm (u := y) (v := x)]
  simp only [link,swap (markedGraph G),swap (bare G),sum_add_distrib]
  change into (markedGraph G) (P \ T.erase z) x + into (bare G) (P \ T.erase z) x ≤ _
  have h₁ := into_mono (markedGraph G) sub x
  have h₂ := into_mono (bare G) (sub.trans live_in_active) x
  simp only [capacity,extraAt]
  omega

/-- At any next preliminary root i, let R be the already deleted roots.
    Every subset of R is allowed. The pending vertices include the final
    deletion z. No assumption about the ambient cap is needed. -/
theorem loss_bill (s : Series C q β G T z D univ k p) (hi : i ∈ univ \ T)
    (S : Finset (Fin n)) (sub : S ⊆ univ \ D i) :
    (∑ y ∈ D i \ T.erase z,
      max 0 (need (Trial.initial (cutRow G y)) (3*extraAt G (D i) i + 2*into (bare G) (D i) i)
        - ((univ \ D i).card:ℤ) + S.card)) ≤
    (∑ y ∈ univ \ T.erase z, missed G (D y) y) +
      ∑ x ∈ S, capacity ⟨cutRow G x,extraAt G (D x) x,into (bare G) (D x) x⟩ := by
  obtain ⟨⟨_,_,suffix⟩,past⟩ := stage s hi
  have bound : (∑ y ∈ D i \ T.erase z, missed G (D y) y) ≤ ∑ y ∈ univ \ T.erase z, missed G (D y) y :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) Subset.rfl) (fun _ _ _ => positive ..)
  refine le_trans ?_ (add_le_add bound le_rfl)
  exact subset_capacity (edge:=link G) sub binary (fun _ _ => positive ..)
    (fun _ hy => demand suffix (s.pre hi).2.2 hy) (fun _ hx => supply s suffix past hx)

/-- Taking a cheapest subset of each cardinality gives the sorted
    capacity test. This statement uses the doubled slack of the checker. -/
theorem sorted_bill (s : Series C q β G T z D univ k p) (hi : i ∈ univ \ T) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (ell : ℕ) (le : ell ≤ (univ \ D i).card) :
    let t := Trial.record G T z D (fun j => graphDegree (side (untrimmed good) j))
    let cost := fun S : Finset (Fin n) => ∑ x ∈ S, capacity (t.state x)
    ∃ S ⊆ univ \ D i, S.card = ell ∧
      (∀ A ⊆ univ \ D i, A.card = ell → cost S ≤ cost A) ∧
      2 * (∑ y ∈ D i \ T.erase z,
        max 0 (need (Trial.initial (t.row y)) (t.state i).score - ((univ \ D i).card:ℤ) + ell)) ≤
        t.seven.slack2 + 2 * cost S := by
  intro t cost
  obtain ⟨S,sel,best⟩ := exists_min_image _ cost (powersetCard_nonempty.mpr le)
  obtain ⟨inc,size⟩ := mem_powersetCard.mp sel
  refine ⟨S,inc,size,fun _ sub eq => best _ (mem_powersetCard.mpr ⟨sub,eq⟩),?_⟩
  rw [← size,show t.seven.slack2 = _ from Trial.slack_record s good,← mul_add]
  exact mul_le_mul_of_nonneg_left (loss_bill s hi S inc) (by decide)

#print axioms subset_capacity
#print axioms loss_bill
#print axioms sorted_bill
end
end Erdos151.Adaptive.Immediate
