import FrontierPlan
import SecondTrial
import LiveTrial

/-! A marked-contact budget at any height above the terminal maximum.
    A pending deletion can charge extinct neighbours to its own missed
    bill. For a terminal live vertex the number of such neighbours is
    bounded by its final degree outside the terminal live set. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Adaptive Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p H : ℤ} {G : SimpleGraph (Fin n)}
  {U T : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

private theorem pending (s : Series C q β G T z D U k p) (hy : y ∈ U \ T.erase z) :
    D y ⊆ U ∧ y ∈ liveSet G U := by
  have sub : D y ⊆ U := by
    by_cases eq : y = z
    · rw [eq,s.last.2.2.2.2]
      exact s.last.1
    exact s.pre_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun a =>
      (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,a⟩)⟩)
  have live := (s.chosen hy).2
  exact ⟨sub,liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩)⟩

private def past (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (y : Fin n) :=
  into (markedGraph G) (univ \ U) y

private def root (G : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n)) (H : ℤ) (y : Fin n) :=
  balance H (cutRow G y).q (extraAt G (D y) y) (into (bare G) (D y) y) + missed G (D y) y

private theorem persist (s : Series C q β G T z D U k p) {R : Finset (Fin n)}
    (sub : T ⊆ R) (le : R ⊆ U) (y) : missed G U y ≤ missed G R y := by
  have loss (Q) : missed G Q y =
      into (markedGraph G) ((Q ∩ activeSet G) \ liveSet G Q) y := by
    rw [missed,sub_eq_iff_eq_add]
    exact (sum_sdiff live_in_active).symm
  rw [loss,loss]
  apply into_mono
  intro a ha
  obtain ⟨act,off⟩ := mem_sdiff.mp ha
  obtain ⟨inU,on⟩ := mem_inter.mp act
  have keep : a ∈ T.erase z := by
    by_contra bad
    exact off (pending s (mem_sdiff.mpr ⟨inU,bad⟩)).2
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub (mem_erase.mp keep).2,on⟩,
    fun live => off (liveSet_subset le live)⟩

private theorem initial_le (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (y) :
    ((cutRow G y).q:ℤ) ≤ past G U y + missed G U y + 8 + extraAt G U y := by
  have row : ((cutRow G y).q:ℤ) = into (markedGraph G) (activeSet G) y := by
    rw [into_card]; rfl
  have sub : U ∩ activeSet G ⊆ activeSet G := inter_subset_right
  have a : into (markedGraph G) (activeSet G \ (U ∩ activeSet G)) y +
      into (markedGraph G) (U ∩ activeSet G) y = into (markedGraph G) (activeSet G) y :=
    sum_sdiff sub
  have b : into (markedGraph G) (activeSet G \ (U ∩ activeSet G)) y ≤ past G U y := by
    apply into_mono
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun e =>
      (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨e,(mem_sdiff.mp hv).1⟩)⟩
  unfold missed extraAt
  omega

private theorem low_root (s : Series C q β G T z D U k p) (hy : y ∈ U \ T.erase z)
    (lo : ∀ i ∈ liveSet G U, 3*extraAt G U i + 2*into (bare G) U i ≤ H) :
    0 ≤ root G D H y + past G U y := by
  obtain ⟨sub,live⟩ := pending s hy
  have a := initial_le G U y
  have b := persist s (s.chosen hy).1 sub y
  have c := into_mono (bare G) sub y
  have d := lo y live
  have e : 0 ≤ missed G (D y) y := sub_nonneg.mpr (into_mono _ live_in_active _)
  have f : 0 ≤ past G U y := into_nonneg _ _ _
  have bound : -8 ≤ extraAt G (D y) y := by
    unfold extraAt
    have := into_nonneg (markedGraph G) (liveSet G (D y)) y
    omega
  unfold root balance due
  split <;> omega

private theorem high_root (eq : D x = U) (hi : H < 3*extraAt G U x + 2*into (bare G) U x) :
    into (markedGraph G) (liveSet G U) x ≤ root G D H x + past G U x := by
  have a := initial_le G U x
  rw [root,eq,balance,if_pos hi]
  unfold extraAt at a ⊢
  omega

/-- The potential counts contacts already available to the pending roots
    and to W. In a high step the increase in these contacts is at most
    the current live degree. At a low step the demands are paid directly. -/
private theorem potential (s : Series C q β G T z D U k p)
    (low : ∀ i ∈ liveSet G T, 3*extraAt G T i + 2*into (bare G) T i ≤ H)
    (W : Finset (Fin n)) (sub : W ⊆ (liveSet G T).erase z)
    (f : Fin n → ℤ)
    (pay : ∀ {U k p}, Series C q β G T z D U k p →
      (∀ i ∈ liveSet G U, 3*extraAt G U i + 2*into (bare G) U i ≤ H) →
      ∀ y ∈ W, f y ≤ past G U y) :
    (∑ y ∈ W, f y) ≤ (∑ y ∈ U \ T.erase z, (root G D H y + past G U y)) +
      ∑ y ∈ W, past G U y := by
  have small {R l b} (u : Series C q β G T z D R l b)
      (lo : ∀ i ∈ liveSet G R, 3*extraAt G R i + 2*into (bare G) R i ≤ H) :
      (∑ y ∈ W, f y) ≤ (∑ y ∈ R \ T.erase z, (root G D H y + past G R y)) +
        ∑ y ∈ W, past G R y :=
    le_add_of_nonneg_of_le (sum_nonneg fun _ h => low_root u h lo) (sum_le_sum (pay u lo))
  induction s with
  | stop hz num en eq => exact small (.stop hz num en eq) low
  | @step R l i a hi least eq next ih =>
    by_cases high : H < 3*extraAt G R i + 2*into (bare G) R i
    · let Y := R.erase i \ T.erase z
      have h : i ∈ R \ T.erase z := mem_sdiff.mpr ⟨hi.mem,fun v =>
        (mem_erase.mp (next.last.1 (mem_erase.mp v).2)).1 rfl⟩
      have split : (R \ T.erase z).erase i = Y := by ext; simp [Y,and_assoc]
      have dis : Disjoint Y W := disjoint_left.mpr fun y hy hw =>
        (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨(mem_erase.mp (sub hw)).1,
          (mem_filter.mp (mem_erase.mp (sub hw)).2).1⟩)
      have inc : Y ∪ W ⊆ liveSet G R := by
        apply union_subset
        · exact fun _ hy => liveSet_subset (erase_subset ..) (pending next hy).2
        · exact fun _ hw => liveSet_subset (next.last.1.trans (erase_subset ..))
            (mem_erase.mp (sub hw)).2
      have bound := (into_mono (markedGraph G) inc i).trans (high_root eq high)
      rw [into,sum_union dis] at bound
      have more (y) : past G (R.erase i) y = past G R y + incidence (markedGraph G) i y := by
        have e : univ \ R.erase i = insert i (univ \ R) := by
          ext u; by_cases e : u = i <;> simp [e]
        rw [past,past,e,into,sum_insert (by simp [hi.mem]),add_comm]
        simp only [into,incidence,(markedGraph G).adj_comm (u := y) (v := i)]
      rw [← add_sum_erase _ _ h,split]
      simp only [more,add_assoc,sum_add_distrib] at ih
      rw [sum_add_distrib]
      unfold Y at *
      omega
    · refine small (.step hi least eq next) ?_
      intro y hy
      have := least y hy
      unfold adaptiveScore gapAt shortfall deficit at this
      unfold extraAt at this high ⊢
      omega


variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)}
  {z : Fin M.n} {D : Fin M.n → Finset (Fin M.n)}

/-- Supply from earlier marked contacts minus pending and surviving demand.
    The only allowance for missed contacts is a single copy of the slack. -/
theorem marked_frontier (s : Series M.C M.q M.beta G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ i ∈ liveSet G T, 3*extraAt G T i + 2*into (bare G) T i ≤ H) :
    let v := fun i => graphDegree (PaidDeletion.side (untrimmed good) i)
    let t := Trial.record G T z D v
    let u := label G T z
    2*(∑ y ∈ T.erase z ∩ activeSet G,
        ask H (cutRow G y).q (marked (cutRow G y) (degrees v y) (u y).loss)
          ((cutRow G y).b-(u y).loss) (u y)) ≤
      2*(∑ y ∈ univ \ T.erase z, balance H (cutRow G y).q (t.e y) (t.B y)) + t.seven.slack2 := by
  intro v t u
  let S := T.erase z ∩ activeSet G
  let W := (liveSet G T).erase z
  let f := fun y => ask H (cutRow G y).q (marked (cutRow G y) (degrees v y) (u y).loss)
          ((cutRow G y).b-(u y).loss) (u y)
  have sub : W ⊆ S := fun y hy => by
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne,(mem_filter.mp mem).1⟩,
      (mem_inter.mp (live_in_active mem)).2⟩
  have total : ∑ y ∈ W, f y = ∑ y ∈ S, f y := by
    refine sum_subset sub fun y hy hw => ?_
    have off : y ∉ liveSet G T := fun h =>
      hw (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hy).1).1,h⟩)
    simp [f,ask,u,label,off]
  have part := potential s low W Subset.rfl f (by
    intro U l b a lo y hy
    have mem := (mem_erase.mp hy).2
    have atU := lo y (liveSet_subset a.last.1 mem)
    have bb := into_mono (bare G) ((erase_subset z T).trans a.last.1) y
    have init := initial_le G U y
    have lost := persist a Subset.rfl a.last.1 y
    have nonneg : 0 ≤ past G U y := into_nonneg _ _ _
    have hz := s.last.2.1
    have zmem := live_in_active (G:=G) (P:=T) (mem_filter.mpr ⟨hz.mem,hz⟩)
    have drop : into (markedGraph G) (T.erase z ∩ activeSet G) y +
        incidence (markedGraph G) z y = into (markedGraph G) (T ∩ activeSet G) y := by
      rw [show T.erase z ∩ activeSet G = (T ∩ activeSet G).erase z by ext; simp,
        show incidence (markedGraph G) z y = incidence (markedGraph G) y z by
          simp only [incidence,(markedGraph G).adj_comm (u := z) (v := y)]]
      exact sum_erase_add _ _ zmem
    obtain ⟨ma,ba⟩ := remaining (M:=M) s good y (sub hy)
    dsimp only [f,v,u]
    rw [ma,ba]
    simp only [ask,label,if_pos mem,if_true,due]
    unfold missed at lost
    unfold extraAt at init atU ⊢
    unfold missed at init
    omega)
  rw [total] at part
  simp only [past,sdiff_self,Finset.bot_eq_empty,into,sum_empty,add_zero,sum_const_zero,root,sum_add_distrib] at part
  dsimp only [t,v]
  rw [Trial.slack_record s good]
  exact (mul_le_mul_of_nonneg_left part (by decide : (0:ℤ) ≤ 2)).trans_eq (mul_add ..)

#print axioms marked_frontier
end
end Erdos151.Cap21.Limit.Frontier
