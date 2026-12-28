import FrontierLoss
import ExcessTerminal

/-! Fund each marked-contact threshold once. The remaining slack pays
    the seven-neighbour charge. Count, adjacency and excess all refer
    to the same terminal live graph. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Adaptive Erdos151.PriceCheck Erdos151.PriceCheck.Paired.Live
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

def reserve (rs : List (ℤ × ℕ)) := (rs.map fun t => (t.2:ℤ)).sum

theorem combine {α : Type} (S K : Finset α) (q g b e B : α → ℤ)
    (u : α → Label) (slack : ℤ) (rs : List (ℤ × ℕ))
    (h : ∀ t ∈ rs, 2*(∑ y ∈ S, ask t.1 (q y) (g y) (b y) (u y)) ≤
      2*(∑ y ∈ K, balance t.1 (q y) (e y) (B y)) + slack) :
    (∑ y ∈ S, debit rs (q y) (g y) (b y) (u y)) ≤
      (∑ y ∈ K, income rs (q y) (e y) (B y)) + reserve rs*slack := by
  induction rs with
  | nil => simp [debit,income,reserve]
  | cons a rs ih =>
    have step := mul_le_mul_of_nonneg_left (h a List.mem_cons_self) (Int.natCast_nonneg a.2)
    specialize ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [debit,income,reserve,List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum] at ih ⊢
    linarith only [step,ih]

variable {G : SimpleGraph (Fin 177)} {T : Finset (Fin 177)} {z : Fin 177}
  {D : Fin 177 → Finset (Fin 177)} {p : ℤ}

set_option maxHeartbeats 2400000 in
theorem payment (s : Series 21 20 16 G T z D univ 35 p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, 20 ≤ adaptiveScore 21 G T y) :
    let v := fun i => graphDegree (PaidDeletion.side (untrimmed good) i)
    let t := Trial.record G T z D v
    let u := label G T z
    bonus ≤ (∑ y ∈ T.erase z ∩ activeSet G, reward (cutRow G y) (degrees v y) (u y)) +
      (∑ y ∈ univ \ T.erase z, income rates (cutRow G y).q (t.e y) (t.B y)) +
      final (t.e z) + 15194633*t.seven.crossing + 9764928*t.seven.slack2 := by
  intro v t u
  let S := T.erase z ∩ activeSet G
  let K := univ \ T.erase z
  let g := fun y => marked (cutRow G y) (degrees v y) (u y).loss
  let b := fun y => ((cutRow G y).b:ℤ) - (u y).loss
  have weight := combine S K (fun y => (cutRow G y).q) g b t.e t.B u t.seven.slack2 rates (by
    intro a ha
    have test : rates.all fun j => decide (6 ≤ j.1) := by decide +kernel
    have bot := of_decide_eq_true (List.all_eq_true.mp test a ha)
    refine marked_frontier (M:=P) (H:=a.1) s good ?_
    intro y hy
    have h := low y hy
    change 3*extraAt G T y + 2*into (bare G) T y ≤ a.1
    unfold adaptiveScore gapAt shortfall deficit at h
    unfold extraAt at h ⊢
    omega)
  rw [show reserve rates = 3352803 by decide +kernel] at weight
  have funds := budget_record (M:=P) s h4 good
  change Budget P 1 (t.e z) t.seven.crossing t.seven.slack2
    (∑ y ∈ S, (u y).loss) (∑ y ∈ S, max 0 (7-g y))
    (∑ y ∈ S, (u y).onSet) (∑ y ∈ S, (u y).link) (∑ y ∈ S, (u y).extra) at funds
  obtain ⟨loss,seven,count,links,_⟩ := funds
  change (1:ℤ)*((19:ℕ):ℤ) ≤ _ at count
  have en := Excess.excess_record (m:=-20) (C:=21) h4 s.last.2.1
    ⟨by decide,by simpa using low⟩
  rw [show extraAt G T z = t.e z by simp only [t,Trial.record,s.last.2.2.2.2]] at en
  simp only [Excess.cut,TenCut.row,TenCut.last,zero_mul,one_mul,zero_add,add_zero,sub_zero,
    sum_add_distrib,← mul_sum] at en
  change 60 ≤ 2*(∑ y ∈ S, (u y).onSet) + (∑ y ∈ S, (u y).extra) + t.e z at en
  change bonus ≤ (∑ y ∈ S, (credit (cutRow G y).q (g y) (b y) (u y) - 15194633*(u y).loss)) +
    (∑ y ∈ K, income rates (cutRow G y).q (t.e y) (t.B y)) +
    final (t.e z) + 15194633*t.seven.crossing + 9764928*t.seven.slack2
  simp only [bonus,credit,final,sum_sub_distrib,sum_add_distrib,← mul_sum]
  omega

#print axioms combine
#print axioms payment
end
end Erdos151.Cap21.Limit.Frontier
