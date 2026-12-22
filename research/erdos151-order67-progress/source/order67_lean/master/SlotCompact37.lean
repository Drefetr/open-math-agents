import order67_lean.master.SlotPrice37

/-! When the singleton price vanishes the largest option price
is already bounded by the conflict allowance. The remaining rows
are evaluated by the full checker. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Slots
open Reduction Exterior41 LowerPrices PurePrices Conflict37

def quickRate (u v : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  decide ((b = 11 ∨ b = 12) ∧ r.pin = 0 ∧ (r.conflict:Int)*lim ≤ r.fill ∧ r.busy = 0) ||
    allowedRate u v r b t lim

theorem rate_valid {u v b t : Nat} {r : Rate} {lim : Int}
    (ok : quickRate u v r b t lim = true) : allowedRate u v r b t lim = true := by
  rw [quickRate,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨d,p,h,c⟩|ok
  · have hi : 6 ≤ b := by omega
    simp only [allowedRate,if_pos d,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,.inr hi⟩,c⟩
    refine List.all_eq_true.mpr (fun z _ => List.all_eq_true.mpr (fun i _ =>
      List.all_eq_true.mpr (fun j _ => decide_eq_true ?_)))
    intro _ _
    unfold localPrice Conflict.localPrice
    rw [p,Int.natCast_zero,Int.zero_mul,Int.mul_sub]
    have := Int.mul_nonneg (Int.natCast_nonneg r.port) (Int.natCast_nonneg j)
    have := Int.mul_nonneg (Int.natCast_nonneg r.conflict) (Int.natCast_nonneg (demand b t z i j))
    have := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg (need 11 b t z i))
    have := Int.mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (need 12 b t z i))
    omega
  exact ok

def quickEntry (P : Prices) (q z u v : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  quickRate u v s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.c.rates.map (vertex e w r)).sum + bonus s.r r.b r.t + income u v r.b r.t ≤ 0)

private def half : List Line → Bool
  | [] => true
  | s :: ss => ((s :: ss).all (fun t => decide (arc s t + arc t s ≤ 0))) && half ss

private theorem pairs {ss : List Line} (checked : half ss = true) :
    ∀ s ∈ ss, ∀ t ∈ ss, decide (arc s t + arc t s ≤ 0) = true := by
  induction ss with
  | nil => simp
  | cons x xs ih =>
    rw [half,Bool.and_eq_true,List.all_eq_true] at checked
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl|a
    · exact checked.1 _ ht
    rcases List.mem_cons.mp ht with rfl|b
    · exact decide_eq_true (by have := of_decide_eq_true (checked.1 _ hs); omega)
    exact ih checked.2 s a t b

def quick (P : Prices) (ls : List Line) (q z u v : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (quickEntry P q z u v g (2*d-e) w lim) &&
  half ls


theorem certify {e w d lim target : Int} (P : Prices) (ls : List Line) (q z u v : Nat) (g : Int)
    (hp : quick P ls q z u v g e w d lim target = true) : Accepts e w d lim target := by
  refine ⟨P,ls,q,z,u,v,g,?_⟩
  simp only [quick,valid,Bool.and_eq_true,List.all_eq_true] at hp ⊢
  refine ⟨⟨hp.1.1,?_⟩,pairs hp.2⟩
  intro s mem
  have h := hp.1.2 s mem
  simp only [entry,quickEntry,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1,rate_valid h.1.2⟩,h.2⟩

end Erdos151.Order67.Master.Spend37.Sloped.Slots
