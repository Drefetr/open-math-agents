import order67_lean.master.SharpPrice37

/-! Check each unordered class pair once, retaining the complete
directed inequality by commutativity. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.WideSlots
open Reduction Exterior41 LowerPrices PurePrices Conflict37

def half : List Line → Bool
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


def header (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int)
    (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (entry P q z u v o g (2*d-e) w lim)

theorem certify {e w d lim target : Int} (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int)
    (hp : header P ls q z u v o g e w d lim target = true)
    (ok : half ls = true) : Accepts e w d lim target := by
  refine ⟨P,ls,q,z,u,v,o,g,?_⟩
  simp only [header,valid,Bool.and_eq_true,List.all_eq_true] at hp ⊢
  exact ⟨hp,pairs ok⟩

end Erdos151.Order67.Master.Spend37.Sloped.WideSlots
