import order67_lean.master.WidePacked38

/-! At twenty-eight active vertices the eleven/eight row can
use the exact outsider ceiling, in place of its common upper hull. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide.Tight
open PurePrices Conflict37
open private thin triangle triangle_sound from order67_lean.master.WidePacked38

private def short (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  if b = 11 ∧ t = 8 then options n u v o r b t e w lim else compactOptions n u v o r b t e w lim

private theorem sound {n u v o b t : Nat} {r : Rate} {e w lim : Int}
    (ok : short n u v o r b t e w lim = true) : options n u v o r b t e w lim = true := by
  unfold short at ok
  split at ok
  · exact ok
  exact expandOptions ok

private def fitLine (s : Line) : Prop := thin s ∧ s.c.base.t ≤ s.c.base.b
private instance (s : Line) : Decidable (fitLine s) := by unfold fitLine thin; infer_instance

private def shortRate (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then short n u v o r b t e w lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0 ∧ r.g = 0 ∧ r.q = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.g = 0 ∨ t < b)

private theorem safeRate (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int)
    (ok : shortRate n u v o r b t e w lim = true) : allowedRate n u v o r b t e w lim = true := by
  simp only [shortRate,allowedRate,Bool.and_eq_true] at ok ⊢
  refine ⟨⟨?_,ok.1.2⟩,ok.2⟩
  split
  · next yes => exact sound (by simpa only [if_pos yes] using ok.1.1)
  · next no => simpa only [if_neg no] using ok.1.1

private def shortEntry (n m : Nat) (P : Prices) (q z u v o : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  shortRate n u v o s.r r.b r.t e w lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value m 1 1 w r + (s.c.rates.map (vertex n e w r)).sum +
    bonus n s.r r.b r.t + income u v o r.b r.t r.d ≤ 0)

private theorem safeEntry (n m : Nat) (P : Prices) (q z u v o : Nat) (g e w lim : Int) (s : Line)
    (ok : shortEntry n m P q z u v o g e w lim s = true) : entry n m P q z u v o g e w lim s = true := by
  simp only [shortEntry,entry,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨ok.1.1,safeRate n u v o _ _ _ _ _ _ ok.1.2⟩,ok.2⟩


def packed (n m : Nat) (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < (n:Int)*P.a + (m:Int)*P.h + P.m*(8*(n:Int)+e) + ((P.w:Int)+g)*w +
    (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (shortEntry n m P q z u v o g e w lim) &&
  ls.all (fun s => decide (fitLine s)) && triangle ls

theorem certify (n m : Nat) (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int) (e w d lim target : Int)
    (ok : packed n m P ls q z u v o g e w d lim target = true) :
    Accepts n m e w d lim target := by
  simp only [packed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨P,ls,q,z,u,v,o,g,?_⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨ok.1.1.1,?_⟩,triangle_sound ls ok.2 ok.1.2⟩
  intro s hs
  exact safeEntry n m P q z u v o g e w lim s (ok.1.1.2 s hs)

end Erdos151.Order67.Master.Spend38.Sloped.Wide.Tight
