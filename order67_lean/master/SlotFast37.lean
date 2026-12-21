import order67_lean.master.SlotCompact37
import order67_lean.master.CnfPacked37

/-! Use the conflict catalogue for eleven-rows. There the two
additional double-user prices have no demand. At twelve the
full options and their two prices are checked directly. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Slots
open PurePrices Conflict37 PureSide.Loose
open private Conflict.fits Conflict.triangle Conflict.triangle_sound from order67_lean.master.CnfPacked37
open private Conflict.thin from order67_lean.master.CnfFast37

private def sparseRate (u v : Nat) (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (decide (b = 11 ∧ r.busy = 0) && Hull.passes 30 b t r.pin r.port r.conflict r.fill lim) ||
    quickRate u v r b t lim

private theorem sparse_valid {u v b t : Nat} {r : Rate} {lim : Int}
    (ok : sparseRate u v r b t lim = true) : allowedRate u v r b t lim = true := by
  rw [sparseRate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨rfl,c⟩,t⟩|h
  · simp only [allowedRate,
      Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,.inr (by decide)⟩,c⟩
    refine List.all_eq_true.mpr (fun z _ => List.all_eq_true.mpr (fun i _ =>
      List.all_eq_true.mpr (fun j _ => decide_eq_true ?_)))
    intro row _
    have a : Conflict.localPrice r 11 _ z i j lim ≤ r.fill := Hull.covers t row
    simp [localPrice,need]
    exact a
  exact rate_valid h

private def sparseEntry (P : Prices) (q z u v : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  sparseRate u v s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.c.rates.map (vertex e w r)).sum + bonus s.r r.b r.t + income u v r.b r.t ≤ 0)

private instance (s : Line) : Decidable (Conflict.fits s) := by
  unfold Conflict.fits Conflict.thin
  infer_instance

def fast (P : Prices) (ls : List Line) (q z u v : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (sparseEntry P q z u v g (2*d-e) w lim) &&
  ls.all (fun s => decide (Conflict.fits s)) && Conflict.triangle ls

theorem verify {e w d lim target : Int} (P : Prices) (ls : List Line) (q z u v : Nat) (g : Int)
    (hp : fast P ls q z u v g e w d lim target = true) : Accepts e w d lim target := by
  refine ⟨P,ls,q,z,u,v,g,?_⟩
  simp only [fast,valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hp ⊢
  refine ⟨⟨hp.1.1.1,?_⟩,Conflict.triangle_sound ls hp.2 hp.1.2⟩
  intro s mem
  have h := hp.1.1.2 s mem
  simp only [entry,sparseEntry,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1,sparse_valid h.1.2⟩,h.2⟩

end Erdos151.Order67.Master.Spend37.Sloped.Slots
