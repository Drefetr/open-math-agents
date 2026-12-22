import order67_lean.master.CnfEdge37
import order67_lean.master.CnfFast37
import order67_lean.master.CnfCatalogue37

/-! Evaluate the nonzero rows on the certified extremal triples. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Conflict
open PurePrices Conflict37
open private thin low_cost from order67_lean.master.CnfFast37

private def shortlist (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  if r.pin = 0 ∧ (r.conflict:Int)*lim ≤ r.fill then true else
    Hull.passes 30 b t r.pin r.port r.conflict r.fill lim

private theorem safe (r : Rate) (b t : Nat) (lim : Int)
    (ok : shortlist r b t lim = true) : options r b t lim = true := by
  unfold options
  simp only [List.all_eq_true,decide_eq_true_eq]
  intro z _ i _ j _ row
  unfold shortlist at ok
  split at ok
  · next low =>
    have pay := Int.mul_le_mul_of_nonneg_left
      (show lim - (Conflict37.demand b t z i j:Int) ≤ lim by omega) (Int.natCast_nonneg r.conflict)
    have neg := Int.mul_nonneg (Int.natCast_nonneg r.port) (Int.natCast_nonneg j)
    simp only [localPrice,low.1,Int.natCast_zero,Int.zero_mul]
    omega
  exact Hull.covers ok row

private def shortRate (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then shortlist r b t lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.busy = 0 ∨ b = 12)

private theorem safeRate (r : Rate) (b t : Nat) (lim : Int)
    (ok : shortRate r b t lim = true) : allowedRate r b t lim = true := by
  simp only [shortRate,allowedRate,Bool.and_eq_true] at ok ⊢
  refine ⟨⟨?_,ok.1.2⟩,ok.2⟩
  split
  · next yes => exact safe r b t lim (by simpa only [if_pos yes] using ok.1.1)
  · next no => simpa only [if_neg no] using ok.1.1

private def shortEntry (P : Prices) (q z : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  shortRate s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.c.rates.map (vertex e w r)).sum + bonus s.r r.b r.t ≤ 0)

private theorem safeEntry (P : Prices) (q z : Nat) (g e w lim : Int) (s : Line)
    (ok : shortEntry P q z g e w lim s = true) : entry P q z g e w lim s = true := by
  simp only [shortEntry,entry,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨ok.1.1,safeRate _ _ _ _ ok.1.2⟩,ok.2⟩

private def raw (s : Line) : Affine.Raw :=
  ⟨s.c,s.r.pin,s.r.port,s.r.conflict,s.r.dom,s.r.busy⟩

private def check (s t : Line) : Bool :=
  if s.c.base.b < 6 then
    if t.c.base.b < 6 then true else
      decide (Affine.arc (Affine.data (raw t)) (Affine.data (raw s)) ≤ s.c.base.highRate)
  else decide (Affine.arc (Affine.data (raw s)) (Affine.data (raw t)) +
    Affine.arc (Affine.data (raw t)) (Affine.data (raw s)) ≤ 0)

private def triangle : List Line → Bool
  | [] => true
  | s::ss => (s::ss).all (check s) && triangle ss

private def fits (s : Line) : Prop := thin s ∧ s.c.base.t ≤ s.c.base.b
private instance (s : Line) : Decidable (fits s) := by unfold fits thin; infer_instance

private theorem good (s t : Line) (a : fits s) (b : fits t) (ok : check s t = true) :
    arc s t + arc t s ≤ 0 := by
  have st : arc s t = Affine.arc (Affine.data (raw s)) (Affine.data (raw t)) :=
    Affine.correct (raw s) (raw t) b.2
  have ts : arc t s = Affine.arc (Affine.data (raw t)) (Affine.data (raw s)) :=
    Affine.correct (raw t) (raw s) a.2
  unfold check at ok
  split at ok
  · next lo =>
    rw [low_cost s t a.1 lo]
    split at ok
    · next sm =>
      rw [low_cost t s b.1 sm,if_neg (Nat.not_le_of_gt sm),if_neg (Nat.not_le_of_gt lo)]
      have := (a.1 lo).1
      have := (b.1 sm).1
      omega
    rw [if_pos (show 6 ≤ t.c.base.b by omega)]
    have := of_decide_eq_true ok
    omega
  rw [st,ts]
  exact of_decide_eq_true ok

private theorem triangle_sound (ls : List Line) (ok : triangle ls = true)
    (a : ∀ s ∈ ls, fits s) :
    ∀ s ∈ ls, ∀ t ∈ ls, arc s t + arc t s ≤ 0 := by
  induction ls with
  | nil => simp
  | cons s ss ih =>
    rw [triangle,Bool.and_eq_true,List.all_eq_true] at ok
    have e (t) (m : t ∈ s::ss) := good s t (a s (.head _)) (a t m) (ok.1 t m)
    intro u i t j
    rcases List.mem_cons.mp i with rfl|i1
    · exact e _ j
    rcases List.mem_cons.mp j with rfl|j1
    · rw [Int.add_comm]
      exact e _ (.tail _ i1)
    exact ih ok.2 (fun v m => a v (.tail _ m)) _ i1 _ j1

def packed (P : Prices) (ls : List Line) (q z : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (shortEntry P q z g e w lim) &&
  ls.all (fun s => decide (fits s)) && triangle ls

theorem certify (P : Prices) (ls : List Line) (q z : Nat) (g : Int) (e w d lim target : Int)
    (ok : packed P ls q z g e w d lim target = true) :
    Accepts e w d lim target := by
  simp only [packed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨P,ls,q,z,g,?_⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨ok.1.1.1,?_⟩,triangle_sound ls ok.2 ok.1.2⟩
  intro s hs
  exact safeEntry P q z g e w lim s (ok.1.1.2 s hs)

end Erdos151.Order67.Master.Spend37.Sloped.Conflict
