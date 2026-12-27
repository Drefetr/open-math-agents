import FirstProfiles
import ForkDiagnostics177

/-! The finite price projection. Column maxima for the sharp host model
    are computed by the external integer replay. This file proves the
    aggregation step, with the individual price bounds as hypotheses. -/
namespace Erdos151.Cap21.Paired.FirstScreen
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support)
open Erdos151.Cap19 (Bounds)

structure Bound where
  constant : ℤ
  light : ℤ
  broad : ℤ
  stay : ℤ
  pre : ℤ
  last : ℤ
  idle : ℤ
  first : ℤ

def Bound.target (r : Bound) (b : Branch) : ℤ :=
  r.constant + r.light*b.light + r.broad*b.broad

def Bound.total (r : Bound) : ℤ :=
  58*r.stay + 34*r.pre + r.last + 83*r.idle + r.first

def Bound.limits (r : Bound) : Bounds := ⟨r.stay,r.pre,r.last,r.idle,0,0⟩

variable {b : Branch} {f : Support} {D : ℤ} {L : Profile} {U : Entries} {x : CutRow}

/-- Obtain the exact score range for the first full copy, even if the
    earlier initialMax witness chose some other tied host. -/
theorem score_range (h : joint 177 D L (tags U)) (ok : supportOK f D L U)
    (unit : firstUnit D L x) :
    -20 ≤ initial x - 26 ∧ initial x - 26 ≤ if f.high then 13 else 11 := by
  obtain ⟨a,ha,pre,rfl,e,B⟩ := first_present h.2.1.1 unit
  have on : a.2.onSet := Or.inr (Or.inl pre)
  have graph : a.2.graph := by simp [Sample.graph,pre]
  have mem : a ∈ withTags L (tags U) := by simp [withTags,ha,graph]
  have good : a.2.ok := of_decide_eq_true (List.all_eq_true.mp h.2.1.2.1 a mem)
  constructor
  · simpa [initial,e,B] using good.2.2.1 pre
  split
  · obtain ⟨v,eq⟩ := good.1 graph
    simp [ValidRow,CutRow.d,eq,on] at v
    simp [initial,CutRow.excess,eq,on]
    omega
  · rename_i off
    have high := ok.2
    simp only [PriceCheck.Paired.Live.Fork.passes,if_neg off] at high
    have := initial_ceiling h high ha on
    omega

/-- A price can charge the host together with its attached terminal
    labels. For a split host, the bound is on its total weighted charge. -/
def Bound.valid (r : Bound) (b : Branch) (D : ℤ) (L : Profile) (U : Entries)
    (x : CutRow) (charge : ℕ × Sample → ℤ) : Prop :=
  r.first ≤ r.pre ∧ D*r.target b ≤ ((withTags L (tags U)).map charge).sum ∧
  ∀ a ∈ withTags L (tags U), charge a + (a.1:ℤ)*((r.pre-r.first)*firstWeight x a.2) ≤
    (a.1:ℤ)*a.2.limit r.limits

theorem Bound.necessary {r : Bound} {charge} (h : joint 177 D L (tags U))
    (unit : firstUnit D L x) (valid : r.valid b D L U x charge) :
    r.target b ≤ r.total := by
  obtain ⟨pos,_,stay,pre,last,idle,_⟩ := h.2.1
  obtain ⟨le,lo,col⟩ := valid
  have sum (P : Profile) (sub : P ⊆ withTags L (tags U)) :
      (P.map charge).sum + (r.pre-r.first)*ws P (firstWeight x) ≤
        ws P (fun y => y.limit r.limits) := by
    induction P with
    | nil => simp [ws]
    | cons a P ih =>
      have one := col a (sub (by simp))
      have rest := ih (fun _ ha => sub (List.mem_cons_of_mem _ ha))
      simp only [ws,List.map_cons,List.sum_cons] at rest ⊢
      linear_combination one + rest
  have all := sum _ (List.Subset.refl _)
  rw [limit_formula,stay,pre,last,idle,At178.hostSum_eq L (tags U) (f:=firstWeight x)
    (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph,firstWeight])] at all
  have paid := mul_le_mul_of_nonneg_left unit.1 (sub_nonneg.mpr le)
  unfold firstMass at paid
  dsimp only [Bound.limits] at all
  norm_num at all
  apply le_of_mul_le_mul_left _ pos
  unfold Bound.total
  linear_combination lo + paid + all

#print axioms score_range
#print axioms Bound.necessary
end Erdos151.Cap21.Paired.FirstScreen
