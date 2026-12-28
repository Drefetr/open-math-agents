import SortedDebit
import FrontierPayment

/-! Project the marked-contact bounds onto arbitrary weighted profiles.
    There are no branch, prefix, denominator or integrality tests here. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open LiveCell
open At178 (ws_plus hostSum_eq)
open Seven (ws_mul)

def demand (H : ℤ) (x : CutRow) (d : ℤ) (u : Label) :=
  ask H x.q (marked x d u.loss) ((x.b:ℤ)-u.loss) u

def supply (H : ℤ) (y : Sample) :=
  if y.gone then balance H y.x.q y.e y.B else 0

def frontiers (L : Profile) (U : Entries) : Prop :=
  ∀ H : ℤ, 6 ≤ H → 2*tally L U (demand H) ≤
    2*ws (withTags L (tags U)) (supply H) + (jointSeven L (tags U)).slack2

def demands (rs : List (ℤ × ℕ)) (x : CutRow) (d : ℤ) (u : Label) :=
  debit rs x.q (marked x d u.loss) ((x.b:ℤ)-u.loss) u

def supplies (rs : List (ℤ × ℕ)) (y : Sample) :=
  if y.gone then income rs y.x.q y.e y.B else 0

private theorem head_sum (L : Profile) (U : Entries) (t : ℤ × ℕ) (rs : List (ℤ × ℕ)) :
    tally L U (demands (t::rs)) =
      2*(t.2:ℤ)*tally L U (demand t.1) + tally L U (demands rs) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;>
      simp only [demands,demand,debit,List.map_cons,List.sum_cons] <;> ring

variable {L : Profile} {U : Entries} {D : ℤ}

theorem priced (h : frontiers L U) (rs : List (ℤ × ℕ)) (lo : ∀ t ∈ rs, 6 ≤ t.1) :
    tally L U (demands rs) ≤ ws (withTags L (tags U)) (supplies rs) +
      reserve rs * (jointSeven L (tags U)).slack2 := by
  induction rs with
  | nil =>
    have zero : tally L U (demands []) = 0 := by
      clear h
      induction U with
      | nil => rfl
      | cons u us ih =>
        simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]
        cases e : (stayRows L)[u.1.index]? <;> simp [demands,debit]
    simp [zero,ws,supplies,income,reserve]
  | cons t rs ih =>
    have eq : supplies (t::rs) = fun y => 2*(t.2:ℤ)*supply t.1 y + supplies rs y := by
      funext y
      simp only [supplies,supply,income,List.map_cons,List.sum_cons]
      split <;> simp
    have step := mul_le_mul_of_nonneg_left (h t.1 (lo _ List.mem_cons_self)) (Int.natCast_nonneg t.2)
    specialize ih (fun j hj => lo j (List.mem_cons_of_mem _ hj))
    rw [head_sum,eq,ws_plus,ws_mul]
    simp only [reserve,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [step,ih]

private theorem expand (L : Profile) (U : Entries) :
    tally L U reward =
      23275647*tally L U (fun _ _ u => u.onSet) +
      5275264*(tally L U (fun _ _ u => Excess.cut.row u) - tally L U (fun _ _ u => u.link)) -
      2*6412125*tally L U (fun x d u => gap x d u.loss) -
      tally L U (demands rates) - 15194633*tally L U (fun _ _ u => u.loss) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;>
      simp only [reward,credit,demands,Excess.cut,TenCut.row,gap] <;> ring

def rule : HostRule := ⟨fun _ => reward, final, fun _ => 0, fun _ => bonus⟩

set_option maxHeartbeats 1200000 in
theorem funded (live : jointLive 177 D L U) (energy : 60*D ≤ excessScore L U)
    (h : frontiers L U) :
    D*bonus ≤ tally L U reward + ws (withTags L (tags U)) (fun y =>
      (if y.role = Role.last then final y.e else 0) + (if y.gone then (0:ℤ) else 0)) +
      15194633*(jointSeven L (tags U)).crossing + 9764928*(jointSeven L (tags U)).slack2 -
      (-ws (withTags L (tags U)) (supplies rates)) := by
  have ok := live.1.1.1.2.1
  have lasts : count (withTags L (tags U)) Role.last = D := ok.2.2.2.2.1
  have endval : ws (withTags L (tags U)) (fun y => if y.role = Role.last then final y.e else 0) =
      5275264*(8*D + lastExtra L) + 5275264*lastExtra L := by
    have ho := hostSum_eq L (tags U) (f := fun y => if y.role = Role.last then y.e else 0)
      (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph])
    unfold lastExtra
    rw [← lasts,← ho,count,mul_add,← mul_assoc]
    simp only [← ws_mul,← ws_plus]
    congr 1
    funext y
    split <;> simp [final]; ring
  have pay := priced h rates (by
    have test : rates.all fun j => decide (6 ≤ j.1) := by decide +kernel
    exact fun t ht => of_decide_eq_true (List.all_eq_true.mp test t ht))
  rw [show reserve rates = 3352803 by decide +kernel] at pay
  obtain ⟨loss,seven,total,links,_⟩ := live.2.2
  change D*((19:ℕ):ℤ) ≤ _ at total
  change _ ≤ tally L U (fun _ _ u => Excess.cut.row u) +
    ws L (fun y => if y.role = Role.last then Excess.cut.last y.e else 0) at energy
  have last_eq (e : ℤ) : Excess.cut.last e = e := by simp [Excess.cut,TenCut.last]
  simp only [last_eq] at energy
  change _ ≤ tally L U (fun _ _ u => Excess.cut.row u) + lastExtra L at energy
  simp only [ite_self,add_zero,expand,endval,bonus]
  omega

#print axioms priced
#print axioms funded
end Erdos151.Cap21.Limit.Frontier
