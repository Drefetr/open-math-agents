import Profiles20
import TrialInterface

/-! Which tests distinguish the two dual supports from graph data?
    The new weights are integral and pass parity, both side tests and
    the initial maximum rule. The local terminal budget separates even
    arbitrary reweightings on the same supports. -/
namespace Erdos151.Cap20.Limit
open Erdos151.Adaptive Erdos151.GeneralLower.PaidDeletion.DirectBand Role

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def hostSum (L : Profile) (f : CutRow → ℤ) : ℤ :=
  ws L (fun y => if y.graph then f y.x else 0)

theorem original160 :
    hostSum profile160 (fun x => x.b) = 2177 ∧
    ¬ Trial.parity (hostSum profile160) := by decide +kernel

theorem original161 :
    hostSum profile161 (fun x => x.b) = 2249484 ∧
    ¬ (1024 : ℤ) ∣ hostSum profile161 (fun x => x.b) := by decide +kernel

private def sameRow (x y : Sample) : Bool :=
  decide (x.role = y.role ∧ x.x.m = y.x.m ∧ x.x.b = y.x.b ∧ x.x.a = y.x.a ∧
    x.x.q = y.x.q ∧ x.x.live = y.x.live ∧ x.e = y.e ∧ x.B = y.B ∧ x.d = y.d)

def reweights (L original : Profile) : Bool :=
  L.all fun a => decide (0 < a.1) && original.any fun b => sameRow a.2 b.2

def initialMax (L : Profile) : Bool :=
  L.any fun a => decide (a.2.role = pre ∧ a.2.e = a.2.x.excess ∧ a.2.B = a.2.x.b) &&
    L.all fun b => decide (b.2.onSet → Trial.initial b.2.x ≤ Trial.initial a.2.x)

/-- Assign exactly half the copies of each terminal type to each side. -/
def half (L : Profile) : Profile :=
  ((L.filter fun a => decide (¬ a.2.graph)).map fun a => (a.1/2,a.2))

def sideTest (n : ℕ) (L : Profile) : Prop :=
  (L.all fun a => decide (¬ a.2.graph → 2 ∣ a.1)) ∧
  count (half L) d0 = n-70 ∧ count (half L) d1 = 43 ∧
  2 ∣ ws (half L) (fun y => y.d) ∧ 0 ≤ ws (half L) (fun y => y.z n)

def refined (n : ℕ) (L original : Profile) : Prop :=
  feasible n 1 L ∧ reweights L original ∧ Trial.parity (hostSum L) ∧
  initialMax L ∧ sideTest n L

instance (n : ℕ) (L original : Profile) : Decidable (refined n L original) := by
  unfold refined sideTest
  infer_instance

def integral160 : Profile := [
  (22,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (9,⟨stay,⟨13,7,5,13,true⟩,0,0,0⟩),
  (12,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (2,⟨pre,⟨8,12,2,8,true⟩,0,10,0⟩),
  (2,⟨pre,⟨8,12,2,8,true⟩,0,11,0⟩),
  (2,⟨pre,⟨8,12,3,8,true⟩,0,9,0⟩),
  (1,⟨pre,⟨8,12,3,8,true⟩,0,12,0⟩),
  (3,⟨pre,⟨8,12,4,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,11,2,9,true⟩,1,10,0⟩),
  (1,⟨pre,⟨9,11,3,9,true⟩,0,8,0⟩),
  (2,⟨pre,⟨10,10,4,10,true⟩,2,10,0⟩),
  (2,⟨pre,⟨11,9,4,11,true⟩,3,9,0⟩),
  (5,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (3,⟨pre,⟨15,5,0,15,true⟩,1,5,0⟩),
  (2,⟨pre,⟨15,5,2,15,true⟩,7,5,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (9,⟨idle,⟨0,15,3,0,false⟩,0,0,0⟩),
  (2,⟨idle,⟨0,17,5,0,false⟩,0,0,0⟩),
  (14,⟨idle,⟨0,18,6,0,false⟩,0,0,0⟩),
  (63,⟨idle,⟨0,19,5,0,false⟩,0,0,0⟩),
  (2,⟨idle,⟨13,5,0,13,false⟩,0,0,0⟩),
  (132,⟨d0,⟨0,0,0,0,false⟩,0,0,16⟩),
  (48,⟨d0,⟨0,0,0,0,false⟩,0,0,17⟩),
  (32,⟨d1,⟨0,0,0,0,false⟩,0,0,11⟩),
  (54,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem refined160 : refined 160 integral160 profile160 := by decide +kernel

theorem stillBlocked160 (b : Bid) :
    Scalar.accepts (atOrder 160) b 70 26 (-18) = false :=
  obstruction refined160.1 b

def integral161 : Profile := [
  (24,⟨stay,⟨8,12,1,8,true⟩,0,0,0⟩),
  (5,⟨stay,⟨12,8,5,12,true⟩,0,0,0⟩),
  (6,⟨stay,⟨19,1,0,18,true⟩,0,0,0⟩),
  (8,⟨stay,⟨20,0,0,18,true⟩,0,0,0⟩),
  (3,⟨pre,⟨8,12,1,8,true⟩,0,11,0⟩),
  (4,⟨pre,⟨8,12,2,8,true⟩,0,10,0⟩),
  (1,⟨pre,⟨8,12,3,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨8,12,4,8,true⟩,0,8,0⟩),
  (1,⟨pre,⟨9,11,2,9,true⟩,1,10,0⟩),
  (1,⟨pre,⟨9,11,3,9,true⟩,1,11,0⟩),
  (2,⟨pre,⟨11,9,3,11,true⟩,3,9,0⟩),
  (2,⟨pre,⟨13,7,0,13,true⟩,0,7,0⟩),
  (2,⟨pre,⟨14,6,0,14,true⟩,1,6,0⟩),
  (3,⟨pre,⟨14,6,1,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨14,6,2,14,true⟩,6,6,0⟩),
  (1,⟨pre,⟨16,4,1,16,true⟩,8,4,0⟩),
  (4,⟨pre,⟨20,0,0,18,true⟩,3,0,0⟩),
  (1,⟨last,⟨20,0,0,18,true⟩,0,0,0⟩),
  (4,⟨idle,⟨0,15,3,0,false⟩,0,0,0⟩),
  (25,⟨idle,⟨0,18,6,0,false⟩,0,0,0⟩),
  (58,⟨idle,⟨0,19,5,0,false⟩,0,0,0⟩),
  (4,⟨idle,⟨8,7,0,8,false⟩,0,0,0⟩),
  (126,⟨d0,⟨0,0,0,0,false⟩,0,0,16⟩),
  (56,⟨d0,⟨0,0,0,0,false⟩,0,0,17⟩),
  (86,⟨d1,⟨0,0,0,0,false⟩,0,0,12⟩)]

theorem refined161 : refined 161 integral161 profile161 := by decide +kernel

theorem stillBlocked161 (b : Bid) :
    Scalar.accepts (atOrder 161) b 70 26 (-18) = false :=
  obstruction refined161.1 b

/-- Only the last, inactive and inactive terminal types are relevant.
    Allow arbitrary multiplicities, even zero for some of the entries. -/
def Uses {n : ℕ} (t : Trial n) (L : Profile) : Prop :=
  (∃ a ∈ L, a.2.role = last ∧ a.2.x = t.row t.last) ∧
  (∀ x, (t.row x).live = false → ∃ a ∈ L, a.2.role = idle ∧ a.2.x = t.row x) ∧
  (∀ x, (t.row x).live = false → ∀ i, ∃ a ∈ L, a.2.role = d0 ∧ a.2.d = t.degree i x)

def narrow (L : Profile) : Bool :=
  L.all fun a => decide ((a.2.role = last → 0 < a.2.x.r) ∧
    (a.2.role = idle → 0 < a.2.x.q → a.2.x.width < 32) ∧
    (a.2.role = d0 → 16 ≤ a.2.d))

theorem no_trial {n s k : ℕ} {t : Trial n} {L : Profile}
    (h : t.Ready s k) (cut : narrow L) : ¬ Uses t L := by
  rintro ⟨⟨a,ha,al,ax⟩,off,deg⟩
  have spec := List.all_eq_true.mp cut
  have pos := (of_decide_eq_true (spec a ha)).1 al
  rw [ax] at pos
  have zero (x) (hx : (t.row x).live = false) : (t.row x).q = 0 := by
    by_contra ne
    obtain ⟨b,hb,bi,bx⟩ := off x hx
    have small := (of_decide_eq_true (spec b hb)).2.1 bi
    rw [bx] at small
    have low (i) : 16 ≤ t.degree i x := by
      obtain ⟨u,hu,ud,ux⟩ := deg x hx i
      rw [← ux]
      exact (of_decide_eq_true (spec u hu)).2.2 ud
    have := h.budget x hx
    have := low true
    have := low false
    have := small (Nat.pos_of_ne_zero ne)
    omega
  have posSum : 0 < ∑ x, (t.row x).markFlow := by
    apply Finset.sum_pos' _ ⟨t.last,Finset.mem_univ _,?_⟩
    · intro x _
      cases hx : (t.row x).live
      · simp [CutRow.markFlow,hx,zero x hx]
      · simp [CutRow.markFlow,hx]
    · simpa [CutRow.markFlow,h.live] using pos
  exact (ne_of_gt posSum) h.mark

theorem excluded_supports {n s k : ℕ} {t : Trial n} (h : t.Ready s k) :
    ¬ Uses t profile160 ∧ ¬ Uses t profile161 ∧ ¬ Uses t integral160 ∧ ¬ Uses t integral161 :=
  ⟨no_trial h (by decide +kernel),no_trial h (by decide +kernel),
    no_trial h (by decide +kernel),no_trial h (by decide +kernel)⟩

#print axioms original160
#print axioms original161
#print axioms refined160
#print axioms refined161
#print axioms stillBlocked160
#print axioms stillBlocked161
#print axioms excluded_supports
end Erdos151.Cap20.Limit
