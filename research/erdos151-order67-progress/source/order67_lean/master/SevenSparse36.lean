import order67_lean.master.SevenAnchors36
import order67_lean.master.TightZero36

/-! The zero with four repeated users has exactly ten marked neighbours.
The losses at its four core neighbours leave too little room for the
forced edges in its link. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private triple zero_adj zero_pair from order67_lean.master.PureTwelve
variable {G : Host} {x a b c p q r i : V}

namespace Seven.Frame
variable (h : Frame G x a b c p q r)
include h

theorem minimum :
    count (again G x a b c) + count (twin G a q r) + 4 ≤ degree (marked G) a := by
  let A := again G x a b c
  let T := twin G a q r
  let U := fun i => A i ∨ T i
  have m : ∀ i, U i → (marked G).adj a i := fun _ u => u.elim (fun e => h.repeatMark e) (fun t => t.1)
  have d : ∀ i, U i → ¬ core b c q r i :=
    fun _ u => h.userAway (u.elim (fun a => a.1) (fun t => h.twinUser t))
  have le : count U + count (core b c q r) ≤ degree (marked G) a :=
    count_disjoint_le m (fun _ t => h.coreMark t) d
  have dis : ∀ i, A i → ¬ T i := fun _ u => h.dis u
  unfold U at le
  rw [sumOr dis,h.coreCount] at le
  exact le

theorem fiveLoss (e : count (again G x a b c) = 5) : 3 ≤ loss G a := by
  have := h.minimum
  have := h.spread
  have := h.occupied.1
  have := degree_split G a
  unfold loss
  omega

theorem markedUser (b5 : count (again G x b c a) = 5) (c5 : count (again G x c a b) = 5)
    (m : (marked G).adj a i) (u : users G x a i) : again G x a b c i ∨ twin G a q r i := by
  rcases h.touch u m with iq|ir
  · have qi : (marked G).adj q i := ⟨G.symm iq,a,G.symm h.qa,m.1⟩
    have e := (h.rot.saturation b5).2.2.2 i qi (.inr (G.symm m.1))
    rcases e with (rfl|rfl)|v|t|t
    · exact False.elim ((user_off u).2.2 h.hc)
    · exact False.elim (G.loopless _ m.1)
    · exact .inl ⟨u,.inl v.1⟩
    · exact False.elim ((h.rot.rot.twinAway t).1 (G.symm m.1))
    exact .inr t
  have ri : (marked G).adj r i := ⟨G.symm ir,a,G.symm h.ra,m.1⟩
  have e := (h.rot.rot.saturation c5).2.2.2 i ri (.inl (G.symm m.1))
  rcases e with (rfl|rfl)|v|t|t
  · exact False.elim (G.loopless _ m.1)
  · exact False.elim ((user_off u).2.2 h.hb)
  · exact .inl ⟨u,.inr v.1⟩
  · exact .inr t
  exact False.elim ((h.rot.twinAway t).2 (G.symm m.1))

theorem ten (a4 : count (again G x a b c) = 4)
    (b5 : count (again G x b c a) = 5) (c5 : count (again G x c a b) = 5) :
    degree (marked G) a = 10 := by
  let A := again G x a b c
  let T := twin G a q r
  have dis : ∀ i, A i → ¬ T i := fun _ u => h.dis u
  have upper : degree (marked G) a ≤ count (fun i => A i ∨ T i) + count (core b c q r) := by
    apply count_cover_le
    intro i m
    rcases h.occupied.2.2 i m.1 with hi|u|e
    · exact False.elim (hi.1.2 m.2)
    · exact .inl (h.markedUser b5 c5 m u)
    exact .inr e
  rw [sumOr dis,h.coreCount] at upper
  unfold A T at upper
  have := (h.rot.saturation b5).2.2.1
  have := h.minimum
  omega

theorem contradiction (a4 : count (again G x a b c) = 4)
    (b5 : count (again G x b c a) = 5) (c5 : count (again G x c a b) = 5) : False := by
  have sq := h.rot.saturation b5
  have sr := h.rot.rot.saturation c5
  refine tightZero h.f h.part h.d h.ha h.hb h.hc h.tri h.occupied.1 (h.ten a4 b5 c5)
    h.ta h.aq h.ar h.diff h.xq h.xr (h.rot.fiveLoss b5) (h.rot.rot.fiveLoss c5)
    sq.1 sr.1 a4 sq.2.2.1 (fun _ u => h.dis u) (fun _ u => u.1) (fun _ t => h.twinUser t)
    ?_ (fun _ t => t.2)
  intro i u
  refine ⟨?_,h.touch u.1 (h.repeatMark u)⟩
  exact u.2.elim (fun v => .inl (G.symm v.1.1)) (fun v => .inr (G.symm v.1.1))

theorem impossible : False := by
  have := h.counts
  have := h.bound
  have := h.rot.bound
  have := h.rot.rot.bound
  by_cases a4 : count (again G x a b c) = 4
  · exact h.contradiction a4 (by omega) (by omega)
  by_cases b4 : count (again G x b c a) = 4
  · exact h.rot.contradiction b4 (by omega) (by omega)
  exact h.rot.rot.contradiction (by omega) (by omega) (by omega)

end Seven.Frame

theorem sevenSparse (f : Facts G) (stop : NoSigning G) (done : Complete G) (part : Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (hz : noContact G x = 3)
    (hk : count (double35 G x) = 7) :
    ∃ v, zeros G x v ∧ highBare G v ≤ 1 := by
  apply Classical.byContradiction
  intro no
  have two (v : V) (z : zeros G x v) : highBare G v = 2 := by
    have low : ¬ highBare G v ≤ 1 := fun le => no ⟨v,z,le⟩
    have := busy_point36 f done part hx v z
    rw [hz,if_pos rfl] at this
    omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := triple (S := zeros G x) (Nat.le_of_eq hz.symm)
  have t : Reduction.Tri G a b c :=
    ⟨zero_adj f.cap hx ha hb ab,zero_adj f.cap hx hb hc bc,zero_adj f.cap hx hc ha ac.symm⟩
  obtain ⟨_,p,xp,pb,pc⟩ := zero_pair f.cap hx hb hc bc (fun e => e.2 t.rotate.mark.2)
  obtain ⟨_,q,xq,qc,qa⟩ := zero_pair f.cap hx hc ha ac.symm (fun e => e.2 t.rotate.rotate.mark.2)
  obtain ⟨_,r,xr,ra,rb⟩ := zero_pair f.cap hx ha hb ab (fun e => e.2 t.mark.2)
  have frame : Seven.Frame G x a b c p q r :=
    ⟨f,stop,part,hx,hk,ha,hb,hc,t,two a ha,two b hb,two c hc,xp,xq,xr,pb,pc,qc,qa,ra,rb⟩
  exact frame.impossible

end Erdos151.Order67.Master.Spend36
#print axioms Erdos151.Order67.Master.Spend36.sevenSparse
