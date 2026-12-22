import order67_lean.master.BusyPoint35

/-! Three uncovered vertices at a pure twelve form a triangle. The
same occupied high anchors constrain the bare neighbourhoods of all
three vertices, so none of them needs to be selected in advance. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open private zero_adj triple from order67_lean.master.PureTwelve
open private Pure.anchor from order67_lean.lowerprices.Pure

def sparse35 (G : Host) (n : Nat) (v : V) : Prop :=
  active G v ∧ highBare G v ≤ n

def busyTri35 (G : Host) (n : Nat) : Prop :=
  ∃ a b c, Reduction.Tri G a b c ∧ sparse35 G n a ∧ sparse35 G n b ∧ sparse35 G n c

theorem busy_triangle35 {G : Host} (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    {n : Nat} (many : 9 ≤ n + count (double35 G x)) : busyTri35 G n := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := triple (S := zeros G x) (Nat.le_of_eq h3.symm)
  have low (v : V) (hv : zeros G x v) : sparse35 G n v := by
    have bill := busy_point35 f done p hx v hv
    rw [h3,if_pos rfl] at bill
    refine ⟨?_,by omega⟩
    by_contra off
    obtain ⟨y,xy,vy⟩ := done x v hv.1.symm hv.2.1
    have hi : high G x := by unfold high; omega
    have xp := p.pure x (fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hi)
    exact hv.2.2 ⟨y,Pure.anchor xp (G.symm xy),
      ⟨vy,fun ⟨z,q,r⟩ => (Pure.anchor (p.pure v off) (G.symm vy)).2 ⟨z,r,q⟩⟩⟩
  exact ⟨a,b,c,⟨zero_adj f.cap hx ha hb ab,zero_adj f.cap hx hb hc bc,
    zero_adj f.cap hx hc ha ac.symm⟩,low a ha,low b hb,low c hc⟩

theorem busy_cap35 {G : Host} (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    {x : V} (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    {n : Nat} (none : ¬ busyTri35 G n) : n + count (double35 G x) ≤ 8 := by
  have : ¬ 9 ≤ n + count (double35 G x) :=
    fun h => none (busy_triangle35 f done p hx h3 h)
  omega

end Erdos151.Order67.Master
