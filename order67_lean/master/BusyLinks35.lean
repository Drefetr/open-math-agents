import order67_lean.master.BusyDegree35
import order67_lean.master.BusyLinkMass35

/-! Count link edges over three zero outsiders. For each occupied
group, a blocking user spends either a bare incidence or an edge to
an anchor. A user blocking two zeros spends two further link edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {x a b c : V}

namespace Busy35

theorem anchor_pay (cap : Cap G) (d : Reduction.bareDegree G x = 12) (ha : zeros G x a) :
    (count (double35 G x) : Int) ≤ mass G (users G x a) (anchors G x a) +
      ((Reduction.bareDegree G a:Int) - highBare G a) := by
  have many := many_users cap d ha
  apply Int.le_trans (Int.ofNat_le.mpr many)
  change _ ≤ _ + ((count (Reduction.Bare G a):Int) -
    count (fun i => Reduction.Bare G a i ∧ high G i))
  unfold mass
  rw [← indicator,← indicator,← indicator,← total_sub,← total_add]
  apply Exterior41.total_le
  intro i
  by_cases u : users G x a i
  · have low := (user_off u).1
    rcases u.1.2 with bare|⟨j,z,e⟩
    · simp [keep,u,low,bare]
    have pay := first_hit z e
    simp only [keep,if_pos u,low,and_false,if_false]
    split <;> omega
  by_cases t : Reduction.Bare G a i <;> by_cases h : high G i <;> simp [keep,t,h,u]

private theorem mutual_pay (G : Host) (x a b c i : V) :
    keep (shared G x a b c i) 2 ≤
      keep (users G x a i) (into G (others b c) i) +
      keep (users G x b i) (into G (others c a) i) +
      keep (users G x c i) (into G (others a b) i) := by
  have left (q r) (h : users G x q i) : 1 ≤ into G (others q r) i :=
    first_hit (show others q r q from .inl rfl) (G.symm h.1.1)
  have right (q r) (h : users G x r i) : 1 ≤ into G (others q r) i :=
    first_hit (show others q r r from .inr rfl) (G.symm h.1.1)
  by_cases z : shared G x a b c i
  · rw [keep,if_pos z]
    rcases z with ⟨u,v⟩|⟨v,w⟩|⟨w,u⟩
    · have := left b c v
      have := right c a u
      simp only [keep,if_pos u,if_pos v]
      split <;> omega
    · have := left c a w
      have := right a b v
      simp only [keep,if_pos v,if_pos w]
      split <;> omega
    have := left a b u
    have := right b c w
    simp only [keep,if_pos w,if_pos u]
    split <;> omega
  rw [keep,if_neg z]
  unfold keep
  split_ifs <;> omega

theorem shared_pay (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c) :
    2*(count (double35 G x):Int) ≤
      mass G (users G x a) (others b c) +
      mass G (users G x b) (others c a) +
      mass G (users G x c) (others a b) := by
  have many := many_shared cap d ha hb hc
  have pay := Exterior41.total_le (mutual_pay G x a b c)
  rw [total_keep,total_add,total_add] at pay
  exact Int.le_trans (by omega) pay

end Busy35

theorem busy_links35 (f : Facts G) {x : V} (hx : Reduction.bareDegree G x = 12)
    {a b c : V} (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    9 + 5*(count (double35 G x):Int) ≤
      linkEdges (marked G) a + linkEdges (marked G) b + linkEdges (marked G) c +
      ((Reduction.bareDegree G a:Int)-highBare G a) +
      ((Reduction.bareDegree G b:Int)-highBare G b) +
      ((Reduction.bareDegree G c:Int)-highBare G c) := by
  have := Busy35.link_count f.cap hx ha hb hc tri
  have := Busy35.link_count f.cap hx hb hc ha tri.rotate
  have := Busy35.link_count f.cap hx hc ha hb tri.rotate.rotate
  have := Busy35.anchor_pay f.cap hx ha
  have := Busy35.anchor_pay f.cap hx hb
  have := Busy35.anchor_pay f.cap hx hc
  have := Busy35.shared_pay f.cap hx ha hb hc
  omega

end Erdos151.Order67.Master
