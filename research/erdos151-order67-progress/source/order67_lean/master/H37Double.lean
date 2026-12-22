import order67_lean.master.H37Cost

/-! The triangle of zeros can support at most seven double groups
if there are at most two mixed highs. At most five mixed highs still
rule out nine groups. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open Spend36 (internal loss room)
open private Spend36.charged_link from order67_lean.master.DoubleCount36
open private zero_adj triple from order67_lean.master.PureTwelve
variable {G : Host} {x a b c : V}

private def allowance (d b t : Nat) : Int :=
  17 * ((d:Int)-b) + 11*((b:Int)-t) + 24*t - LowerPrices.contacts d b -
    2*(18-(d:Int)-b)

private theorem local_room (f : Facts G) (stop : NoSigning G)
    (s : zeros G x a) (u : zeros G x b) (v : zeros G x c) (tri : Reduction.Tri G a b c)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x)) :
    room G a ≤ 36 ∧ (degree (marked G) a < 8 → room G a ≤ 18) ∧
      (highBare G a + 12 < degree G a → room G a ≤ 25) := by
  have lim := degree_le f.free f.cap a
  have bot := degree_lb f d s u v tri
  have pos := WitnessCore.support_iff_degree_pos.mp (show support (marked G) a from ⟨b,tri.mark⟩)
  have five : 5 ≤ degree (marked G) a := by
    by_cases hi : high G a
    · apply Nat.le_of_not_gt
      have := degree_split G a
      intro h
      have := heavy_pure f.free stop (show degree (marked G) a ≤ 4 by omega)
      unfold high at hi
      omega
    have := degree_split G a
    unfold high at hi
    omega
  have sp := degree_split G a
  have eq : room G a = allowance (degree G a) (Reduction.bareDegree G a) (highBare G a) := by
    unfold room allowance internal loss
    omega
  have table : ∀ i : Fin 9, ∀ j : Fin 2, ∀ k : Fin 2,
      k.val ≤ i.val → k.val ≤ j.val →
      allowance (12+j.val) i.val k.val ≤ 36 ∧
      (12+j.val < i.val+8 → allowance (12+j.val) i.val k.val ≤ 18) ∧
      (k.val < j.val → allowance (12+j.val) i.val k.val ≤ 25) := by decide +kernel
  have z := table ⟨Reduction.bareDegree G a,by omega⟩ ⟨degree G a-12,by omega⟩ ⟨highBare G a,by omega⟩
    (highBare_le G a) (by simp; omega)
  simp only [show 12+(degree G a-12) = degree G a by omega] at z
  rw [eq]
  omega

private theorem row (f : Facts G) (stop : NoSigning G)
    (act : ∀ v, 8 ≤ degree (marked G) v → active G v)
    (p : count (Initial34.mixed G) ≤ 2 ∨
      9 ≤ count (double35 G x) ∧ count (Initial34.mixed G) ≤ 5)
    (d : Reduction.bareDegree G x = 12) (many : 8 ≤ count (double35 G x))
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + 3*(count (double35 G x) : Int) + mass G (users G x a) (others b c) +
      loss G b + loss G c ≤ 35 + 2 * loss G a := by
  have bound := local_room f stop ha hb hc tri d many
  have := Spend36.charged_link f.cap d ha hb hc tri
  have top := triangle_supply_total35 f a
  by_cases sat : 8 ≤ degree (marked G) a ∧ degree G a ≤ highBare G a + count (double35 G x) + 4
  · obtain ⟨l,q,r,h⟩ := frame_of f d many ha hb hc tri (act a sat.1) sat.2
    have hit := h.pay
    have charge := two_users f stop act d ha hb hc tri (S := fun _ => False)
      (fun y e nb nc hi => h.low y e nb nc hi)
    rw [show count (fun _ : V => False) = 0 from count_empty (fun _ z => z)] at charge
    unfold room internal loss at *
    omega
  have hit := anchor_pay f.cap d ha
  have charge := two_users f stop act d ha hb hc tri (S := Initial34.mixed G)
    (fun _ e _ _ hi => ⟨hi,a,(marked G).symm e⟩)
  have bot := degree_lb f d ha hb hc tri
  have := degree_le f.free f.cap a
  have pay : room G a + 3 * (count (Initial34.mixed G) : Int) ≤ 35 := by omega
  unfold room internal loss at *
  omega

private theorem impossible (f : Facts G) (stop : NoSigning G)
    (act : ∀ v, 8 ≤ degree (marked G) v → active G v)
    (p : count (Initial34.mixed G) ≤ 2 ∨
      9 ≤ count (double35 G x) ∧ count (Initial34.mixed G) ≤ 5)
    (d : Reduction.bareDegree G x = 12) (z : noContact G x = 3)
    (many : 8 ≤ count (double35 G x)) : False := by
  obtain ⟨i,j,k,si,sj,sk,ij,ik,jk⟩ := triple (S := Pure.zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G i j k :=
    ⟨zero_adj f.cap d si sj ij,zero_adj f.cap d sj sk jk,zero_adj f.cap d sk si ik.symm⟩
  have := row f stop act p d many si sj sk tri
  have := row f stop act p d many sj sk si tri.rotate
  have := row f stop act p d many sk si sj tri.rotate.rotate
  have := shared_pay f.cap d si sj sk
  omega

theorem capSeven (f : Facts G) (stop : NoSigning G)
    (active8 : ∀ v, 8 ≤ degree (marked G) v → active G v)
    (few : count (Initial34.mixed G) ≤ 2) (x : V) (hx : Reduction.bareDegree G x = 12)
    (hz : noContact G x = 3) : count (double35 G x) ≤ 7 := by
  exact Nat.le_of_not_gt fun h => impossible f stop active8 (.inl few) hx hz h

theorem capEight (f : Facts G) (stop : NoSigning G)
    (active8 : ∀ v, 8 ≤ degree (marked G) v → active G v)
    (few : count (Initial34.mixed G) ≤ 5) (x : V) (hx : Reduction.bareDegree G x = 12)
    (hz : noContact G x = 3) : count (double35 G x) ≤ 8 := by
  exact Nat.le_of_not_gt fun h => impossible f stop active8 (.inr ⟨h,few⟩) hx hz (by omega)

end Erdos151.Order67.Master.H37
