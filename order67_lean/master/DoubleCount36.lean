import order67_lean.master.DoubleIncidence36

/-! Charge all neighbours of the users as well as their mandatory
contacts with anchors and the other two zeros. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Busy35 PathRank
open LowerPrices.Pure (zeros)
open scoped Classical
open private Busy35.core Busy35.actual_link from order67_lean.master.BusyLinkMass35
open private Eleven.split from order67_lean.pathrank.Eleven
variable {G : Host} {a b c x : V}

private theorem charged_link (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + mass G (users G x a) (anchors G x a) + mass G (users G x a) (others b c) +
      mass G (users G x a) (G.adj a) ≤ linkPairs (marked G) a := by
  let U := users G x a
  let A := anchors G x a
  let B := others b c
  let N := fun i => G.adj a i ∧ ¬ U i
  have an : ∀ i, A i → N i := fun _ h => ⟨h.2,fun u => (user_off u).2.1 h.1.1⟩
  have bn : ∀ i, B i → N i := by
    rintro i (rfl|rfl)
    · exact ⟨tri.1,fun u => (user_off u).2.2 hb⟩
    exact ⟨G.symm tri.2.2,fun u => (user_off u).2.2 hc⟩
  have dis : ∀ i, A i → ¬ B i := by
    rintro i h (rfl|rfl)
    · exact hb.2.1 h.1.1
    exact hc.2.1 h.1.1
  have pay : mass G U A + mass G U B ≤ mass G U N := by
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro i
    have le : into G A i + into G B i ≤ into G N i :=
      count_disjoint_le (fun j h => ⟨an j h.1,h.2⟩) (fun j h => ⟨bn j h.1,h.2⟩)
        (fun j h k => dis j h.1 k.1)
    by_cases u : U i
    · simp only [keep,if_pos u]; omega
    simp [keep,u]
  have base := Busy35.core cap d ha hb hc tri bn an
  obtain ⟨_,eq⟩ := Eleven.split (P := G.adj a) (A := U) (B := N) G
    (fun _ h => h.1.1) (fun _ h => h.1) (fun _ h t => t.2 h)
    (fun i h => (Classical.em (U i)).imp_right (fun t => ⟨h,t⟩))
  have parts : mass G U (G.adj a) = mass G U U + mass G U N := by
    rw [mass_symm G U (G.adj a),mass_symm G U N]
    unfold mass
    rw [← total_add]
    apply Exterior41.total_congr
    intro y
    by_cases hy : U y
    · have ay := hy.1.1
      simp [keep,N,hy,ay]
    simp [keep,N,hy]
  rw [mass_eq] at parts
  have e : linkPairs (marked G) a = 2 * linkEdges (marked G) a := twice_edges _
  rw [e,Busy35.actual_link,eq]
  change 6 + mass G U A + mass G U B + mass G U (G.adj a) ≤ _
  omega

noncomputable def room (G : Host) (v : V) : Int :=
  17 * (degree (marked G) v : Int) + 11*internal G v + 24*highBare G v -
    LowerPrices.contacts (degree G v) (Reduction.bareDegree G v) - 2*loss G v

theorem user_sum (f : Facts G) (p : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    6 + 3*(count (double35 G x) : Int) + mass G (users G x a) (others b c)
      + loss G b + loss G c ≤ room G a + 2*loss G a := by
  have h := two_users f p d ha hb hc tri
  have := anchor_pay f.cap d ha
  have := charged_link f.cap d ha hb hc tri
  have top := triangle_supply_total35 f a
  unfold room internal loss at *
  omega

theorem triangle_room (f : Facts G) (p : Exterior G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    18 + 11*(count (double35 G x) : Int) ≤ room G a + room G b + room G c := by
  have := user_sum f p d ha hb hc tri
  have := user_sum f p d hb hc ha tri.rotate
  have := user_sum f p d hc ha hb tri.rotate.rotate
  have := shared_pay f.cap d ha hb hc
  omega

end Erdos151.Order67.Master.Spend36
