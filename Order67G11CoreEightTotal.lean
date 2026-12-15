import Order67G11CoreEightLocal

/-! Every fee and triangle charge occurs once on each side of the sum.
The resulting inequality is 14 times the order at most 48 times the
degree excess. Large maximum degree is handled directly for the final
uniform bound. -/
namespace Erdos151.Order67.G11Core.Eight
open Finset SimpleGraph Excess Six
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

theorem mantel (core : Critical G Q) (hv : v ∈ active Q) :
    2 * score Q v ≤ Q.degree v * Q.degree v := by
  let L := Q.neighborFinset v
  have card : L.card = Q.degree v := Q.card_neighborFinset_eq_degree _
  have pos : 0 < L.card := card.symm ▸ (mem_filter.mp hv).2
  obtain ⟨x,hx,best⟩ := exists_max_image L (cd Q v) (card_pos.mp pos)
  let A := L.filter (Q.Adj x)
  have sub : A ⊆ L := filter_subset _ _
  have bound (y) (hy : y ∈ A) : cd Q v y ≤ L.card - A.card := by
    rw [← card_sdiff_of_subset sub]
    apply card_le_card
    intro z hz
    obtain ⟨vy,xy⟩ := mem_filter.mp hy
    obtain ⟨vz,yz⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨vz,fun w => no_adj_on_common_pair core.four
      ((Q.mem_neighborFinset _ _).mp hx) ((Q.mem_neighborFinset _ _).mp vy) xy
      ((Q.mem_neighborFinset _ _).mp vz) (mem_filter.mp w).2 yz⟩
  have p := sum_le_sum bound
  have q : (∑ y ∈ L \ A, cd Q v y) ≤ ∑ _y ∈ L \ A, A.card :=
    sum_le_sum fun y hy => best y (mem_sdiff.mp hy).1
  rw [sum_const,smul_eq_mul] at p
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at q
  have eq : L.card = L.card - A.card + A.card := (Nat.sub_add_cancel (card_le_card sub)).symm
  have upper := Nat.add_le_add q p
  rw [sum_sdiff sub] at upper
  change 2 * (∑ y ∈ L, cd Q v y) ≤ _
  rw [← card]
  nlinarith only [upper,eq,sq_nonneg ((L.card - A.card : Nat) - (A.card : Int))]

theorem big (core : Critical G Q) (av : v ∈ active Q)
    (lo : 10 ≤ Q.degree v) (hi : Q.degree v ≤ 40) :
    2 * score Q v + (∑ x ∈ active Q, fee Q v x) ≤ 34 + 54*(Q.degree v - 8) := by
  have up : ∑ x ∈ active Q, fee Q v x ≤ ∑ x ∈ active Q, (if Q.Adj v x then 4 else 0) := by
    apply sum_le_sum
    intro x _
    unfold fee weight
    split_ifs <;> first | decide | grind
  have eq : (active Q).filter (Q.Adj v) = Q.neighborFinset v := by
    ext x
    exact ⟨fun h => (Q.mem_neighborFinset _ _).mpr (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨active_of_adj ((Q.mem_neighborFinset _ _).mp h),
        (Q.mem_neighborFinset _ _).mp h⟩⟩
  rw [← sum_filter,eq,sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at up
  have sq : Q.degree v * Q.degree v + 400 ≤ 50*Q.degree v := by
    nlinarith
  have := mantel core av
  omega

theorem local_sum (c8 : Coverage 8) (c9 : Coverage 9) (core : Critical G Q)
    (clean : NoDiamond Q) (v) (av : v ∈ active Q) (top : Q.degree v ≤ 40) :
    2 * score Q v + (∑ x ∈ active Q, fee Q v x) + (∑ x ∈ active Q, paid Q x v) ≤
    (34 + 54 * (Q.degree v - 8)) + (∑ x ∈ active Q, fee Q x v) + (∑ x ∈ active Q, paid Q v x) := by
  by_cases lo : mark Q v = false
  · have d := endpoint core av lo
    have zero : ∑ x ∈ active Q, fee Q v x = 0 := by simp [fee,lo]
    have := at_light c8 core clean d
    omega
  · have h : mark Q v = true := by simpa using lo
    have zero : ∑ x ∈ active Q, paid Q x v = 0 := by simp [paid,h]
    have dv : 9 ≤ Q.degree v := of_decide_eq_true h
    by_cases eq : Q.degree v = 9
    · have := at_nine c9 core eq
      omega
    · have := big core av (by omega) top
      omega

theorem rank_bound (c8 : Coverage 8) (c9 : Coverage 9) (core : Critical G Q) (clean : NoDiamond Q)
    (mx : ∀ v ∈ active Q, Q.degree v ≤ 40) :
    14 * (active Q).card + 48 * (8 * (active Q).card) ≤ 48 * (2 * Q.edgeFinset.card) := by
  have up := sum_le_sum (s := active Q) fun v av => local_sum c8 c9 core clean v av (mx v av)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at up
  have flip (f : Fin n → Fin n → Nat) :
      (∑ x ∈ active Q, ∑ v ∈ active Q, f v x) = ∑ v ∈ active Q, ∑ x ∈ active Q, f v x := sum_comm
  rw [flip (paid Q),flip (fee Q)] at up
  have total : ∑ v ∈ active Q, (8 + (Q.degree v - 8)) = 2 * Q.edgeFinset.card := by
    rw [← sum_degree_active]
    exact sum_congr rfl fun v hv => Nat.add_sub_of_le (core.positive v hv)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at total
  obtain ⟨r,ge,eq⟩ := score_total core
  omega

theorem excess (c8 : Coverage 8) (c9 : Coverage 9) (core : Critical G Q) (clean : NoDiamond Q) :
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card := by
  by_contra! ne
  have mx (v) (hv : v ∈ active Q) : Q.degree v ≤ 40 := by
    have low := sum_le_sum (s := (active Q).erase v) (f := fun _ => 8)
      (g := fun x => Q.degree x) (fun x hx => core.positive x (mem_of_mem_erase hx))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at low
    have total := sum_erase_add (active Q) (fun x => Q.degree x) hv
    rw [sum_degree_active] at total
    omega
  have := rank_bound c8 c9 core clean mx
  have := core.twenty_one
  omega

#print axioms rank_bound
#print axioms excess
end Erdos151.Order67.G11Core.Eight
