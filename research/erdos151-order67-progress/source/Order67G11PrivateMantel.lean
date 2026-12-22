import Order67G11PrivateAssignment

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

noncomputable def chords (G : SimpleGraph V) (p : V → V) (L : Finset V) :=
  ∑ j ∈ L, ∑ k ∈ L, if G.Adj (p j) (p k) then 1 else 0

variable {G : SimpleGraph V} {p : V → V} {L J : Finset V}

theorem chords_empty (off : ∀ j ∈ L, ∀ k ∈ L, ¬G.Adj (p j) (p k)) :
    chords G p L = 0 := by
  exact sum_eq_zero fun j hj => sum_eq_zero fun k hk => if_neg (off j hj k hk)

theorem chords_in (sub : J ⊆ L) (live : ∀ j ∈ L, ∀ k ∈ L, G.Adj (p j) (p k) → j ∈ J) :
    chords G p L = chords G p J := by
  unfold chords
  symm
  refine Eq.trans (sum_congr rfl ?_) (sum_subset sub ?_)
  · intro j hj
    exact sum_subset sub (fun k hk no => if_neg fun a => no (live k hk j (sub hj) a.symm))
  · intro j hj no
    exact sum_eq_zero fun k hk => if_neg fun a => no (live j hj k hk a)

theorem chords_touch (sub : J ⊆ L)
    (one : ∀ j ∈ L, ∀ k ∈ L, G.Adj (p j) (p k) → j ∈ J ∨ k ∈ J) :
    chords G p L ≤ 2*(J.card*L.card-J.card*(J.card+1)/2) := by
  have r (j) (hj : j ∈ J) :
      (∑ k ∈ L, if G.Adj (p j) (p k) then 1 else 0) ≤ L.card-1 := by
    rw [← card_filter,← card_erase_of_mem (sub hj)]
    exact card_le_card fun k hk => mem_erase.mpr
      ⟨fun eq => (mem_filter.mp hk).2.ne (congrArg p eq.symm),(mem_filter.mp hk).1⟩
  have s (j) (hj : j ∈ L \ J) :
      (∑ k ∈ L, if G.Adj (p j) (p k) then 1 else 0) ≤ J.card := by
    rw [← card_filter]
    exact card_le_card fun k hk =>
      (one j (mem_sdiff.mp hj).1 k (mem_filter.mp hk).1 (mem_filter.mp hk).2).resolve_left
        (mem_sdiff.mp hj).2
  have b := Nat.add_le_add (sum_le_sum s) (sum_le_sum r)
  rw [sum_sdiff sub,sum_const,smul_eq_mul,sum_const,smul_eq_mul,card_sdiff_of_subset sub] at b
  refine le_trans b ?_
  have c := card_le_card sub
  rcases L.eq_empty_or_nonempty with e|ne
  · simp [e] at c ⊢
  have := card_pos.mpr ne
  have x := Nat.mul_sub_right_distrib L.card J.card J.card
  have y := Nat.mul_sub_left_distrib J.card L.card 1
  rw [x,y,Nat.mul_one,Nat.mul_comm L.card,J.card.mul_add]
  have := Nat.mul_le_mul_left J.card c
  have := Nat.mul_le_mul_left J.card (card_pos.mpr ne)
  rw [Nat.mul_one] at *
  omega

theorem chords_mantel (h4 : G.CliqueFree 4) (p : Fin 67 → Fin 67)
    (i : Fin 67) (L : Finset (Fin 67)) (nb : ∀ j ∈ L, G.Adj i (p j)) :
    chords G p L ≤ 2*(L.card*L.card/4) := by
  rcases L.eq_empty_or_nonempty with rfl|pos
  · simp [chords]
  let degree (j) := (L.filter fun k => G.Adj (p j) (p k)).card
  obtain ⟨x,hx,best⟩ := exists_max_image L degree pos
  let A := L.filter fun k => G.Adj (p x) (p k)
  have sub : A ⊆ L := filter_subset _ _
  have bound (y) (hy : y ∈ A) : degree y ≤ L.card - A.card := by
    rw [← card_sdiff_of_subset sub]
    apply card_le_card
    intro z hz
    obtain ⟨vy,xy⟩ := mem_filter.mp hy
    obtain ⟨vz,yz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨vz,fun w => ?_⟩
    have tri := G.is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp w).2,yz⟩
    apply h4 _ (tri.insert (a := i) ?_)
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact nb x hx
    · exact nb y vy
    · exact nb z vz
  have a := sum_le_sum bound
  have b : (∑ y ∈ L \ A, degree y) ≤ ∑ _y ∈ L \ A, A.card :=
    sum_le_sum fun y hy => best y (mem_sdiff.mp hy).1
  rw [sum_const,smul_eq_mul] at a
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at b
  have eq : L.card = L.card - A.card + A.card := (Nat.sub_add_cancel (card_le_card sub)).symm
  have upper := Nat.add_le_add b a
  rw [sum_sdiff sub] at upper
  have m : (L.card - A.card)*A.card ≤ L.card*L.card/4 := by
    apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
    nlinarith only [eq,sq_nonneg ((L.card - A.card : Nat) - (A.card : Int))]
  unfold chords
  simp only [← card_filter]
  change (∑ y ∈ L, degree y) ≤ _
  rw [Nat.mul_comm A.card] at upper
  omega


end Erdos151.Order67.G11.PrivatePath
