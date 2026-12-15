import Order67G11StarData
import Order67G11Pointwise
import Order67G11LowPoint
import Order67G11RootSums
import Order67G11CoreCharge

/-! If all but one of the marked neighbours are independent, every
triangle through the root goes through the omitted centre. An outsider
with positive U charge is a marked neighbour of that centre. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) (X : SharedRoot G v s)

theorem star_centre (star : X.I.card+1 = G.degree v - bareDegree G v) :
    ∃ z ∈ markedNbrs G v, X.I ⊆ markedNbrs G z ∧
      ∀ x, 0 < contactU G v x → x ∈ markedNbrs G z := by
  have near : X.I ⊆ markedNbrs G v :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,X.selected x hx⟩
  have one : (markedNbrs G v \ X.I).card = 1 := by
    rw [card_sdiff_of_subset near, ← degree_sub_bare, ← star]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have covers (a b : Fin n) (ha : a ∈ markedNbrs G v) (hb : b ∈ markedNbrs G v)
      (ab : G.Adj a b) : a = z ∨ b = z := by
    have sel (y : Fin n) (hy : y ∈ markedNbrs G v) (ne : y ≠ z) : y ∈ X.I := by
      by_contra bad
      have h := mem_sdiff.mpr ⟨hy,bad⟩
      rw [hz] at h
      exact ne (mem_singleton.mp h)
    by_contra! bad
    have h := sel a ha bad.1
    have j := sel b hb bad.2
    rw [X.image_eq] at h j
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    obtain ⟨l,hl,rfl⟩ := mem_map.mp j
    exact X.ind hi hl (fun e => ab.ne (congrArg X.e e)) (X.sub ab)
  have zo : z ∈ markedNbrs G v \ X.I := by rw [hz]; simp
  refine ⟨z,(mem_sdiff.mp zo).1,?_,?_⟩
  · intro y hy
    obtain ⟨vy,nb⟩ := (mem_filter.mp (near hy)).2
    have wit : ∃ w, G.Adj w v ∧ G.Adj w y := by
      by_contra bad
      exact nb ⟨vy,bad⟩
    obtain ⟨w,wv,wy⟩ := wit
    have wm : w ∈ markedNbrs G v :=
      mem_filter.mpr ⟨mem_univ _,wv.symm,not_bare_of_common vy wy.symm⟩
    have wz := (covers w y wm (near hy) wy).resolve_right (fun e => (mem_sdiff.mp zo).2 (e ▸ hy))
    rw [← wz]
    exact mem_filter.mpr ⟨mem_univ _,wy,not_bare_of_common wv vy⟩
  · intro x hx
    rw [contactU_eq_target_card] at hx
    obtain ⟨a,ha⟩ := card_pos.mp hx
    obtain ⟨av,b,bv,ab⟩ := mem_filter.mp ha
    have ma := common_witness_marked av bv ab
    have mb := common_witness_marked bv av ab.symm
    rcases covers a b (low_marked_flip G ma.1) (low_marked_flip G mb.1) ab with e | e
    · exact e ▸ ma.2
    · exact e ▸ mb.2

theorem star_demand_le (hd : ∀ y, G.degree y ≤ 13) {ell : Nat}
    (contact : ell ≤ ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    starDemand (G.degree v) (bareDegree G v) X.I.card (highBareContacts G v) ell ≤
      ∑ y ∈ markedNbrs G v, (bareDegree G y-5) := by
  unfold starDemand
  split
  case isFalse => exact Nat.zero_le _
  next star =>
    obtain ⟨z,hz,sub,cover⟩ := star_centre G v X star
    let O := outsiderSet G v
    let T := O.filter fun x => 0 < contactU G v x
    let M := markedNbrs G v
    have bound : T.card + M.card ≤ (markedNbrs G z).card := by
      have sub' : insert v X.I ⊆ markedNbrs G z :=
        insert_subset (low_marked_flip G hz) sub
      have small : T ⊆ markedNbrs G z \ insert v X.I := by
        intro x hx
        obtain ⟨ho,hp⟩ := mem_filter.mp hx
        have no := (mem_filter.mp ho).2
        refine mem_sdiff.mpr ⟨cover x hp,?_⟩
        intro h
        exact (mem_insert.mp h).elim no.1 (fun hx => no.2 (X.selected x hx).1)
      have h := card_le_card small
      have nv : v ∉ X.I := fun e => (X.selected v e).1.ne rfl
      rw [card_sdiff_of_subset sub',card_insert_of_notMem nv,star,degree_sub_bare G v] at h
      have h' := card_le_card sub'
      rw [card_insert_of_notMem nv,star,degree_sub_bare G v] at h'
      exact Nat.add_le_of_le_sub h' h
    have point (x : Fin n) : contactLambda2 G v x ≤
        2*((rawBareCenters G v x).card + (M.filter fun y => Bare G y x).card) +
         (if 0 < contactU G v x then 4 else 0) := by
      split
      · exact (contactLambda2_le_four v x).trans (Nat.le_add_left _ _)
      next none =>
        have h : contactB G v x ≤ (rawBareCenters G v x).card +
            (M.filter fun y => Bare G y x).card := by
          unfold contactB
          refine (card_le_card ?_).trans (card_union_le _ _)
          intro y hy
          obtain ⟨hv,hx⟩ := mem_filter.mp hy
          by_cases b : Bare G v y
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,b,hx⟩)
          · exact mem_union_right _ (mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hv,b⟩,low_bare_flip G hx⟩)
        exact (contactLambda2_le v x).trans (by omega)
    have flip : (∑ x ∈ O, (M.filter fun y => Bare G y x).card) ≤ ∑ y ∈ M, bareDegree G y := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      rw [← card_filter]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have budget : (∑ y ∈ M, bareDegree G y) + 2*T.card ≤
        3*M.card + 21 + ∑ y ∈ M, (bareDegree G y-5) := by
      have h := sum_le_sum (s := M.erase z) (fun y _ =>
        show bareDegree G y ≤ 5 + (bareDegree G y-5) by omega)
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (show z ∈ M from hz)] at h
      rw [← sum_erase_add _ _ (show z ∈ M from hz),
        ← sum_erase_add M (fun y => bareDegree G y-5) (show z ∈ M from hz)]
      have part := original_partition G z
      have dg := hd z
      have pos : 0 < M.card := card_pos.mpr ⟨z,hz⟩
      omega
    have raw := raw_bare_root_le G hd v
    rw [cover_outsiders_eq_outsiderSet] at contact
    have b := contact.trans (sum_le_sum (s := O) fun x _ => point x)
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at b
    rw [degree_sub_bare G v]
    unfold T M O at *
    omega

theorem star_balance_nonneg (Y : ∀ y, SharedRoot G y s)
    (hd : ∀ y, G.degree y ≤ 13) (ell : Fin n → Nat)
    (contact : ∀ y, ell y ≤ ∑ x ∈ coverOutsiders G y, contactLambda2 G y x) :
    0 ≤ ∑ y, starBalance (G.degree y) (bareDegree G y) (Y y).I.card
      (highBareContacts G y) (ell y) := by
  have swap : (∑ v, ∑ y ∈ markedNbrs G v, (bareDegree G y-5)) =
      ∑ y, (G.degree y - bareDegree G y) * (bareDegree G y-5) := by
    have expand (a : Fin n) : (∑ y ∈ markedNbrs G a, (bareDegree G y-5)) =
        ∑ y, if a ∈ markedNbrs G y then bareDegree G y-5 else 0 := by
      rw [← sum_filter]
      have eq : (univ.filter fun y => a ∈ markedNbrs G y) = markedNbrs G a := by
        ext
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨low_marked_flip G,low_marked_flip G⟩
      rw [eq]
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,degree_sub_bare]
  have h := sum_le_sum (s := univ) (fun y _ => star_demand_le G y (Y y) hd (contact y))
  rw [swap] at h
  unfold starBalance
  rw [sum_sub_distrib,sub_nonneg]
  have lift : ∀ t : Nat, Int.ofNat t = (t : Int) := fun _ => rfl
  simp_rw [lift]
  exact_mod_cast h

#print axioms star_centre
#print axioms star_demand_le
#print axioms star_balance_nonneg
end Erdos151.Order67.G11
