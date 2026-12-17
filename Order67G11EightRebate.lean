import Order67G11EightTerms
import Order67G11TenRootSend
import Order67G11TripleSigned
import Order67G11ExtendedAccounting

/-! The top payment at a pure ten-spoke root comes either from
two clipped units still unused or from the charged high spokes.
Only the second case needs the shortfall hypothesis. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {X : ∀ v, SharedRoot G v 13} {A : Finset V}
    {L : Band.System} {R : Rebate} {P : Schedule} {rho : Nat} {x : V}

private theorem enough (d : G.degree x = 10) (b : bareDegree G x = 10)
    (a c : Nat) (high : 130 ≤ Triple.clipped G X x) :
    2 ≤ Triple.remainder G X (clip a c) x := by
  have empty : markedNbrs G x = ∅ := card_eq_zero.mp (by
    have := original_partition G x
    omega)
  have zero : Triple.debit G x = 0 := by simp [Triple.debit,empty]
  have raw : (Double.rates 26).raw 10 10 (highBareContacts G x) = 124 := rfl
  have boost : clip a c 10 10 (highBareContacts G x) ≤ 4 := by
    simp [clip,Seven.clip]
    split_ifs <;> omega
  simp only [Triple.remainder,d,b,raw,zero]
  rw [if_pos (by decide)]
  omega

private theorem spokes (a h t : Nat) (f : Bool) (j : Nat)
    (pure : pureRow f j 10) (lo : 4 ≤ t) (hi : t ≤ 5) (contacts : highBareContacts G x = t)
    (few : (((highSet G).filter (Bare G x)).filter
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)).card ≤ 2*(t-4)) :
    2*((8-t)*rate a h t) ≤ ∑ y ∈ univ.filter (Bare G x),
      bill a h f j 10 t (bareDegree G y) (highBareContacts G y) := by
  let S := (highSet G).filter (Bare G x)
  let T := S.filter fun y => ¬5 ≤ bareDegree G y - highBareContacts G y
  have size : 8-t ≤ T.card := by
    have e := card_filter_add_card_filter_not (s:=S)
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)
    have sz : S.card = t := contacts
    change (S.filter _).card + T.card = S.card at e
    change (S.filter _).card ≤ _ at few
    omega
  have sub : T ⊆ univ.filter (Bare G x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hy).1).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun y =>
    bill a h f j 10 t (bareDegree G y) (highBareContacts G y)) sub)
  have eq : (∑ y ∈ T, bill a h f j 10 t (bareDegree G y) (highBareContacts G y)) =
      ∑ _y ∈ T, 2*rate a h t := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨mem,miss⟩ := mem_filter.mp hy
    have high : 6 ≤ bareDegree G y := (mem_filter.mp (mem_filter.mp mem).1).2
    exact if_pos ⟨pure,rfl,high,by omega⟩
  rw [eq,sum_const,smul_eq_mul,← mul_assoc,mul_comm 2,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)

theorem payment (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (ok : checkPairs L R rho P.lam4 P.lam5 = true)
    (short : P.use130 → Extended.zTotal G < 23)
    (v : V) :
    let f := flag A v
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let p := paidRate G A L v
    P.bonus L f d b t ≤ (∑ y ∈ univ.filter (Bare G v),
      bill P.lam4 P.lam5 f (idx f d b) b t (bareDegree G y) (highBareContacts G y)) +
      p.q.clipped * Triple.remainder G X (clip P.cut126 P.cut128) v := by
  intro f d b t p
  have hd : d ≤ 13 := by
    simpa [d] using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb : b ≤ d := by unfold b d; rw [original_partition]; omega
  have ht : t ≤ b := highBareContacts_le G v
  unfold Schedule.bonus top
  split
  case isFalse => exact Nat.zero_le _
  next use =>
    split
    case isFalse => exact Nat.zero_le _
    next pure =>
      have eq := (only_pure f hd hb pure.1).2
      have e := eq.trans pure.2
      have price := Eight.cap ok f hd hb ht pure.1 pure.2
      by_cases high : 130 ≤ Triple.clipped G X v
      · have m := Nat.mul_le_mul_left p.q.clipped (enough e pure.2 P.cut126 P.cut128 high)
        change (8-t)*rate P.lam4 P.lam5 t ≤ p.q.clipped at price
        change (if t ≤ 3 then 2*p.q.clipped else _) ≤ _
        split <;> omega
      by_cases tiny : t ≤ 5
      · have z := short use
        rw [Extended.zTotal_eq] at z
        obtain ⟨lo,few⟩ := PureAnchor.Ten.transfer_130 h4 limit hc X eq e z tiny (by omega)
        change 4 ≤ t at lo
        rw [if_neg (by omega : ¬t ≤ 3)]
        apply le_trans _ (Nat.le_add_right _ _)
        have pay := spokes P.lam4 P.lam5 t f (idx f d b)
          (by rw [← pure.2]; exact pure.1) lo tiny (show highBareContacts G v = t from rfl) few
        simp only [pure.2] at pay ⊢
        exact pay
      simp [rate,show t ≠ 4 by omega,show t ≠ 5 by omega,show ¬t ≤ 3 by omega]

#print axioms payment
end Erdos151.Order67.G11.Eight
