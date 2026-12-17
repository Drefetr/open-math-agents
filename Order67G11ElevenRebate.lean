import Order67G11ElevenPairs
import Order67G11EightTerms
import Order67G11TenRootSend
import Order67G11TripleSigned
import Order67G11ExtendedAccounting

/-! Charge either the available clipped margin or the high spokes
with few low neighbours. In the first stage the six-spoke row can
pay two bonuses. A clipped supply between 128 and 129 pays one
of them directly, and the two forced incidences pay the other. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open Erdos151.Order67.G11.Frontier.Transfer.Third (rich)
open scoped Classical

def Ready (G : SimpleGraph (Fin 67)) (P : Schedule) : Prop :=
  P.stage = 0 ∨
    (P.stage = 1 ∧ P.cut126 = 6 ∧ (P.cut128 = 5 ∨ P.cut128 = 6) ∧ Extended.zTotal G < 23) ∨
    (P.stage = 2 ∧ P.cut126 = 6 ∧ P.cut128 = 4 ∧ Extended.zTotal G < 29)

variable {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13} {A : Finset (Fin 67)}
    {L : Band.System} {R : Rebate} {P : Schedule} {rho : Nat} {x : Fin 67}

private theorem margin (d : G.degree x = 10) (b : bareDegree G x = 10)
    (a c : Nat) {m : Nat}
    (high : 124 + Eight.clip a c 10 10 (highBareContacts G x) + m ≤ Triple.clipped G X x) :
    m ≤ Triple.remainder G X (Eight.clip a c) x := by
  have empty : markedNbrs G x = ∅ := card_eq_zero.mp (by
    have := original_partition G x
    omega)
  have zero : Triple.debit G x = 0 := by simp [Triple.debit,empty]
  have raw : (Double.rates 26).raw 10 10 (highBareContacts G x) = 124 := rfl
  simp only [Triple.remainder,d,b,raw,zero]
  rw [if_pos (by decide)]
  omega

private noncomputable def shortSet (G : SimpleGraph (Fin 67)) (x : Fin 67) (s t : Nat) :=
  ((highSet G).filter (Bare G x)).filter (fun y =>
    bareDegree G y - highBareContacts G y ≤ threshold s t)

private theorem spokes (P : Schedule) (f : Bool) (j t n : Nat)
    (pure : pureRow f j 10) (pos : 0 < units P.stage t)
    (size : n ≤ (shortSet G x P.stage t).card) :
    2*(n*rate P.lam4 P.lam5 P.lam6 t) ≤ ∑ y ∈ univ.filter (Bare G x),
      bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f j 10 t (bareDegree G y) (highBareContacts G y) := by
  let T := shortSet G x P.stage t
  have sub : T ⊆ univ.filter (Bare G x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hy).1).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun y =>
    bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f j 10 t (bareDegree G y) (highBareContacts G y)) sub)
  have eq : (∑ y ∈ T, bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f j 10 t (bareDegree G y) (highBareContacts G y)) =
      ∑ _y ∈ T, 2*rate P.lam4 P.lam5 P.lam6 t := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨mem,miss⟩ := mem_filter.mp hy
    have high : 6 ≤ bareDegree G y := (mem_filter.mp (mem_filter.mp mem).1).2
    have hf : f = false := by
      cases f with
      | false => rfl
      | true => simp [pureRow] at pure
    have hnot : ¬ (f = true ∧ 10 = 5 ∧ j = 3 ∧ t = 3 ∧ 12 ≤ bareDegree G y) := by
      intro h
      have := h.1
      rw [hf] at this
      exact Bool.false_ne_true this
    unfold bill
    rw [if_pos ⟨pure,rfl,pos,high,miss⟩, if_neg hnot, add_zero]
  rw [eq,sum_const,smul_eq_mul,← mul_assoc,mul_comm 2,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)

private theorem complement_size (s t n : Nat) (contacts : highBareContacts G x = t)
    (q : threshold s t = 4)
    (few : (((highSet G).filter (Bare G x)).filter
      (fun y => 5 ≤ bareDegree G y - highBareContacts G y)).card ≤ 2*(t-n)) :
    t - 2*(t-n) ≤ (shortSet G x s t).card := by
  let T := (highSet G).filter (Bare G x)
  have e := card_filter_add_card_filter_not (s:=T)
    (fun y => 5 ≤ bareDegree G y - highBareContacts G y)
  have sz : T.card = t := contacts
  have sub : T.filter (fun y => ¬ 5 ≤ bareDegree G y - highBareContacts G y) ⊆
      shortSet G x s t := by
    intro y hy
    obtain ⟨m,no⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨m,by omega⟩
  have := card_le_card sub
  change (T.filter _).card ≤ _ at few
  omega

private theorem first_size (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (z : Extended.zTotal G < 23)
    (low : Triple.clipped G X x < 130)
    {t : Nat} (contacts : highBareContacts G x = t) (tiny : t ≤ 6) :
    4 ≤ t ∧ units 1 t ≤ (shortSet G x 1 t).card := by
  rw [Extended.zTotal_eq] at z
  obtain ⟨lo,few⟩ := PureAnchor.Ten.transfer_130_six h4 limit hc X pure d z
    (by omega) low
  rw [contacts] at lo few
  refine ⟨lo,?_⟩
  by_cases six : t = 6
  · have num := complement_size 1 t 4 contacts (by simp [threshold,six]) few
    rw [six] at num ⊢
    exact num
  have guard := PureAnchor.Ten.transfer_rich_bound h4 limit hc X pure d z low
  have sub : (highSet G).filter (Bare G x) ⊆ shortSet G x 1 t := by
    intro y hy
    have b := guard y ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1)
    exact mem_filter.mpr ⟨hy,by unfold threshold; split <;> omega⟩
  have num := card_le_card sub
  change highBareContacts G x ≤ _ at num
  unfold units
  split_ifs <;> omega

private theorem second_size (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (z : Extended.zTotal G < 29)
    (low : Triple.clipped G X x < 128)
    {t : Nat} (contacts : highBareContacts G x = t) (tiny : t ≤ 6)
    (s : Nat) (pos : 5 ≤ t) :
    units 2 t ≤ (shortSet G x s t).card := by
  rw [Extended.zTotal_eq] at z
  have few := (PureAnchor.Ten.transfer_128_rich h4 limit hc X pure d z
    (by omega) low).2
  rw [contacts] at few
  have e := complement_size s t 5 contacts (by unfold threshold; split <;> omega) few
  unfold units
  split_ifs <;> omega

private theorem finance (stage a t c u r B H : Nat)
    (price : u*r ≤ c)
    (small : stage = 1 ∧ t ≤ 3 → 2 ≤ H)
    (first : 2 ≤ H ∨ 2*(u*r) ≤ B)
    (double : stage = 1 ∧ a = 5 ∧ t = 6 → 4 ≤ H ∨ 2*(2*u*r) ≤ B ∨ (2 ≤ H ∧ 2*(u*r) ≤ B)) :
    (if stage = 1 ∧ t ≤ 3 then 2*c
     else 2*((if stage = 1 ∧ a = 5 ∧ t = 6 then 2*u else u)*r)) ≤ B + c*H := by
  have pay {k : Nat} (h : k ≤ H) : k*c ≤ c*H :=
    (Nat.mul_comm k c).le.trans (Nat.mul_le_mul_left c h)
  split
  · next h => exact le_trans (pay (small h)) (Nat.le_add_left _ _)
  split
  · next h =>
    rw [mul_assoc 2 u r]
    rcases double h with enough|enough|⟨enough,partialPay⟩
    · have := pay enough
      omega
    · rw [mul_assoc 2 u r] at enough
      omega
    · have := pay enough
      omega
  rcases first with h|h
  · have := pay h
    omega
  omega

theorem payment (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (ok : checkPairs L R rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate = true)
    (short : Ready G P)
    (allRich : P.limitRate ≠ 0 → ∀ v, flag A v = true → G.degree v = 13 →
      bareDegree G v = 5 → highBareContacts G v = 3 →
      3 ≤ (univ.filter (rich G v)).card)
    (v : Fin 67) :
    let f := flag A v
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let p := paidRate G A L v
    P.bonus L f d b t ≤ (∑ y ∈ univ.filter (Bare G v),
      bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f (idx f d b) b t
        (bareDegree G y) (highBareContacts G y)) +
      p.q.clipped * Triple.remainder G X (Eight.clip P.cut126 P.cut128) v := by
  intro f d b t p
  have hd : d ≤ 13 := by
    simpa [d] using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb : b ≤ d := by unfold b d; rw [original_partition]; omega
  have ht : t ≤ b := highBareContacts_le G v
  have hitPay (hhit : f = true ∧ d = 13 ∧ b = 5 ∧ t = 3)
      (hlim : P.limitRate ≠ 0) :
      6 * P.limitRate ≤ (∑ y ∈ univ.filter (Bare G v),
        bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f (idx f d b) b t
          (bareDegree G y) (highBareContacts G y)) := by
    rcases hhit with ⟨hf,hd13,hb5,ht3⟩
    have cardRich : 3 ≤ (univ.filter (rich G v)).card :=
      allRich hlim v hf hd13 hb5 ht3
    have sub : univ.filter (rich G v) ⊆ univ.filter (Bare G v) := by
      intro y hy
      have hry : rich G v y := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, hry.1⟩
    have term (y) (hy : y ∈ univ.filter (rich G v)) :
        2 * P.limitRate ≤
          bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f (idx f d b) b t
            (bareDegree G y) (highBareContacts G y) := by
      have hry : rich G v y := (mem_filter.mp hy).2
      have h12 : 12 ≤ bareDegree G y := hry.2
      unfold bill
      have hcond : f = true ∧ b = 5 ∧ idx f d b = 3 ∧ t = 3 ∧
          12 ≤ bareDegree G y := by
        have hidx : idx f d b = 3 := by
          simp only [Pure.idx, if_pos hb5]
          omega
        exact ⟨hf, hb5, hidx, ht3, h12⟩
      have hnotpure : ¬ (pureRow f (idx f d b) b = true ∧ b = 10 ∧
          0 < units P.stage t ∧ 6 ≤ bareDegree G y ∧
          bareDegree G y - highBareContacts G y ≤ threshold P.stage t) := by
        intro h; rw [hb5] at h; exact absurd h.2.1 (by decide)
      rw [if_neg hnotpure, if_pos hcond]
      omega
    have lower := sum_le_sum_of_subset (f := fun y =>
        bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f (idx f d b) b t
          (bareDegree G y) (highBareContacts G y)) sub
    have const : (∑ _y ∈ univ.filter (rich G v), 2 * P.limitRate) =
        (univ.filter (rich G v)).card * (2 * P.limitRate) := by
      rw [sum_const, smul_eq_mul]
    have paid := sum_le_sum term
    rw [const] at paid
    have mul := Nat.mul_le_mul_right (2 * P.limitRate) cardRich
    have hsix : 3 * (2 * P.limitRate) = 6 * P.limitRate := by ring
    rw [← hsix]
    exact le_trans mul (le_trans paid lower)
  unfold Schedule.bonus
  by_cases hhit : f = true ∧ d = 13 ∧ b = 5 ∧ t = 3
  · have hpureFalse : ¬ (pureRow f (idx f d b) b ∧ b = 10) := by
      intro h
      have hf : f = true := hhit.1
      simp [pureRow, hf] at h
    rw [if_neg hpureFalse, if_pos hhit, zero_add]
    by_cases hlim : P.limitRate = 0
    · simp [hlim]
    · exact le_trans (hitPay hhit hlim) (Nat.le_add_right _ _)
  · rw [if_neg hhit, add_zero]
    by_cases hpure : pureRow f (idx f d b) b ∧ b = 10
    · rw [if_pos hpure]
      have eq := (only_pure f hd hb hpure.1).2
      have e := eq.trans hpure.2
      have price := Eleven.cap ok f hd hb ht hpure.1 hpure.2
      have charge (n : Nat) (pos : 0 < units P.stage t)
          (size : n ≤ (shortSet G v P.stage t).card) :
          2*(n*rate P.lam4 P.lam5 P.lam6 t) ≤ ∑ y ∈ univ.filter (Bare G v),
            bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate f (idx f d b) b t
              (bareDegree G y) (highBareContacts G y) := by
        have q := spokes P f (idx f d b) t n (by rw [← hpure.2]; exact hpure.1) pos size
        simp only [hpure.2] at q ⊢
        exact q
      have margin2 (hi : 130 ≤ Triple.clipped G X v) :
          2 ≤ Triple.remainder G X (Eight.clip P.cut126 P.cut128) v := by
        apply margin e hpure.2
        have q : Eight.clip P.cut126 P.cut128 10 10 t ≤ 4 := by
          change (if 0 < P.cut128 ∧ t ≤ P.cut128 then 4 else if 0 < P.cut126 ∧ t ≤ P.cut126 then 2 else 0) ≤ 4
          split_ifs <;> omega
        change 124 + Eight.clip _ _ 10 10 t + 2 ≤ _
        omega
      apply finance P.stage P.cut128 t p.q.clipped (units P.stage t)
        (rate P.lam4 P.lam5 P.lam6 t) _ _ price
      · rintro ⟨s,tiny⟩
        by_cases hi : 130 ≤ Triple.clipped G X v
        · exact margin2 hi
        have z : Extended.zTotal G < 23 := by rcases short with h|h|h <;> omega
        have lo := (first_size h4 limit hc eq e z (by exact Nat.lt_of_not_ge hi)
          (show highBareContacts G v = t from rfl) (by omega)).1
        omega
      · by_cases use : 0 < units P.stage t
        · have tiny : t ≤ 6 := by unfold units at use; split_ifs at use <;> omega
          rcases short with s|⟨s,_,_,z⟩|⟨s,a,c,z⟩
          · simp [s,units] at use
          · by_cases hi : 130 ≤ Triple.clipped G X v
            · exact Or.inl (margin2 hi)
            apply Or.inr
            apply charge _ use
            rw [s]
            exact (first_size h4 limit hc eq e z (Nat.lt_of_not_ge hi) rfl tiny).2
          · have lo : 5 ≤ t := by rw [s] at use; unfold units at use; split_ifs at use <;> omega
            by_cases hi : 128 ≤ Triple.clipped G X v
            · left
              apply margin e hpure.2
              change 124 + Eight.clip _ _ 10 10 t + 2 ≤ _
              rw [a,c]
              rcases (show t = 5 ∨ t = 6 by omega) with h|h <;> rw [h] <;> exact hi
            apply Or.inr
            apply charge _ use
            rw [s]
            exact second_size h4 limit hc eq e z (Nat.lt_of_not_ge hi) rfl tiny 2 lo
        · right
          simp [Nat.eq_zero_of_not_pos use]
      · rintro ⟨s,c,six⟩
        have z : Extended.zTotal G < 23 := by rcases short with h|h|h <;> omega
        have a : P.cut126 = 6 := by rcases short with h|h|h <;> omega
        have cost : Eight.clip P.cut126 P.cut128 10 10 (highBareContacts G v) = 2 := by
          change Eight.clip _ _ 10 10 t = 2
          rw [a,c,six]
          rfl
        have use : 0 < units P.stage t := by rw [s,six]; decide
        by_cases hi : 130 ≤ Triple.clipped G X v
        · left
          apply margin e hpure.2
          rw [cost]
          exact hi
        by_cases mid : 128 ≤ Triple.clipped G X v
        · right; right
          constructor
          · apply margin e hpure.2
            rw [cost]
            exact mid
          apply charge _ use
          rw [s]
          exact (first_size h4 limit hc eq e z (Nat.lt_of_not_ge hi) rfl six.le).2
        right; left
        apply charge _ use
        have size := second_size h4 limit hc eq e (by omega) (Nat.lt_of_not_ge mid)
          (show highBareContacts G v = t from rfl) six.le P.stage (by omega)
        rw [six,s] at size ⊢
        exact size
    · rw [if_neg hpure]
      exact Nat.zero_le _

#print axioms payment

end Erdos151.Order67.G11.Eleven
