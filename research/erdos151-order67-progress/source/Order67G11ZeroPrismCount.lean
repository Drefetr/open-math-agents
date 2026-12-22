import Order67G11PureAnchorProtect
import Order67G11PureTwelvePairs

/-! A supported triangle needs six units of pair weight. Two disjoint
triangles with total defect at most seven force exactly three anchors
of defect at least two, and at most one positive defect different from two. -/

namespace Erdos151.Order67.G11.PureAnchor.Prism

open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

structure Base (G : SimpleGraph V) (x : V) : Prop where
  h4 : G.CliqueFree 4
  pure : G.degree x = bareDegree G x
  cap : ∀ U, Safe G U → U.card ≤ 13

structure Row (G : SimpleGraph V) (x : V) (T : Finset V) : Prop where
  card : T.card = 3
  sub : T ⊆ Z G x
  edge : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b ∧ ∃ y ∈ S G x,
    a ∈ J G x y ∧ b ∈ J G x y

noncomputable def major (G : SimpleGraph V) (x : V) :=
  (S G x).filter fun y => 2 ≤ m G x y

noncomputable def extra (G : SimpleGraph V) (x : V) :=
  (S G x).filter fun y => m G x y = 1 ∨ 3 ≤ m G x y

noncomputable def labels (G : SimpleGraph V) (x a : V) :=
  (major G x).filter fun y => a ∈ J G x y

structure Tight (G : SimpleGraph V) (x : V) : Prop extends Base G x where
  three : (major G x).card = 3
  one : (extra G x).card ≤ 1

variable {G : SimpleGraph V} {x y q a b c : V} {T U : Finset V}

theorem Base.minor_pair (B : Base G x) (hy : y ∈ S G x) (low : m G x y ≤ 1)
    (ha : a ∈ J G x y) (hb : b ∈ J G x y) (ne : a ≠ b) :
    G.Adj a b ∧ ∃ q ∈ (S G x).erase y, a ∈ J G x q ∧ b ∈ J G x q := by
  have sub : ({a,b} : Finset V) ⊆ J G x y := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨q,hq,i,hi,j,hj,e,qi,qj⟩ := support_J B.h4 B.pure B.cap hy sub
    (by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega)
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (e.ne rfl).elim
  · exact ⟨e,q,hq,qi,qj⟩
  · exact ⟨e.symm,q,hq,qj,qi⟩
  · exact (e.ne rfl).elim

theorem Base.minor_size (B : Base G x) (hy : y ∈ S G x) (low : m G x y ≤ 1) :
    (J G x y).card ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  exact free_J G x y B.h4 a ha b hb c hc
    ⟨(B.minor_pair hy low ha hb ab).1,(B.minor_pair hy low ha hc ac).1,
      (B.minor_pair hy low hb hc bc).1⟩

private noncomputable def pairPay (G : SimpleGraph V) (x a b y : V) : Nat :=
  if a ∈ J G x y ∧ b ∈ J G x y then min 2 (m G x y) else 0

private noncomputable def rowPay (G : SimpleGraph V) (x : V) (T : Finset V) (y : V) : Nat :=
  if 2 ≤ (T ∩ J G x y).card then min 2 (m G x y) else 0

private theorem Base.pairPay_two (B : Base G x) (ne : a ≠ b)
    (sup : ∃ y ∈ S G x, a ∈ J G x y ∧ b ∈ J G x y) :
    2 ≤ ∑ y ∈ S G x, pairPay G x a b y := by
  obtain ⟨y,hy,ay,by'⟩ := sup
  rw [← add_sum_erase _ _ hy,show pairPay G x a b y = min 2 (m G x y) from if_pos ⟨ay,by'⟩]
  by_cases low : m G x y ≤ 1
  · obtain ⟨q,hq,aq,bq⟩ := (B.minor_pair hy low ay by' ne).2
    have s := single_le_sum (f := pairPay G x a b) (s := (S G x).erase y)
      (fun _ _ => Nat.zero_le _) hq
    rw [show pairPay G x a b q = min 2 (m G x q) from if_pos ⟨aq,bq⟩] at s
    have := defect_of_member B.h4 B.pure B.cap hy ay
    have := defect_of_member B.h4 B.pure B.cap (mem_of_mem_erase hq) aq
    omega
  omega

private theorem Row.six (R : Row G x T) (B : Base G x) : 6 ≤ ∑ y ∈ S G x, rowPay G x T y := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by rw [R.card]; decide)
  have p := R.edge a ha b hb ab
  have q := R.edge a ha c hc ac
  have u := R.edge b hb c hc bc
  have point (y : V) : pairPay G x a b y + pairPay G x a c y + pairPay G x b c y ≤
      rowPay G x T y := by
    have no (ah : a ∈ J G x y) (bh : b ∈ J G x y) (ch : c ∈ J G x y) : False :=
      free_J G x y B.h4 a ah b bh c ch ⟨p.1,q.1,u.1⟩
    have pay {i j} (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j)
        (ii : i ∈ J G x y) (jj : j ∈ J G x y) : rowPay G x T y = min 2 (m G x y) :=
      if_pos (one_lt_card.mpr ⟨i,mem_inter.mpr ⟨hi,ii⟩,j,mem_inter.mpr ⟨hj,jj⟩,ne⟩)
    unfold pairPay
    by_cases ah : a ∈ J G x y
    · by_cases bh : b ∈ J G x y
      · have ch : c ∉ J G x y := no ah bh
        simp [ah,bh,ch,pay ha hb ab ah bh]
      · by_cases ch : c ∈ J G x y
        · simp [ah,bh,ch,pay ha hc ac ah ch]
        · simp [ah,bh,ch]
    · by_cases bh : b ∈ J G x y
      · by_cases ch : c ∈ J G x y
        · simp [ah,bh,ch,pay hb hc bc bh ch]
        · simp [ah,bh,ch]
      · simp [ah,bh]
  have tot := sum_le_sum (s := S G x) fun y _ => point y
  rw [sum_add_distrib,sum_add_distrib] at tot
  have := B.pairPay_two ab p.2
  have := B.pairPay_two ac q.2
  have := B.pairPay_two bc u.2
  omega

theorem Base.tight (B : Base G x) (R : Row G x T) (R' : Row G x U)
    (sep : Disjoint T U) (small : (∑ y ∈ S G x, m G x y) ≤ 7) : Tight G x := by
  have pay (y) (hy : y ∈ S G x) :
      rowPay G x T y + rowPay G x U y ≤ m G x y + (if 2 ≤ m G x y then 2 else 0) := by
    unfold rowPay
    by_cases h : 2 ≤ m G x y
    · split_ifs <;> omega
    have sub : (T ∩ J G x y) ∪ (U ∩ J G x y) ⊆ J G x y :=
      union_subset inter_subset_right inter_subset_right
    have s := (card_le_card sub).trans (B.minor_size hy (by omega))
    rw [card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left)] at s
    split_ifs <;> omega
  have tot := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at tot
  have first := R.six B
  have second := R'.six B
  have lower : 12 ≤ (∑ y ∈ S G x, m G x y) + (major G x).card * 2 :=
    le_trans (Nat.add_le_add first second) tot
  have cost := sum_le_sum (s := S G x) (fun (y : V) _ =>
    show (if 2 ≤ m G x y then 2 else 0) +
      (if m G x y = 1 ∨ 3 ≤ m G x y then 1 else 0) ≤ m G x y by split_ifs <;> omega)
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,mul_one] at cost
  change (major G x).card * 2 + (extra G x).card ≤ _ at cost
  exact ⟨B,by omega,by omega⟩

end Erdos151.Order67.G11.PureAnchor.Prism
