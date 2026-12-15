import Order67Generalisation10RootLunaCore
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Double-support accounting with an optional missing private anchor. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}
local notation "V" => Fin 67

private theorem path_turan (h4 : G.CliqueFree 4) (A : Finset V) (small : A.card ≤ 13)
    (p : V → V) (hp : Set.InjOn p A) :
    (∑ j ∈ A, (A.filter fun k => G.Adj (p j) (p k)).card) ≤ 2*(A.card*A.card/3) := by
  let R := A.image p
  let J := G.induce (R : Set V)
  have four : J.CliqueFree (3+1) := h4.comap (Embedding.induce _).isContained
  have tur := four.card_edgeFinset_le
  change J.edgeFinset.card ≤ (Fintype.card R ^ 2 - (Fintype.card R % 3) ^ 2) *
    (3-1) / (2*3) + (Fintype.card R % 3).choose 2 at tur
  rw [Fintype.card_coe,show R.card=A.card from card_image_of_injOn hp] at tur
  have chk : ∀ k : Fin 14, let a := k.val
      (a ^ 2 - (a % 3) ^ 2) * (3-1) / (2*3) + (a % 3).choose 2 ≤ a*a/3 := by
    decide +kernel
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (tur.trans (chk ⟨A.card,by omega⟩)))
  have count : (∑ j ∈ R, (R.filter (G.Adj j)).card) = 2*J.edgeFinset.card := by
    rw [← J.sum_degrees_eq_twice_card_edges,
      sum_subtype R (p := fun z => z ∈ R) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun v _ =>
      (Generalisation10.RootLuna.induced_degree_eq_card_filter G R v).symm
  rw [← count]
  dsimp only [R]
  rw [sum_image hp]
  exact sum_le_sum fun j _ => by rw [filter_image,card_image_of_injOn (hp.mono (filter_subset _ _))]

private theorem path_numeric {d q o : Nat} (lo : d ≤ q) (hi : q ≤ 12) (one : o ≤ 1) :
    14*d + (d+o)*(q-d) + d + 2*o ≤ d*d + o*d + 6*q + 20 := by
  have chk : ∀ a b : Fin 13, ∀ c : Fin 2,
      let d := a.val; let q := b.val; let o := c.val
      d ≤ q → 14*d + (d+o)*(q-d) + d + 2*o ≤ d*d + o*d + 6*q + 20 := by
    decide +kernel
  exact chk ⟨d,by omega⟩ ⟨q,by omega⟩ ⟨o,by omega⟩ lo

private theorem path_finish {n D r Q x : Nat} (large : 12 ≤ n) (small : n ≤ 13)
    (tur : Q ≤ 2*(n*n/3)) (eq : D+2*r = 2*x) (full : n=13 → r=0)
    (cost : 14*D + 2*r + 2*(r*r) ≤ 44*n + 4*Q + 14*r) :
    (n=13 → x ≤ 36) ∧ x ≤ 39 := by
  have sq : 40*r ≤ 2*(r*r)+200 := by nlinarith [sq_nonneg ((r:Int)-10)]
  rcases (show n=12 ∨ n=13 by omega) with h|h <;> rw [h] at tur <;> norm_num at tur <;> omega


private noncomputable def toll (G : SimpleGraph V) (A : Finset V) (p : V → V)
    (ends L : V → Finset V) (i j y : V) : ℕ :=
  if i ∈ ends y ∧ (∃ k ∈ ends y, k ≠ i ∧ k ∈ A) ∧ G.Adj (p j) y then
    if i ∈ A ∧ (∃ k ∈ ends y, k ≠ i ∧ j ∈ L k) then 1 else 2
  else 0

private theorem toll_le (A S : Finset V) (p : V → V) (ends L : V → Finset V)
    (j y : V) (two : (ends y).card = 2) :
    (∑ i ∈ S, if j ∈ L i then toll G A p ends L i j y else 0) ≤
      2*(if G.Adj (p j) y then 1 else 0) := by
  let f := fun i => if j ∈ L i then toll G A p ends L i j y else 0
  have eq : (∑ i ∈ S, f i) = ∑ i ∈ S ∩ ends y, f i := by
    symm
    apply sum_subset inter_subset_left
    intro i hi no
    have m : i ∉ ends y := fun h => no (mem_inter.mpr ⟨hi,h⟩)
    simp [f,toll,m]
  refine eq.le.trans ((sum_le_sum_of_subset inter_subset_right).trans ?_)
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp two
  rw [e,sum_pair ne]
  simp only [f,toll,e,mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left,
    or_true,ne,Ne.symm ne,ne_eq,not_true_eq_false,false_and,true_and,or_false,false_or]
  by_cases m : G.Adj (p j) y
  · by_cases a1 : j ∈ L a <;> by_cases b1 : j ∈ L b <;>
      by_cases a2 : a ∈ A <;> by_cases b2 : b ∈ A <;>
      simp [m,a1,b1,a2,b2]
  · simp [m]

private theorem toll_row (L Q : V → Finset V) (A : Finset V)
    (i : V) (sub : L i ⊆ A) (full : A.card ≤ 13)
    (pay : V → V → Nat)
    (subL : ∀ j ∈ A, L j ⊆ A)
    (cover : ∀ j ∈ L i, ∀ k ∈ L i,
      2 + (if i ∉ A ∧ k ∈ L j then 2 else 0) ≤
      (if j=k then 2 else 0) + (if k ∈ Q j \ L j then 2 else 0) +
        pay j k + pay k j) :
    (L i).card*(L i).card +
      (if i ∈ A then 0 else (L i).card*(L i).card + ∑ j ∈ L i, (L j).card) ≤
    (L i).card + (if i ∈ A then 0 else 13*(L i).card) +
      (∑ j ∈ L i, (Q j \ L j).card) + ∑ j ∈ L i, ∑ k ∈ L i, pay j k := by
  have row (j) (hj : j ∈ L i) :
      2*(L i).card + (if i ∈ A then 0 else 2*((L i).card+(L j).card)) ≤
      2 + (if i ∈ A then 0 else 26) + 2*(Q j \ L j).card +
        (∑ k ∈ L i, pay j k) + ∑ k ∈ L i, pay k j := by
    have h := sum_le_sum (cover j hj)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,if_pos hj] at h
    have le : ((L i).filter (· ∈ Q j \ L j)).card ≤ (Q j \ L j).card :=
      card_le_card (fun x hx => (mem_filter.mp hx).2)
    by_cases hi : i ∈ A
    · simp only [hi,not_true_eq_false,false_and,if_false,sum_const_zero,if_true,
        ← sum_filter,sum_const,smul_eq_mul] at h ⊢
      omega
    · have us : L i ∪ L j ⊆ A := union_subset sub (subL j (sub hj))
      have b := (card_le_card us).trans full
      have e := card_union_add_card_inter (L i) (L j)
      rw [filter_mem_eq_inter] at le
      simp only [hi,not_false_eq_true,true_and,if_false,
        ← sum_filter,sum_const,smul_eq_mul,filter_mem_eq_inter] at h ⊢
      omega
  have h := sum_le_sum row
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h
  rw [sum_comm (f := fun j k => pay k j)] at h
  by_cases hi : i ∈ A <;> simp only [hi,if_true,if_false,sum_const_zero, mul_add,
    sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h ⊢ <;> nlinarith


private theorem path_transpose (B A : Finset V) (L : V → Finset V)
    (sub : ∀ i, L i ⊆ A) (f : V → Nat) :
    (∑ i ∈ B, ∑ j ∈ L i, f j) = ∑ j ∈ A, (B.filter fun i => j ∈ L i).card * f j := by
  have row (i : V) : (∑ j ∈ L i, f j) = ∑ j ∈ A, if j ∈ L i then f j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i)]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_filter,sum_const,smul_eq_mul]

private theorem path_account (S A : Finset V) (large : 12 ≤ A.card)
    (size : S.card=13) (subA : A ⊆ S)
    (L Q : V → Finset V) (sub : ∀ i, L i ⊆ A)
    (sym : ∀ i ∈ A, ∀ j ∈ A, j ∈ L i ↔ i ∈ L j)
    (subQ : ∀ j ∈ A, L j ⊆ Q j)
    (tur : (∑ j ∈ A, (Q j).card) ≤ 2*(A.card*A.card/3))
    (x : Nat) (eq : (∑ j ∈ A, (L j).card)+2*(∑ i ∈ S \ A, (L i).card)=2*x)
    (cost : V → V → Nat)
    (lower : ∀ i ∈ S,
      (L i).card*(L i).card +
        (if i ∈ A then 0 else (L i).card*(L i).card + ∑ j ∈ L i, (L j).card) ≤
      (L i).card + (if i ∈ A then 0 else 13*(L i).card) +
        (∑ j ∈ L i, (Q j \ L j).card) + ∑ j ∈ L i, cost i j)
    (upper : ∀ j ∈ A, 2*(Q j).card + (∑ i ∈ S, if j ∈ L i then cost i j else 0) ≤ 24) :
    (A.card=13 → x ≤ 36) ∧ x ≤ 39 := by
  let o (j) := ((S \ A).filter fun i => j ∈ L i).card
  let r := ∑ i ∈ S \ A, (L i).card
  have small := (card_le_card subA).trans size.le
  have few : (S \ A).card ≤ 1 := by rw [card_sdiff_of_subset subA]; omega
  have rsum : ∑ j ∈ A, o j = r := by
    simpa [o,r] using (path_transpose (S \ A) A L sub (fun _ => 1)).symm
  have square : (∑ i ∈ S \ A, (L i).card*(L i).card) = r*r := by
    rcases (S \ A).eq_empty_or_nonempty with e|ne
    · simp [r,e]
    obtain ⟨a,e⟩ := card_eq_one.mp (le_antisymm few (card_pos.mpr ne))
    simp [r,e]
  have tr (j) (hj : j ∈ A) :
      (S.filter fun i => j ∈ L i).card = (L j).card + o j := by
    have a : A.filter (fun i => j ∈ L i) = L j := by
      ext i
      exact ⟨fun h => (sym i (mem_filter.mp h).1 j hj).mp (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨sub j h,(sym i (sub j h) j hj).mpr h⟩⟩
    unfold o
    have dif : ((S \ A).filter fun i => j ∈ L i) =
        (S.filter fun i => j ∈ L i) \ (A.filter fun i => j ∈ L i) := by
      ext i; simp; tauto
    rw [← a,dif,card_sdiff_of_subset (filter_subset_filter _ subA),Nat.add_sub_of_le
      (card_le_card (filter_subset_filter _ subA))]
  have num (j) (hj : j ∈ A) :
      14*(L j).card + (S.filter fun i => j ∈ L i).card * (Q j \ L j).card +
        (L j).card + 2*o j ≤
      (L j).card*(L j).card + o j*(L j).card + 6*(Q j).card + 20 := by
    rw [tr j hj,card_sdiff_of_subset (subQ j hj)]
    exact path_numeric (card_le_card (subQ j hj)) (by have := upper j hj; omega)
      ((card_le_card (filter_subset _ _)).trans few)
  have lo := sum_le_sum lower
  have up := sum_le_sum upper
  have ar := sum_le_sum num
  have cross : (∑ i ∈ S, ∑ j ∈ L i, cost i j) =
      ∑ j ∈ A, ∑ i ∈ S, if j ∈ L i then cost i j else 0 := by
    rw [sum_comm (s := A)]
    exact sum_congr rfl fun i _ => by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i)]
  have split (f : V → ℕ) : (∑ i ∈ S, if i ∈ A then 0 else f i) =
      ∑ i ∈ S \ A, f i := by
    have swap (i : V) : (if i ∈ A then 0 else f i) = (if i ∉ A then f i else 0) := by
      by_cases h : i ∈ A <;> simp [h]
    simp_rw [swap]
    rw [← sum_filter]
    congr 1
    ext i; simp
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at lo up ar
  rw [rsum] at ar
  rw [cross,split,split,sum_add_distrib,square,← mul_sum,
    path_transpose (S \ A) A L sub,path_transpose S A L sub,
    ← sum_sdiff subA (f := fun i => (L i).card*(L i).card),square,
    ← sum_sdiff subA (f := fun i => (L i).card)] at lo
  have full : A.card=13 → r=0 := by
    intro h
    have em := card_eq_zero.mp (show (S \ A).card=0 by rw [card_sdiff_of_subset subA]; omega)
    simp [r,em]
  apply path_finish large small tur eq full
  dsimp only [o,r] at lo ar ⊢
  omega


private theorem path_degrees (A S X : Finset V) (large : 12 ≤ A.card)
    (subA : A ⊆ S) (size : S.card=13) (ends : V → Finset V)
    (sub : ∀ x ∈ X, ends x ⊆ S) (two : ∀ x ∈ X, (ends x).card=2)
    (unique : Set.InjOn ends X) (L : V → Finset V)
    (mem : ∀ i j, j ∈ L i ↔ j ∈ A ∧ ∃ x ∈ X, ends x={i,j}) :
    (∑ j ∈ A, (L j).card)+2*(∑ i ∈ S \ A, (L i).card) = 2*X.card := by
  have id (i : V) : (L i).card = ((X.filter fun x => i ∈ ends x).filter
      fun x => ∃ j ∈ A, ends x = {i,j}).card := by
    symm
    let T := (X.filter fun x => i ∈ ends x).filter fun x => ∃ j ∈ A, ends x = {i,j}
    have existsj (x) (hx : x ∈ T) : ∃ j ∈ A, ends x = {i,j} := (mem_filter.mp hx).2
    choose! f fs fe using existsj
    have hx (x) (h : x ∈ T) := (mem_filter.mp (mem_filter.mp h).1).1
    apply card_bij (fun x _ => f x)
    · exact fun x h => (mem _ _).mpr ⟨fs x h,x,hx _ h,fe x h⟩
    · intro x h y g e
      apply unique (hx x h) (hx y g)
      rw [fe x h,fe y g,e]
    · intro j hj
      obtain ⟨ha,x,h,e⟩ := (mem i j).mp hj
      have t : x ∈ T := mem_filter.mpr
        ⟨mem_filter.mpr ⟨h,by rw [e]; simp⟩,j,ha,e⟩
      refine ⟨x,t,?_⟩
      have b := fe x t
      have ne : i ≠ j := by
        rintro rfl
        have q := two x h
        simp [e] at q
      have v : j ∈ ({i,f x} : Finset V) := by rw [← b,e]; simp
      exact ((mem_singleton.mp ((mem_insert.mp v).resolve_left ne.symm))).symm
  simp_rw [id,filter_filter,card_filter]
  rw [sum_comm,sum_comm (s := S \ A),mul_sum,← sum_add_distrib]
  rw [show 2*X.card = ∑ _x ∈ X, 2 by simp [mul_comm]]
  apply sum_congr rfl
  intro x hx
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp (two x hx)
  have sa := sub x hx (show a ∈ ends x by simp [e])
  have sb := sub x hx (show b ∈ ends x by simp [e])
  have p (i : V) : (i ∈ ends x ∧ ∃ j ∈ A, ends x={i,j}) ↔
      (i=a ∧ b ∈ A) ∨ (i=b ∧ a ∈ A) := by
    rw [e]
    constructor
    · rintro ⟨hi,j,hj,h⟩
      have ma : a ∈ ({i,j} : Finset V) := by rw [← h]; simp
      have mb : b ∈ ({i,j} : Finset V) := by rw [← h]; simp
      simp only [mem_insert,mem_singleton] at hi ma mb
      grind
    · rintro (⟨rfl,hb⟩|⟨rfl,ha⟩)
      · exact ⟨by simp,b,hb,rfl⟩
      · exact ⟨by simp,a,ha,pair_comm _ _⟩
  have term (i : V) : (if i ∈ ends x ∧ ∃ j ∈ A, ends x={i,j} then 1 else 0) =
      (if i=a then if b ∈ A then 1 else 0 else 0) +
      (if i=b then if a ∈ A then 1 else 0 else 0) := by
    simp only [p]; split_ifs <;> grind
  have either : a ∈ A ∨ b ∈ A := by
    by_contra! no
    have w : ends x ⊆ S \ A := by
      rw [e]
      exact insert_subset (mem_sdiff.mpr ⟨sa,no.1⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨sb,no.2⟩))
    have z := card_le_card w
    rw [two x hx,card_sdiff_of_subset subA] at z
    omega
  simp only [term,sum_add_distrib,sum_ite_eq',mem_sdiff,sa,sb,true_and]
  by_cases h : a ∈ A <;> by_cases k : b ∈ A <;> simp [h,k] at either ⊢


theorem triangle_path_bound (h4 : G.CliqueFree 4) (hd : ∀ v, G.degree v ≤ 13)
    (S X : Finset V) (size : S.card = 13) (A : Finset V) (subA : A ⊆ S)
    (large : 12 ≤ A.card) (p : V → V)
    (hp : Set.InjOn p A) (dis : Disjoint S (A.image p)) (disX : Disjoint X (A.image p))
    (dsx : Disjoint S X) (adj : ∀ i ∈ A, G.Adj (p i) i)
    (ends : V → Finset V) (sub : ∀ x ∈ X, ends x ⊆ S)
    (two : ∀ x ∈ X, (ends x).card = 2) (unique : Set.InjOn ends X)
    (edge : ∀ x ∈ X, ∀ i ∈ ends x, ∀ j ∈ ends x, i ∈ A → j ∈ A →
      i ≠ j → G.Adj (p i) (p j))
    (path : ∀ x ∈ X, ∀ y ∈ X, ∀ i j k, ends x = {i,j} → ends y = {i,k} →
      j ∈ A → k ∈ A → j ≠ k → ¬ G.Adj (p j) (p k) → G.Adj (p j) y ∨ G.Adj (p k) x)
    (triangle : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ i j k, ends x = {i,j} → ends y = {i,k} →
      ends z = {j,k} → j ∈ A → j ≠ k → G.Adj (p j) y) :
    (A.card = 13 → X.card ≤ 36) ∧ X.card ≤ 39 := by
  let L (i : V) := A.filter fun j => ∃ x ∈ X, ends x = {i,j}
  let Q (i : V) := A.filter fun j => G.Adj (p i) (p j)
  have mem (i j) : j ∈ L i ↔ j ∈ A ∧ ∃ x ∈ X, ends x={i,j} := mem_filter
  have subL (i) : L i ⊆ A := filter_subset _ _
  have small := (card_le_card subA).trans size.le
  have sym : ∀ i ∈ A, ∀ j ∈ A, j ∈ L i ↔ i ∈ L j := by
    intro i hi j hj
    simp only [mem,hi,hj,true_and,pair_comm j i]
  have wit (i j) (h : j ∈ L i) : ∃ x ∈ X, ends x = {i,j} := ((mem i j).mp h).2
  choose! lab used eq using wit
  have diff (i j) (h : j ∈ L i) : i ≠ j := by
    rintro rfl
    have := two _ (used i i h)
    simp [eq i i h] at this
  have subQ (i) (hi : i ∈ A) : L i ⊆ Q i := by
    intro j h
    exact mem_filter.mpr ⟨subL i h,edge _ (used i j h) i (by simp [eq i j h]) j
      (by simp [eq i j h]) hi (subL i h) (diff i j h)⟩
  let cost (i j : V) := ∑ y ∈ X, toll G A p ends L i j y
  apply path_account S A large size subA L Q subL sym subQ (path_turan h4 A small p hp)
    X.card (path_degrees A S X large subA size ends sub two unique L mem) cost
  · intro i _hi
    let pay (j k : V) := toll G A p ends L i j (lab i k)
    have use (j k) (hk : k ∈ L i) (a : G.Adj (p j) (lab i k)) :
        pay j k = if i ∈ A ∧ j ∈ L k then 1 else 2 := by
      have h := diff i k hk
      have q := subL i hk
      have e : ∀ r : V → Prop, (∃ b ∈ ends (lab i k), b ≠ i ∧ r b) ↔ r k := by
        intro r; simp [eq i k hk,h.symm]
      dsimp only [pay,toll]
      simp only [e (fun b => b ∈ A),e (fun b => j ∈ L b),a,q,and_true]
      simp [eq i k hk]
    have cover (j) (hj : j ∈ L i) (k) (hk : k ∈ L i) :
        2 + (if i ∉ A ∧ k ∈ L j then 2 else 0) ≤
        (if j=k then 2 else 0) + (if k ∈ Q j \ L j then 2 else 0) +
          pay j k + pay k j := by
      have ja := subL i hj
      have ka := subL i hk
      have s := sym j ja k ka
      by_cases link : k ∈ L j
      · have ne := diff j k link
        have e := triangle _ (used i j hj) _ (used i k hk) _ (used j k link)
            i j k (eq i j hj) (eq i k hk) (eq j k link) ja ne
        have f := triangle _ (used i k hk) _ (used i j hj) _ (used j k link)
            i k j (eq i k hk) (eq i j hj) ((eq j k link).trans (pair_comm _ _)) ka ne.symm
        rw [use j k hk e,use k j hj f]
        by_cases hi : i ∈ A <;> simp [hi,link,s.mp link,mem_sdiff,ne]
      by_cases same : j=k
      · rw [if_pos same,if_neg (fun h => link h.2)]
        omega
      by_cases a : G.Adj (p j) (p k)
      · have q : k ∈ Q j \ L j := mem_sdiff.mpr ⟨mem_filter.mpr ⟨ka,a⟩,link⟩
        rw [if_pos q,if_neg (fun h => link h.2)]
        omega
      rw [if_neg (fun h => link h.2)]
      rcases path _ (used i j hj) _ (used i k hk) i j k (eq i j hj) (eq i k hk)
          ja ka same a with e|e
      · rw [use j k hk e,if_neg (fun h : i ∈ A ∧ j ∈ L k => link (s.mpr h.2))]
        omega
      · rw [use k j hj e,if_neg (fun h : i ∈ A ∧ k ∈ L j => link h.2)]
        omega
    refine (toll_row L Q A i (subL i) small pay (fun j _ => subL j) cover).trans ?_
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro j _
    have h : Set.InjOn (lab i) (L i) := by
      intro k hk l hl e
      have m : k ∈ ends (lab i k) := by simp [eq i k hk]
      rw [e,eq i l hl] at m
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (diff i k hk).symm)
    have z : (L i).image (lab i) ⊆ X := image_subset_iff.mpr (used i)
    refine le_trans ?_ (sum_le_sum_of_subset (f := toll G A p ends L i j) z)
    rw [sum_image h]
  · intro j hj
    let T := (Q j).image p
    have subT : T ⊆ A.image p := image_mono p (filter_subset _ _)
    have ct : T.card = (Q j).card := card_image_of_injOn (hp.mono (filter_subset _ _))
    let B := X.filter (G.Adj (p j))
    have dt : Disjoint T B := disX.symm.mono subT (filter_subset _ _)
    have no : j ∉ T ∪ B := fun h => (mem_union.mp h).elim
      (fun t => disjoint_left.mp dis (subA hj) (subT t))
      (fun b => disjoint_left.mp dsx (subA hj) (mem_filter.mp b).1)
    have subN : insert j (T ∪ B) ⊆ G.neighborFinset (p j) := by
      intro z hz
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hz with rfl|m
      · exact adj _ hj
      rcases mem_union.mp m with a|a
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp a
        exact (mem_filter.mp hk).2
      · exact (mem_filter.mp a).2
    have room := (card_le_card subN).trans ((G.card_neighborFinset_eq_degree _).le.trans (hd _))
    rw [card_insert_of_notMem no,card_union_of_disjoint dt,ct] at room
    have w := sum_le_sum (s := X) fun y hy => toll_le (G := G) A S p ends L j y (two y hy)
    rw [sum_comm,← mul_sum,← card_filter] at w
    change _ ≤ 2 * B.card at w
    have eqc (i : V) : (if j ∈ L i then cost i j else 0) =
        ∑ y ∈ X, if j ∈ L i then toll G A p ends L i j y else 0 := by
      by_cases h : j ∈ L i <;> simp [h,cost]
    simp_rw [eqc]
    omega

#print axioms triangle_path_bound
end Erdos151.Order67.G11.Frontier
