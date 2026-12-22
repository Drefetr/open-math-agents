import Order67G11TenRootThirteen

/-! At most one exceptional high private. Its bare neighbours among
the zeros form an independent set of size at most three. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

private theorem extra_capacity (hz : z ∈ Z G x)
    (low : ∀ u ∈ Z G x, u ∉ highSet G)
    (D : Finset (Fin 67)) (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∈ highSet G → u ∈ D) :
    rZ G x z + (A G x z).card + (∑ y ∈ S G x, hits G x y z) + highBareContacts G z ≤ G.degree z + (D.filter (Bare G z)).card := by
  let F := fun y => (P G x y).filter (G.Adj z)
  let U := (Z G x).filter (G.Adj z)
  have dis : Disjoint U (A G x z) :=
    (disjoint_Z G x).symm.mono (filter_subset _ _) (filter_subset _ _)
  have dis' : Disjoint (U ∪ A G x z) ((S G x).biUnion F) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,f⟩ := mem_biUnion.mp h
    have py := (mem_filter.mp f).1
    rcases mem_union.mp hp with u|a
    · exact Finset.disjoint_left.mp (P_disjoint_Z hy) py (mem_filter.mp u).1
    exact Finset.disjoint_left.mp (disjoint_P G x y) (mem_filter.mp a).1 py
  have sub : U ∪ A G x z ∪ ((S G x).biUnion F) ⊆ G.neighborFinset z := by
    intro p hp
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_union.mp hp with u|f
    · rcases mem_union.mp u with z'|a
      · exact (mem_filter.mp z').2
      exact (mem_filter.mp a).2.symm
    obtain ⟨y,_,h⟩ := mem_biUnion.mp f
    exact (mem_filter.mp h).2
  let H := (highSet G).filter (Bare G z)
  have sep : Disjoint (U ∪ A G x z ∪ ((S G x).biUnion F)) (H \ D) := by
    apply Finset.disjoint_left.mpr
    intro p hp hu
    obtain ⟨hh,no⟩ := mem_sdiff.mp hu
    obtain ⟨hi,b⟩ := mem_filter.mp hh
    rcases mem_union.mp hp with k|f
    · rcases mem_union.mp k with a|a
      · exact low _ (mem_filter.mp a).1 hi
      · exact zero_contact (mem_filter.mp a).1 hz (low_bare_flip G b)
    obtain ⟨y,hy,py⟩ := mem_biUnion.mp f
    exact no (priv y hy p (mem_filter.mp py).1 hi)
  have bound := card_le_card (union_subset sub
    (show H \ D ⊆ G.neighborFinset z from fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_sdiff.mp h).1).2.1))
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis',card_union_of_disjoint dis,
    card_biUnion (fun y hy a _ ne => (P_disjoint hy ne).mono (filter_subset _ _) (filter_subset _ _)),
    card_neighborFinset_eq_degree] at bound
  have card : H.card ≤ (H \ D).card + (D.filter (Bare G z)).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    by_cases hd : p ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,(mem_filter.mp hp).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hd⟩)
  change U.card + (A G x z).card + (∑ y ∈ S G x, (F y).card) + H.card ≤ _
  unfold F
  omega

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem weight_extra (lo : 13 ≤ (Z G x).card) :
    W G x ≤ 6*((Z G x).card : Int) - 5 ∧ ((Z G x).card = 13 → W G x ≤ 67) := by
  let P := (Z G x).filter fun u => 7 ≤ h G x u ∧ a G x u = 1
  have small : P.card ≤ 3 := by
    apply C.clique_bound
    intro i ii j jj ne
    obtain ⟨zi,bi,_⟩ := mem_filter.mp ii
    obtain ⟨zj,_,on⟩ := mem_filter.mp jj
    by_contra no
    have := (C.high zi bi).2.1 _ (mem_link.mpr ⟨ne.symm,zj,no⟩)
    omega
  by_cases ex : P.Nonempty
  · obtain ⟨z,hz⟩ := ex
    obtain ⟨s,big,one⟩ := mem_filter.mp hz
    have each (u) (hu : u ∈ Z G x) :
        w G x u + (if u ∈ link G x z then 2 else 0) ≤
          6 + (if u ∈ P then 1 else 0) := by
      have := C.bound hu
      have := C.positive u hu
      by_cases mem : u ∈ link G x z
      · have := (C.high s big).2.1 u mem
        have low : h G x u ≤ 6 := by
          by_contra! bad
          have := (C.high hu bad).2.1 z (reverse_link s mem)
          omega
        unfold w
        split_ifs <;> omega
      simp only [if_neg mem]
      simp only [P,mem_filter,hu,true_and,w]
      split <;> omega
    have cut {U : Finset (Fin 67)} (sub : U ⊆ Z G x) : (Z G x).filter (· ∈ U) = U := by
      ext u
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    have sum := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,cut (link_subset _ _ _),
      cut (show P ⊆ Z G x from filter_subset _ _),sum_const,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
    change W G x + (h G x z : Int)*2 ≤ ((Z G x).card : Int)*6 + (P.card : Int)*1 at sum
    constructor <;> omega
  have rate (u) (hu : u ∈ Z G x) : w G x u ≤ 6 ∧ (w G x u = 6 → h G x u = 8) := by
    have := C.positive u hu
    have := C.bound hu
    have no : ¬(7 ≤ h G x u ∧ a G x u = 1) := fun p => ex ⟨u,mem_filter.mpr ⟨hu,p⟩⟩
    unfold w
    omega
  by_cases peak : ∃ z ∈ Z G x, w G x z = 6
  · obtain ⟨z,hz,six⟩ := peak
    have high := (rate z hz).2 six
    have big := (C.high hz (by omega)).2.2 high
    constructor
    · have cost := sum_le_sum (s:=link G x z) fun u hu =>
        show (a G x u : Int) ≤ 2 + (6-w G x u) by
          have := C.bound (link_subset G x z hu)
          unfold w
          omega
      rw [← Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at cost
      have total := sum_le_sum_of_subset_of_nonneg (link_subset G x z)
        (f:=fun u => 6 - w G x u) (fun u hu _ => sub_nonneg.mpr (rate u hu).1)
      rw [sum_sub_distrib (s := Z G x),sum_const,nsmul_eq_mul] at total
      have z8 := (C.high hz (by omega)).1
      unfold W
      unfold h at high
      omega
    · intro n
      have many := C.total_eight n hz high
      have each (u) (hu : u ∈ Z G x) :
          w G x u + (if u ∈ link G x z then (a G x u : Int) - 2 else 0) ≤
            5 + (if h G x u = 8 then 1 else 0) := by
        have := rate u hu
        have := C.bound hu
        by_cases inside : u ∈ link G x z
        · unfold w
          split_ifs <;> omega
        simp only [if_neg inside]
        split <;> omega
      have eq : (Z G x).filter (· ∈ link G x z) = link G x z := by
        ext i
        exact ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨link_subset _ _ _ e,e⟩⟩
      have sum := sum_le_sum each
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,eq,
        sum_sub_distrib,← Nat.cast_sum,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
      unfold h at high
      unfold W
      omega
  push Not at peak
  have hi := sum_le_sum (s:=Z G x) fun u hu => show w G x u ≤ 5 by
    have := rate u hu
    have := peak u hu
    omega
  rw [sum_const,nsmul_eq_mul] at hi
  unfold W
  constructor <;> omega

theorem twelve_weight (n : (Z G x).card = 12) (g : 9 ≤ gap) : W G x ≤ 57 := by
  let P := (Z G x).filter fun u => 7 ≤ h G x u ∧ a G x u = 1
  have small : P.card ≤ 3 := by
    apply C.clique_bound
    intro i ii j jj ne
    obtain ⟨zi,bi,_⟩ := mem_filter.mp ii
    obtain ⟨zj,_,on⟩ := mem_filter.mp jj
    by_contra no
    have := (C.high zi bi).2.1 _ (mem_link.mpr ⟨ne.symm,zj,no⟩)
    omega
  have high (z) (hz : z ∈ Z G x) (big : 7 ≤ h G x z) :
      (h G x z = 7 ∧ a G x z ≤ 2) ∨ (h G x z = 8 ∧ a G x z = 1) := by
    have := C.positive _ hz
    have := C.bound hz
    have L := (C.high hz big).1
    unfold w at L
    omega
  have bound (u) (hu : u ∈ Z G x) : w G x u ≤ 5 + (if u ∈ P then 2 else 0) := by
    have := C.positive u hu
    have := high u hu
    simp only [P,mem_filter,hu,true_and,w]
    split <;> omega
  have low (z) (hz : z ∈ Z G x) (_big : 7 ≤ h G x z) :
      (∑ u ∈ link G x z, w G x u) + 5*(12-(h G x z : Int)) + 2*P.card ≤ 57 → W G x ≤ 57 := by
    intro lim
    have inZ := link_subset G x z
    have e := sum_le_sum (s := Z G x \ link G x z) (fun u hu => bound u (mem_sdiff.mp hu).1)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_sdiff_of_subset inZ,n] at e
    have := card_le_card (show ((Z G x \ link G x z).filter (· ∈ P)) ⊆ P from
      fun u hu => (mem_filter.mp hu).2)
    unfold W
    rw [← sum_sdiff inZ]
    unfold h at lim
    have := C.bound hz
    unfold h at this
    omega
  have cost (z) (_hz : z ∈ Z G x) (_big : 7 ≤ h G x z) :
      (∑ u ∈ link G x z, w G x u) + (∑ u ∈ link G x z, a G x u : Nat) =
      (∑ u ∈ link G x z, (h G x u : Int)) := by
    simp [w,sum_sub_distrib]
  by_cases any : P.Nonempty
  · obtain ⟨z,hz⟩ := any
    obtain ⟨hz,big,one⟩ := mem_filter.mp hz
    apply low z hz big
    have b := sum_le_sum (s:=link G x z) fun u hu => show (h G x u : Int) ≤ 6 by
      by_contra! many
      have := (C.high (link_subset G x z hu) (by omega)).2.1 z (reverse_link hz hu)
      omega
    rw [sum_const,nsmul_eq_mul] at b
    change _ ≤ (h G x z : Int)*6 at b
    obtain ⟨_,E,_⟩ := C.price hz
    have := cost z hz big
    rcases high z hz big with ⟨seven,_⟩|⟨eight,_⟩
    · have := (E.seven seven).2.2
      omega
    · have := (E.eight eight).2.2
      omega
  have empty := not_nonempty_iff_eq_empty.mp any
  have no (u) (hu : u ∈ Z G x) (b : 7 ≤ h G x u) : h G x u = 7 ∧ a G x u = 2 := by
    have := C.positive u hu
    have ne : a G x u ≠ 1 := fun e => any ⟨u,mem_filter.mpr ⟨hu,b,e⟩⟩
    have := high u hu b
    omega
  by_cases all : ∀ z ∈ Z G x, h G x z ≤ 6
  · have := coarse_weight C.positive all C.many
    omega
  push Not at all
  obtain ⟨z,hz,big⟩ := all
  have seven := (no z hz big).1
  apply low z hz big
  obtain ⟨_,E,_⟩ := C.price hz
  have spread := (E.seven seven).2.2
  have b : (∑ u ∈ link G x z, (h G x u : Int)) < ∑ _ ∈ link G x z, (7 : Int) := by
    have miss : ∃ u ∈ link G x z, h G x u < 7 := by
      by_contra! opp
      have eq : (∑ u ∈ link G x z, a G x u) = ∑ _ ∈ link G x z, 2 :=
        sum_congr rfl (fun u hu => (no u (link_subset G x z hu) (opp u hu)).2)
      unfold h at seven
      rw [eq,sum_const,seven] at spread
      norm_num at spread
    obtain ⟨u,hu,lt⟩ := miss
    exact sum_lt_sum (fun v hv => by have := no v (link_subset G x z hv); omega)
      ⟨u,hu,by exact_mod_cast lt⟩
  rw [sum_const,nsmul_eq_mul] at b
  change _ < (h G x z : Int)*7 at b
  have := cost z hz big
  rw [empty,card_empty]
  omega

theorem extra_shortfall (lo : 12 ≤ (Z G x).card)
    (low : ∀ u ∈ Z G x, u ∉ highSet G)
    (D : Finset (Fin 67)) (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∈ highSet G → u ∈ D)
    (few : D.card ≤ 1) (strong : 9 ≤ gap) (stronger : D.card = 0 ∨ 10 ≤ gap) :
    (if 15 ≤ (Z G x).card ∧ 10 ≤ gap ∧ D.card = 0 then 35 else if (Z G x).card = 12 then 20 else 24) ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) := by
  let f := fun z => G.degree z - 10 - highBareContacts G z
  have count (z) (hz : z ∈ Z G x) :
      ((∑ y ∈ S G x, hits G x y z : Nat) : Int) ≤ 11 - ((Z G x).card : Int) + w G x z + (f z : Int) + ((D.filter (Bare G z)).card : Int) := by
    have := extra_capacity hz low D priv
    have := split_degree hz
    unfold f w a
    omega
  have debit : ∑ z ∈ Z G x, (D.filter (Bare G z)).card ≤ D.card * 3 := by
    calc
      _ = ∑ p ∈ D, ((Z G x).filter (Bare G p)).card := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => ?_))
        rw [show Bare G z p ↔ Bare G p z from ⟨low_bare_flip G,low_bare_flip G⟩]
      _ ≤ ∑ _p ∈ D, 3 := by
        apply sum_le_sum
        intro p _
        let T := (Z G x).filter (Bare G p)
        have ind : G.IsIndepSet T := fun i hi j hj _ e =>
          (mem_filter.mp hi).2.2 ⟨j,(mem_filter.mp hj).2.1.symm,e.symm⟩
        have sub : T ⊆ Z G x := filter_subset _ _
        have lim := C.cap _ (safe_union_of_independent (independent C.pure) ind
          (fun _ ha _ ht => zero_contact ha (sub ht)))
        rw [card_union_of_disjoint ((disjoint_Z G x).mono_right sub),card_S,C.d] at lim
        change T.card ≤ 3
        omega
      _ = _ := by simp
  have total : (paid G x : Int) ≤ (Z G x).card * (11 - ((Z G x).card : Int)) + W G x +
      (∑ z ∈ Z G x, f z : Nat) + (∑ z ∈ Z G x, (D.filter (Bare G z)).card : Nat) := by
    unfold paid spent W
    rw [sum_comm,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum]
    have b := sum_le_sum count
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at b
    exact b
  have top : (Z G x).card ≤ 17 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z G x).card by omega)
    have := C.min_h hz
    have := C.bound hz
    omega
  have loss := C.loss
  have sub : Z G x ⊆ univ.filter (fun v => bareDegree G v < 6) := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge (fun h => low z hz (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := f) (by intros; omega))
  generalize (∑ z ∈ Z G x, f z) = V at total ⊢
  generalize (∑ z ∈ Z G x, (D.filter (Bare G z)).card) = L at debit total
  by_cases twelve : (Z G x).card = 12
  · have dem := C.simple_pay (by omega) twelve.le
    have upper := C.twelve_weight twelve strong
    rw [twelve] at total dem
    norm_num at total dem
    split_ifs <;> omega
  have dem := C.demand (by omega)
  have upper := C.weight_extra (by omega)
  split_ifs <;> rcases (show (Z G x).card = 13 ∨ (Z G x).card = 14 ∨ (Z G x).card = 15 ∨ (Z G x).card = 16 ∨ (Z G x).card = 17 by omega)
    with h|h|h|h|h <;> rw [h] at total dem <;> norm_num at total dem <;> omega

end Tight

end Erdos151.Order67.G11.PureAnchor.Ten
