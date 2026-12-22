import Order67G11ElevenRootSmallHigh
import Order67G11PureSmall

/-! Retain each missing low-anchor incidence in the low-anchor budget. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

private theorem reserved (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    {D : Finset (Fin 67)} (sub : D ⊆ S G x) (low : ∀ y ∈ D, bareDegree G y ≤ 5) :
    2*(55-4*D.card) + 2*(∑ y ∈ D, (5-bareDegree G y)) + (∑ y ∈ S G x \ D, m G x y) ≤
      (11-D.card)*(13-D.card) + 2*(Z G x).card + 3*(11-D.card) := by
  let O := outsiderSet G x
  let C := O.filter fun z => ∃ y ∈ D, Bare G y z
  let U := O \ C
  let B := S G x \ D
  let f := fun z => (B.filter fun y => Bare G y z).card
  have dis : Disjoint (S G x) U := (disjoint_out G x).mono_right sdiff_subset
  have miss (y) (hy : y ∈ D) (z) (hz : z ∈ U) : ¬ Bare G y z := fun e =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,y,hy,e⟩)
  have cu : 55-4*D.card + (∑ y ∈ D, (5-bareDegree G y)) ≤ U.card := by
    have free : Disjoint C ({x} : Finset (Fin 67)) := by
      refine disjoint_left.mpr ?_
      intro z hz h
      exact (mem_filter.mp (mem_filter.mp hz).1).2.1 (mem_singleton.mp h)
    let F (a) := C.filter (Bare G a)
    have num (a) (ha : a ∈ D) : (F a).card + 1 + (5-bareDegree G a) ≤ 5 := by
      have sub' : insert x (F a) ⊆ univ.filter (Bare G a) := by
        intro v hv
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hv with rfl|h
        · have p := spoke pure (sub ha)
          exact ⟨p.1.symm,fun ⟨w,r,s⟩ => p.2 ⟨w,s,r⟩⟩
        exact (mem_filter.mp h).2
      have b : (insert x (F a)).card ≤ bareDegree G a := card_le_card sub'
      rw [card_insert_of_notMem (fun h => disjoint_left.mp free
        (mem_filter.mp h).1 (mem_singleton_self x))] at b
      unfold F
      have := low a ha
      omega
    have p := sum_le_sum num
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at p
    have le : C.card ≤ ∑ a ∈ D, (F a).card := by
      refine le_trans (card_le_card ?_) (card_biUnion_le (s:=D) (t:=F))
      intro v hv
      obtain ⟨a,ha,av⟩ := (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hv,av⟩⟩
    have cnt : O.card = 55 := by
      have eq : O = univ \ insert x (G.neighborFinset x) := by ext z; simp [O,outsiderSet]
      rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
    have := card_le_card sub
    rw [card_S,d] at this
    unfold U
    rw [card_sdiff_of_subset (show C ⊆ O from filter_subset _ _),cnt]
    omega
  have each (a : Fin 67) : (U.filter (Bare G a)).card ≤ 13-D.card := by
    let T := U.filter (Bare G a)
    have sl : G.IsIndepSet D := fun _ hx _ hy => independent pure (sub hx) (sub hy)
    have ss : G.IsIndepSet T := by
      intro u hu v hv _ e
      exact (mem_filter.mp hu).2.2 ⟨v,(mem_filter.mp hv).2.1.symm,e.symm⟩
    have h := cap _ (safe_union_of_independent sl ss
      (fun i hi u hu => miss i hi u (mem_filter.mp hu).1))
    rw [card_union_of_disjoint ((dis.mono_left sub).mono_right
      (show T ⊆ U from filter_subset _ _))] at h
    change T.card ≤ _
    omega
  have upper : (∑ z ∈ U, f z) ≤ B.card*(13-D.card) := by
    have eq : (∑ z ∈ U, f z) = ∑ a ∈ B, (U.filter (Bare G a)).card := by
      simp only [f,card_filter]
      rw [sum_comm]
    rw [eq,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun a _ => each a)
  have point (z) (hz : z ∈ U) :
      2 ≤ f z + (if z ∈ Z G x then 2 else 0) + ∑ y ∈ B, if z ∈ P G x y then 1 else 0 := by
    by_cases zero : z ∈ Z G x
    · rw [if_pos zero]; omega
    have pos : 0 < f z := by
      by_contra! no
      refine zero (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,?_⟩)
      intro y hy e
      by_cases yd : y ∈ D
      · exact miss _ yd _ hz e
      exact (Nat.not_lt_of_le no) (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,yd⟩,e⟩⟩)
    by_cases one : f z = 1
    · obtain ⟨y,eq⟩ := card_eq_one.mp (show (B.filter fun a => Bare G a z).card = 1 from one)
      obtain ⟨yb,yz⟩ := mem_filter.mp (eq.symm ▸ mem_singleton_self y :
        y ∈ B.filter (fun a => Bare G a z))
      have pr : z ∈ P G x y := by
        refine mem_filter.mpr ⟨(mem_sdiff.mp hz).1,yz,?_⟩
        intro a ha e
        by_cases ad : a ∈ D
        · exact (miss _ ad _ hz e).elim
        have q : a ∈ B.filter (fun a => Bare G a z) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,ad⟩,e⟩
        rwa [eq,mem_singleton] at q
      have paid := single_le_sum (f := fun a => if z ∈ P G x a then 1 else 0)
        (s := B) (fun _ _ => Nat.zero_le _) yb
      rw [if_pos pr] at paid
      omega
    omega
  have tot := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
    smul_eq_mul,sum_comm (s := U) (t := B)] at tot
  have price : (∑ y ∈ B, ∑ z ∈ U, if z ∈ P G x y then 1 else 0) +
      (∑ y ∈ B, m G x y) ≤ 3*B.card := by
    rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have le : (U.filter (· ∈ P G x y)).card ≤ (P G x y).card :=
      card_le_card fun _ h => (mem_filter.mp h).2
    have py := card_P pure cap (mem_sdiff.mp hy).1
    unfold m
    rw [r,d] at *
    omega
  have zc : (U.filter (· ∈ Z G x)).card ≤ (Z G x).card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have bc : B.card = 11-D.card := by rw [card_sdiff_of_subset sub,card_S,d]
  rw [bc] at price upper
  change 2*(55-4*D.card) + 2*(∑ y ∈ D, (5-bareDegree G y)) + (∑ y ∈ B, m G x y) ≤ _
  omega


theorem reserve_bound (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) :
    2*(∑ y ∈ S G x \ high G x, (5-bareDegree G y)) + 22 + 3*highBareContacts G x + (∑ y ∈ high G x, m G x y) ≤
      2*(Z G x).card + highBareContacts G x * highBareContacts G x := by
  let B := high G x
  have sub : B ⊆ S G x := fun y hy =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
  let D := S G x \ B
  have low (y) (hy : y ∈ D) : bareDegree G y ≤ 5 := by
    obtain ⟨ys,out⟩ := mem_sdiff.mp hy
    by_contra! hi
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,spoke pure ys⟩)
  have eq : S G x \ D = B := by
    ext y
    simp only [D,mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨sub h,fun k => k.2 h⟩⟩
  have q := reserved cap pure d (D:=D) sdiff_subset low
  have h : D.card + B.card = 11 := by rw [card_sdiff_add_card_eq_card sub,card_S,d]
  rw [eq,show 11-D.card = B.card by omega,show 13-D.card = 2+B.card by omega,
      Nat.mul_add] at q
  change 2*(∑ y ∈ D, (5-bareDegree G y)) + 22 + 3*B.card + (∑ y ∈ B, m G x y) ≤ 2*(Z G x).card + B.card*B.card
  omega


theorem few_zeros (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (num : (Z G x).card ≤ 3) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 3 := by
  by_contra! bad
  have := full_plus_defect G x
  have touch : ∀ z ∈ Z G x, (A G x z).Nonempty :=
    fun _ hz => A_nonempty spare pure cap (by omega) (by omega) hz
  have lb := cost_sum touch
  have each (y) (hy : y ∈ S G x) : cost G x y ≤ 2*m G x y := by
    by_contra! fail
    have := (exceptional h4 pure cap (by omega) hy fail).1
    omega
  have e := sum_le_sum each
  rw [← mul_sum] at e
  omega

end Erdos151.Order67.G11.PureAnchor.Eleven
