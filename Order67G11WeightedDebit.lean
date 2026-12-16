import Order67G11FrontierInsert
import Order67G11DoubleRaw
import Order67G11TransferClip

/-! Weighted accounting consequences at a pure ten root.  A bare-spoke
extension records both the raw-contact transfer and the bare-degree changes
needed for the missed-heavy classification and raw-supply debits. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph G12 PureAnchor Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x z : Fin 67}

structure SpokeExtension (G : SimpleGraph (Fin 67)) (x z : Fin 67) where
  F : SimpleGraph (Fin 67)
  h4 : F.CliqueFree 4
  cap : ∀ U, Safe F U → U.card ≤ 13
  pure : F.degree x = bareDegree F x
  deg : F.degree x = G.degree x + 1
  extend : ∀ a b, F.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x)
  bare_old : ∀ a b, Bare G a b → Bare F a b
  bare_new : Bare F x z
  bare_extend : ∀ a b, Bare F a b ↔
    Bare G a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x)
  not_adj : ¬ G.Adj x z
  out : outsiderSet F x ⊆ outsiderSet G x
  back : ∀ w ∈ outsiderSet F x, ∀ a, Bare F w a → Bare G w a
  contact : (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
    (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z

noncomputable def spokeExtension (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) : SpokeExtension G x z := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  let hex := add_bare_edge_with_adjacencies h4 zx.symm xz none
  let F := Classical.choose hex
  have hspec := Classical.choose_spec hex
  obtain ⟨hF,safe,bareold,new,adj⟩ := hspec
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset,mem_insert]
    rw [show F.Adj x u ↔ G.Adj x u ∨ (x = x ∧ u = z) ∨ (x = z ∧ u = x) from adj x u]
    simp [zx.symm,or_comm,or_assoc,or_left_comm]
  have deg : F.degree x = G.degree x + 1 := by
    rw [← F.card_neighborFinset_eq_degree,nbr,card_insert_of_notMem
      (fun h => xz ((G.mem_neighborFinset _ _).mp h)),G.card_neighborFinset_eq_degree]
  have fp : F.degree x = bareDegree F x := by
    rw [bareDegree_eq_neighborFilter,← F.card_neighborFinset_eq_degree]
    congr 1
    symm
    apply filter_eq_self.mpr
    intro u hu
    rw [nbr] at hu
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => bareold _ _ (spoke pure h))
  have bare_extend (a b : Fin 67) : Bare F a b ↔
      Bare G a b ∨ (a = x ∧ b = z) ∨ (a = z ∧ b = x) := by
    constructor
    · intro h
      rcases (adj a b).mp h.1 with hG | hxz | hzx
      · left
        refine ⟨hG,?_⟩
        rintro ⟨w,gaw,gbw⟩
        exact h.2 ⟨w,(adj _ _).mpr (Or.inl gaw),(adj _ _).mpr (Or.inl gbw)⟩
      · exact Or.inr (Or.inl hxz)
      · exact Or.inr (Or.inr hzx)
    · rintro (hG | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact bareold a b hG
      · exact new
      · exact ⟨new.1.symm,fun ⟨w,zw,xw⟩ => new.2 ⟨w,xw,zw⟩⟩
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have back (v) (hv : v ∈ outsiderSet F x) (a) (e : Bare F v a) : Bare G v a := by
    have vx := (mem_filter.mp hv).2.1
    have vz : v ≠ z := by rintro rfl; exact (mem_filter.mp hv).2.2 new.1
    have old := (adj v a).mp e.1
    refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
    rintro ⟨w,p,q⟩
    exact e.2 ⟨w,sub p,sub q⟩
  have point (v) (hv : v ∈ outsiderSet F x) :
      contactLambda2 F x v ≤ contactLambda2 G x v + (if Bare G z v then 2 else 0) := by
    have bound : ((G.neighborFinset x).filter (Bare F v)).card ≤ contactB G x v := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,back v hv a (mem_filter.mp ha).2⟩
    rw [Ten.pure_cost fp]
    unfold contactLambda2
    unfold contactB at *
    rw [nbr,filter_insert]
    split
    next e =>
      have h := back v hv z e
      have flip : Bare G z v := ⟨h.1.symm,fun ⟨w,p,q⟩ => h.2 ⟨w,q,p⟩⟩
      rw [if_pos flip]
      have := card_insert_le z ((G.neighborFinset x).filter (Bare F v))
      omega
    split <;> omega
  have contact : (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z := by
    have total := sum_le_sum point
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm] at total
    exact total.trans (Nat.add_le_add (sum_le_sum_of_subset out)
      (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ _)))))
  exact ⟨F,hF,capF,fp,deg,adj,bareold,new,bare_extend,xz,out,back,contact⟩

namespace SpokeExtension

variable {G : SimpleGraph (Fin 67)} {x z : Fin 67} (E : SpokeExtension G x z)

theorem bareDegree_other (w : Fin 67) (hwx : w ≠ x) (hwz : w ≠ z) :
    bareDegree E.F w = bareDegree G w := by
  unfold bareDegree
  congr 1
  ext u
  simp only [mem_filter,mem_univ,true_and]
  rw [E.bare_extend w u]
  constructor
  · rintro (h | ⟨rfl,_⟩ | ⟨rfl,_⟩)
    · exact h
    · exact (hwx rfl).elim
    · exact (hwz rfl).elim
  · intro h
    exact Or.inl h

theorem bareDegree_right : bareDegree E.F z = bareDegree G z + 1 := by
  have hzx : z ≠ x := by
    intro h
    subst h
    exact E.bare_new.1.ne rfl
  unfold bareDegree
  have hset : univ.filter (Bare E.F z) =
      insert x (univ.filter (Bare G z)) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    rw [E.bare_extend z u]
    constructor
    · rintro (h | ⟨h,_⟩ | ⟨_,rfl⟩)
      · exact Or.inr h
      · exact (hzx h).elim
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inl h
  have hx : x ∉ univ.filter (Bare G z) := by
    intro h
    exact E.not_adj (mem_filter.mp h).2.1.symm
  rw [hset,card_insert_of_notMem hx]

theorem missed_sub (hw : missedHeavy E.F x w) : missedHeavy G x w := by
  have hble : bareDegree E.F w ≤ bareDegree G w := by
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,E.back w hw.1 u (mem_filter.mp hu).2⟩
  refine ⟨E.out hw.1,hw.2.1.trans hble,?_⟩
  · rintro ⟨y,xy,wy⟩
    exact hw.2.2 ⟨y,(E.extend x y).mpr (Or.inl xy),(E.extend w y).mpr (Or.inl wy)⟩

theorem missed_other {G : SimpleGraph (Fin 67)} {x z : Fin 67}
    (E : SpokeExtension G x z) {w : Fin 67} (hw : missedHeavy G x w)
    (hwx : w ≠ x) (hwz : w ≠ z) (hnonadj : ¬ G.Adj z w) :
    missedHeavy E.F x w := by
  have hxw : ¬ G.Adj x w := (mem_filter.mp hw.1).2.2
  have houts : w ∈ outsiderSet E.F x := by
    refine mem_filter.mpr ⟨mem_univ _,hwx,?_⟩
    rw [E.extend x w]
    rintro (h | ⟨_,hw_eq⟩ | ⟨_,hw_eq⟩)
    · exact hxw h
    · exact hwz hw_eq
    · exact hwx hw_eq
  refine ⟨houts,?_,?_⟩
  · rw [E.bareDegree_other w hwx hwz]
    exact hw.2.1
  · rintro ⟨y,xy,wy⟩
    rcases (E.extend x y).mp xy with hxy | ⟨_,hy_eq⟩ | ⟨hx_eq,_⟩
    · have gwy : G.Adj w y := by
        rcases (E.extend w y).mp wy with h | ⟨h,_⟩ | ⟨h,_⟩
        · exact h
        · exact (hwx h).elim
        · exact (hwz h).elim
      exact hw.2.2 ⟨y,hxy,gwy⟩
    · have gyw : G.Adj y w := by
        rcases (E.extend w y).mp wy with h | ⟨h,_⟩ | ⟨h,_⟩
        · exact h.symm
        · exact (hwx h).elim
        · exact (hwz h).elim
      rw [hy_eq] at gyw
      exact hnonadj gyw
    · exact (E.bare_new.1.ne) hx_eq

end SpokeExtension

/-- In a branch with no missed degree-twelve outsider, every later missed
heavy vertex created by inserting a missed degree-eleven spoke still has
bare degree eleven. -/
theorem missedTwelve_eq_zero_of_step (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (E : SpokeExtension G x z)
    (no12 : missedTwelve G x = 0) : missedTwelve E.F x = 0 := by
  by_contra ne
  unfold missedTwelve at ne
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨_,hmissF,hbF⟩ := mem_filter.mp hw
  have hmissG := E.missed_sub hmissF
  have hbG12 := missedHeavy_bare_le_twelve h4 cap hmissG
  have hle : bareDegree E.F w ≤ bareDegree G w := by
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,E.back w hmissF.1 u (mem_filter.mp hu).2⟩
  have hG12 : bareDegree G w = 12 := by omega
  have pos : 0 < missedTwelve G x := by
    apply card_pos.mpr
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,hmissG,hG12⟩⟩
  omega

noncomputable def contactTotal (G : SimpleGraph (Fin 67)) (x : Fin 67) : Nat :=
  ∑ v ∈ outsiderSet G x, contactLambda2 G x v

private theorem exists_missedEleven (h : missedEleven G x ≠ 0) :
    ∃ z, missedHeavy G x z ∧ bareDegree G z = 11 := by
  unfold missedEleven at h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨_,hm,hb⟩ := mem_filter.mp hz
  exact ⟨z,hm,hb⟩

private theorem external_zero_of_counts {H : SimpleGraph (Fin 67)}
    (h4 : H.CliqueFree 4) (cap : ∀ U, Safe H U → U.card ≤ 13)
    (h11 : missedEleven H x = 0) (h12 : missedTwelve H x = 0) :
    Frontier.Debit.weightedExternal H x = 0 := by
  have h := Frontier.Debit.weightedExternal_eq_counts (G:=H) (x:=x) h4 cap
  rw [h,h11,h12]

private theorem account_eq_contact_of_counts {H : SimpleGraph (Fin 67)}
    (h4 : H.CliqueFree 4) (cap : ∀ U, Safe H U → U.card ≤ 13)
    (h11 : missedEleven H x = 0) (h12 : missedTwelve H x = 0) :
    Frontier.Debit.weightedAccount H x = contactTotal H x := by
  unfold Frontier.Debit.weightedAccount contactTotal
  rw [external_zero_of_counts (x:=x) h4 cap h11 h12,add_zero]

theorem contact_ge_120_no_twelve (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (no12 : missedTwelve G x = 0) :
    120 ≤ contactTotal G x := by
  by_cases h11 : missedEleven G x = 0
  · have h := Frontier.Debit.ten_missed_weighted h4 cap pure d
    have hz := account_eq_contact_of_counts (x:=x) h4 cap h11 no12
    have hw := Frontier.Debit.weighted_ten_raw h4 cap pure d
    rw [hz] at hw
    omega
  · obtain ⟨z1,hz1,hb1⟩ := exists_missedEleven (G:=G) (x:=x) h11
    let E1 := spokeExtension h4 cap pure hz1.1 hz1.2.2
    have no12_1 := missedTwelve_eq_zero_of_step h4 cap E1 no12
    by_cases h11_1 : missedEleven E1.F x = 0
    · have eq1 := account_eq_contact_of_counts (H:=E1.F) (x:=x) E1.h4 E1.cap h11_1 no12_1
      have hacc := Frontier.Debit.weighted_eleven_account E1.h4 E1.cap E1.pure
        (by rw [E1.deg]; omega)
      rw [eq1] at hacc
      have step := E1.contact
      have hb : 2 * bareDegree G z1 = 22 := by rw [hb1]
      unfold contactTotal at hacc step ⊢
      omega
    · obtain ⟨z2,hz2,hb2⟩ := exists_missedEleven (G:=E1.F) (x:=x) h11_1
      let E2 := spokeExtension E1.h4 E1.cap E1.pure hz2.1 hz2.2.2
      have no12_2 := missedTwelve_eq_zero_of_step E1.h4 E1.cap E2 no12_1
      by_cases h11_2 : missedEleven E2.F x = 0
      · have eq2 := account_eq_contact_of_counts (H:=E2.F) (x:=x) E2.h4 E2.cap h11_2 no12_2
        have hacc := Frontier.Debit.weighted_twelve_account E2.h4 E2.cap E2.pure
          (by rw [E2.deg,E1.deg]; omega)
        rw [eq2] at hacc
        have step1 := E1.contact
        have step2 := E2.contact
        have hb1' : 2 * bareDegree G z1 = 22 := by rw [hb1]
        have hb2' : 2 * bareDegree E1.F z2 = 22 := by rw [hb2]
        unfold contactTotal at hacc step1 step2 ⊢
        omega
      · obtain ⟨z3,hz3,hb3⟩ := exists_missedEleven (G:=E2.F) (x:=x) h11_2
        let E3 := spokeExtension E2.h4 E2.cap E2.pure hz3.1 hz3.2.2
        have lb := strongContactFloor_le_lambdaSum E3.F x E3.h4 E3.cap
        rw [cover_outsiders_eq_outsiderSet] at lb
        have hpure3 : E3.F.degree x = bareDegree E3.F x := E3.pure
        rw [← hpure3] at lb
        rw [E3.deg,E2.deg,E1.deg,d] at lb
        change 186 ≤ contactTotal E3.F x at lb
        have step1 := E1.contact
        have step2 := E2.contact
        have step3 := E3.contact
        have hb1' : 2 * bareDegree G z1 = 22 := by rw [hb1]
        have hb2' : 2 * bareDegree E1.F z2 = 22 := by rw [hb2]
        have hb3' : 2 * bareDegree E2.F z3 = 22 := by rw [hb3]
        unfold contactTotal at lb step1 step2 step3 ⊢
        omega

theorem debit_le_min_no_twelve (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (no12 : missedTwelve G x = 0) :
    124 - contactTotal G x ≤ min 4 (2 * missedEleven G x) := by
  have h120 := contact_ge_120_no_twelve h4 cap pure d no12
  have hw := Frontier.Debit.ten_missed_weighted h4 cap pure d
  rw [no12,mul_zero,add_zero] at hw
  unfold contactTotal at h120 ⊢
  apply le_min <;> omega

theorem rawSupply_pure (X : ∀ v, SharedRoot G v 13)
    (pure : G.degree x = bareDegree G x) :
    rawSupply G X x =
      2 * ∑ y ∈ univ.filter (Bare G x), (bareDegree G y - 1) := by
  have hpart := Generalisation12.Luna.original_partition G x
  have hcard : (markedNbrs G x).card = 0 := by omega
  have hempty : markedNbrs G x = ∅ := card_eq_zero.mp hcard
  unfold rawSupply
  rw [hempty,sum_empty,add_zero]

theorem rawSupply_step (E : SpokeExtension G x z)
    (X : ∀ v, SharedRoot G v 13) (XF : ∀ v, SharedRoot E.F v 13)
    (pureG : G.degree x = bareDegree G x)
    (pureF : E.F.degree x = bareDegree E.F x) :
    rawSupply E.F XF x = rawSupply G X x + 2 * bareDegree G z := by
  rw [rawSupply_pure X pureG,rawSupply_pure XF pureF]
  have hzBareG : z ∉ univ.filter (Bare G x) := by
    intro h
    exact E.not_adj (mem_filter.mp h).2.1
  have hset : univ.filter (Bare E.F x) = insert z (univ.filter (Bare G x)) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    rw [E.bare_extend x y]
    constructor
    · rintro (h | ⟨_,hy_eq⟩ | ⟨hx_eq,_⟩)
      · exact Or.inr h
      · exact Or.inl hy_eq
      · exact (E.bare_new.1.ne hx_eq).elim
    · rintro (rfl | h)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inl h
  have hsum : (∑ y ∈ univ.filter (Bare E.F x), (bareDegree E.F y - 1)) =
      (∑ y ∈ univ.filter (Bare G x), (bareDegree G y - 1)) + bareDegree G z := by
    rw [hset,sum_insert hzBareG,E.bareDegree_right]
    have hzsub : bareDegree G z + 1 - 1 = bareDegree G z := by omega
    rw [hzsub]
    have hsame : ∀ y ∈ univ.filter (Bare G x),
        bareDegree E.F y = bareDegree G y := by
      intro y hy
      obtain ⟨_,hbare⟩ := mem_filter.mp hy
      have hyx : y ≠ x := by
        intro h
        subst h
        exact hbare.1.ne rfl
      have hyz : y ≠ z := by
        intro h
        subst h
        exact hzBareG (mem_filter.mpr ⟨mem_univ _,hbare⟩)
      exact E.bareDegree_other y hyx hyz
    have hsumEq : (∑ y ∈ univ.filter (Bare G x), (bareDegree E.F y - 1)) =
        ∑ y ∈ univ.filter (Bare G x), (bareDegree G y - 1) :=
      sum_congr rfl fun y hy => by rw [hsame y hy]
    rw [hsumEq]
    exact Nat.add_comm _ _
  rw [hsum,Nat.mul_add]

private theorem no_adj_step (E : SpokeExtension G x z) {a b : Fin 67}
    (hax : a ≠ x) (haz : a ≠ z) (hn : ¬ G.Adj a b) : ¬ E.F.Adj a b := by
  intro h
  rcases (E.extend a b).mp h with hg | ⟨hxa,_⟩ | ⟨hza,_⟩
  · exact hn hg
  · exact hax hxa
  · exact haz hza

theorem rawSupply_ge_124_of_three_independent (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (X : ∀ v, SharedRoot G v 13)
    {z1 z2 z3 : Fin 67}
    (hm1 : missedHeavy G x z1) (hm2 : missedHeavy G x z2) (hm3 : missedHeavy G x z3)
    (hb1 : bareDegree G z1 = 11) (hb2 : bareDegree G z2 = 11) (hb3 : bareDegree G z3 = 11)
    (hne12 : z1 ≠ z2) (hne13 : z1 ≠ z3) (hne23 : z2 ≠ z3)
    (hno12 : ¬ G.Adj z1 z2) (hno13 : ¬ G.Adj z1 z3) (hno23 : ¬ G.Adj z2 z3) :
    124 ≤ rawSupply G X x := by
  have hx1 : z1 ≠ x := (mem_filter.mp hm1.1).2.1
  have hx2 : z2 ≠ x := (mem_filter.mp hm2.1).2.1
  have hx3 : z3 ≠ x := (mem_filter.mp hm3.1).2.1
  let E1 := spokeExtension h4 cap pure hm1.1 hm1.2.2
  let X1 : ∀ v, SharedRoot E1.F v 13 := fun v =>
    Classical.choice (Generalisation12.Luna.shared_root_exists E1.F v 13 E1.h4 E1.cap)
  have raw1 := rawSupply_step E1 X X1 pure E1.pure
  have hb1' : 2 * bareDegree G z1 = 22 := by rw [hb1]
  have hm2F1 := E1.missed_other hm2 hx2 hne12.symm hno12
  have hm3F1 := E1.missed_other hm3 hx3 hne13.symm hno13
  let E2 := spokeExtension E1.h4 E1.cap E1.pure hm2F1.1 hm2F1.2.2
  let X2 : ∀ v, SharedRoot E2.F v 13 := fun v =>
    Classical.choice (Generalisation12.Luna.shared_root_exists E2.F v 13 E2.h4 E2.cap)
  have raw2 := rawSupply_step E2 X1 X2 E1.pure E2.pure
  have hbF1z2 : bareDegree E1.F z2 = 11 := by
    rw [E1.bareDegree_other z2 hx2 hne12.symm,hb2]
  have hb2' : 2 * bareDegree E1.F z2 = 22 := by rw [hbF1z2]
  have hm3F2 : missedHeavy E2.F x z3 := by
    have hnF1 : ¬ E1.F.Adj z2 z3 :=
      no_adj_step E1 hx2 hne12.symm hno23
    exact E2.missed_other hm3F1 hx3 hne23.symm hnF1
  let E3 := spokeExtension E2.h4 E2.cap E2.pure hm3F2.1 hm3F2.2.2
  let X3 : ∀ v, SharedRoot E3.F v 13 := fun v =>
    Classical.choice (Generalisation12.Luna.shared_root_exists E3.F v 13 E3.h4 E3.cap)
  have raw3 := rawSupply_step E3 X2 X3 E2.pure E3.pure
  have hbF2z3 : bareDegree E2.F z3 = 11 := by
    rw [E2.bareDegree_other z3 hx3 hne23.symm]
    rw [E1.bareDegree_other z3 hx3 hne13.symm,hb3]
  have hb3' : 2 * bareDegree E2.F z3 = 22 := by rw [hbF2z3]
  have d3 : E3.F.degree x = 13 := by
    rw [E3.deg,E2.deg,E1.deg,d]
  have b3 : 9 ≤ bareDegree E3.F x := by
    rw [← E3.pure,d3]
    omega
  have supply3 : 190 ≤ rawSupply E3.F X3 x :=
    Double.supply E3.F X3 E3.h4 E3.cap x d3 b3
  omega

theorem missedHeavy_degree_le_twelve (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) {z : Fin 67}
    (hz : missedHeavy G x z) : G.degree z ≤ 12 := by
  obtain ⟨hout,_,none⟩ := hz
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hout
  obtain ⟨F,hF,safe,keep,new,adj⟩ :=
    add_bare_edge_with_adjacencies h4 zx.symm xz none
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have room : G.degree z + 1 ≤ 13 := by
    have dz : F.degree z ≤ 13 := by
      simpa using capF _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF z)
    have eq : F.neighborFinset z = insert x (G.neighborFinset z) := by
      ext u
      simp [adj,zx,or_comm]
    rw [← F.card_neighborFinset_eq_degree,eq,card_insert_of_notMem
      (fun h => xz ((G.mem_neighborFinset _ _).mp h).symm),G.card_neighborFinset_eq_degree] at dz
    exact dz
  omega

theorem missedHeavy_pure (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) {z : Fin 67}
    (hz : missedHeavy G x z) : G.degree z = bareDegree G z := by
  have hdeg := missedHeavy_degree_le_twelve h4 cap hz
  have hi := hz.2.1
  have hpart := Generalisation12.Luna.original_partition G z
  have hne1 := Generalisation12.Luna.marked_original_ne_one G z
  have hzero : (markedNbrs G z).card = 0 := by
    by_contra hc
    have h2 : 2 ≤ (markedNbrs G z).card := by omega
    omega
  omega

noncomputable def missedSet (G : SimpleGraph (Fin 67)) (x : Fin 67) : Finset (Fin 67) :=
  univ.filter (missedHeavy G x)

theorem missed_triangleFree (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) :
    TriangleFree G (missedSet G x) := by
  rintro a ha b hb c hc tri
  have hma : missedHeavy G x a := (mem_filter.mp ha).2
  have hpa := missedHeavy_pure h4 cap hma
  have hpart := Generalisation12.Luna.original_partition G a
  have hcard : (markedNbrs G a).card = 0 := by omega
  have hempty : markedNbrs G a = ∅ := card_eq_zero.mp hcard
  have notbare : ¬ Bare G a b := by
    intro hbare
    exact hbare.2 ⟨c,tri.2.1.symm,tri.2.2.symm⟩
  have hmem : b ∈ markedNbrs G a :=
    mem_filter.mpr ⟨mem_univ _,tri.1,notbare⟩
  rw [hempty] at hmem
  exact notMem_empty b hmem

theorem missed_indep_card_le_three (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    {I : Finset (Fin 67)} (sub : I ⊆ missedSet G x)
    (ind : G.IsIndepSet I) : I.card ≤ 3 := by
  by_contra hle
  have hI4 : 4 ≤ I.card := by omega
  obtain ⟨J,hJI,hJ4⟩ := exists_subset_card_eq hI4
  have indJ : G.IsIndepSet J := by
    intro a ha b hb ne e
    exact ind (hJI ha) (hJI hb) ne e
  have hmJ {z : Fin 67} (hz : z ∈ J) : missedHeavy G x z :=
    (mem_filter.mp (sub (hJI hz))).2
  obtain ⟨z1,hz1⟩ := card_pos.mp (show 0 < J.card by omega)
  let K1 := J.erase z1
  have hK1card : K1.card = 3 := by
    rw [card_erase_of_mem hz1,hJ4]
  obtain ⟨z2,hz2⟩ := card_pos.mp (show 0 < K1.card by omega)
  let K2 := K1.erase z2
  have hK2card : K2.card = 2 := by
    rw [card_erase_of_mem hz2,hK1card]
  obtain ⟨z3,hz3⟩ := card_pos.mp (show 0 < K2.card by omega)
  let K3 := K2.erase z3
  have hK3card : K3.card = 1 := by
    rw [card_erase_of_mem hz3,hK2card]
  obtain ⟨z4,hz4eq⟩ := card_eq_one.mp hK3card
  have hz2K1 := (mem_erase.mp hz2).2
  have hz2J : z2 ∈ J := mem_of_mem_erase hz2
  have hne21 : z2 ≠ z1 := (mem_erase.mp hz2).1
  have hz3K2 := (mem_erase.mp hz3).2
  have hz3K1 : z3 ∈ K1 := mem_of_mem_erase hz3
  have hz3J : z3 ∈ J := mem_of_mem_erase hz3K1
  have hne32 : z3 ≠ z2 := (mem_erase.mp hz3).1
  have hne31 : z3 ≠ z1 := (mem_erase.mp hz3K1).1
  have hz4K3 : z4 ∈ K3 := by rw [hz4eq]; exact mem_singleton_self z4
  have hz4K2 := (mem_erase.mp hz4K3).2
  have hz4K1 : z4 ∈ K1 := mem_of_mem_erase hz4K2
  have hz4J : z4 ∈ J := mem_of_mem_erase hz4K1
  have hne43 : z4 ≠ z3 := (mem_erase.mp hz4K3).1
  have hne42 : z4 ≠ z2 := (mem_erase.mp hz4K2).1
  have hne41 : z4 ≠ z1 := (mem_erase.mp hz4K1).1
  have hm1 := hmJ hz1
  have hm2 := hmJ hz2J
  have hm3 := hmJ hz3J
  have hm4 := hmJ hz4J
  have hno12 : ¬ G.Adj z1 z2 := indJ hz1 hz2J hne21.symm
  have hno13 : ¬ G.Adj z1 z3 := indJ hz1 hz3J hne31.symm
  have hno14 : ¬ G.Adj z1 z4 := indJ hz1 hz4J hne41.symm
  have hno23 : ¬ G.Adj z2 z3 := indJ hz2J hz3J hne32.symm
  have hno24 : ¬ G.Adj z2 z4 := indJ hz2J hz4J hne42.symm
  have hno34 : ¬ G.Adj z3 z4 := indJ hz3J hz4J hne43.symm
  have hx1 : z1 ≠ x := (mem_filter.mp hm1.1).2.1
  have hx2 : z2 ≠ x := (mem_filter.mp hm2.1).2.1
  have hx3 : z3 ≠ x := (mem_filter.mp hm3.1).2.1
  have hx4 : z4 ≠ x := (mem_filter.mp hm4.1).2.1
  let E1 := spokeExtension h4 cap pure hm1.1 hm1.2.2
  have hm2F1 := E1.missed_other hm2 hx2 hne21 hno12
  have hm3F1 := E1.missed_other hm3 hx3 hne31 hno13
  have hm4F1 := E1.missed_other hm4 hx4 hne41 hno14
  let E2 := spokeExtension E1.h4 E1.cap E1.pure hm2F1.1 hm2F1.2.2
  have hn23F1 : ¬ E1.F.Adj z2 z3 :=
    no_adj_step E1 hx2 hne21 hno23
  have hn24F1 : ¬ E1.F.Adj z2 z4 :=
    no_adj_step E1 hx2 hne21 hno24
  have hm3F2 := E2.missed_other hm3F1 hx3 hne32 hn23F1
  have hm4F2 := E2.missed_other hm4F1 hx4 hne42 hn24F1
  let E3 := spokeExtension E2.h4 E2.cap E2.pure hm3F2.1 hm3F2.2.2
  have hn34F2 : ¬ E2.F.Adj z3 z4 := by
    intro h
    have h1 : ¬ E1.F.Adj z3 z4 := no_adj_step E1 hx3 hne31 hno34
    rcases (E2.extend z3 z4).mp h with hg | ⟨hxa,_⟩ | ⟨hza,_⟩
    · exact h1 hg
    · exact hx3 hxa
    · exact hne32 hza
  have hm4F3 := E3.missed_other hm4F2 hx4 hne43 hn34F2
  let E4 := spokeExtension E3.h4 E3.cap E3.pure hm4F3.1 hm4F3.2.2
  have d4 : E4.F.degree x = 14 := by
    rw [E4.deg,E3.deg,E2.deg,E1.deg,d]
  have capdeg : E4.F.degree x ≤ 13 := by
    simpa using E4.cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood E4.F E4.h4 x)
  omega

theorem six_missed_independent_triple (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    {R : Finset (Fin 67)} (sub : R ⊆ missedSet G x) (six : 6 ≤ R.card) :
    ∃ T ⊆ R, G.IsIndepSet T ∧ T.card = 3 := by
  have freeR : TriangleFree G R := by
    intro a ha b hb c hc tri
    exact missed_triangleFree (G:=G) (x:=x) h4 cap a (sub ha) b (sub hb) c (sub hc) tri
  obtain ⟨T,hTR,indT,hT3⟩ :=
    PureAnchor.Ten.free_triple (G:=G) (R:=R) freeR six
  have hle := missed_indep_card_le_three (x:=x) h4 cap pure d
    (hTR.trans sub) indT
  exact ⟨T,hTR,indT,by omega⟩

theorem clipped126_of_missed_outsider (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    {z : Fin 67} (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    126 ≤ contactTotal G x + clipSlack G x := by
  unfold contactTotal
  exact Frontier.Transfer.clipped10_of_missing h4 cap pure d hz none

/-- The weighted raw inequality and the missing-outsider clipped floor hold
jointly at the same root. -/
theorem ten_joint_missed_bounds (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (hm : ∃ z, missedHeavy G x z) :
    (124 ≤ contactTotal G x + 2 * missedEleven G x +
        4 * missedTwelve G x) ∧
      (126 ≤ contactTotal G x + clipSlack G x) := by
  constructor
  · exact Frontier.Debit.ten_missed_weighted h4 cap pure d
  · obtain ⟨z,hz⟩ := hm
    exact clipped126_of_missed_outsider h4 cap pure d hz.1 hz.2.2

/-- Coupled raw debit cost when a missing outsider may supply two extra
clipped units.  If a clipped improvement is already active, the baseline
branch flag disables this second use of the same clipped gain. -/
def coupledDebitCost (rawPrice clippedPrice weightedDebit : Nat)
    (clippedImprovementUsed : Bool) : Int :=
  if clippedImprovementUsed then (rawPrice * weightedDebit : Int)
  else max 0 ((rawPrice * weightedDebit : Int) - 2 * (clippedPrice : Int))

theorem coupledDebitCost_nonneg (rawPrice clippedPrice weightedDebit : Nat)
    (used : Bool) : 0 ≤ coupledDebitCost rawPrice clippedPrice weightedDebit used := by
  unfold coupledDebitCost
  split
  · exact Int.natCast_nonneg _
  · exact le_max_left _ _

end Erdos151.Order67.G11.Frontier

#print axioms Erdos151.Order67.G11.Frontier.Debit.weightedExternal_eq_counts
#print axioms Erdos151.Order67.G11.Frontier.Debit.ten_missed_weighted
#print axioms Erdos151.Order67.G11.Frontier.contact_ge_120_no_twelve
#print axioms Erdos151.Order67.G11.Frontier.debit_le_min_no_twelve
#print axioms Erdos151.Order67.G11.Frontier.rawSupply_pure
#print axioms Erdos151.Order67.G11.Frontier.rawSupply_step
#print axioms Erdos151.Order67.G11.Frontier.rawSupply_ge_124_of_three_independent
#print axioms Erdos151.Order67.G11.Frontier.missedHeavy_pure
#print axioms Erdos151.Order67.G11.Frontier.missed_triangleFree
#print axioms Erdos151.Order67.G11.Frontier.missed_indep_card_le_three
#print axioms Erdos151.Order67.G11.Frontier.six_missed_independent_triple
#print axioms Erdos151.Order67.G11.Frontier.clipped126_of_missed_outsider
#print axioms Erdos151.Order67.G11.Frontier.ten_joint_missed_bounds
#print axioms Erdos151.Order67.G11.Frontier.coupledDebitCost_nonneg
