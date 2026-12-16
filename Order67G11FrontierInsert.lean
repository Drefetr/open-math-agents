import Order67G11TenRootFinish
import Order67G11BandPoint
import Order67G11PureTwelve
import Order67G11CoreCharge

/-! Track just those heavy outsiders which have no ordinary contact.
Inserting a spoke to such a vertex removes its four-unit credit.
No completion or global bound on the number of heavy vertices is used. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

variable {G F : SimpleGraph (Fin 67)} {x z : Fin 67}

def missedHeavy (G : SimpleGraph (Fin 67)) (x z : Fin 67) : Prop :=
  z ∈ outsiderSet G x ∧ 11 ≤ bareDegree G z ∧ ¬ ∃ y, G.Adj x y ∧ G.Adj z y

def bad (G : SimpleGraph (Fin 67)) (x z : Fin 67) : Prop :=
  G.degree x = bareDegree G x ∧ G.degree x = 10 ∧ missedHeavy G x z

noncomputable def missedEleven (G : SimpleGraph (Fin 67)) (x : Fin 67) : Nat :=
  (univ.filter fun z => missedHeavy G x z ∧ bareDegree G z = 11).card

noncomputable def missedTwelve (G : SimpleGraph (Fin 67)) (x : Fin 67) : Nat :=
  (univ.filter fun z => missedHeavy G x z ∧ bareDegree G z = 12).card

theorem missedHeavy_bare_le_twelve (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) {x z : Fin 67} (hz : missedHeavy G x z) :
    bareDegree G z ≤ 12 := by
  obtain ⟨hout,_,none⟩ := hz
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hout
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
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
  have := Generalisation12.Luna.original_partition G z
  omega

namespace Debit
noncomputable def external (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  univ.filter (missedHeavy G x)

noncomputable def account (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 4*(external G x).card

noncomputable def weight (G : SimpleGraph (Fin 67)) (x z : Fin 67) : Nat :=
  if missedHeavy G x z then 2 * (bareDegree G z - 10) else 0

noncomputable def weightedExternal (G : SimpleGraph (Fin 67)) (x : Fin 67) : Nat :=
  ∑ z, weight G x z

noncomputable def weightedAccount (G : SimpleGraph (Fin 67)) (x : Fin 67) : Nat :=
  (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + weightedExternal G x

private theorem transfer
    (out : outsiderSet F x ⊆ outsiderSet G x)
    (back : ∀ v ∈ outsiderSet F x, ∀ a, Bare F v a → Bare G v a)
    (nbr : F.neighborFinset x = insert z (G.neighborFinset x))
    (pure : F.degree x = bareDegree F x) :
    (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z := by
  have point (v) (hv : v ∈ outsiderSet F x) :
      contactLambda2 F x v ≤ contactLambda2 G x v + (if Bare G z v then 2 else 0) := by
    have bound : ((G.neighborFinset x).filter (Bare F v)).card ≤ contactB G x v := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,back v hv a (mem_filter.mp ha).2⟩
    rw [Ten.pure_cost pure]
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
  have total := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm] at total
  exact total.trans (Nat.add_le_add (sum_le_sum_of_subset out)
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ _)))))

theorem insert_spoke (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧ (∀ U, Safe F U → U.card ≤ 13) ∧
      F.degree x = bareDegree F x ∧ F.degree x = G.degree x + 1 ∧
      account F x ≤ account G x + min 20 (2 * bareDegree G z) := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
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
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => keep _ _ (spoke pure h))
  refine ⟨F,hF,capF,fp,deg,?_⟩
  have room : bareDegree G z ≤ 12 := by
    have le : G.degree z + 1 ≤ 13 := by
      have dz : F.degree z ≤ 13 := by
        simpa using capF _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF z)
      have eq : F.neighborFinset z = insert x (G.neighborFinset z) := by
        ext u
        simp [adj,zx,or_comm]
      rw [← F.card_neighborFinset_eq_degree,eq,card_insert_of_notMem
        (fun h => xz ((G.mem_neighborFinset _ _).mp h).symm),G.card_neighborFinset_eq_degree] at dz
      exact dz
    have := Generalisation12.Luna.original_partition G z
    omega
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have gone : z ∉ outsiderSet F x := fun h => (mem_filter.mp h).2.2 new.1
  have back (v) (hv : v ∈ outsiderSet F x) (a) (e : Bare F v a) : Bare G v a := by
    have vx := (mem_filter.mp hv).2.1
    have vz : v ≠ z := by rintro rfl; exact gone hv
    have old := (adj v a).mp e.1
    refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
    rintro ⟨w,p,q⟩
    exact e.2 ⟨w,sub p,sub q⟩
  have left : external F x ⊆ external G x := by
    intro v hv
    obtain ⟨mem,vo,hi,miss⟩ := mem_filter.mp hv
    have le : bareDegree F v ≤ bareDegree G v := by
      apply card_le_card
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,back v vo u (mem_filter.mp hu).2⟩
    refine mem_filter.mpr ⟨mem,out vo,hi.trans le,?_⟩
    rintro ⟨u,xu,vu⟩
    exact miss ⟨u,sub xu,sub vu⟩
  have pay := transfer out back nbr fp
  unfold account
  have := card_le_card left
  by_cases high : 11 ≤ bareDegree G z
  · have lt : (external F x).card < (external G x).card := by
      apply card_lt_card
      refine ⟨left,fun rev => gone (mem_filter.mp (rev ?_)).2.1⟩
      exact mem_filter.mpr ⟨mem_univ _,hz,high,none⟩
    omega
  omega

private theorem twelve_dominated (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12)
    (dom : ∀ z ∈ outsiderSet G x, ∃ y, G.Adj x y ∧ G.Adj z y) :
    164 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have defect : 2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 2 := by
    have count := card_Z_twelve h4 pure cap d
    by_cases three : (Z G x).card = 3
    · have := twelve_three h4 pure cap d three
      omega
    by_contra! small
    have two : (Z G x).card = 2 := by omega
    have member (z) (hz : z ∈ Z G x) : ∃ y ∈ S G x, z ∈ J G x y := by
      obtain ⟨y,xy,zy⟩ := dom z (mem_filter.mp hz).1
      exact ⟨y,(G.mem_neighborFinset _ _).mpr xy,mem_filter.mpr ⟨hz,zy.symm⟩⟩
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
    have := two_supported h4 pure cap ne (member a (by simp [eq])) (member b (by simp [eq]))
    omega
  have num : (outsiderSet G x).card = 54 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 24 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 24 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have := lambda_lower G x
  omega

private theorem twelve_step (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12)
    (hz : z ∈ outsiderSet G x) (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    166 ≤ account G x := by
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke h4 cap pure hz none
  have lb := strongContactFloor_le_lambdaSum F x hF capF
  rw [cover_outsiders_eq_outsiderSet,← fp,deg,d] at lb
  change 186 ≤ _ at lb
  unfold account at pay ⊢
  omega

private theorem twelve_account (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    164 ≤ account G x := by
  by_cases dom : ∀ z ∈ outsiderSet G x, ∃ y, G.Adj x y ∧ G.Adj z y
  · exact (twelve_dominated h4 cap pure d dom).trans (Nat.le_add_right _ _)
  obtain ⟨z,bad⟩ := not_forall.mp dom
  obtain ⟨hz,none⟩ := Classical.not_imp.mp bad
  exact le_trans (by decide : 164 ≤ 166) (twelve_step h4 cap pure d hz none)

theorem eleven_account (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) :
    144 ≤ account G x := by
  by_cases near : Ten.Near G x
  · have h := Ten.eleven_near h4 cap near pure d
    unfold account
    omega
  unfold Ten.Near at near
  obtain ⟨z,bad⟩ := not_forall.mp near
  obtain ⟨_,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨ne,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨no,none⟩ := Classical.not_imp.mp bad
  have hz : z ∈ outsiderSet G x := mem_filter.mpr ⟨mem_univ _,ne.symm,no⟩
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke h4 cap pure hz none
  have lower := twelve_account hF capF fp (by omega)
  omega

private theorem ten_step (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (hz : z ∈ outsiderSet G x) (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    124 ≤ account G x := by
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke h4 cap pure hz none
  have lower := eleven_account hF capF fp (by omega)
  omega

theorem ten_missed (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) +
      4 * (univ.filter (missedHeavy G x)).card := by
  by_cases all : ∀ v ∈ Z G x, ∃ y, G.Adj x y ∧ G.Adj v y
  · have pos (v) (hv : v ∈ Z G x) : 1 ≤ Ten.a G x v := by
      obtain ⟨y,xy,vy⟩ := all v hv
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,vy.symm⟩⟩
    exact (Ten.Root.contact_gain ⟨h4,cap,pure,d,pos⟩).trans (Nat.le_add_right _ _)
  push Not at all
  obtain ⟨v,hv,w⟩ := all
  exact ten_step h4 cap pure d (mem_filter.mp hv).1 (fun ⟨y,xy,vy⟩ => w y xy vy)

private theorem insert_spoke_weighted (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hz : z ∈ outsiderSet G x)
    (none : ¬ ∃ y, G.Adj x y ∧ G.Adj z y) :
    ∃ F : SimpleGraph (Fin 67), F.CliqueFree 4 ∧
      (∀ U, Safe F U → U.card ≤ 13) ∧
      F.degree x = bareDegree F x ∧ F.degree x = G.degree x + 1 ∧
      weightedAccount F x ≤ weightedAccount G x + 20 := by
  obtain ⟨_,zx,xz⟩ := mem_filter.mp hz
  obtain ⟨F,hF,safe,keep,new,adj⟩ := add_bare_edge_with_adjacencies h4 zx.symm xz none
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (U) (h : Safe F U) := cap U (safe U h)
  have nbr : F.neighborFinset x = insert z (G.neighborFinset x) := by
    ext u
    simp [adj,zx.symm,or_comm]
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
    exact (mem_insert.mp hu).elim (fun eq => eq.symm ▸ new) (fun h => keep _ _ (spoke pure h))
  refine ⟨F,hF,capF,fp,deg,?_⟩
  have out : outsiderSet F x ⊆ outsiderSet G x := by
    intro v hv
    obtain ⟨mem,vx,no⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,vx,fun e => no (sub e)⟩
  have gone : z ∉ outsiderSet F x := fun h => (mem_filter.mp h).2.2 new.1
  have back (v) (hv : v ∈ outsiderSet F x) (a) (e : Bare F v a) : Bare G v a := by
    have vx := (mem_filter.mp hv).2.1
    have vz : v ≠ z := by rintro rfl; exact gone hv
    have old := (adj v a).mp e.1
    refine ⟨old.resolve_right (fun h => h.elim (fun p => vx p.1) (fun p => vz p.1)),?_⟩
    rintro ⟨w,p,q⟩
    exact e.2 ⟨w,sub p,sub q⟩
  have pay := transfer out back nbr fp
  have mono (v) : weight F x v ≤ weight G x v := by
    unfold weight
    by_cases hm : missedHeavy F x v
    · have houtF := hm.1
      have hiF := hm.2.1
      have houtG := out houtF
      have bm : bareDegree F v ≤ bareDegree G v := by
        apply card_le_card
        intro u hu
        exact mem_filter.mpr ⟨mem_univ _,back v houtF u (mem_filter.mp hu).2⟩
      have hG : missedHeavy G x v := by
        refine ⟨houtG,?_,?_⟩
        · exact (show 11 ≤ bareDegree G v by omega)
        · rintro ⟨y,xy,vy⟩
          exact hm.2.2 ⟨y,sub xy,sub vy⟩
      simp only [hm,hG,if_true]
      omega
    · simp [hm]
  have ext_le : weightedExternal F x ≤ weightedExternal G x := by
    unfold weightedExternal
    exact sum_le_sum fun v _ => mono v
  by_cases heavy : missedHeavy G x z
  · have bG11 := heavy.2.1
    have bG12 := missedHeavy_bare_le_twelve h4 cap heavy
    have hFgone : weight F x z = 0 := by
      have hnot : ¬ missedHeavy F x z := fun h => gone h.1
      simp [weight,hnot]
    have hset : (univ : Finset (Fin 67)) = insert z (univ.erase z) := by ext u; simp
    have hsumG : weightedExternal G x =
        weight G x z + ∑ u ∈ univ.erase z, weight G x u := by
      unfold weightedExternal
      conv_lhs => rw [hset]
      rw [sum_insert (by simp)]
    have hsumF : weightedExternal F x =
        ∑ u ∈ univ.erase z, weight F x u := by
      unfold weightedExternal
      conv_lhs => rw [hset]
      rw [sum_insert (by simp),hFgone,zero_add]
    have hsum_le : (∑ u ∈ univ.erase z, weight F x u) ≤
        ∑ u ∈ univ.erase z, weight G x u :=
      sum_le_sum fun u _ => mono u
    have ext_add : weightedExternal F x + weight G x z ≤ weightedExternal G x := by
      omega
    have bweight : weight G x z = 2 * (bareDegree G z - 10) := by
      simp [weight,heavy]
    have hident : 2 * bareDegree G z = 20 + weight G x z := by
      rw [bweight]
      omega
    unfold weightedAccount
    omega
  · have b10 : bareDegree G z ≤ 10 := by
      by_contra! big
      exact heavy ⟨hz,by omega,none⟩
    have hpay : (∑ v ∈ outsiderSet F x, contactLambda2 F x v) ≤
        (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 2 * bareDegree G z := pay
    unfold weightedAccount
    omega

theorem weighted_twelve_account (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    164 ≤ weightedAccount G x := by
  by_cases dom : ∀ z ∈ outsiderSet G x, ∃ y, G.Adj x y ∧ G.Adj z y
  · have hc := twelve_dominated h4 cap pure d dom
    unfold weightedAccount
    omega
  obtain ⟨z,bad⟩ := not_forall.mp dom
  obtain ⟨hz,none⟩ := Classical.not_imp.mp bad
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke_weighted h4 cap pure hz none
  have lb := strongContactFloor_le_lambdaSum F x hF capF
  rw [cover_outsiders_eq_outsiderSet,← fp,deg,d] at lb
  change 186 ≤ _ at lb
  have lower : 186 ≤ weightedAccount F x := by
    unfold weightedAccount
    omega
  omega

theorem weighted_eleven_account (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) :
    144 ≤ weightedAccount G x := by
  by_cases near : Ten.Near G x
  · have h := Ten.eleven_near h4 cap near pure d
    unfold weightedAccount
    omega
  unfold Ten.Near at near
  obtain ⟨z,bad⟩ := not_forall.mp near
  obtain ⟨_,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨ne,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨no,none⟩ := Classical.not_imp.mp bad
  have hz : z ∈ outsiderSet G x := mem_filter.mpr ⟨mem_univ _,ne.symm,no⟩
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke_weighted h4 cap pure hz none
  have lower := weighted_twelve_account hF capF fp (by omega)
  omega

theorem weighted_ten_raw (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ weightedAccount G x := by
  by_cases all : ∀ v ∈ Z G x, ∃ y, G.Adj x y ∧ G.Adj v y
  · have pos (v) (hv : v ∈ Z G x) : 1 ≤ Ten.a G x v := by
      obtain ⟨y,xy,vy⟩ := all v hv
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,vy.symm⟩⟩
    have h := Ten.Root.contact_gain ⟨h4,cap,pure,d,pos⟩
    unfold weightedAccount
    omega
  push Not at all
  obtain ⟨v,hv,w⟩ := all
  obtain ⟨F,hF,capF,fp,deg,pay⟩ := insert_spoke_weighted h4 cap pure
    (mem_filter.mp hv).1 (fun ⟨y,xy,vy⟩ => w y xy vy)
  have lower := weighted_eleven_account hF capF fp (by omega)
  omega

theorem weightedExternal_eq_counts (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) :
    weightedExternal G x = 2 * missedEleven G x + 4 * missedTwelve G x := by
  have hle : ∀ z, missedHeavy G x z → bareDegree G z ≤ 12 :=
    fun z hz => missedHeavy_bare_le_twelve h4 cap hz
  have term (z : Fin 67) :
      weight G x z =
        (if missedHeavy G x z ∧ bareDegree G z = 11 then 2 else 0) +
        (if missedHeavy G x z ∧ bareDegree G z = 12 then 4 else 0) := by
    unfold weight
    by_cases hm : missedHeavy G x z
    · have hi := hm.2.1
      have hup := hle z hm
      have hb : bareDegree G z = 11 ∨ bareDegree G z = 12 := by omega
      rcases hb with hb | hb <;> simp [hm,hb]
    · simp [hm]
  calc
    weightedExternal G x = ∑ z, weight G x z := rfl
    _ = ∑ z, ((if missedHeavy G x z ∧ bareDegree G z = 11 then 2 else 0) +
          (if missedHeavy G x z ∧ bareDegree G z = 12 then 4 else 0)) :=
        sum_congr rfl fun z _ => term z
    _ = (∑ z, if missedHeavy G x z ∧ bareDegree G z = 11 then 2 else 0) +
          (∑ z, if missedHeavy G x z ∧ bareDegree G z = 12 then 4 else 0) :=
        sum_add_distrib
    _ = 2 * missedEleven G x + 4 * missedTwelve G x := by
        unfold missedEleven missedTwelve
        simp only [← sum_filter,sum_const,smul_eq_mul]
        omega

theorem ten_missed_weighted (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) +
      2 * missedEleven G x + 4 * missedTwelve G x := by
  have base := weighted_ten_raw h4 cap pure d
  have sumeq := weightedExternal_eq_counts (G:=G) (x:=x) h4 cap
  unfold weightedAccount at base
  rw [sumeq] at base
  omega

theorem credit (pure : G.degree x = bareDegree G x) :
    4 * (univ.filter (missedHeavy G x)).card ≤ clipSlack G x := by
  have sub : univ.filter (missedHeavy G x) ⊆ outsiderSet G x ∩ highSet G := by
    intro v hv
    obtain ⟨mem,vo,hi,_⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨vo,mem_filter.mpr ⟨mem,by omega⟩⟩
  unfold clipSlack
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro v hv
  obtain ⟨_,_,_,miss⟩ := mem_filter.mp hv
  have zero : contactB G x v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨xu,vu⟩ := mem_filter.mp hu
    exact miss ⟨u,(G.mem_neighborFinset _ _).mp xu,vu.1⟩
  rw [Ten.pure_cost pure,zero]
  decide

end Debit

theorem ten_debit (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) +
      4 * (univ.filter (bad G x)).card := by
  have eq : bad G x = missedHeavy G x := by
    funext z
    simp only [bad,pure,pure.symm.trans d,true_and]
  rw [eq]
  exact Debit.ten_missed h4 cap pure d

theorem ten_clip (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x :=
  (Debit.ten_missed h4 cap pure d).trans (Nat.add_le_add_left (Debit.credit pure) _)

theorem bad_heavy (h : bad G x z) : 11 ≤ bareDegree G z := h.2.2.2.1

theorem bad_subset (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    univ.filter (bad G x) ⊆ Band.heavySet G :=
  fun _ hv => mem_filter.mpr ⟨mem_univ _,bad_heavy (mem_filter.mp hv).2⟩

theorem ten_one (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (one : (Band.heavySet G).card ≤ 1) :
    120 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
  have h := ten_debit h4 cap pure d
  have := (card_le_card (bad_subset G x)).trans one
  omega

theorem ten_none (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (zero : (Band.heavySet G).card = 0) :
    124 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v := by
  have h := ten_debit h4 cap pure d
  have := (card_le_card (bad_subset G x)).trans zero.le
  omega

#print axioms ten_debit
#print axioms ten_clip
#print axioms ten_one
#print axioms ten_none
end Erdos151.Order67.G11.Frontier
