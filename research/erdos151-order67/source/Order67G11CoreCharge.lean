import Order67G11StrongContact
import Order67Generalisation12ChargeGeneral
import Order67Generalisation13RootInsertion
import Order67PrivateGroups

/-! A sharper clipped contact bound for every root at safe cap at most thirteen.
A dominating neighbourhood pays for private outsiders from its own contacts.
At other roots insert bare edges one at a time and transfer the estimate back. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

/- The stronger pool allowance increases by at least 2(s+1) on undoing
a bare insertion. This compensates for the new neighbour and the
change in the number of outsiders. -/
section Budget

private theorem fold_max_bound (xs : List Nat) (a u : Nat) :
    xs.foldl max a ≤ u ↔ a ≤ u ∧ ∀ x ∈ xs, x ≤ u := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,and_assoc]

theorem strongPoolBudget_le_iff (s d b u : Nat) :
    strongPoolBudget s d b ≤ u ↔ ∀ a, a ≤ s-d → strongPoolTerm s d b a ≤ u := by
  simp [strongPoolBudget,fold_max_bound]

theorem strongPoolTerm_le {s d b a : Nat} (ha : a ≤ s-d) :
    strongPoolTerm s d b a ≤ strongPoolBudget s d b :=
  (strongPoolBudget_le_iff _ _ _ _).mp le_rfl a ha

/-- With three or more places left after selection, either the full
selection at the old root, or a selection of the same size as at the
new root, absorbs the possible extra contacts. -/
private theorem private_allowance (j h a : Nat) (h₃ : 3 ≤ j) (h₁₃ : j ≤ 13) :
    h * privateCap j + 4*a + 2 ≤ 2*(h+a+j)*j ∨
      h * privateCap j + 2*h + 2*a + 4*j + 2 ≤ h * privateCap (j+1) := by
  interval_cases j <;> norm_num [privateCap] <;> omega

private theorem strongPoolTerm_step {s d b a : Nat} (hs : s ≤ 13)
    (hd : d < s) (hb : b ≤ d) (ha : a ≤ s-(d+1)) :
    strongPoolTerm s (d+1) (b+1) a + 2*(s+1) ≤ strongPoolBudget s d b := by
  let j := s-d-a
  have pos : 1 ≤ j := by omega
  have size : s = b + (d-b) + a + j := by omega
  unfold strongPoolTerm
  rw [show s+1-(d+1)-a = j by omega,show d+1-(b+1)=d-b by omega]
  by_cases small : j ≤ 2
  · refine le_trans ?_ (strongPoolTerm_le (a := a+1) (by omega))
    unfold strongPoolTerm
    rw [show s+1-d-(a+1) = j by omega]
    interval_cases j <;> norm_num <;> nlinarith
  rcases private_allowance j (d-b) a (by omega) (by omega) with h | h
  · refine le_trans ?_ (strongPoolTerm_le (a := s-d) le_rfl)
    unfold strongPoolTerm
    rw [show s+1-d-(s-d)=1 by omega,show s-d=a+j by omega]
    simp only [if_neg (show j ≠ 1 by omega),if_true,show privateCap 1 = 2 by rfl]
    rw [size] at *
    nlinarith only [h]
  · refine le_trans ?_ (strongPoolTerm_le (a := a) (by omega))
    unfold strongPoolTerm
    rw [show s+1-d-a=j+1 by omega]
    simp only [if_neg (show j ≠ 1 by omega),if_neg (show j+1 ≠ 1 by omega)]
    rw [size] at *
    nlinarith only [h]

theorem strongPoolBudget_step {s d b : Nat} (hs : s ≤ 13)
    (hd : d < s) (hb : b ≤ d) :
    strongPoolBudget s (d+1) (b+1) + 2*(s+1) ≤ strongPoolBudget s d b := by
  have start := strongPoolTerm_step hs hd hb (a := 0) (Nat.zero_le _)
  have bound : strongPoolBudget s (d+1) (b+1) ≤ strongPoolBudget s d b - 2*(s+1) := by
    apply (strongPoolBudget_le_iff _ _ _ _).mpr
    intro a ha
    have := strongPoolTerm_step hs hd hb ha
    omega
  omega

#print axioms strongPoolBudget_step
end Budget

/- Sharper accounting for the private neighbours of an anchor.
If an anchor has two private neighbours, they form a triangle with it.
At saturation each such neighbour must share a contact in the original
neighbourhood with the anchor. K₄-freeness makes the contacts distinct. -/

section PrivateContacts

variable {n s : Nat} {G : SimpleGraph (Fin n)} {v a x : Fin n} {A : Finset (Fin n)}

private theorem private_common
    (cap : ∀ T, Safe G T → T.card ≤ s) (safe : Safe G (G.neighborFinset v))
    (sub : A ⊆ addableSet G v) (ind : G.IsIndepSet A)
    (sat : A.card + G.degree v = s) (ha : a ∈ A)
    (hx : x ∈ privateFiber G (addableSet G v) A a) (mark : ¬Bare G x a) :
    ∃ y ∈ G.neighborFinset v, G.Adj a y ∧ G.Adj x y := by
  let S := G.neighborFinset v
  have dis := (disjoint_neighbor_coverOutsiders G v).mono_right
    (sub.trans (addableSet_subset_coverOutsiders G v))
  have union : Safe G (S ∪ A) := independent_addable_union safe ind
    (fun _ hz => (mem_filter.mp (sub hz)).2)
  have xr := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have add : Safe G (insert x S) := (mem_filter.mp xr).2
  obtain ⟨notA,_,other⟩ := private_fiber_unique_anchor ha hx
  have out : x ∉ S ∪ A := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_coverOutsiders.mp (mem_filter.mp xr).1).2 ((G.mem_neighborFinset _ _).mp h)
    · exact notA h
  have onlyA (y : Fin n) (hy : y ∈ A) (xy : G.Adj x y) : y = a := by
    by_contra ne
    exact other _ (mem_erase.mpr ⟨ne,hy⟩) xy.symm
  by_contra! miss
  have good : Safe G (insert x (S ∪ A)) := by
    apply safe_insert union
    · intro y hy bare
      rcases mem_union.mp hy with hy|hy
      · exact add.2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) bare
      · exact mark ((onlyA y hy bare.1) ▸ bare)
    · rintro y hy z hz ⟨xy,xz,yz⟩
      rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
      · exact add.1 x (mem_insert_self _ _) y (mem_insert_of_mem hy) z
          (mem_insert_of_mem hz) ⟨xy,xz,yz⟩
      · exact miss y hy ((onlyA z hz xz) ▸ yz.symm) xy
      · exact miss z hz ((onlyA y hy xy) ▸ yz) xz
      · exact ind hy hz yz.ne yz
  have := cap _ good
  rw [card_insert_of_notMem out,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at this
  omega

theorem private_card_strong (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s) (sub : A ⊆ addableSet G v)
    (ind : G.IsIndepSet A) (mx : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card)
    (dom : ∀ x ∈ coverOutsiders G v, ∃ y, G.Adj v y ∧ G.Adj x y)
    (ha : a ∈ A) :
    (privateFiber G (addableSet G v) A a).card ≤
      ((G.neighborFinset v).filter (G.Adj a)).card +
        (if A.card + G.degree v = s then 0 else 1) := by
  have upper := private_fiber_card_le_two h4 ind sub mx ha
  have pos : 1 ≤ ((G.neighborFinset v).filter (G.Adj a)).card := by
    obtain ⟨y,vy,ay⟩ := dom a (mem_filter.mp (sub ha)).1
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,ay⟩⟩
  split
  next sat =>
    by_cases two : (privateFiber G (addableSet G v) A a).card = 2
    · obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
      have hx : x ∈ privateFiber G (addableSet G v) A a := by rw [eq]; simp
      have hy : y ∈ privateFiber G (addableSet G v) A a := by rw [eq]; simp
      have ax := (private_fiber_unique_anchor ha hx).2.1
      have ay := (private_fiber_unique_anchor ha hy).2.1
      have xy := private_fiber_pair_adj ind sub mx ha hx hy ne
      have safe := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
      obtain ⟨p,hp,ap,xp⟩ := private_common cap safe sub ind sat ha hx
        (fun b => b.2 ⟨y,xy.symm,ay.symm⟩)
      obtain ⟨q,hq,aq,yq⟩ := private_common cap safe sub ind sat ha hy
        (fun b => b.2 ⟨x,xy,ax.symm⟩)
      have pq : p ≠ q := by
        rintro rfl
        have tri := G.is3Clique_triple_iff.mpr ⟨ax,ay,xy⟩
        apply h4 _ (tri.insert (a := p) ?_)
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ap.symm
        · exact xp.symm
        · exact yq.symm
      have pair : ({p,q} : Finset (Fin n)) ⊆ (G.neighborFinset v).filter (G.Adj a) := by
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact mem_filter.mpr ⟨hp,ap⟩
        · exact (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨hq,aq⟩
      simpa [pq,two] using card_le_card pair
    · omega
  next => omega

#print axioms private_card_strong
end PrivateContacts

/- For a dominating root, charge the addable pool and the outsiders
meeting its selected independent set before counting repair groups. -/

section Pool

variable {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n} {A : Finset (Fin n)}

theorem strong_meeting_bound (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s) (sub : A ⊆ addableSet G v)
    (ind : G.IsIndepSet A) (mx : ∀ J ⊆ addableSet G v, G.IsIndepSet J → J.card ≤ A.card)
    (dom : ∀ x ∈ coverOutsiders G v, ∃ y, G.Adj v y ∧ G.Adj x y) :
    2 * (addableSet G v).card + (meetA G v A).card ≤
      (s + 2 + (if A.card + G.degree v = s then 0 else 1)) * A.card := by
  let R := addableSet G v
  let D := R \ A
  let penalty := if A.card + G.degree v = s then 0 else 1
  let f (x : Fin n) := (A.filter fun a => G.Adj a x).card
  let pay (x a : Fin n) :=
    (if G.Adj a x then 1 else 0) + (if G.Adj a x ∧ f x = 1 then 1 else 0)
  have row (x : Fin n) (hx : x ∈ D) : 2 ≤ ∑ a ∈ A,pay x a := by
    have pos : 0 < f x := by
      by_contra! z
      have miss (a : Fin n) (ha : a ∈ A) : ¬ G.Adj x a := fun e =>
        Nat.not_lt_of_le z (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e.symm⟩⟩)
      have h := mx (insert x A) (insert_subset (mem_sdiff.mp hx).1 sub)
        (indep_insert_misses ind miss)
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2] at h
      omega
    dsimp only [pay]
    rw [sum_add_distrib,← card_filter,← card_filter]
    by_cases one : f x = 1
    · simp only [one,and_true]
      dsimp only [f] at one
      omega
    · change 2 ≤ f x + _
      omega
  have col (a : Fin n) (ha : a ∈ A) :
      (∑ x ∈ D,pay x a) ≤ (R.filter (G.Adj a)).card +
        ((G.neighborFinset v).filter (G.Adj a)).card + penalty := by
    dsimp only [pay]
    rw [sum_add_distrib,← card_filter,← card_filter,add_assoc]
    refine add_le_add (card_le_card ?_) (private_card_strong h4 cap sub ind mx dom ha)
    exact fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have rows := sum_le_sum row
  rw [sum_const,smul_eq_mul,sum_comm] at rows
  have bound := rows.trans (sum_le_sum col)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at bound
  have cost := meetA_card_le G v A (s := s) (fun a _ => by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 a))
  have count : D.card = R.card - A.card := card_sdiff_of_subset sub
  change 2 * R.card + (meetA G v A).card ≤ (s + 2 + penalty) * A.card
  dsimp only [R] at count bound ⊢
  rw [add_mul,add_mul,mul_comm penalty]
  omega

/-- The sharpened clipped contact bound for a dominating neighbourhood. -/
theorem strong_contact_of_dominating (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s)
    (dom : ∀ x ∈ coverOutsiders G v, ∃ y, G.Adj v y ∧ G.Adj x y) :
    strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x := by
  let X := coverOutsiders G v
  let R := addableSet G v
  let S := G.neighborFinset v
  obtain ⟨A,sub,ind,mx⟩ := exists_max_independent_addable G v
  let M := meetA G v A
  let N := missA G v A
  have safe : Safe G S := Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have rx : R ⊆ X := addableSet_subset_coverOutsiders G v
  have dis : Disjoint S A := (disjoint_neighbor_coverOutsiders G v).mono_right (sub.trans rx)
  have bound := cap _ (independent_addable_union safe ind (fun _ hx => (mem_filter.mp (sub hx)).2))
  rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at bound
  have clip (x : Fin n) (hx : x ∈ X) :
      4 ≤ contactLambda2 G v x + (if x ∈ R then 4 else 0) +
        (if x ∈ M then 2 else 0) + (if x ∈ N then charge2 G v x else 0) := by
    by_cases hr : x ∈ R
    · rw [if_pos hr]
      omega
    have h := pointwise_charge_bound G v x h4 safe hx hr
    by_cases hm : x ∈ M
    · have := charge2_le_two G v x safe hx hr
      rw [if_pos hm]
      omega
    have hn : x ∈ N := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hr⟩,fun a ha e =>
      hm (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hr⟩,a,ha,e.symm⟩)⟩
    rw [if_pos hn]
    omega
  have total := sum_le_sum clip
  have mm : M ⊆ X := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have nn : N ⊆ X := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have cut (A : Finset (Fin n)) (h : A ⊆ X) : X.filter (· ∈ A) = A := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => h hx)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    cut R rx,cut M mm,cut N nn,sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    smul_eq_mul] at total
  have cost := strong_meeting_bound h4 cap sub ind mx dom
  have groups := (sum_charge2_missA_eq_sum_groupCharge G v A).trans_le
    (sum_groupCharge_le G v A h4 safe cap sub ind)
  rw [nonbare_filter_card,← bareDegree_eq_neighborFilter,G.card_neighborFinset_eq_degree] at groups
  have pool := strongPoolTerm_le (s := s) (d := G.degree v) (b := bareDegree G v) (a := A.card)
    (by omega)
  unfold strongPoolTerm at pool
  dsimp only at pool
  simp only [show s+1-G.degree v-A.card = 1 ↔ A.card+G.degree v = s by omega] at pool
  rw [mul_assoc 2 _ A.card] at pool
  dsimp only [R,M,N,X] at total
  rw [coverOutsiders_card] at total
  unfold strongContactFloorAt
  omega

#print axioms strong_meeting_bound
#print axioms strong_contact_of_dominating
end Pool

/- Adding a bare edge to an undominated outsider cannot introduce
a new triangle. Only the new neighbour's bare contacts can increase
the clipped sum for the root. -/

section Insertion

variable {n : Nat} {G F : SimpleGraph (Fin n)} {v x : Fin n}

private theorem clipped_insert_bound
    (new : Bare F v x) (sub : G ≤ F)
    (adj : ∀ a b, F.Adj a b ↔ G.Adj a b ∨ (a=v ∧ b=x) ∨ (a=x ∧ b=v))
    (nbr : F.neighborFinset v = insert x (G.neighborFinset v))
    (z : Fin n) (hz : z ∈ coverOutsiders F v) :
    contactLambda2 F v z ≤ contactLambda2 G v z +
      (if F.Adj x z then 2 else 0) := by
  obtain ⟨zv,vz⟩ := mem_coverOutsiders.mp hz
  have zx : z ≠ x := by rintro rfl; exact vz new.1
  have keep (y : Fin n) (zy : F.Adj z y) : G.Adj z y :=
    ((adj z y).mp zy).resolve_right fun h => h.elim (fun i => zv i.1) (fun i => zx i.1)
  have bare : contactB F v z ≤ contactB G v z + (if F.Adj x z then 1 else 0) := by
    have old : (G.neighborFinset v).filter (Bare F z) ⊆ (G.neighborFinset v).filter (Bare G z) := by
      intro y hy
      obtain ⟨vy,zy,no⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨vy,keep _ zy,fun ⟨a,az,ay⟩ => no ⟨a,sub az,sub ay⟩⟩
    have less := card_le_card old
    unfold contactB
    rw [nbr,filter_insert]
    split
    next h =>
      rw [if_pos h.1.symm]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right less _)
    next => exact less.trans (Nat.le_add_right _ _)
  have old_triangle_edge (y t : Fin n) (vy : F.Adj v y) (vt : F.Adj v t) (yt : F.Adj y t) :
      G.Adj v y := by
    rcases (adj v y).mp vy with e|p|p
    · exact e
    · exact (new.2 ⟨t,vt.symm,p.2 ▸ yt.symm⟩).elim
    · exact (new.1.ne p.1).elim
  have u : contactU F v z ≤ contactU G v z := by
    apply card_le_card
    intro y hy
    obtain ⟨yM,t,tM,yt⟩ := mem_filter.mp hy
    obtain ⟨vy,zy⟩ := (mem_filter.mp yM).2
    obtain ⟨vt,zt⟩ := (mem_filter.mp tM).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,old_triangle_edge y t vy vt yt,keep _ zy⟩,t,
      mem_filter.mpr ⟨mem_univ _,old_triangle_edge t y vt vy yt.symm,keep _ zt⟩,?_⟩
    exact ((adj y t).mp yt).resolve_right (fun h =>
      h.elim (fun i => vy.ne i.1.symm) (fun i => vt.ne i.2.symm))
  unfold contactLambda2
  split_ifs at * <;> omega

theorem contact_sum_insert_le
    (new : Bare F v x) (sub : G ≤ F)
    (adj : ∀ a b, F.Adj a b ↔ G.Adj a b ∨ (a=v ∧ b=x) ∨ (a=x ∧ b=v))
    (nbr : F.neighborFinset v = insert x (G.neighborFinset v)) :
    (∑ z ∈ coverOutsiders F v, contactLambda2 F v z) ≤
      (∑ z ∈ coverOutsiders G v, contactLambda2 G v z) + 2*(F.degree x - 1) := by
  have total := sum_le_sum (clipped_insert_bound new sub adj nbr)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ 2] at total
  refine total.trans (add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (by intros; omega))
    (Nat.mul_le_mul_left _ ?_))
  · intro z hz
    obtain ⟨ne,non⟩ := mem_coverOutsiders.mp hz
    exact mem_coverOutsiders.mpr ⟨ne,fun h => non (sub h)⟩
  · have vx := (F.mem_neighborFinset _ _).mpr new.1.symm
    rw [← F.card_neighborFinset_eq_degree,← card_erase_of_mem vx]
    exact card_le_card fun z hz => mem_erase.mpr
      ⟨(mem_coverOutsiders.mp (mem_filter.mp hz).1).1,(F.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2⟩

#print axioms contact_sum_insert_le
end Insertion

/- A sharp clipped contact floor for every root, including roots whose
neighbourhood does not yet dominate the remaining vertices. -/

section Main

theorem strongContactFloorAt_le_lambdaSum {n s : Nat} (G : SimpleGraph (Fin n))
    (v : Fin n) (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ s)
    (hs : s ≤ 13) :
    strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x := by
  by_cases dom : ∀ x ∈ coverOutsiders G v, ∃ y, G.Adj v y ∧ G.Adj x y
  · exact strong_contact_of_dominating h4 cap dom
  push Not at dom
  obtain ⟨x,hx,none⟩ := dom
  obtain ⟨xv,vx⟩ := mem_coverOutsiders.mp hx
  obtain ⟨F,hF,safe,bare,new,adj⟩ := add_bare_edge_with_adjacencies h4 xv.symm vx
    (fun ⟨y,vy,xy⟩ => none y vy xy)
  have sub : G ≤ F := fun a b h => (adj a b).mpr (Or.inl h)
  have capF (T) (ht : Safe F T) := cap T (safe T ht)
  have size (z) : F.degree z ≤ s := by
    simpa using capF _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF z)
  have nbr : F.neighborFinset v = insert x (G.neighborFinset v) := by
    ext z
    simp [adj,xv.symm,or_comm]
  have deg : F.degree v = G.degree v + 1 := by
    have out : x ∉ G.neighborFinset v := fun h => vx ((G.mem_neighborFinset _ _).mp h)
    rw [← F.card_neighborFinset_eq_degree,nbr,card_insert_of_notMem out,G.card_neighborFinset_eq_degree]
  have bdeg : bareDegree F v = bareDegree G v + 1 := by
    have bf : univ.filter (Bare F v) = insert x (univ.filter (Bare G v)) := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro h
        rcases (adj v z).mp h.1 with e|p|p
        · exact Or.inr ⟨e,fun ⟨y,yv,yz⟩ => h.2 ⟨y,sub yv,sub yz⟩⟩
        · exact Or.inl p.2
        · exact (xv p.1.symm).elim
      · rintro (rfl|h)
        · exact new
        · exact bare _ _ h
    have out : x ∉ univ.filter (Bare G v) := fun h => vx (mem_filter.mp h).2.1
    unfold bareDegree
    rw [bf,card_insert_of_notMem out]
  have climb := strongContactFloorAt_le_lambdaSum F v hF capF hs
  have charge := contact_sum_insert_le new sub adj nbr
  have hb : bareDegree G v ≤ G.degree v := by
    rw [bareDegree_eq_neighborFilter,← G.card_neighborFinset_eq_degree]
    exact card_le_card (filter_subset _ _)
  have dv := size v
  have step := strongPoolBudget_step hs (by omega : G.degree v < s) hb
  have top := F.degree_lt_card_verts v
  rw [Fintype.card_fin] at top
  have dx := size x
  unfold strongContactFloorAt at climb ⊢
  rw [deg,bdeg] at climb
  omega
termination_by s-G.degree v
decreasing_by have := size v; omega

theorem strongContactFloor_le_lambdaSum (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13) :
    strongContactFloor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x :=
  strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl

#print axioms strongContactFloorAt_le_lambdaSum
#print axioms strongContactFloor_le_lambdaSum
end Main

end Erdos151.Order67.G12
