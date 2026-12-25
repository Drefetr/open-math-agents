import WitnessOrder.Drop

/-!
# The union of possible retained sets

At a ten-position link with weight budget six, the union of all
stable sets is itself stable. If the root drops, the surviving
positions form a nonempty subset of that union. We use the cut
bound on small sides to force the union to have size two.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

def stableUnion (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :=
  H.filter fun y => ∃ A, Stable Q H A ∧ y ∈ A

theorem Stable.in_union (s : Stable Q H A) : A ⊆ stableUnion Q H :=
  fun _ h => mem_filter.mpr ⟨s.sub h,A,s,h⟩

theorem stable_union (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :
    Stable Q H (stableUnion Q H) := by
  refine ⟨filter_subset _ _,?_⟩
  intro y hy
  obtain ⟨A,s,h⟩ := (mem_filter.mp hy).2
  exact le_trans (Nat.add_le_add_left (deg_mono Q (sdiff_subset_sdiff Subset.rfl s.in_union) y) 1)
    (s.pay _ h)

/-- All fields here are the hypotheses on the original graph and
the outcomes on its particular link. -/
structure Ten (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop where
  free : Q.CliqueFree 4
  minimal : Minimal Q
  bounds : Limits Q
  small : order Q ≤ 26
  top : ∀ y ∈ sites Q, Q.degree y ≤ 10
  root : ∃ x ∈ sites Q, H = Q.neighborFinset x
  size : H.card = 10
  out : Outcomes Q H

namespace Ten

variable (t : Ten Q H)
include t

theorem amount : load Q H ≤ 6 := by
  obtain ⟨x,hx,rfl⟩ := t.root
  have d := t.size
  rw [card_neighborFinset_eq_degree] at d
  simpa [d,toll] using (t.bounds x hx).2

theorem inside : H ⊆ sites Q := by
  obtain ⟨_,_,rfl⟩ := t.root
  exact neighbors_in ..

theorem hard : Firm Q H := by
  obtain ⟨x,hx,rfl⟩ := t.root
  exact hard_link t.minimal hx

theorem two : TwoIn Q H := by
  obtain ⟨_,_,rfl⟩ := t.root
  exact two_link t.minimal _

theorem some_loss : ∃ v ∈ H, Lost Q H v := by
  obtain ⟨x,hx,rfl⟩ := t.root
  have d := t.size
  rw [card_neighborFinset_eq_degree] at d
  exact force_loss t.free t.minimal t.bounds hx t.out d.ge

theorem retain (bill : 120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)) :
    A.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := t.root
  have d := t.size
  rw [card_neighborFinset_eq_degree] at d
  have high := ten_loss t.free t.minimal t.bounds t.small t.top hx d
  have bound := firm_mass t.free (Subset.refl _) t.hard
  rw [t.size] at bound
  norm_num at bound
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty,lossBill,t.size] at bill
  omega

theorem exit_cap (s : Stable Q H A) (hy : y ∈ A) :
    1 + degIn Q (H \ A) y ≤ wt Q y ∧ wt Q y ≤ 2 :=
  ⟨s.pay _ hy,by have := t.top _ (t.inside (s.sub hy)); unfold wt; omega⟩

theorem internal (s : Stable Q H A) (hy : y ∈ A) : ∃ z ∈ A, Q.Adj y z := by
  have := t.exit_cap s hy
  have := deg_split Q s.sub y
  have := t.two _ (s.sub hy)
  have pos : 0 < degIn Q A y := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨z,mem_filter.mp hz⟩

theorem cost_four (s : Stable Q H A) (ne : A.Nonempty) (size : A.card ≤ 4) :
    2 ≤ cutMass Q A (H \ A) := by
  obtain ⟨x,_,rfl⟩ := t.root
  by_cases h : A.card ≤ 3
  · exact cost_two s.sub t.free (Subset.refl _) t.two ne h
  exact t.hard.exit_bound t.free (Subset.refl _) s.sub size
    (by have := card_sdiff_add_card_eq_card s.sub; have := t.size; omega)

theorem stable_size (s : Stable Q H A) (ne : A.Nonempty) :
    2 ≤ A.card ∧ A.card ≤ 5 := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨z,hz,e⟩ := t.internal s hy
  refine ⟨one_lt_card.mpr ⟨_,hy,_,hz,e.ne⟩,?_⟩
  have := t.amount
  have := s.size
  by_contra! many
  have price := s.price
  have size := card_sdiff_add_card_eq_card s.sub
  have := t.size
  have := load_le Q s.sub
  obtain ⟨x,_,link⟩ := t.root
  have out := t.hard.exit_bound t.free link.subset
    (show H \ A ⊆ H from sdiff_subset) (by omega)
    (by rw [Finset.sdiff_sdiff_eq_self s.sub]; omega)
  rw [Finset.sdiff_sdiff_eq_self s.sub,cross_comm] at out
  omega

theorem union_size : 2 ≤ (stableUnion Q H).card ∧ (stableUnion Q H).card ≤ 5 := by
  obtain ⟨_,_,A,s,_,bill⟩ := t.some_loss
  exact t.stable_size (stable_union ..) ((t.retain bill).mono s.in_union)

/-- A smaller set avoiding v would cost two extra weight units.
In addition the union must pay v's own exits. -/
theorem avoid_price (s : Stable Q H A) (r : Stable Q H B) (ne : A.Nonempty)
    (le : A ⊆ B) (few : A.card ≤ 4) (hv : v ∈ B) (miss : v ∉ A) :
    B.card + 2 + degIn Q (H \ B) v ≤ load Q B := by
  have price := s.price
  have two := t.cost_four s ne few
  let L := (B \ A).erase v
  have c (i) (hi : i ∈ L) : 1 ≤ wt Q i :=
    le_trans (Nat.le_add_right _ _) (r.pay _ (mem_sdiff.mp (mem_erase.mp hi).2).1)
  have w := sum_le_sum c
  rw [sum_const,smul_eq_mul,mul_one] at w
  have h : v ∈ B \ A := mem_sdiff.mpr ⟨hv,miss⟩
  have m : L.card + 1 = (B \ A).card := card_erase_add_one h
  have e := sum_erase_add (B \ A) (wt Q) h
  have y := sum_sdiff (f := wt Q) le
  have := card_sdiff_add_card_eq_card le
  have := r.pay _ hv
  unfold L at w m
  unfold load at *
  omega

theorem union_small : (stableUnion Q H).card ≤ 3 := by
  let R := stableUnion Q H
  have s : Stable Q H R := stable_union ..
  have size : R.card ≤ 5 := t.union_size.2
  by_contra! large
  change 3 < R.card at large
  have space := card_sdiff_add_card_eq_card s.sub
  have d := t.size
  obtain ⟨x,_,link⟩ := t.root
  have ne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,price⟩ : ∃ v ∈ R, 5 ≤ R.card + degIn Q (H \ R) v := by
    by_cases a : R.card = 5
    · obtain ⟨v,hv⟩ := ne
      exact ⟨v,hv,by omega⟩
    by_contra no
    have empty : cutMass Q R (H \ R) = 0 := by
      apply sum_eq_zero
      intro v hv
      have h : ¬ 5 ≤ R.card + degIn Q (H \ R) v := fun e => no ⟨_,hv,e⟩
      rw [valence]
      omega
    have := t.cost_four s ne (by omega)
    omega
  have up : load Q R ≤ 6 := (load_le Q s.sub).trans t.amount
  rcases t.out v (s.sub hv) with keep|⟨A,p,miss,bill⟩
  · obtain ⟨r⟩ := keep
    have := exit_after t.free link.subset s.sub hv size (by omega) r.after
    have := s.price
    omega
  · have le : A ⊆ R := p.in_union
    have lt := card_lt_card (ssubset_iff_of_subset le |>.mpr ⟨_,hv,miss⟩)
    have := t.avoid_price p s (t.retain bill) le (by omega) hv miss
    omega

/-- Deleting v separates the other union positions. None of them can
belong to a retained strong link or to a smaller stable set. -/
theorem outside (s : Stable Q H A) (maximal : stableUnion Q H ⊆ A) (hv : v ∈ A)
    (apart : ∀ y ∈ A, y ≠ v → ∀ z ∈ A, z ≠ v → ¬ Q.Adj y z) :
    ∃ r : Kept Q H v, r.link ⊆ H \ A := by
  rcases t.out _ (s.sub hv) with keep|⟨B,u,miss,bill⟩
  · obtain ⟨r⟩ := keep
    refine ⟨r,fun y hy => mem_sdiff.mpr ⟨r.positions hy,?_⟩⟩
    intro a
    have bound : degIn Q r.link y ≤ degIn Q (H \ A) y := by
      apply card_le_card
      intro z h
      obtain ⟨hz,e⟩ := mem_filter.mp h
      have neq {i} (hi : i ∈ r.link) : i ≠ v := (mem_erase.mp (r.under hi)).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨r.positions hz,
        fun b => apart y a (neq hy) z b (neq hz) e⟩,e⟩
    have := t.exit_cap s a
    have := r.two _ hy
    omega
  · obtain ⟨y,hy⟩ := t.retain bill
    obtain ⟨z,hz,e⟩ := t.internal u hy
    have sub : B ⊆ A := u.in_union.trans maximal
    exact (apart _ (sub hy) (fun eq => miss (eq ▸ hy)) _ (sub hz) (fun eq => miss (eq ▸ hz)) e).elim

theorem union_two : (stableUnion Q H).card = 2 := by
  let R := stableUnion Q H
  have s : Stable Q H R := stable_union ..
  have lo : 2 ≤ R.card := t.union_size.1
  have hi : R.card ≤ 3 := t.union_small
  by_contra no
  change R.card ≠ 2 at no
  have count : R.card = 3 := by omega
  obtain ⟨a,b,c,_,_,_,set⟩ := card_eq_three.mp count
  obtain ⟨x,_,link⟩ := t.root
  have tf := tf_link t.free (s.sub.trans link.subset)
  obtain ⟨v,hv,noedge⟩ : ∃ v ∈ R, ∀ i ∈ R, i ≠ v → ∀ j ∈ R, j ≠ v → ¬ Q.Adj i j := by
    have e : ¬Q.Adj a b ∨ ¬Q.Adj b c ∨ ¬Q.Adj c a := by
      by_contra! yes
      exact tf a b c (by simp [set]) (by simp [set]) (by simp [set]) yes
    have sym (i j) (e : Q.Adj i j) := e.symm
    have irr (i) := Q.irrefl (v := i)
    rcases e with h|h|h
    · refine ⟨c,by simp [set],?_⟩
      simp only [set,mem_insert,mem_singleton]
      grind
    · refine ⟨a,by simp [set],?_⟩
      simp only [set,mem_insert,mem_singleton]
      grind
    · refine ⟨b,by simp [set],?_⟩
      simp only [set,mem_insert,mem_singleton]
      grind
  obtain ⟨r,out⟩ := t.outside s (Subset.refl _) hv noedge
  have := card_le_card out
  have := card_sdiff_add_card_eq_card s.sub
  have := t.size
  have := r.big
  omega

theorem pair_data (hv : v ∈ stableUnion Q H) :
    Q.degree v = 10 ∧ ∃ z ∈ H \ stableUnion Q H, Q.Adj v z ∧ Q.degree z ≠ 8 ∧
      ∀ y ∈ H \ stableUnion Q H, Q.Adj v y → y = z := by
  let R := stableUnion Q H
  have s : Stable Q H R := stable_union ..
  have size : R.card = 2 := t.union_two
  have small : (R.erase v).card ≤ 1 := by
    have a : v ∈ R := hv
    have := card_erase_add_one a
    omega
  have apart (i) (hi : i ∈ R) (ne : i ≠ v) (j) (hj : j ∈ R) (nj : j ≠ v) : ¬Q.Adj i j :=
    fun e => e.ne (card_le_one.mp small _ (mem_erase.mpr ⟨ne,hi⟩) _ (mem_erase.mpr ⟨nj,hj⟩))
  obtain ⟨r,sub⟩ := t.outside s (Subset.refl _) hv apart
  have full : r.link = H \ R := by
    apply eq_of_subset_of_card_le sub
    have := r.big
    have := t.size
    have := card_sdiff_add_card_eq_card s.sub
    omega
  have inner : degIn Q R v ≤ 1 := le_trans (card_le_card
      (show R.filter (Q.Adj v) ⊆ R.erase v from fun _ h => mem_erase.mpr
        ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩)) small
  have := t.two _ (s.sub hv)
  have := deg_split Q s.sub v
  have := t.exit_cap s hv
  have count : ((H \ R).filter (Q.Adj v)).card = 1 := by
    change degIn Q (H \ R) v = 1
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((H \ R).filter (Q.Adj v)).card)
  obtain ⟨pos,e⟩ := mem_filter.mp hz
  refine ⟨by unfold wt at *; omega,z,pos,e,fun h =>
    r.avoid e (mem_sdiff.mp pos).1 h (full.symm ▸ pos),?_⟩
  intro y hy a
  exact card_le_one.mp count.le _ (mem_filter.mpr ⟨hy,a⟩) _ hz

theorem pair_weight : load Q (stableUnion Q H) = 4 := by
  have eq (v) (hv : v ∈ stableUnion Q H) : wt Q v = 2 := by
    rw [wt,(t.pair_data hv).1]
  rw [load,sum_congr rfl eq,sum_const,smul_eq_mul,t.union_two]

theorem layout : (lights Q H).card = 6 ∧ large Q H = stableUnion Q H ∧ load Q H = 6 := by
  let R := stableUnion Q H
  have s : Stable Q H R := stable_union ..
  have size : R.card = 2 := t.union_two
  obtain ⟨a,b,ne,set⟩ := card_eq_two.mp size
  have ha : a ∈ R := by simp [set]
  have hb : b ∈ R := by simp [set]
  obtain ⟨u,hu,au,u8,_⟩ := (t.pair_data ha).2
  obtain ⟨v,hv,bv,v8,_⟩ := (t.pair_data hb).2
  have ab : Q.Adj a b := by
    obtain ⟨i,hi,e⟩ := t.internal s ha
    have : i = b := (by simpa [set,e.ne.symm] using hi)
    exact this ▸ e
  have uv : u ≠ v := by
    obtain ⟨x,_,link⟩ := t.root
    intro eq
    exact tf_link t.free link.subset _ _ _ (s.sub ha) (s.sub hb) (mem_sdiff.mp hu).1
      ⟨ab,eq.symm ▸ bv,au.symm⟩
  have sub : R ⊆ large Q H := fun i hi => mem_filter.mpr ⟨s.sub hi,(t.pair_data hi).1.ge⟩
  have other : insert u (insert v R) ⊆ H \ lights Q H := by
    have atOther (z) (hz : z ∈ H) (h : Q.degree z ≠ 8) : z ∈ H \ lights Q H :=
      mem_sdiff.mpr ⟨hz,fun e => h (mem_filter.mp e).2⟩
    refine insert_subset (atOther u (mem_sdiff.mp hu).1 u8)
      (insert_subset (atOther v (mem_sdiff.mp hv).1 v8) ?_)
    exact fun i hi => atOther _ (s.sub hi) (by rw [(t.pair_data hi).1]; decide)
  have a := card_le_card other
  have uoff : u ∉ insert v R := fun h => (mem_sdiff.mp hu).2
    ((mem_insert.mp h).resolve_left uv)
  rw [card_insert_of_notMem uoff,card_insert_of_notMem (mem_sdiff.mp hv).2] at a
  change R.card + 1 + 1 ≤ (H \ lights Q H).card at a
  have part := card_sdiff_add_card_eq_card (show lights Q H ⊆ H from filter_subset _ _)
  have := t.size
  have := weight_balance t.inside t.free t.minimal t.top
  have := card_le_card sub
  have := t.amount
  exact ⟨by omega,(eq_of_subset_of_card_le sub (by omega)).symm,by omega⟩

theorem no_shared_light {v : Fin n} (hv : v ∈ H) (d : Q.degree v = 10) :
    Disjoint (lights Q H) (lights Q (Q.neighborFinset v)) := by
  have h : v ∈ stableUnion Q H := t.layout.2.1 ▸ (mem_filter.mpr ⟨hv,d.ge⟩ : v ∈ large Q H)
  obtain ⟨z,_,_,dark,all⟩ := (t.pair_data h).2
  apply Finset.disjoint_left.mpr
  intro y a b
  obtain ⟨hy,l⟩ := mem_filter.mp a
  have out : y ∉ stableUnion Q H := fun i => by have := (t.pair_data i).1; omega
  exact dark ((all y (mem_sdiff.mpr ⟨hy,out⟩) ((mem_neighborFinset _ _ _).mp (mem_filter.mp b).1)) ▸ l)

theorem expensive : 112 ≤ Q.edgeFinset.card := by
  obtain ⟨_,_,A,s,_,bill⟩ := t.some_loss
  have room := (t.stable_size s (t.retain bill)).1
  have eq := eq_of_subset_of_card_le s.in_union (by rw [t.union_two]; exact room)
  have price : load Q A = 4 := by rw [eq,t.pair_weight]
  have h : load Q (H \ A) + load Q A = load Q H := sum_sdiff s.sub
  have d := card_sdiff_add_card_eq_card s.sub
  have size : A.card = 2 := by rw [eq,t.union_two]
  have count := t.size
  have z : (H \ A).card = 8 := by omega
  obtain ⟨x,_,link⟩ := t.root
  have cap := link_bound t.free ((show H \ A ⊆ H from sdiff_subset).trans link.subset)
  rw [z] at cap
  norm_num at cap
  have := t.layout.2.2
  unfold lossBill at bill
  omega

theorem triangle :
    ∃ a ∈ H, ∃ b ∈ H, Q.Adj a b ∧ Q.degree a = 10 ∧ Q.degree b = 10 := by
  have s := stable_union Q H
  obtain ⟨a,ha⟩ := card_pos.mp (by rw [t.union_two]; decide : 0 < (stableUnion Q H).card)
  obtain ⟨b,hb,e⟩ := t.internal s ha
  exact ⟨_,s.sub ha,_,s.sub hb,e,(t.pair_data ha).1,(t.pair_data hb).1⟩

end Ten

theorem no_ten (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (small : order Q ≤ 26) (out : ∀ x ∈ sites Q, Outcomes Q (Q.neighborFinset x))
    (x : Fin n) (hx : x ∈ sites Q) : Q.degree x ≤ 9 := by
  have top := no_eleven k m bound small out
  have ten (v) (hv : v ∈ sites Q) (d : Q.degree v = 10) : Ten Q (Q.neighborFinset v) :=
    ⟨k,m,bound,small,top,⟨_,hv,rfl⟩,(card_neighborFinset_eq_degree ..).trans d,out _ hv⟩
  by_contra! high
  have t := ten x hx (by have := top x hx; omega)
  obtain ⟨a,ha,b,hb,ab,da,db⟩ := t.triangle
  have A := ten a (t.inside ha) da
  have B := ten b (t.inside hb) db
  let L (v) := lights Q (Q.neighborFinset v)
  have xa : Disjoint (L x) (L a) := t.no_shared_light ha da
  have xb : Disjoint (L x) (L b) := t.no_shared_light hb db
  have both : Disjoint (L a) (L b) :=
    A.no_shared_light ((mem_neighborFinset _ _ _).mpr ab) db
  have many : 18 ≤ (lights Q (sites Q)).card := by
    have incl (v) : L v ⊆ lights Q (sites Q) := filter_subset_filter _ (neighbors_in Q v)
    have e := card_le_card (union_subset (union_subset (incl x) (incl a)) (incl b))
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xb,both⟩),
      card_union_of_disjoint xa] at e
    unfold L at e
    rwa [t.layout.1,A.layout.1,B.layout.1] at e
  have nine : ∃ y ∈ sites Q, Q.degree y = 9 := by
    have h : a ∈ stableUnion Q (Q.neighborFinset x) :=
      t.layout.2.1 ▸ (mem_filter.mpr ⟨ha,da.ge⟩ : a ∈ large Q (Q.neighborFinset x))
    obtain ⟨z,hz,_,ne,_⟩ := (t.pair_data h).2
    obtain ⟨pos,off⟩ := mem_sdiff.mp hz
    rw [← t.layout.2.1] at off
    have up : ¬ 10 ≤ Q.degree z := fun e => off (mem_filter.mpr ⟨pos,e⟩)
    exact ⟨z,t.inside pos,by have := minimum k m (t.inside pos); omega⟩
  obtain ⟨z,hz,dz⟩ := nine
  have strict : (lights Q (sites Q)).card + (large Q (sites Q)).card < order Q := by
    have dis : Disjoint (lights Q (sites Q)) (large Q (sites Q)) := by
      apply Finset.disjoint_left.mpr
      intro i h g
      have := (mem_filter.mp h).2
      have := (mem_filter.mp g).2
      omega
    rw [← card_union_of_disjoint dis,← sites_card]
    apply card_lt_card
    refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),fun sub => ?_⟩
    have := sub hz
    simp [lights,large,dz] at this
  have a := weight_balance (Subset.refl _) k m top
  rw [sites_card] at a
  have := total_load k m
  have := t.expensive
  omega

end
end Erdos151.GeneralLower.Order27
