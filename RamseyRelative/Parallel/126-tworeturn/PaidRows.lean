import TwoReturn

namespace Erdos151.TwoReturn
open Erdos151.Return78 Erdos151.JointRepair

variable {V : Type} {G : Graph V} {J K D : V → Prop} {a b i t z : V}

/-- Ambient return on the complement of a single paid row.
The return field is SixCycle.ReturnsAt G (fun z => ¬ X z) a b unfolded. -/
structure Paid (G : Graph V) (X : V → Prop) (a b : V) : Prop where
  first : X a
  second : X b
  back : ∀ E : V → Prop, (∀ z, E z → ¬ X z) → Safe G E →
    Safe G (fun z => E z ∨ z = a ∨ z = b)

private theorem tiny (x y : V) (m : G.adj x y → MarkedIn G (fun _ => True) x y) :
    Safe G (pair x y) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro r s (rfl|rfl) (rfl|rfl) e
    · exact (G.loopless _ e).elim
    · exact m e
    · obtain ⟨_,w,_,xw,yw⟩ := m (G.symm e)
      exact ⟨e,w,trivial,yw,xw⟩
    · exact (G.loopless _ e).elim
  · rintro r s w (rfl|rfl) (rfl|rfl) (rfl|rfl) ⟨rs,rw,sw⟩
    all_goals exact G.loopless _ (by assumption)

theorem Paid.singleton (h : Paid G J a b) (dz : ¬ J z) :
    Safe G (fun s => pair z z s ∨ s = a ∨ s = b) :=
  h.back _ (by rintro _ (rfl|rfl) <;> exact dz)
    (tiny z z fun e => (G.loopless _ e).elim)

/-- A tip outside the row forces the opposite endpoint into the row.
It cannot be the mate or the paid endpoint itself. -/
theorem Paid.force (h : Paid G J a b) (hi : i = a ∨ i = b)
    (dz : ¬ J z) (tri : Triangle G i t z) : J t ∧ ¬ (t = a ∨ t = b) := by
  refine ⟨Classical.byContradiction fun nt => ?_,fun ht => ?_⟩
  · have ok := h.back (pair t z) (by rintro _ (rfl|rfl) <;> assumption)
      (tiny t z fun e => ⟨e,i,trivial,G.symm tri.1,G.symm tri.2.1⟩)
    exact ok.2.2 i t z (.inr hi) (.inl (.inl rfl)) (.inl (.inr rfl)) tri
  · exact (h.singleton dz).2.2 i t z (.inr hi) (.inr ht) (.inl (.inl rfl)) tri

structure Six (V : Type) where
  hub : V
  x : V
  u : V
  y : V
  v : V
  w : V
  l : V

def Six.base (s : Six V) := [s.y,s.l,s.v,s.w]
def Six.all (s : Six V) := s.base ++ [s.u,s.x]
def Six.armU (s : Six V) : Roots V := ⟨s.y,s.l,s.v,s.w,s.u,s.y⟩
def Six.armX (s : Six V) : Roots V := ⟨s.y,s.l,s.v,s.w,s.x,s.l⟩

/-- The two nine-rows. D can be any subset of their common exterior.
Only the upper inclusion of the exact overlap is used. -/
structure PaidRows (G : Graph V) (J K D : V → Prop) (s : Six V) : Prop where
  free : NoFour G (fun _ => True)
  nd : s.all.Nodup
  hub : ∀ i ∈ s.all, G.adj s.hub i
  uy : G.adj s.u s.y
  yv : G.adj s.y s.v
  xl : G.adj s.x s.l
  lw : G.adj s.l s.w
  left : Paid G J s.y s.v
  right : Paid G K s.l s.w
  exterior : ∀ z, D z → ¬ J z ∧ ¬ K z
  overlap : ∀ z, J z → K z → z = s.hub ∨ z = s.v ∨ z = s.w
  uj : J s.u
  xk : K s.x

variable {s : Six V}

theorem PaidRows.safe (h : PaidRows G J K D s) : Safe G (fun i => i ∈ s.all) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · intro r t hr ht e
    exact ⟨e,s.hub,trivial,G.symm (h.hub r hr),G.symm (h.hub t ht)⟩
  · intro r t w hr ht hw tri
    exact h.free s.hub r t w trivial trivial trivial trivial
      (h.hub r hr) (h.hub t ht) (h.hub w hw) tri.1 tri.2.1 tri.2.2

private theorem PaidRows.shared (h : PaidRows G J K D s) (hi : i ∈ s.all)
    (j : J i) (k : K i) : i = s.v ∨ i = s.w := by
  rcases h.overlap i j k with e|e
  · subst i
    exact (G.loopless _ (h.hub _ hi)).elim
  · exact e

private theorem PaidRows.clean (h : PaidRows G J K D s) (hi : i ∈ s.base)
    (dz : D z) :
    (G.adj i z → MarkedIn G (fun _ => True) i z) ∧
    (∀ t, D t → ¬ Triangle G i t z) := by
  have aux : ∀ {X : V → Prop} {r q : V}, Paid G X r q → (i = r ∨ i = q) →
      (∀ w, D w → ¬ X w) →
      (G.adj i z → MarkedIn G (fun _ => True) i z) ∧
      (∀ t, D t → ¬ Triangle G i t z) := by
    intro X r q paid mem off
    exact ⟨(paid.singleton (off z dz)).2.1 i z (.inr mem) (.inl (.inl rfl)),
      fun t dt tri => off t dt (paid.force mem (off z dz) tri).1⟩
  simp [Six.base] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact aux h.left (.inl rfl) fun w d => (h.exterior w d).1
  · exact aux h.right (.inl rfl) fun w d => (h.exterior w d).2
  · exact aux h.left (.inr rfl) fun w d => (h.exterior w d).1
  · exact aux h.right (.inr rfl) fun w d => (h.exterior w d).2

private theorem PaidRows.ends (h : PaidRows G J K D s)
    (hi : i ∈ s.base) (ht : t ∈ s.base) (dz : D z) (tri : Triangle G i t z) :
    t = s.v ∨ t = s.w := by
  apply h.shared (List.mem_append_left _ ht)
  · by_cases j : t = s.y ∨ t = s.v
    · rcases j with rfl|rfl
      · exact h.left.first
      · exact h.left.second
    by_cases m : i = s.y ∨ i = s.v
    · exact (h.left.force m (h.exterior z dz).1 tri).1
    simp [Six.base] at hi ht
    exact False.elim ((h.right.force (by grind) (h.exterior z dz).2 tri).2 (by grind))
  · by_cases k : t = s.l ∨ t = s.w
    · rcases k with rfl|rfl
      · exact h.right.first
      · exact h.right.second
    by_cases m : i = s.l ∨ i = s.w
    · exact (h.right.force m (h.exterior z dz).2 tri).1
    simp [Six.base] at hi ht
    exact False.elim ((h.left.force (by grind) (h.exterior z dz).1 tri).2 (by grind))

theorem PaidRows.base_crossing (h : PaidRows G J K D s)
    (hi : i ∈ s.base) (ht : t ∈ s.base) (dz : D z) (tri : Triangle G i t z) :
    (i = s.w ∨ t = s.w) ∧ Triangle G s.v s.w z := by
  have a := h.ends hi ht dz tri
  have b := h.ends ht hi dz ⟨G.symm tri.1,tri.2.2,tri.2.1⟩
  rcases b with rfl|rfl <;> rcases a with rfl|rfl
  · exact (G.loopless _ tri.1).elim
  · exact ⟨.inr rfl,tri⟩
  · exact ⟨.inl rfl,G.symm tri.1,tri.2.2,tri.2.1⟩
  · exact (G.loopless _ tri.1).elim

private theorem PaidRows.arm (h : PaidRows G J K D s) (r c : V)
    (sub : [r].Sublist [s.u,s.x])
    (cross : ∀ i ∈ s.base, ∀ z, D z → Triangle G r i z → i = c) :
    Ordinary G D ⟨s.y,s.l,s.v,s.w,r,c⟩ := by
  have inc := (List.Sublist.refl s.base).append sub
  refine ⟨h.free,inc.nodup h.nd,?_,⟨fun _ _ => trivial,?_,?_⟩,?_,?_,?_,cross⟩
  · intro i hi di
    obtain ⟨nj,nk⟩ := h.exterior i di
    have m : i ∈ s.all := inc.subset hi
    simp [Six.all,Six.base] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact nj h.left.first
    · exact nk h.right.first
    · exact nj h.left.second
    · exact nk h.right.second
    · exact nj h.uj
    · exact nk h.xk
  · exact fun i j hi hj => h.safe.2.1 i j (inc.subset hi) (inc.subset hj)
  · exact fun i j k hi hj hk => h.safe.2.2 i j k (inc.subset hi) (inc.subset hj) (inc.subset hk)
  · exact fun _ hi _ dz => (h.clean hi dz).1
  · exact fun _ hi z _ dz dt => (h.clean hi dt).2 z dz
  · intro i hi t ht z dz tri
    have e := h.base_crossing hi ht dz tri
    exact ⟨e.1,dz,e.2⟩

theorem PaidRows.ordinary_u (h : PaidRows G J K D s) : Ordinary G D s.armU := by
  apply h.arm s.u s.y (.cons_cons _ (.cons _ .slnil))
  intro i hi z dz tri
  have off : ¬ K s.u := by
    intro k
    have m := h.shared (by simp [Six.all]) h.uj k
    have nd := h.nd
    simp [Six.all,Six.base] at nd
    grind
  have n : ¬ (i = s.l ∨ i = s.w) := fun m =>
    off (h.right.force m (h.exterior z dz).2 ⟨G.symm tri.1,tri.2.2,tri.2.1⟩).1
  have nv : i ≠ s.v := by
    rintro rfl
    exact h.safe.2.2 s.u s.y s.v (by simp [Six.all]) (by simp [Six.all,Six.base])
      (by simp [Six.all,Six.base]) ⟨h.uy,tri.1,h.yv⟩
  simp [Six.base] at hi
  grind

theorem PaidRows.ordinary_x (h : PaidRows G J K D s) : Ordinary G D s.armX := by
  apply h.arm s.x s.l (.cons _ (.cons_cons _ .slnil))
  intro i hi z dz tri
  have off : ¬ J s.x := by
    intro j
    have m := h.shared (by simp [Six.all]) j h.xk
    have nd := h.nd
    simp [Six.all,Six.base] at nd
    grind
  have n : ¬ (i = s.y ∨ i = s.v) := fun m =>
    off (h.left.force m (h.exterior z dz).1 ⟨G.symm tri.1,tri.2.2,tri.2.1⟩).1
  have nw : i ≠ s.w := by
    rintro rfl
    exact h.safe.2.2 s.x s.l s.w (by simp [Six.all]) (by simp [Six.all,Six.base])
      (by simp [Six.all,Six.base]) ⟨h.xl,tri.1,h.lw⟩
  simp [Six.base] at hi
  grind

theorem ordinary_both (h : PaidRows G J K D s) :
    Ordinary G D s.armU ∧ Ordinary G D s.armX :=
  ⟨h.ordinary_u,h.ordinary_x⟩

/-- Active tips can supply both reciprocal memberships and the two cycle edges. -/
theorem of_active
    (free : NoFour G (fun _ => True)) (nd : s.all.Nodup)
    (hub : ∀ i ∈ s.all, G.adj s.hub i)
    (yv : G.adj s.y s.v) (lw : G.adj s.l s.w)
    (left : Paid G J s.y s.v) (right : Paid G K s.l s.w)
    (exterior : ∀ z, D z → ¬ J z ∧ ¬ K z)
    (overlap : ∀ z, J z → K z → z = s.hub ∨ z = s.v ∨ z = s.w)
    (uy : ∃ z, ¬ J z ∧ Triangle G s.u s.y z)
    (xl : ∃ z, ¬ K z ∧ Triangle G s.x s.l z) : PaidRows G J K D s := by
  obtain ⟨z,nj,a⟩ := uy
  obtain ⟨t,nk,b⟩ := xl
  exact ⟨free,nd,hub,a.1,yv,b.1,lw,left,right,exterior,overlap,
    (left.force (.inl rfl) nj ⟨G.symm a.1,a.2.2,a.2.1⟩).1,
    (right.force (.inl rfl) nk ⟨G.symm b.1,b.2.2,b.2.1⟩).1⟩

private theorem shared_count {j k union : List V}
    (ej : Enum J j) (ek : Enum K k) (eu : Enum (fun x => J x ∨ K x) union)
    (l : List V) (nd : l.Nodup) (sub : ∀ x ∈ l, J x ∧ K x) :
    union.length + l.length ≤ j.length + k.length := by
  classical
  let f : V → Bool := fun x => decide (K x)
  have part := (List.filter_append_perm f j).length_eq
  rw [List.length_append] at part
  have same : l ⊆ j.filter f := by
    intro x hx
    obtain ⟨a,b⟩ := sub x hx
    exact List.mem_filter.mpr ⟨(ej.2 x).mpr a,by simp [f,b]⟩
  have cover : union ⊆ j.filter (fun x => !f x) ++ k := by
    intro x hx
    apply List.mem_append.mpr
    by_cases b : K x
    · exact .inr ((ek.2 x).mpr b)
    · exact .inl (List.mem_filter.mpr ⟨(ej.2 x).mpr (((eu.2 x).mp hx).resolve_right b),
        by simp [f,b]⟩)
  have total := eu.1.length_le_of_subset cover
  rw [List.length_append] at total
  have common := nd.length_le_of_subset same
  omega

private theorem shared_three
    (hub : ∀ i ∈ s.all, G.adj s.hub i)
    (yv : G.adj s.y s.v) (lw : G.adj s.l s.w)
    (left : Paid G J s.y s.v) (right : Paid G K s.l s.w)
    (vw : ∃ z, ¬ J z ∧ ¬ K z ∧ Triangle G s.v s.w z) :
    [s.hub,s.v,s.w].Nodup ∧ ∀ t ∈ [s.hub,s.v,s.w], J t ∧ K t := by
  obtain ⟨z,dj,dk,tr⟩ := vw
  have jw := (left.force (.inr rfl) dj tr).1
  have kv := (right.force (.inr rfl) dk ⟨G.symm tr.1,tr.2.2,tr.2.1⟩).1
  have hv := hub s.v (by simp [Six.all,Six.base])
  have hw := hub s.w (by simp [Six.all,Six.base])
  have ja : J s.hub := Classical.byContradiction fun n =>
    (left.force (.inl rfl) n
      ⟨yv,G.symm (hub s.y (by simp [Six.all,Six.base])),G.symm hv⟩).2 (.inr rfl)
  have ka : K s.hub := Classical.byContradiction fun n =>
    (right.force (.inl rfl) n
      ⟨lw,G.symm (hub s.l (by simp [Six.all,Six.base])),G.symm hw⟩).2 (.inr rfl)
  have ne : ∀ {r t}, G.adj r t → r ≠ t := by
    rintro r _ e rfl
    exact G.loopless _ e
  refine ⟨by simp [ne hv,ne hw,ne tr.1],?_⟩
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨ja,ka⟩
  · exact ⟨left.second,kv⟩
  · exact ⟨jw,right.second⟩

/-- The active vw crossing accounts for v,w in the intersection.
The hub is compulsory for each paid pair. No fourth point fits. -/
theorem of_nines
    (free : NoFour G (fun _ => True)) (nd : s.all.Nodup)
    (hub : ∀ i ∈ s.all, G.adj s.hub i)
    (yv : G.adj s.y s.v) (lw : G.adj s.l s.w)
    (left : Paid G J s.y s.v) (right : Paid G K s.l s.w)
    (exterior : ∀ z, D z → ¬ J z ∧ ¬ K z)
    (uy : ∃ z, ¬ J z ∧ Triangle G s.u s.y z)
    (xl : ∃ z, ¬ K z ∧ Triangle G s.x s.l z)
    (vw : ∃ z, ¬ J z ∧ ¬ K z ∧ Triangle G s.v s.w z)
    {j k union : List V} (ej : Enum J j) (ek : Enum K k)
    (eu : Enum (fun x => J x ∨ K x) union)
    (nj : j.length = 9) (nk : k.length = 9) (big : 15 ≤ union.length) :
    PaidRows G J K D s := by
  refine of_active free nd hub yv lw left right exterior ?_ uy xl
  obtain ⟨distinct,common⟩ := shared_three hub yv lw left right vw
  intro x jx kx
  apply Classical.byContradiction
  intro n
  have four : [x,s.hub,s.v,s.w].Nodup :=
    List.nodup_cons.mpr ⟨by simpa using n,distinct⟩
  have count := shared_count ej ek eu _ four (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨jx,kx⟩
    · exact common t h)
  simp [nj,nk] at count
  omega

/-- A supplied row on either arm contradicts the smaller-cap order bound.
The row witness is local to its arm. No closure hypothesis is needed. -/
theorem paid_row_contradiction (paid : PaidRows G J K D s)
    (row : (∃ U, Row G D U s.armU) ∨ (∃ U, Row G D U s.armX))
    {C : Nat} (capG : Cap G C) {old : List V} (enumD : Enum D old)
    (ram : Nat → Nat) (size : ram (C-3) - 1 ≤ old.length)
    (smaller : ∀ (g : Graph (Sum V Bool)) (d : Sum V Bool → Prop) (l : List (Sum V Bool)),
      Enum d l → NoFour g d →
      (∀ xs : List (Sum V Bool), xs.Nodup → SafeIn g d (fun z => z ∈ xs) → xs.length ≤ C-3) →
      l.length ≤ ram (C-3)) : False := by
  obtain ⟨ou,ox⟩ := ordinary_both paid
  rcases row with ⟨_,hu⟩ | ⟨_,hx⟩
  · exact boundary ou hu capG enumD ram size smaller
  · exact boundary ox hx capG enumD ram size smaller

/-- Enumerate the full exterior and count it without assuming a subtraction formula. -/
theorem paid_exterior_size {vertices union : List V}
    (allV : Enum (fun _ => True) vertices)
    (eu : Enum (fun z => J z ∨ K z) union)
    (outside : ∀ z, D z ↔ ¬ J z ∧ ¬ K z)
    {C : Nat} (ram : Nat → Nat) (order : vertices.length = ram C + 1)
    (fifteen : union.length = 15) (gap : 13 ≤ ram C - ram (C-3)) :
    ∃ old : List V, Enum D old ∧ old.length + 15 = vertices.length ∧
      ram (C-3) - 1 ≤ old.length := by
  classical
  let old := vertices.filter (fun z => decide (D z))
  have ed : Enum D old := by
    refine ⟨List.filter_sublist.nodup allV.1,?_⟩
    intro z
    simp [old,allV.2]
  have nd : (old ++ union).Nodup := by
    refine List.nodup_append.mpr ⟨ed.1,eu.1,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨nj,nk⟩ := (outside x).mp ((ed.2 x).mp hx)
    exact ((eu.2 x).mp hy).elim nj nk
  have cover : vertices ⊆ old ++ union := by
    intro z _
    apply List.mem_append.mpr
    by_cases h : J z ∨ K z
    · exact .inr ((eu.2 z).mpr h)
    · exact .inl ((ed.2 z).mpr ((outside z).mpr
        ⟨fun j => h (.inl j), fun k => h (.inr k)⟩))
  have back : old ++ union ⊆ vertices := fun z _ => (allV.2 z).mpr trivial
  have count := Nat.le_antisymm (nd.length_le_of_subset back)
    (allV.1.length_le_of_subset cover)
  rw [List.length_append,fifteen] at count
  exact ⟨old,ed,count,by omega⟩

/-- At first-failure order the fifteen-label deletion and the gap supply
the entire size input to the either-arm comparison. -/
theorem paid_row_gap_contradiction (paid : PaidRows G J K D s)
    (full : ∀ z, ¬ J z → ¬ K z → D z)
    (row : (∃ U, Row G D U s.armU) ∨ (∃ U, Row G D U s.armX))
    {C : Nat} (capG : Cap G C) {vertices union : List V}
    (allV : Enum (fun _ => True) vertices)
    (eu : Enum (fun z => J z ∨ K z) union)
    (ram : Nat → Nat) (order : vertices.length = ram C + 1)
    (fifteen : union.length = 15) (gap : 13 ≤ ram C - ram (C-3))
    (smaller : ∀ (g : Graph (Sum V Bool)) (d : Sum V Bool → Prop) (l : List (Sum V Bool)),
      Enum d l → NoFour g d →
      (∀ xs : List (Sum V Bool), xs.Nodup → SafeIn g d (fun z => z ∈ xs) → xs.length ≤ C-3) →
      l.length ≤ ram (C-3)) : False := by
  have outside : ∀ z, D z ↔ ¬ J z ∧ ¬ K z :=
    fun z => ⟨paid.exterior z, fun h => full z h.1 h.2⟩
  obtain ⟨_,ed,_,size⟩ := paid_exterior_size allV eu outside ram order fifteen gap
  exact paid_row_contradiction paid row capG ed ram size smaller

/-- Start with the two paid nines and active tips. The row is on
the full common exterior, and only a lower bound on the union is needed. -/
theorem nines_gap_contradiction
    (free : NoFour G (fun _ => True)) (nd : s.all.Nodup)
    (hub : ∀ i ∈ s.all, G.adj s.hub i)
    (yv : G.adj s.y s.v) (lw : G.adj s.l s.w)
    (left : Paid G J s.y s.v) (right : Paid G K s.l s.w)
    (uy : ∃ z, ¬ J z ∧ Triangle G s.u s.y z)
    (xl : ∃ z, ¬ K z ∧ Triangle G s.x s.l z)
    (vw : ∃ z, ¬ J z ∧ ¬ K z ∧ Triangle G s.v s.w z)
    {j k union : List V} (ej : Enum J j) (ek : Enum K k)
    (eu : Enum (fun z => J z ∨ K z) union)
    (nj : j.length = 9) (nk : k.length = 9) (big : 15 ≤ union.length)
    (row : (∃ U, Row G (fun z => ¬ J z ∧ ¬ K z) U s.armU) ∨
           (∃ U, Row G (fun z => ¬ J z ∧ ¬ K z) U s.armX))
    {C : Nat} (capG : Cap G C) {vertices : List V}
    (allV : Enum (fun _ => True) vertices)
    (ram : Nat → Nat) (order : vertices.length = ram C + 1)
    (gap : 13 ≤ ram C - ram (C-3))
    (smaller : ∀ (g : Graph (Sum V Bool)) (d : Sum V Bool → Prop) (l : List (Sum V Bool)),
      Enum d l → NoFour g d →
      (∀ xs : List (Sum V Bool), xs.Nodup → SafeIn g d (fun z => z ∈ xs) → xs.length ≤ C-3) →
      l.length ≤ ram (C-3)) : False := by
  have paid := of_nines (D := fun z => ¬ J z ∧ ¬ K z) free nd hub yv lw left right
    (fun _ h => h) uy xl vw ej ek eu nj nk big
  obtain ⟨distinct,common⟩ := shared_three hub yv lw left right vw
  have count := shared_count ej ek eu _ distinct common
  simp [nj,nk] at count
  have fifteen : union.length = 15 := by omega
  exact paid_row_gap_contradiction paid (fun _ nj' nk' => ⟨nj',nk'⟩)
    row capG allV eu ram order fifteen gap smaller

#print axioms Paid.force
#print axioms of_active
#print axioms of_nines
#print axioms PaidRows.base_crossing
#print axioms PaidRows.ordinary_u
#print axioms PaidRows.ordinary_x
#print axioms ordinary_both
#print axioms paid_row_contradiction
#print axioms paid_exterior_size
#print axioms paid_row_gap_contradiction
#print axioms nines_gap_contradiction
end Erdos151.TwoReturn
