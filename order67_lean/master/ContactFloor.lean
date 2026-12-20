import order67_lean.lowerprices.Payments

namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LowerPrices.Pay
open scoped Classical

variable {G : Host} {v x y z : V}

/-- An outsider can be adjoined to the safe set if it creates neither
a bare edge nor a triangle. -/
private def fits (G : Host) (A : Set67) (x : V) : Prop :=
  (∀ y, A y → ¬ Bare G x y) ∧ ∀ y, A y → ∀ z, A z → ¬ Tri G x y z

private theorem safe_fit {A : Set67} (s : Safe G A) (f : fits G A x) :
    Safe G (fun t => t = x ∨ A t) := by
  constructor
  · rintro a (rfl|ha) b (rfl|hb) c (rfl|hc) h
    · exact G.loopless _ h.1
    · exact G.loopless _ h.1
    · exact G.loopless _ h.2.2
    · exact f.2 _ hb _ hc h
    · exact G.loopless _ h.2.1
    · exact f.2 _ hc _ ha h.rotate
    · exact f.2 _ ha _ hb h.rotate.rotate
    · exact s.1 _ ha _ hb _ hc h
  · rintro a (rfl|ha) b (rfl|hb) h
    · exact G.loopless _ h.1
    · exact f.1 _ hb h
    · exact f.1 _ ha ⟨G.symm h.1,fun ⟨t,p,q⟩ => h.2 ⟨t,q,p⟩⟩
    · exact s.2 _ ha _ hb h

private theorem add_one {A : Set67} (off : ¬ A x) :
    count A < count (fun t => t = x ∨ A t) :=
  count_lt (fun _ h => .inr h) (.inl rfl) off

private def repair (G : Host) (v x y : V) : Prop :=
  outsider G v x ∧ G.adj v y ∧ G.adj x y ∧ fits G (fun z => G.adj v z ∧ z ≠ y) x

private noncomputable def weightAt (G : Host) (v x y : V) : Int :=
  keep (repair G v x y) (if Bare G x y then 2 else 1)

/-- Any two distinct outsiders repaired at one anchor must be adjacent.
Otherwise both fit after the anchor is removed. -/
private theorem pair_adj (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (a : repair G v x y) (b : repair G v z y) (ne : x ≠ z) : G.adj x z := by
  apply Classical.byContradiction
  intro no
  let S := fun t => G.adj v t ∧ t ≠ y
  have s : Safe G S := ⟨fun i p j q l r => k v i j l p.1 q.1 r.1,
    fun _ p _ q e => e.2 ⟨v,p.1,q.1⟩⟩
  have fit : fits G (fun t => t = x ∨ S t) z := by
    constructor
    · rintro t (rfl|ht) h
      · exact no (G.symm h.1)
      · exact b.2.2.2.1 t ht h
    · rintro p (rfl|hp) q (rfl|hq) h
      · exact no (G.symm h.1)
      · exact no (G.symm h.1)
      · exact no h.2.2
      · exact b.2.2.2.2 p hp q hq h
  have lim := cap _ (safe_fit (safe_fit s a.2.2.2) fit)
  have one := add_one (A := S) (x := x) (fun h => a.1.2 h.1)
  have two := add_one (A := fun t => t = x ∨ S t) (x := z)
    (fun h => h.elim ne.symm (fun q => b.1.2 q.1))
  have size : degree G v ≤ count S + count (fun t => t = y) := by
    apply count_cover_le
    intro t ht
    by_cases e : t = y
    · exact .inr e
    exact .inl ⟨ht,e⟩
  rw [count_singleton] at size
  have : count S + 2 ≤ 13 := Nat.le_trans (Nat.succ_le_succ one) (Nat.le_trans two lim)
  omega

private theorem col_bound (k : K4Free G) (cap : Cap G) (d : degree G v = 13) (y : V) :
    Exterior41.total (fun x => weightAt G v x y) ≤ keep (G.adj v y) 2 := by
  let R := fun x => repair G v x y
  by_cases edge : G.adj v y
  · rw [keep,if_pos edge]
    by_cases bare : ∃ x, R x ∧ Bare G x y
    · obtain ⟨x,hx,b⟩ := bare
      have le : count R ≤ 1 := by
        rw [← count_singleton x]
        apply count_mono
        intro z hz
        exact Classical.byContradiction fun ne =>
          b.2 ⟨z,pair_adj k cap d hz hx ne,hz.2.2.1⟩
      apply Int.le_trans (b := Exterior41.total fun z => keep (R z) 2)
      · apply Exterior41.total_le
        intro z
        by_cases hz : R z <;> simp only [weightAt,keep,show repair G v z y = R z from rfl,hz,
          if_false,if_true] <;> first | omega | (split <;> omega)
      rw [total_keep]
      omega
    have le : count R ≤ 2 := by
      by_cases any : ∃ x, R x
      · obtain ⟨x,hx⟩ := any
        let S := fun z => R z ∧ z ≠ x
        have b : count S ≤ 1 := by
          by_cases some : ∃ z, S z
          · obtain ⟨z,hz⟩ := some
            rw [← count_singleton z]
            apply count_mono
            intro t ht
            exact Classical.byContradiction fun ne =>
              k y x z t (G.symm hx.2.2.1) (G.symm hz.1.2.2.1) (G.symm ht.1.2.2.1)
                ⟨pair_adj k cap d hx hz.1 hz.2.symm,pair_adj k cap d hz.1 ht.1 (Ne.symm ne),
                  pair_adj k cap d ht.1 hx ht.2⟩
          rw [count_empty (fun z h => some ⟨z,h⟩)]
          omega
        have c : count R ≤ count S + count (fun t => t = x) := by
          apply count_cover_le
          intro t ht
          by_cases e : t = x
          · exact .inr e
          exact .inl ⟨ht,e⟩
        rw [count_singleton] at c
        omega
      rw [count_empty (fun x h => any ⟨x,h⟩)]
      omega
    apply Int.le_trans (b := Exterior41.total fun z => keep (R z) 1)
    · apply Exterior41.total_le
      intro z
      by_cases hz : repair G v z y
      · have n : ¬ Bare G z y := fun t => bare ⟨z,hz,t⟩
        simp [weightAt,keep,hz,R,n]
      simp [weightAt,keep,hz,R]
    rw [indicator]
    omega
  · simp [weightAt,keep,repair,edge]

private def central (G : Host) (v x y : V) : Prop :=
  G.adj v y ∧ G.adj x y ∧ ∃ z, G.adj v z ∧ G.adj x z ∧ G.adj y z

private theorem endpoints (p : G.adj v y) (q : G.adj v z) (t : Tri G x y z) :
    central G v x y ∧ central G v x z :=
  ⟨⟨p,t.1,z,q,G.symm t.2.2,t.2.1⟩,⟨q,G.symm t.2.2,y,p,t.1,G.symm t.2.1⟩⟩

private theorem only_third {S : Set67} {a b : V}
    (small : count S ≤ 3) (p : S y) (q : S z) (ne : y ≠ z)
    (ha : S a) (ay : a ≠ y) (az : a ≠ z) (hb : S b) (by' : b ≠ y) (bz : b ≠ z) :
    a = b := by
  let D := fun t => S t ∧ t ≠ y
  let E := fun t => D t ∧ t ≠ z
  have one : count D < count S := count_lt (fun _ h => h.1) p (fun h => h.2 rfl)
  have two : count E < count D := count_lt (fun _ h => h.1) (v := z) ⟨q,ne.symm⟩ (fun h => h.2 rfl)
  exact Exterior41.one (A := E) (by omega) ⟨⟨ha,ay⟩,az⟩ ⟨⟨hb,by'⟩,bz⟩

private theorem bare_zero (b : B G v x = 0) (a : G.adj v y) : ¬ Bare G x y := by
  intro h
  have le : count (fun i => i = y) ≤ B G v x := count_mono fun i e => e.symm ▸ ⟨a,h⟩
  rw [count_singleton] at le
  omega

private theorem fails_swap (o : outsider G v x) (b : B G v x = 0)
    (p : central G v x y) (q : central G v x z) (ne : y ≠ z)
    (few : U G v x ≤ 3) (bad : ¬ repair G v x y) :
    ∃ t, central G v x t ∧ t ≠ y ∧ t ≠ z ∧ G.adj z t := by
  apply Classical.byContradiction
  intro no
  refine bad ⟨o,p.1,p.2.1,fun _ h => bare_zero b h.1,?_⟩
  intro a ha c hc t
  obtain ⟨l,r⟩ := endpoints ha.1 hc.1 t
  by_cases ea : a = z
  · subst a
    exact no ⟨c,r,hc.2,fun e => G.loopless _ (e ▸ t.2.1),t.2.1⟩
  by_cases ec : c = z
  · subst c
    exact no ⟨a,l,ha.2,ea,G.symm t.2.1⟩
  have eq := only_third few p q ne l ha.2 ea r hc.2 ec
  exact G.loopless _ (eq ▸ t.2.1)

private theorem two_vertices {S : Set67} (a : S y) (b : S z) (ne : y ≠ z) :
    2 ≤ count S := by
  have h := count_disjoint_le (U := S) (S := fun i => i = y) (T := fun i => i = z)
    (fun _ e => e.symm ▸ a) (fun _ e => e.symm ▸ b) (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at h
  exact h

private theorem one_charge (r : repair G v x y) :
    (if Bare G x y then (2 : Int) else 1) ≤ Exterior41.total (weightAt G v x) := by
  have le : Exterior41.total (fun t => keep (t = y) (if Bare G x y then 2 else 1)) ≤
      Exterior41.total (weightAt G v x) := by
    apply Exterior41.total_le
    intro t
    by_cases e : t = y
    · subst t; simp [weightAt,keep,r]
    simp only [weightAt,keep,if_neg e]
    split <;> first | omega | (split <;> omega)
  rw [total_keep,count_singleton] at le
  simpa using le

private theorem two_charges (r : repair G v x y) (s : repair G v x z) (ne : y ≠ z) :
    2 ≤ Exterior41.total (weightAt G v x) := by
  have le : Exterior41.total (fun t => keep (repair G v x t) 1) ≤
      Exterior41.total (weightAt G v x) := by
    apply Exterior41.total_le
    intro t
    unfold weightAt keep
    split <;> first | omega | (split <;> omega)
  rw [indicator] at le
  have := two_vertices (S := repair G v x) r s ne
  omega

private theorem row_bound (k : K4Free G) (cap : Cap G) (d : degree G v = 13) (x : V) :
    keep (outsider G v x) 4 ≤
      keep (outsider G v x) (min 4 (cost G v x)) + Exterior41.total (weightAt G v x) := by
  have nonneg : 0 ≤ Exterior41.total (weightAt G v x) := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply Exterior41.total_le
    intro t
    unfold weightAt keep
    split <;> first | omega | (split <;> omega)
  by_cases o : outsider G v x
  · rw [keep,if_pos o,keep,if_pos o]
    unfold cost
    by_cases big : 4 ≤ 2 * B G v x + U G v x
    · omega
    by_cases tri : ∃ y z, G.adj v y ∧ G.adj v z ∧ Tri G x y z
    · obtain ⟨y,z,p,q,t⟩ := tri
      obtain ⟨l,r⟩ := endpoints p q t
      have ne : y ≠ z := fun e => G.loopless _ (e ▸ t.2.1)
      have two : 2 ≤ U G v x := two_vertices l r ne
      have b : B G v x = 0 := by omega
      have few : U G v x ≤ 3 := by omega
      by_cases a : repair G v x y
      · by_cases c : repair G v x z
        · have := two_charges a c ne
          omega
        obtain ⟨w,u,wz,wy,_⟩ := fails_swap o b r l ne.symm few c
        have more : 2 < U G v x :=
          Nat.lt_of_le_of_lt (two_vertices (S := fun i => central G v x i ∧ i ≠ w)
            ⟨l,wy.symm⟩ ⟨r,wz.symm⟩ ne)
            (count_lt (fun _ h => h.1) u (fun h => h.2 rfl))
        have := one_charge a
        split at this <;> omega
      obtain ⟨w,u,wy,wz,zw⟩ := fails_swap o b l r ne few a
      by_cases c : repair G v x z
      · have more : 2 < U G v x :=
          Nat.lt_of_le_of_lt (two_vertices (S := fun i => central G v x i ∧ i ≠ w)
            ⟨l,wy.symm⟩ ⟨r,wz.symm⟩ ne)
            (count_lt (fun _ h => h.1) u (fun h => h.2 rfl))
        have := one_charge c
        split at this <;> omega
      obtain ⟨a',u',az,ay,ya⟩ := fails_swap o b r l ne.symm few c
      have eq := only_third few l r ne u wy wz u' ay az
      exact False.elim (k v y z w p q u.1 ⟨t.2.1,zw,G.symm (eq.symm ▸ ya)⟩)
    by_cases edge : ∃ y, G.adj v y ∧ Bare G x y
    · obtain ⟨y,p,q⟩ := edge
      have pos : 1 ≤ B G v x := by
        rw [← count_singleton y]
        exact count_mono (fun _ e => e.symm ▸ ⟨p,q⟩)
      have s : repair G v x y := by
        refine ⟨o,p,q.1,?_,fun i a j b h => tri ⟨i,j,a.1,b.1,h⟩⟩
        intro z hz e
        have two : 2 ≤ B G v x := two_vertices ⟨hz.1,e⟩ ⟨p,q⟩ hz.2
        omega
      have h := one_charge s
      rw [if_pos q] at h
      omega
    have f : fits G (G.adj v) x :=
      ⟨fun i p h => edge ⟨i,p,h⟩,fun i p j q h => tri ⟨i,j,p,q,h⟩⟩
    have size : degree G v < 13 := Nat.lt_of_lt_of_le (add_one o.2)
      (cap _ (safe_fit (safe_neighbourhood k v) f))
    omega
  simp [keep,o,nonneg]

/-- At degree thirteen a neighbourhood is saturated. The missed charges
are repaired at its thirteen anchors, at most two per anchor. -/
theorem basic13 (k : K4Free G) (cap : Cap G) (d : degree G v = 13) :
    186 ≤ basic G v := by
  have rows := Exterior41.total_le (row_bound k cap d)
  rw [total_add,total_keep,transpose] at rows
  have cols := Exterior41.total_le (col_bound k cap d)
  rw [total_keep] at cols
  have c : 67 ≤ count (outsider G v) + degree G v + 1 := by
    let W := fun x => outsider G v x ∨ G.adj v x
    have first : count W ≤ count (outsider G v) + degree G v := count_cover_le fun _ h => h
    have second : count (fun _ : V => True) ≤ count W + count (fun t => t = v) := by
      apply count_cover_le
      intro t _
      by_cases e : t = v
      · exact .inr e
      by_cases a : G.adj v t
      · exact .inl (.inr a)
      exact .inl (.inl ⟨e,a⟩)
    rw [count_all,count_singleton] at second
    omega
  change count (G.adj v) = 13 at d
  change 67 ≤ count (outsider G v) + count (G.adj v) + 1 at c
  unfold basic
  omega

/-- The scalar floor is zero through degree five. At degree thirteen
the repair bound supplies the entire floor for every bare degree. -/
theorem basic_of_middle (k : K4Free G) (cap : Cap G)
    (middle : ∀ v, 6 ≤ degree G v → degree G v ≤ 12 → bareDegree G v ≤ 8 →
      (contacts (degree G v) (bareDegree G v) : Int) ≤ basic G v)
    (v : V) (low : bareDegree G v ≤ 8) :
    (contacts (degree G v) (bareDegree G v) : Int) ≤ basic G v := by
  have d := degree_le k cap v
  have b := degree_split G v
  by_cases high : degree G v = 13
  · have table : ∀ i : Fin 9, contacts 13 i = 186 := by decide +kernel
    rw [high,table ⟨bareDegree G v,by omega⟩]
    exact basic13 k cap high
  by_cases small : degree G v ≤ 5
  · have table : ∀ i j : Fin 6, contacts i j = 0 := by decide +kernel
    rw [table ⟨degree G v,by omega⟩ ⟨bareDegree G v,by omega⟩]
    change 0 ≤ _
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply Exterior41.total_le
    intro x
    unfold keep cost
    split <;> omega
  exact middle v (by omega) (by omega) low

end Erdos151.Order67.Master
