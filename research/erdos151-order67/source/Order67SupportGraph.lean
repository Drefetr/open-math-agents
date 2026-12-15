
import Order67PrivateGroups
import Order67BarePacking

/-!
# Support graphs of independent twelve- and thirteen-sets

A double-contact outsider contributes an edge between its two bare anchors. Safe
replacements give constraints on the private outsiders associated with edges and
triangles of this support graph.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The anchors joined to a vertex by ambient bare edges. -/
noncomputable def bareSupport (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact I.filter (Bare G x)

@[simp] theorem mem_bareSupport {I : Finset (Fin n)} {a x : Fin n} :
    a ∈ bareSupport G I x ↔ a ∈ I ∧ Bare G x a := by
  classical
  simp [bareSupport]

theorem card_bareSupport (I : Finset (Fin n)) (x : Fin n) :
    (bareSupport G I x).card = bareContacts G I x := by
  classical
  rfl

private theorem support_bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem support_nonadj {I : Finset (Fin n)} {a x y : Fin n}
    (hx : a ∈ bareSupport G I x) (hy : a ∈ bareSupport G I y) : ¬ G.Adj x y := by
  intro h
  exact (mem_bareSupport.mp hx).2.2 ⟨y, h.symm, (mem_bareSupport.mp hy).2.1⟩

private theorem outside_of_support_mem {I : Finset (Fin n)} {a x : Fin n}
    (hI : G.IsIndepSet I) (h : a ∈ bareSupport G I x) : x ∉ I := by
  intro hx
  obtain ⟨ha, hxa, _⟩ := mem_bareSupport.mp h
  exact hI hx ha hxa.ne hxa

private theorem safe_union_independent_of_no_bare {A P : Finset (Fin n)}
    (hA : G.IsIndepSet A) (hP : G.IsIndepSet P)
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (support_bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

/-- Replacing deleted anchors by independent outsiders supported on those
anchors stays within any upper bound on the size of a safe set. -/
theorem card_replacements_add_card_le {I D P : Finset (Fin n)} {bound : ℕ}
    (hBound : ∀ S, Safe G S → S.card ≤ bound) (hI : G.IsIndepSet I)
    (hDI : D ⊆ I) (hIP : Disjoint I P) (hP : G.IsIndepSet P)
    (hSupports : ∀ x ∈ P, bareSupport G I x ⊆ D) :
    P.card + I.card ≤ D.card + bound := by
  have hA : G.IsIndepSet (I \ D : Finset (Fin n)) := by
    intro x hx y hy hne
    exact hI (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne
  have hSafe : Safe G ((I \ D) ∪ P) :=
    safe_union_independent_of_no_bare hA hP (by
      intro a ha p hp hbare
      obtain ⟨haI, haD⟩ := mem_sdiff.mp ha
      exact haD (hSupports p hp (mem_bareSupport.mpr ⟨haI, support_bare_symm hbare⟩)))
  have hb := hBound _ hSafe
  rw [card_union_of_disjoint (hIP.mono_left sdiff_subset)] at hb
  have hrest := card_sdiff_add_card_eq_card hDI
  omega

/-- At an independent thirteen-set, independent outsiders whose bare
supports lie in deleted anchors cannot outnumber those anchors. -/
theorem card_replacements_le_card_deleted {I D P : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (hDI : D ⊆ I) (hIP : Disjoint I P) (hP : G.IsIndepSet P)
    (hSupports : ∀ x ∈ P, bareSupport G I x ⊆ D) :
    P.card ≤ D.card := by
  have h := card_replacements_add_card_le hNo14 hI hDI hIP hP hSupports
  omega

/-- An anchor of an independent twelve has at most two bare-private outsiders
when every safe set has size at most thirteen. -/
theorem barePrivate_card_le_two_of_independent_twelve {I P : Finset (Fin n)} {a : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12) (ha : a ∈ I)
    (hPrivate : ∀ p ∈ P, bareSupport G I p = {a}) : P.card ≤ 2 := by
  have hSupport : ∀ p ∈ P, a ∈ bareSupport G I p := by
    intro p hp
    simp [hPrivate p hp]
  have hDisjoint : Disjoint I P :=
    disjoint_left.mpr fun _ hxI hxP => outside_of_support_mem hI (hSupport _ hxP) hxI
  have hIndependent : G.IsIndepSet P := by
    intro p hp q hq _
    exact support_nonadj (hSupport p hp) (hSupport q hq)
  have h := card_replacements_add_card_le (D := {a}) hNo14 hI
    (singleton_subset_iff.mpr ha) hDisjoint hIndependent
    (fun p hp => by rw [hPrivate p hp])
  rw [card_singleton, hcard] at h
  omega

/-- Two distinct outsiders with no bare support at an independent twelve
must be ordinarily adjacent. Otherwise both can be added safely. -/
theorem bareUncovered_adj_of_independent_twelve {I : Finset (Fin n)} {x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (hxSupport : bareSupport G I x = ∅) (hySupport : bareSupport G I y = ∅) :
    G.Adj x y := by
  by_contra hAdj
  have hIndependent : G.IsIndepSet ({x, y} : Finset (Fin n)) := by
    intro u hu v hv hneUV hUV
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hneUV rfl
    · exact hAdj hUV
    · exact hAdj hUV.symm
    · exact hneUV rfl
  have hDisjoint : Disjoint I ({x, y} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro u huI hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx huI
    · exact hy huI
  have h := card_replacements_add_card_le (D := ∅) hNo14 hI
    (empty_subset I) hDisjoint hIndependent (by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [hxSupport, hySupport])
  simp [hne, hcard] at h

/-- There are no bare residual outsiders at an independent thirteen-set. -/
theorem bareSupport_nonempty_of_independent_thirteen {I : Finset (Fin n)} {x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13) (hx : x ∉ I) :
    (bareSupport G I x).Nonempty := by
  obtain ⟨a, ha, hax⟩ := bare_contact_of_independent_thirteen hNo14 hI hcard hx
  exact ⟨a, mem_bareSupport.mpr ⟨ha, support_bare_symm hax⟩⟩

/-- At an independent thirteen-set an anchor has at most one private outsider. -/
theorem barePrivate_unique_of_independent_thirteen {I : Finset (Fin n)} {a x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (hx : bareSupport G I x = {a}) (hy : bareSupport G I y = {a}) : x = y := by
  classical
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hay : a ∈ bareSupport G I y := by simp [hy]
  have ha := (mem_bareSupport.mp hax).1
  have hxo := outside_of_support_mem hI hax
  have hyo := outside_of_support_mem hI hay
  have hbound := bare_private_card_le_one_of_independent_thirteen
    (P := {x,y}) hNo14 hI hcard ha (by simp [Finset.disjoint_insert_right, hxo, hyo]) (by
      intro p hp
      have he : bareSupport G I p = {a} := by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hpa : a ∈ bareSupport G I p := by simp [he]
      refine ⟨support_bare_symm (mem_bareSupport.mp hpa).2, ?_⟩
      intro b hb hbp
      have hb' : b ∈ bareSupport G I p :=
        mem_bareSupport.mpr ⟨mem_of_mem_erase hb, support_bare_symm hbp⟩
      rw [he, mem_singleton] at hb'
      exact (mem_erase.mp hb).1 hb')
  by_contra! hne
  simp [hne] at hbound

private theorem triangle_independent {x y z : Fin n}
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
    G.IsIndepSet ({x,y,z} : Finset (Fin n)) := by
  intro u hu v hv hne hadj
  simp only [Finset.mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact hne rfl
    | exact hxy hadj
    | exact hxy hadj.symm
    | exact hxz hadj
    | exact hxz hadj.symm
    | exact hyz hadj
    | exact hyz hadj.symm

private theorem quad_independent {w x y z : Fin n}
    (hwx : ¬ G.Adj w x) (hwy : ¬ G.Adj w y) (hwz : ¬ G.Adj w z)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
    G.IsIndepSet ({w,x,y,z} : Finset (Fin n)) := by
  intro u hu v hv hne hadj
  simp only [Finset.mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact hne rfl
  · rcases hv with rfl | rfl | rfl <;> first | exact hwx hadj | exact hwy hadj | exact hwz hadj
  · rcases hu with rfl | rfl | rfl <;>
      first | exact hwx hadj.symm | exact hwy hadj.symm | exact hwz hadj.symm
  · have hu' : u ∈ ({x,y,z} : Finset (Fin n)) := by simpa only [mem_insert, mem_singleton]
    have hv' : v ∈ ({x,y,z} : Finset (Fin n)) := by simpa only [mem_insert, mem_singleton]
    exact triangle_independent hxy hxz hyz hu' hv' hne hadj

private theorem indep_insert_of_nonadj {P : Finset (Fin n)} {x : Fin n}
    (hP : G.IsIndepSet P) (hAdj : ∀ y ∈ P, ¬ G.Adj x y) :
    G.IsIndepSet (insert x P : Finset (Fin n)) := by
  classical
  intro u hu v hv hne huv
  simp only [Finset.mem_coe, mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact hne rfl
  · exact hAdj v hv huv
  · exact hAdj u hu huv.symm
  · exact hP hu hv hne huv

/-- At an independent twelve, the supported independent outsiders can
outnumber their deleted anchors by at most one. -/
theorem card_supported_replacements_le_card_deleted_add_one {I D P : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12) (hDI : D ⊆ I)
    (hP : G.IsIndepSet P)
    (hSupports : ∀ x ∈ P, (bareSupport G I x).Nonempty ∧ bareSupport G I x ⊆ D) :
    P.card ≤ D.card + 1 := by
  have hIP : Disjoint I P := disjoint_left.mpr fun _ hxI hxP => by
    obtain ⟨_, ha⟩ := (hSupports _ hxP).1
    exact outside_of_support_mem hI ha hxI
  have h := card_replacements_add_card_le hNo14 hI hDI hIP hP
    (fun x hx => (hSupports x hx).2)
  omega

/-- Two private outsiders at an anchor force uniqueness of each incident
exact double-contact witness in the support graph of a twelve. -/
theorem bareDouble_unique_at_two_privates_of_independent_twelve
    {I : Finset (Fin n)} {a b p q x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12) (hab : a ≠ b) (hpq : p ≠ q)
    (hp : bareSupport G I p = {a}) (hq : bareSupport G I q = {a})
    (hx : bareSupport G I x = {a, b}) (hy : bareSupport G I y = {a, b}) : x = y := by
  classical
  by_contra hxy
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have haq : a ∈ bareSupport G I q := by simp [hq]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hay : a ∈ bareSupport G I y := by simp [hy]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hby : b ∈ bareSupport G I y := by simp [hy]
  have hpx : p ≠ x := by intro h; simp [← h, hp, hab.symm] at hbx
  have hpy : p ≠ y := by intro h; simp [← h, hp, hab.symm] at hby
  have hqx : q ≠ x := by intro h; simp [← h, hq, hab.symm] at hbx
  have hqy : q ≠ y := by intro h; simp [← h, hq, hab.symm] at hby
  have h := card_supported_replacements_le_card_deleted_add_one
    (D := {a, b}) (P := {p, q, x, y}) hNo14 hI hcard
    (by simp [insert_subset_iff, (mem_bareSupport.mp hax).1, (mem_bareSupport.mp hbx).1])
    (quad_independent (support_nonadj hap haq) (support_nonadj hap hax)
      (support_nonadj hap hay) (support_nonadj haq hax)
      (support_nonadj haq hay) (support_nonadj hax hay))
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hp, hq, hx, hy])
  simp [hab, hpq, hpx, hpy, hqx, hqy, hxy] at h

/-- A private outsider at a support neighbor hits the private pair at the
first anchor. -/
theorem adj_one_of_two_privates_of_bareDouble {I : Finset (Fin n)}
    {a b p q r x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12) (hab : a ≠ b) (hpq : p ≠ q)
    (hp : bareSupport G I p = {a}) (hq : bareSupport G I q = {a})
    (hr : bareSupport G I r = {b}) (hx : bareSupport G I x = {a, b}) :
    G.Adj p r ∨ G.Adj q r := by
  classical
  by_contra! hAdj
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have haq : a ∈ bareSupport G I q := by simp [hq]
  have hbr : b ∈ bareSupport G I r := by simp [hr]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hpr : p ≠ r := by intro h; simp [← h, hp, hab.symm] at hbr
  have hqr : q ≠ r := by intro h; simp [← h, hq, hab.symm] at hbr
  have hpx : p ≠ x := by intro h; simp [← h, hp, hab.symm] at hbx
  have hqx : q ≠ x := by intro h; simp [← h, hq, hab.symm] at hbx
  have hrx : r ≠ x := by intro h; simp [← h, hr, hab] at hax
  have h := card_supported_replacements_le_card_deleted_add_one
    (D := {a, b}) (P := {p, q, r, x}) hNo14 hI hcard
    (by simp [insert_subset_iff, (mem_bareSupport.mp hax).1, (mem_bareSupport.mp hbx).1])
    (quad_independent (support_nonadj hap haq) hAdj.1 (support_nonadj hap hax)
      hAdj.2 (support_nonadj haq hax) (support_nonadj hbr hbx))
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hp, hq, hr, hx])
  simp [hab, hpq, hpr, hpx, hqr, hqx, hrx] at h

/-- A support triangle forces its opposite witness to hit the private pair
at an anchor. -/
theorem adj_one_of_two_privates_opposite_bareDouble {I : Finset (Fin n)}
    {a b c p q x y z : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 12)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hpq : p ≠ q)
    (hp : bareSupport G I p = {a}) (hq : bareSupport G I q = {a})
    (hx : bareSupport G I x = {a, b}) (hy : bareSupport G I y = {a, c})
    (hz : bareSupport G I z = {b, c}) : G.Adj p z ∨ G.Adj q z := by
  classical
  by_contra! hAdj
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have haq : a ∈ bareSupport G I q := by simp [hq]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hay : a ∈ bareSupport G I y := by simp [hy]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hcy : c ∈ bareSupport G I y := by simp [hy]
  have hbz : b ∈ bareSupport G I z := by simp [hz]
  have hcz : c ∈ bareSupport G I z := by simp [hz]
  have hpx : p ≠ x := by intro h; simp [← h, hp, hab.symm] at hbx
  have hpy : p ≠ y := by intro h; simp [← h, hp, hac.symm] at hcy
  have hpz : p ≠ z := by intro h; simp [h, hz, hab, hac] at hap
  have hqx : q ≠ x := by intro h; simp [← h, hq, hab.symm] at hbx
  have hqy : q ≠ y := by intro h; simp [← h, hq, hac.symm] at hcy
  have hqz : q ≠ z := by intro h; simp [h, hz, hab, hac] at haq
  have hxy : x ≠ y := by intro h; simp [h, hy, hab.symm, hbc] at hbx
  have hxz : x ≠ z := by intro h; simp [h, hz, hab, hac] at hax
  have hyz : y ≠ z := by intro h; simp [h, hz, hab, hac] at hay
  have hIndependent : G.IsIndepSet ({p, q, x, y, z} : Finset (Fin n)) :=
    indep_insert_of_nonadj
      (quad_independent (support_nonadj haq hax) (support_nonadj haq hay) hAdj.2
        (support_nonadj hax hay) (support_nonadj hbx hbz) (support_nonadj hcy hcz))
      (by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact support_nonadj hap haq
        · exact support_nonadj hap hax
        · exact support_nonadj hap hay
        · exact hAdj.1)
  have h := card_supported_replacements_le_card_deleted_add_one
    (D := {a, b, c}) (P := {p, q, x, y, z}) hNo14 hI hcard
    (by simp [insert_subset_iff, (mem_bareSupport.mp hax).1, (mem_bareSupport.mp hbx).1,
      (mem_bareSupport.mp hcy).1]) hIndependent
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [hp, hq, hx, hy, hz])
  simp [hab, hac, hbc, hpq, hpx, hpy, hpz, hqx, hqy, hqz, hxy, hxz, hyz] at h

/-- A pair of anchors has at most one double-contact outsider when one endpoint
has a bare-private outsider. -/
theorem bareDouble_unique_of_independent_thirteen {I : Finset (Fin n)}
    {a b p x y : Fin n} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13) (hab : a ≠ b)
    (hp : bareSupport G I p = {a})
    (hx : bareSupport G I x = {a,b}) (hy : bareSupport G I y = {a,b}) : x = y := by
  classical
  by_contra! hxy
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hay : a ∈ bareSupport G I y := by simp [hy]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hpout := outside_of_support_mem hI hap
  have hxout := outside_of_support_mem hI hax
  have hyout := outside_of_support_mem hI hay
  have hpx : p ≠ x := by
    intro h
    simp [← h, hp, hab.symm] at hbx
  have hpy : p ≠ y := by
    intro h
    have hby : b ∈ bareSupport G I y := by simp [hy]
    simp [← h, hp, hab.symm] at hby
  have h := card_replacements_le_card_deleted (D := {a,b}) (P := {p,x,y})
    hNo14 hI hcard (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (mem_bareSupport.mp hax).1
      · exact (mem_bareSupport.mp hbx).1)
    (by simp [Finset.disjoint_insert_right, hpout, hxout, hyout])
    (triangle_independent (support_nonadj hap hax) (support_nonadj hap hay) (support_nonadj hax hay))
    (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hp, hx, hy])
  simp [hpx, hpy, hxy, hab] at h

/-- A double-contact outsider forces adjacency between the two private outsiders. -/
theorem adj_privates_of_bareDouble {I : Finset (Fin n)} {a b p q x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13) (hab : a ≠ b)
    (hp : bareSupport G I p = {a}) (hq : bareSupport G I q = {b})
    (hx : bareSupport G I x = {a,b}) : G.Adj p q := by
  classical
  by_contra! hpq
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have hbq : b ∈ bareSupport G I q := by simp [hq]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hpout := outside_of_support_mem hI hap
  have hqout := outside_of_support_mem hI hbq
  have hxout := outside_of_support_mem hI hax
  have hpq' : p ≠ q := by
    intro h
    simp [h, hq, hab] at hap
  have hpx : p ≠ x := by
    intro h
    simp [← h, hp, hab.symm] at hbx
  have hqx : q ≠ x := by
    intro h
    simp [← h, hq, hab] at hax
  have h := card_replacements_le_card_deleted (D := {a,b}) (P := {p,q,x})
    hNo14 hI hcard (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (mem_bareSupport.mp hax).1
      · exact (mem_bareSupport.mp hbx).1)
    (by simp [Finset.disjoint_insert_right, hpout, hqout, hxout])
    (triangle_independent hpq (support_nonadj hap hax) (support_nonadj hbq hbx))
    (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hp, hq, hx])
  simp [hpq', hpx, hqx, hab] at h

/-- A support triangle forces the private outsider at a vertex to be adjacent
to the double-contact outsider on the opposite edge. -/
theorem adj_private_opposite_bareDouble {I : Finset (Fin n)} {a b c p x y z : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : bareSupport G I p = {a}) (hx : bareSupport G I x = {a,b})
    (hy : bareSupport G I y = {a,c}) (hz : bareSupport G I z = {b,c}) :
    G.Adj p z := by
  classical
  by_contra! hpz
  have hap : a ∈ bareSupport G I p := by simp [hp]
  have hax : a ∈ bareSupport G I x := by simp [hx]
  have hay : a ∈ bareSupport G I y := by simp [hy]
  have hbx : b ∈ bareSupport G I x := by simp [hx]
  have hcy : c ∈ bareSupport G I y := by simp [hy]
  have hbz : b ∈ bareSupport G I z := by simp [hz]
  have hcz : c ∈ bareSupport G I z := by simp [hz]
  have hpout := outside_of_support_mem hI hap
  have hxout := outside_of_support_mem hI hax
  have hyout := outside_of_support_mem hI hay
  have hzout := outside_of_support_mem hI hbz
  have hp_x : p ≠ x := by intro h; simp [← h, hp, hab.symm] at hbx
  have hp_y : p ≠ y := by intro h; simp [← h, hp, hac.symm] at hcy
  have hp_z : p ≠ z := by intro h; simp [h, hz, hab, hac] at hap
  have hx_y : x ≠ y := by intro h; simp [h, hy, hab.symm, hbc] at hbx
  have hx_z : x ≠ z := by intro h; simp [h, hz, hab, hac] at hax
  have hy_z : y ≠ z := by intro h; simp [h, hz, hab, hac] at hay
  have h := card_replacements_le_card_deleted (D := {a,b,c}) (P := {p,x,y,z})
    hNo14 hI hcard
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (mem_bareSupport.mp hax).1
      · exact (mem_bareSupport.mp hbx).1
      · exact (mem_bareSupport.mp hcy).1)
    (by simp [Finset.disjoint_insert_right, hpout, hxout, hyout, hzout])
    (quad_independent (support_nonadj hap hax) (support_nonadj hap hay) hpz
      (support_nonadj hax hay) (support_nonadj hbx hbz) (support_nonadj hcy hcz))
    (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [hp, hx, hy, hz])
  simp [hp_x, hp_y, hp_z, hx_y, hx_z, hy_z, hab, hac, hbc] at h

/-- Effective bare-contact sum 95 for an independent thirteen-set at order 67
forces every anchor to have a unique private outsider. -/
theorem barePrivate_existsUnique_of_effective_95 {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 95)
    (a : I) : ∃! x, bareSupport G I x = {a.val} := by
  classical
  let O := univ \ I
  let P := O.filter (fun x => bareContacts G I x = 1)
  have hOcard : O.card = 54 := by
    have hsum := card_sdiff_add_card_eq_card (subset_univ I)
    simp only [hcard, card_univ, Fintype.card_fin] at hsum
    change O.card + 13 = 67 at hsum
    omega
  have hAll : O.filter (fun x => bareContacts G I x ≠ 0) = O := by
    ext x
    simp only [mem_filter]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    rw [← card_bareSupport]
    have hs := bareSupport_nonempty_of_independent_thirteen hNo14 hI hcard (mem_sdiff.mp hx).2
    exact card_ne_zero.mpr hs
  have hPcard : P.card = 13 := by
    have hsum := effective_sum_add_bare_private_count (G := G) I
    change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + P.card =
      2 * (O.filter (fun x => bareContacts G I x ≠ 0)).card at hsum
    rw [hEff, hAll, hOcard] at hsum
    omega
  have hExists : ∃ x, bareSupport G I x = {a.val} := by
    by_contra! hMissing
    have hPdisj : Disjoint I P := by
      refine disjoint_left.mpr ?_
      intro x hxi hx
      exact (mem_sdiff.mp (mem_filter.mp hx).1).2 hxi
    have hbound := bare_private_card_le_anchor_subset_of_independent_thirteen
      (A := I.erase a.val) hNo14 hI hcard (erase_subset _ _) hPdisj (by
        intro x hx
        have hone := (card_bareSupport (G := G) I x).trans (mem_filter.mp hx).2
        obtain ⟨b, hb⟩ := card_eq_one.mp hone
        have hbs : b ∈ bareSupport G I x := by rw [hb]; simp
        obtain ⟨hbi, hxb⟩ := mem_bareSupport.mp hbs
        have hne : b ≠ a.val := fun h => hMissing x (h ▸ hb)
        refine ⟨b, mem_erase.mpr ⟨hne, hbi⟩, support_bare_symm hxb, ?_⟩
        intro y hy hyx
        have hys : y ∈ bareSupport G I x :=
          mem_bareSupport.mpr ⟨mem_of_mem_erase hy, support_bare_symm hyx⟩
        rw [hb, mem_singleton] at hys
        exact (mem_erase.mp hy).1 hys)
    rw [hPcard, card_erase_of_mem a.property, hcard] at hbound
    omega
  obtain ⟨p, hp⟩ := hExists
  exact ⟨p, hp, fun _ hq => barePrivate_unique_of_independent_thirteen hNo14 hI hcard hq hp⟩

/-- The graph on the anchors whose edges are the exact bare supports of
double-contact outsiders. -/
def doubleContactSupport (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    SimpleGraph I where
  Adj a b := a ≠ b ∧ ∃ x, bareSupport G I x = {a.val,b.val}
  symm.symm := by
    rintro a b ⟨hne, x, hx⟩
    exact ⟨hne.symm, x, by simpa only [Finset.pair_comm] using hx⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem doubleContactSupport_edge_existsUnique {I : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (p : I → Fin n) (hp : ∀ a, bareSupport G I (p a) = {a.val})
    {a b : I} (hab : (doubleContactSupport G I).Adj a b) :
    ∃! x, bareSupport G I x = {a.val,b.val} := by
  obtain ⟨hne, x, hx⟩ := hab
  exact ⟨x, hx, fun y hy =>
    bareDouble_unique_of_independent_thirteen hNo14 hI hcard
      (fun h => hne (Subtype.ext h)) (hp a) hy hx⟩

theorem injective_of_barePrivate_assignment {I : Finset (Fin n)}
    (p : I → Fin n) (hp : ∀ a, bareSupport G I (p a) = {a.val}) :
    Function.Injective p := by
  intro a b h
  apply Subtype.ext
  have hmem : a.val ∈ bareSupport G I (p a) := by rw [hp]; simp
  simpa [h, hp] using hmem

/-- The private-outsider assignment embeds the support edges into the ambient
graph. In particular, ambient clique-freeness transfers to the support graph. -/
theorem doubleContactSupport_cliqueFree {I : Finset (Fin n)} {k : ℕ}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (p : I → Fin n) (hp : ∀ a, bareSupport G I (p a) = {a.val})
    (hG : G.CliqueFree k) : (doubleContactSupport G I).CliqueFree k := by
  let ep : I ↪ Fin n := ⟨p, injective_of_barePrivate_assignment p hp⟩
  have hle : doubleContactSupport G I ≤ G.comap ep := by
    rintro a b ⟨hne, x, hx⟩
    exact adj_privates_of_bareDouble hNo14 hI hcard
      (fun h => hne (Subtype.ext h)) (hp a) (hp b) hx
  exact CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨ep, hle⟩) hG

open Classical in
/-- At a support vertex, all support neighbors' private outsiders and all
opposite double-contact outsiders for support triangles are distinct ordinary
neighbors of its own private outsider. Selected anchors contribute their ordinary contacts. -/
theorem doubleContactSupport_anchors_degree_add_triangles_le {I : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (p : I → Fin n) (hp : ∀ a, bareSupport G I (p a) = {a.val}) (a : I) :
    (I.filter (G.Adj (p a))).card + (doubleContactSupport G I).degree a +
        (((doubleContactSupport G I).cliqueFinset 3).filter fun T => a ∈ T).card ≤
      G.degree (p a) := by
  let F := doubleContactSupport G I
  let T := (F.cliqueFinset 3).filter (fun S => a ∈ S)
  have hTriangle (S : T) :
      ∃ z, bareSupport G I z = (S.val.erase a).image Subtype.val ∧ G.Adj (p a) z := by
    have hS := mem_filter.mp S.property
    have hCl := mem_cliqueFinset_iff.mp hS.1
    have hTwo : (S.val.erase a).card = 2 := by
      rw [card_erase_of_mem hS.2, hCl.card_eq]
    obtain ⟨b, c, hbc, hPair⟩ := card_eq_two.mp hTwo
    have hb : b ∈ S.val.erase a := by simp [hPair]
    have hc : c ∈ S.val.erase a := by simp [hPair]
    have hab := (mem_erase.mp hb).1.symm
    have hac := (mem_erase.mp hc).1.symm
    have hAb := hCl.isClique hS.2 (mem_of_mem_erase hb) hab
    have hAc := hCl.isClique hS.2 (mem_of_mem_erase hc) hac
    have hBc := hCl.isClique (mem_of_mem_erase hb) (mem_of_mem_erase hc) hbc
    obtain ⟨_, x, hx⟩ := hAb
    obtain ⟨_, y, hy⟩ := hAc
    obtain ⟨_, z, hz⟩ := hBc
    have hhab : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hhac : a.val ≠ c.val := fun h => hac (Subtype.ext h)
    have hhbc : b.val ≠ c.val := fun h => hbc (Subtype.ext h)
    refine ⟨z, ?_, adj_private_opposite_bareDouble hNo14 hI hcard
      hhab hhac hhbc (hp a) hx hy hz⟩
    simpa [hPair] using hz
  choose d hd using hTriangle
  have hdInj : Function.Injective d := by
    intro x y hxy
    apply Subtype.ext
    have hins := (hd x).1.symm.trans ((congrArg (bareSupport G I) hxy).trans (hd y).1)
    have hers := Finset.image_injective Subtype.val_injective hins
    simpa [insert_erase (mem_filter.mp x.property).2,
      insert_erase (mem_filter.mp y.property).2] using congrArg (insert a) hers
  let P := (F.neighborFinset a).image p
  let D := T.attach.image d
  have hPsize : P.card = F.degree a := by
    rw [card_image_of_injective _ (injective_of_barePrivate_assignment p hp),
      F.card_neighborFinset_eq_degree]
  have hDsize : D.card = T.card := by rw [card_image_of_injective _ hdInj, card_attach]
  have hDtwo {S : T} : (bareSupport G I (d S)).card = 2 := by
    have hS := mem_filter.mp S.property
    have hCl := mem_cliqueFinset_iff.mp hS.1
    rw [(hd S).1, card_image_of_injective _ Subtype.val_injective,
      card_erase_of_mem hS.2, hCl.card_eq]
  have disjPD : Disjoint P D := by
    apply Finset.disjoint_left.mpr
    intro w hwP hwD
    obtain ⟨b, _, rfl⟩ := mem_image.mp hwP
    obtain ⟨S, _, h⟩ := mem_image.mp hwD
    have he := hDtwo (S := S)
    rw [h, hp b] at he
    simp at he

  let A := I.filter (G.Adj (p a))
  have hADisj : Disjoint A (P ∪ D) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw h
    have hwI := (mem_filter.mp hw).1
    rcases mem_union.mp h with hP | hD
    · obtain ⟨b, _, he⟩ := mem_image.mp hP
      have hb : b.val ∈ bareSupport G I (p b) := by rw [hp]; simp
      exact outside_of_support_mem hI hb (he.symm ▸ hwI)
    · obtain ⟨S, _, he⟩ := mem_image.mp hD
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (bareSupport G I (d S)).card by
        rw [hDtwo]; omega)
      exact outside_of_support_mem hI hb (he.symm ▸ hwI)
  have hIncl : A ∪ (P ∪ D) ⊆ G.neighborFinset (p a) := by
    intro x hx
    apply (mem_neighborFinset G (p a) x).mpr
    rcases mem_union.mp hx with hA | hx
    · exact (mem_filter.mp hA).2
    · rcases mem_union.mp hx with hP | hD
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hP
        obtain ⟨hne, y, hy⟩ := (mem_neighborFinset F a b).mp hb
        exact adj_privates_of_bareDouble hNo14 hI hcard
          (fun h => hne (Subtype.ext h)) (hp a) (hp b) hy
      · obtain ⟨S, _, rfl⟩ := mem_image.mp hD
        exact (hd S).2
  have hb := card_le_card hIncl
  rw [card_union_of_disjoint hADisj, card_union_of_disjoint disjPD, hPsize, hDsize,
    G.card_neighborFinset_eq_degree] at hb
  change A.card + F.degree a + T.card ≤ G.degree (p a)
  omega

open Classical in
/-- The bare anchor itself accounts for at least one ordinary anchor contact. -/
theorem doubleContactSupport_degree_add_triangles_le {I : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hcard : I.card = 13)
    (p : I → Fin n) (hp : ∀ a, bareSupport G I (p a) = {a.val}) (a : I) :
    1 + (doubleContactSupport G I).degree a +
        (((doubleContactSupport G I).cliqueFinset 3).filter fun T => a ∈ T).card ≤
      G.degree (p a) := by
  have hBareAt : a.val ∈ bareSupport G I (p a) := by rw [hp]; simp
  have hContact : 0 < (I.filter (G.Adj (p a))).card :=
    card_pos.mpr ⟨a.val, mem_filter.mpr ⟨a.property, (mem_bareSupport.mp hBareAt).2.1⟩⟩
  have hb := doubleContactSupport_anchors_degree_add_triangles_le hNo14 hI hcard p hp a
  omega

end Erdos151.Order67
