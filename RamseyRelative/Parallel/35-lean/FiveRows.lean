import FreeRows

/-! The exact five-row criterion for Link false. -/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff
open Site

variable {α : Type} {d : Enumeration α} {J : α → α → Prop}
    {P X X' Y U V W T : α → Prop} {C : Nat} {R : Rows α}

/-- An independent pair gives a conditional top test on its second row. -/
private theorem pair_test (ok : Works false d J P C R) (a b : Site)
    (ind : Independent (Link false) (fun s => s = a ∨ s = b))
    (sz : sites.card (fun s => s = a ∨ s = b) = 2) :
    FilterHits d J (C - 1) P (fun I => Apart I (R a)) (R b) := by
  have hit : Hits J d.card (C - 1) P (BothRows (R a) (R b)) := by
    refine forced_hit (cap_iff.mp ok.2.2) (fun _ h => h) _ ind (by omega) ?_
    rintro s (rfl | rfl) i _ ri
    · exact .inl ri
    · exact .inr ri
  intro I ip ii n miss
  obtain ⟨i, hi, ai | bi⟩ := hit I ip ii n
  · exact False.elim (miss i hi ai)
  · exact ⟨i, hi, bi⟩

private theorem necessary_five (ok : Works false d J P C (freeRows X X' Y U V W T)) :
    Preliminary d J P C X X' Y U W T ∧ LastRow d J P C X X' Y U V W T := by
  have sub := ok.1
  have law := ((triangle_iff (link_triangle false) sub).mp ok.2.1).2
  have occ := cap_iff.mp ok.2.2
  have near (a : Site) (ha : a = x ∨ a = z ∨ a = y) :
      Hits J d.card (C - 2) P (BothRows (freeRows X X' Y U V W T a) (BothRows U W)) := by
    refine forced_hit occ (fun _ h => h) (fun s => s = a ∨ s = u ∨ s = w) ?_ ?_ ?_
    · rintro b c (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
        rcases ha with rfl | rfl | rfl <;> decide
    · rcases ha with rfl | rfl | rfl <;> simp [sites, Enumeration.card] <;> omega
    · rintro s (rfl | rfl | rfl) i _ ri
      · exact .inl ri
      · exact .inr (.inl ri)
      · exact .inr (.inr ri)
  refine ⟨⟨fun i hi => ⟨sub y i hi, law.sep y x rfl i hi, law.sep y z rfl i hi⟩,
    sub u, sub w, sub t, law.free y, law.free u, law.free w, law.free t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, law.free v, ?_, ?_⟩⟩
  · rintro i ti ((ui | wi) | yi)
    · exact law.sep t u rfl i ti ui
    · exact law.sep t w rfl i ti wi
    · exact law.sep t y rfl i ti yi
  · exact pair_test ok y u (by rintro a b (rfl | rfl) (rfl | rfl) <;> decide)
      (by simp [sites, Enumeration.card])
  · exact pair_test ok y w (by rintro a b (rfl | rfl) (rfl | rfl) <;> decide)
      (by simp [sites, Enumeration.card])
  · refine forced_hit occ (fun _ h => h) (fun a => a = u ∨ a = w) ?_ ?_ ?_
    · rintro a b (rfl | rfl) (rfl | rfl) <;> decide
    · simp [sites, Enumeration.card]
      omega
    · rintro s (rfl | rfl) i _ ri
      · exact .inl ri
      · exact .inr ri
  · intro I ip ii n miss
    obtain ⟨a, ha, absent⟩ : ∃ a, (a = x ∨ a = z ∨ a = y) ∧
        Apart I (freeRows X X' Y U V W T a) := by
      rcases miss with h | h | h
      · exact ⟨x, .inl rfl, h⟩
      · exact ⟨z, .inr (.inl rfl), h⟩
      · exact ⟨y, .inr (.inr rfl), h⟩
    obtain ⟨i, hi, ai | ki⟩ := near a ha I ip ii n
    · exact False.elim (absent i hi ai)
    · exact ⟨i, hi, ki⟩
  · refine forced_hit occ (fun _ h => h.1)
      (fun a => a = x ∨ a = z ∨ a = u ∨ a = w) ?_ ?_ ?_
    · rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    · simp [sites, Enumeration.card]
      omega
    · rintro a (rfl | rfl | rfl | rfl) i hi ri
      · exact False.elim (hi.2.1 ri)
      · exact False.elim (hi.2.2 ri)
      · exact .inl ri
      · exact .inr ri
  · intro i vi
    exact ⟨sub v i vi, law.sep v z rfl i vi,
      fun ki => ki.elim (law.sep v u rfl i vi) (law.sep v w rfl i vi)⟩
  · rintro I ip ii n (my | mt)
    · exact pair_test ok y v (by rintro a b (rfl | rfl) (rfl | rfl) <;> decide)
        (by simp [sites, Enumeration.card]) I ip ii n my
    · exact pair_test ok t v (by rintro a b (rfl | rfl) (rfl | rfl) <;> decide)
        (by simp [sites, Enumeration.card]) I ip ii n mt
  · intro I ip ii n miss
    have hit : Hits J d.card (C - 2) P (BothRows (BothRows X T) V) := by
      refine forced_hit occ (fun _ h => h) (fun a => a = x ∨ a = v ∨ a = t) ?_ ?_ ?_
      · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
      · simp [sites, Enumeration.card]
        omega
      · rintro a (rfl | rfl | rfl) i _ ri
        · exact .inl (.inl ri)
        · exact .inr ri
        · exact .inl (.inr ri)
    obtain ⟨i, hi, xt | vi⟩ := hit I ip ii n
    · exact False.elim (miss i hi xt)
    · exact ⟨i, hi, vi⟩

private theorem free_laws (anc : Anchors d J P C X X')
    (p : Preliminary d J P C X X' Y U W T) (l : LastRow d J P C X X' Y U V W T) :
    (∀ s, Inside (freeRows X X' Y U V W T s) P) ∧
      Legal (Link false) J (freeRows X X' Y U V W T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    cases s with
    | x => exact anc.left.1
    | y => exact fun i hi => (p.subY i hi).1
    | z => exact anc.right.1
    | u => exact p.subU
    | v => exact fun i hi => (l.subV i hi).1
    | w => exact p.subW
    | t => exact p.subT
  · intro s
    cases s with
    | x => exact anc.left.2.1
    | y => exact p.indY
    | z => exact anc.right.2.1
    | u => exact p.indU
    | v => exact l.indV
    | w => exact p.indW
    | t => exact p.indT
  · intro a b ab i ai bi
    cases a <;> cases b <;> simp [Link, edited, freeRows] at ab ai bi
    · exact (p.subY i bi).2.1 ai
    · exact (p.subY i ai).2.1 bi
    · exact (p.subY i ai).2.2 bi
    · exact p.offT i bi (.inr ai)
    · exact (p.subY i bi).2.2 ai
    · exact (l.subV i bi).2.1 ai
    · exact (l.subV i bi).2.2 (.inl ai)
    · exact p.offT i bi (.inl (.inl ai))
    · exact (l.subV i ai).2.1 bi
    · exact (l.subV i ai).2.2 (.inl bi)
    · exact (l.subV i ai).2.2 (.inr bi)
    · exact (l.subV i bi).2.2 (.inr ai)
    · exact p.offT i bi (.inl (.inr ai))
    · exact p.offT i ai (.inr bi)
    · exact p.offT i ai (.inl (.inl bi))
    · exact p.offT i ai (.inl (.inr bi))

/-- Refine the pairs from masks. Once the two anchors are absent,
u or w can only pair with y or with each other, and v with y or t. -/
private theorem pair_cases {S : Site → Prop} (ss : Independent (Link false) S)
    (two : sites.card S = 2) (pair : S x ∨ S z ∨ S u ∨ S v ∨ S w) :
    S x ∨ S z ∨ (S y ∧ S u) ∨ (S y ∧ S w) ∨ (S u ∧ S w) ∨
      ((S y ∨ S t) ∧ S v) := by
  by_cases hx : S x
  · exact .inl hx
  by_cases hz : S z
  · exact .inr (.inl hz)
  refine .inr (.inr ?_)
  rcases pair with h | h | hu | hv | hw
  · exact False.elim (hx h)
  · exact False.elim (hz h)
  · by_cases hy : S y
    · exact .inl ⟨hy, hu⟩
    have nv : ¬ S v := fun h => ss u v hu h rfl
    have nt : ¬ S t := fun h => ss u t hu h rfl
    refine .inr (.inr (.inl ⟨hu, ?_⟩))
    exact Classical.byContradiction fun nw => by
      simp [sites, Enumeration.card, hx, hz, hu, hy, nv, nt, nw] at two
  · have nu : ¬ S u := fun h => ss v u hv h rfl
    have nw : ¬ S w := fun h => ss v w hv h rfl
    refine .inr (.inr (.inr ⟨?_, hv⟩))
    by_cases hy : S y
    · exact .inl hy
    refine .inr (Classical.byContradiction fun nt => ?_)
    simp [sites, Enumeration.card, hx, hz, hv, hy, nu, nt, nw] at two
  · by_cases hy : S y
    · exact .inr (.inl ⟨hy, hw⟩)
    have nv : ¬ S v := fun h => ss w v hw h rfl
    have nt : ¬ S t := fun h => ss w t hw h rfl
    refine .inr (.inr (.inl ⟨?_, hw⟩))
    exact Classical.byContradiction fun nu => by
      simp [sites, Enumeration.card, hx, hz, hw, hy, nv, nt, nu] at two

private theorem triple_cases {S : Site → Prop} (ss : Independent (Link false) S)
    (three : sites.card S = 3)
    (triple : (S x ∧ S z) ∨ (S x ∧ S v) ∨ (S u ∧ S w)) :
    (S x ∧ S z) ∨ (S x ∧ S v ∧ S t) ∨ ((S x ∨ S z ∨ S y) ∧ S u ∧ S w) := by
  rcases triple with both | ⟨hx, hv⟩ | ⟨hu, hw⟩
  · exact .inl both
  · have ny : ¬ S y := fun h => ss x y hx h rfl
    have nz : ¬ S z := fun h => ss v z hv h rfl
    have nu : ¬ S u := fun h => ss v u hv h rfl
    have nw : ¬ S w := fun h => ss v w hv h rfl
    refine .inr (.inl ⟨hx, hv, ?_⟩)
    exact Classical.byContradiction fun nt => by
      simp [sites, Enumeration.card, hx, hv, ny, nz, nu, nw, nt] at three
  · have nv : ¬ S v := fun h => ss u v hu h rfl
    have nt : ¬ S t := fun h => ss u t hu h rfl
    refine .inr (.inr ⟨?_, hu, hw⟩)
    by_cases hx : S x
    · exact .inl hx
    by_cases hz : S z
    · exact .inr (.inl hz)
    refine .inr (.inr (Classical.byContradiction fun ny => ?_))
    simp [sites, Enumeration.card, hu, hw, hx, hz, ny, nv, nt] at three

/-- Test an exact-rank trace for each independent site mask. The conversion
from exact hits to a cap (including oversized exterior parts) is cap_hits_iff. -/
private theorem sufficient_five (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (p : Preliminary d J P C X X' Y U W T) (l : LastRow d J P C X X' Y U V W T) :
    Works false d J P C (freeRows X X' Y U V W T) := by
  obtain ⟨sub, law⟩ := free_laws anc p l
  refine ⟨sub, (triangle_iff (link_triangle false) sub).mpr ⟨ext.tf, law⟩, cap_hits_iff.mpr ?_⟩
  intro S ss I ip ii sz
  apply Classical.byContradiction
  intro no
  have away : Avoids (freeRows X X' Y U V W T) S I :=
    fun a sa i hi ri => no ⟨i, hi, a, sa, ri⟩
  have fail (a : Site) (sa : S a) (hit : ∃ i, I i ∧ freeRows X X' Y U V W T a i) : False := by
    obtain ⟨i, hi, ri⟩ := hit
    exact away a sa i hi ri
  have failK (su : S u) (sw : S w) (hit : ∃ i, I i ∧ BothRows U W i) : False := by
    obtain ⟨i, hi, ki⟩ := hit
    exact ki.elim (away u su i hi) (away w sw i hi)
  have ge := ext.ge
  rcases masks ss with one | ⟨two, pair⟩ | ⟨three, triple⟩ | ⟨four, _, sx, sz', su, sw⟩
  · have bound := ext.cap I ip ii
    omega
  · have n : d.card I = C - 1 := by omega
    rcases pair_cases ss two pair with sx | sz' | ⟨sy, su⟩ | ⟨sy, sw⟩ | ⟨su, sw⟩ | ⟨h, sv⟩
    · exact fail x sx (anc.left.2.2 I ip ii n)
    · exact fail z sz' (anc.right.2.2 I ip ii n)
    · exact fail u su (p.topU I ip ii n (away y sy))
    · exact fail w sw (p.topW I ip ii n (away y sy))
    · exact failK su sw (p.topK I ip ii n)
    · exact fail v sv (l.topV I ip ii n (h.imp (away y) (away t)))
  · have n : d.card I = C - 2 := by omega
    rcases triple_cases ss three triple with ⟨sx, sz'⟩ | ⟨sx, sv, st⟩ | ⟨h, su, sw⟩
    · obtain ⟨i, hi, a⟩ := anc.near I ip ii n
      exact a.elim (away x sx i hi) (away z sz' i hi)
    · exact fail v sv (l.nearV I ip ii n
        (fun i hi a => a.elim (away x sx i hi) (away t st i hi)))
    · exact failK su sw (p.nearK I ip ii n
        (h.imp (away x) (fun a => a.imp (away z) (away y))))
  · exact failK su sw (p.lowerK I
      (fun i hi => ⟨ip i hi, away x sx i hi, away z sz' i hi⟩) ii (by omega))

/-- All five rows range over arbitrary predicates. The right side checks
their domains, independence, the eight disjointness tests and all ranks. -/
theorem five_rows_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (Y U V W T : α → Prop) :
    Works false d J P C (freeRows X X' Y U V W T) ↔
      Preliminary d J P C X X' Y U W T ∧ LastRow d J P C X X' Y U V W T :=
  ⟨necessary_five, fun h => sufficient_five ext anc h.1 h.2⟩

/-- Recover exactly the earlier three-row criterion at the level of tests. -/
theorem empty_rows_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (U V W : α → Prop) :
    (Preliminary d J P C X X' (fun _ => False) U W (fun _ => False) ∧
      LastRow d J P C X X' (fun _ => False) U V W (fun _ => False)) ↔
    Tests d J P C X X' U V W ∧
      Hits J d.card (C - 3) (outside P X X') (BothRows U W) := by
  have eq : freeRows X X' (fun _ => False) U V W (fun _ => False) = rows X X' U V W := by
    funext s
    cases s <;> rfl
  rw [← five_rows_iff ext anc, eq, deleted_xv_iff ext anc]

end Erdos151.RamseyRelative.Repair
