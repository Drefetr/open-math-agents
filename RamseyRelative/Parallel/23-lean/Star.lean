import Shore

/-!
An abstract four-vertex exterior separating the two criteria for fixed
anchors with both prescribed empty rows. This example makes no claim about realization by a signed host.
-/

namespace Erdos151.RamseyRelative.Repair.Star
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

inductive Point where
  | o | a | b | c
  deriving DecidableEq

open Point

def d : Enumeration Point where
  labels := [o, a, b, c]
  nodup := by decide
  covers := by intro i; cases i <;> decide

def P (_ : Point) : Prop := True
abbrev J (i j : Point) : Prop := (i = o ∧ j ≠ o) ∨ (i ≠ o ∧ j = o)
abbrev X (i : Point) : Prop := i = a
abbrev X' (i : Point) : Prop := i = a ∨ i = b
abbrev D (i : Point) : Prop := i = c
abbrev D' (i : Point) : Prop := i = b

private theorem traces {I : Point → Prop} (ind : Independent J I) :
    d.card I ≤ 1 ∨
    (d.card I = 2 ∧ ((I a ∧ I b) ∨ (I a ∧ I c) ∨ (I b ∧ I c))) ∨
    (d.card I = 3 ∧ I a ∧ I b ∧ I c) := by
  by_cases ho : I o
  · have ha : ¬ I a := fun h => ind o a ho h (by decide)
    have hb : ¬ I b := fun h => ind o b ho h (by decide)
    have hc : ¬ I c := fun h => ind o c ho h (by decide)
    simp [d, Enumeration.card, ho, ha, hb, hc]
  · by_cases ha : I a <;> by_cases hb : I b <;> by_cases hc : I c <;>
      simp [d, Enumeration.card, ho, ha, hb, hc]

private theorem ext : Exterior d J P 4 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro i j _ _
    cases i <;> cases j <;> decide
  · intro i _
    cases i <;> decide
  · intro i j k _ _ _
    cases i <;> cases j <;> cases k <;> decide
  · intro I _ ind
    rcases traces ind with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

private theorem top (A : Point → Prop) (ho : ¬ A o) (leaf : A a ∨ A b ∨ A c) :
    Candidate J d.card 3 P A := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro i j hi hj (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact ho hi
    · exact ho hj
  · intro I _ ii sz
    rcases traces ii with h | ⟨h, _⟩ | ⟨_, ia, ib, ic⟩
    · omega
    · omega
    rcases leaf with ha | hb | hc
    · exact ⟨a, ia, ha⟩
    · exact ⟨b, ib, hb⟩
    · exact ⟨c, ic, hc⟩

private theorem near (A : Point → Prop) (ab : A a ∨ A b) (ac : A a ∨ A c) (bc : A b ∨ A c) :
    Hits J d.card 2 P A := by
  intro I _ ii sz
  have meet (i j : Point) (hi : I i) (hj : I j) (h : A i ∨ A j) : ∃ k, I k ∧ A k :=
    h.elim (fun h => ⟨i, hi, h⟩) (fun h => ⟨j, hj, h⟩)
  rcases traces ii with h | ⟨_, ⟨ia, ib⟩ | ⟨ia, ic⟩ | ⟨ib, ic⟩⟩ | ⟨h, _⟩
  · omega
  · exact meet a b ia ib ab
  · exact meet a c ia ic ac
  · exact meet b c ib ic bc
  · omega

/-- Even with both shore tests, deletion alone fails for every U,V,W
when y,t have empty rows. Every independent top transversal misses o. -/
theorem separation :
    Exterior d J P 4 ∧ Anchors d J P 4 X X' ∧ Shore d J P 4 X X' D D' ∧
    Hits J d.card 2 P (BothRows D D') ∧
    Works true d J P 4 (rows X X' D' D X') ∧ ¬ Realizable false d J P 4 X X' := by
  have anc : Anchors d J P 4 X X' :=
    ⟨top X (by decide) (by decide), top X' (by decide) (by decide),
      near _ (by decide) (by decide) (by decide)⟩
  have sh : Shore d J P 4 X X' D D' := by
    refine ⟨top D (by decide) (by decide), top D' (by decide) (by decide), ?_, ?_, ?_,
      near _ (by decide) (by decide) (by decide), near _ (by decide) (by decide) (by decide)⟩
    all_goals intro i; cases i <;> decide
  refine ⟨ext, anc, sh, near _ (by decide) (by decide) (by decide),
    (disjoint_shore ext anc sh).1, ?_⟩
  intro ok
  have avoid (A : Point → Prop) (hit : Candidate J d.card 3 P A) : ¬ A o := by
    intro ho
    obtain ⟨i, leaf, hi⟩ := hit.2.2 (fun i => i ≠ o) (fun _ _ => trivial)
      (by rintro i j ni nj (⟨eq, _⟩ | ⟨_, eq⟩); exact ni eq; exact nj eq)
      (by simp [d, Enumeration.card])
    exact hit.2.1 o i ho hi (.inl ⟨rfl, leaf⟩)
  obtain ⟨U, V, W, tests, lower⟩ := (realizable_iff ext anc false).mp ok
  have miss : Hits J d.card 1 (outside P X X') (BothRows U W) := lower
  obtain ⟨i, rfl, hit⟩ := miss (fun i => i = o)
    (by rintro i rfl; exact ⟨trivial, by decide, by decide⟩)
    (by rintro i j rfl rfl; decide) (by simp [d, Enumeration.card])
  exact hit.elim (avoid U tests.topU) (avoid W tests.topW)

open Site

def loose : Rows Point
  | x => X
  | z => X'
  | u => fun i => i = o
  | v => fun _ => False
  | y => D
  | w => fun i => i = a ∨ i = c
  | t => D'

/-- The restriction to empty rows at y,t is essential on this exterior.
Keep the original anchors and put c at y, o at u, a,c at w and b at t. -/
theorem free_rows : loose x = X ∧ loose z = X' ∧ Works false d J P 4 loose := by
  have sub : ∀ s, Inside (loose s) P := fun _ _ _ => trivial
  refine ⟨rfl, rfl, sub, (Repair.triangle_iff (link_triangle false) sub).mpr
    ⟨ext.tf, ?_, ?_⟩, Repair.cap_iff.mpr ?_⟩
  · intro s i j hi hj ij
    rcases ij with ⟨rfl, ne⟩ | ⟨ne, rfl⟩ <;>
      cases s <;> simp [loose, X, X', D, D'] at hi hj <;> contradiction
  · intro s q edge i hi hq
    cases s <;> cases q <;> simp [Link, edited, loose, X, X', D, D'] at edge hi hq <;>
      simp_all
  · intro S I ss _ ii away
    have noA (ha : I a) : ¬ S x ∧ ¬ S z ∧ ¬ S w :=
      ⟨fun h => away x h a ha rfl, fun h => away z h a ha (.inl rfl),
        fun h => away w h a ha (.inl rfl)⟩
    have noB (hb : I b) : ¬ S z ∧ ¬ S t :=
      ⟨fun h => away z h b hb (.inr rfl), fun h => away t h b hb rfl⟩
    have noC (hc : I c) : ¬ S y ∧ ¬ S w :=
      ⟨fun h => away y h c hc rfl, fun h => away w h c hc (.inr rfl)⟩
    have uv : ¬ S u ∨ ¬ S v := by
      by_cases hu : S u
      · exact .inr (fun hv => ss u v hu hv rfl)
      · exact .inl hu
    rcases traces ii with small | ⟨two, pair⟩ | ⟨three, ia, ib, ic⟩
    · rcases masks ss with one | ⟨h, _⟩ | ⟨h, _⟩ | ⟨four, _, sx, sz, su, sw⟩
      · omega
      · omega
      · omega
      have empty : Inside I (fun _ => False) := by
        intro i hi
        cases i with
        | o => exact away u su o hi rfl
        | a => exact (noA hi).1 sx
        | b => exact (noB hi).1 sz
        | c => exact (noC hi).2 sw
      have bound := d.mono _ _ empty
      have zero : d.card (fun _ => False) = 0 := by simp [d, Enumeration.card]
      omega
    · have few : sites.card S ≤ 2 := by
        rcases pair with ⟨ia, ib⟩ | ⟨ia, ic⟩ | ⟨ib, ic⟩
        · obtain ⟨hx, hz, hw⟩ := noA ia
          have ht := (noB ib).2
          rcases uv with h | h <;> simp [sites, Enumeration.card, hx, hz, ht, hw, h] <;>
            split <;> split <;> decide
        · obtain ⟨hx, hz, hw⟩ := noA ia
          have hy := (noC ic).1
          rcases uv with h | h <;> simp [sites, Enumeration.card, hx, hz, hw, hy, h] <;>
            split <;> split <;> decide
        · obtain ⟨hz, ht⟩ := noB ib
          obtain ⟨hy, hw⟩ := noC ic
          rcases uv with h | h <;> simp [sites, Enumeration.card, hz, ht, hy, hw, h] <;>
            split <;> split <;> decide
      omega
    · obtain ⟨hx, hz, hw⟩ := noA ia
      have hy := (noC ic).1
      have ht := (noB ib).2
      rw [three]
      rcases uv with h | h <;> simp [sites, Enumeration.card, hx, hz, ht, hy, hw, h] <;>
        split <;> decide

end Erdos151.RamseyRelative.Repair.Star
