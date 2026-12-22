import order67_lean.master.Conflict37
import order67_lean.master.PeelTuran35

/-! At eleven bare neighbours, every three distinct zero outsiders
free of pair conflicts must form a triangle. Their non-conflict graph
therefore inherits the four-clique exclusion. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.indep_bare Pure.bare_rev from order67_lean.lowerprices.Pure
open private combine from order67_lean.master.PureTwelve
variable {G : Host} {x a b c : V}

private theorem reverse (p : pair G x a b) : pair G x b a := by
  obtain ⟨e,h|⟨v,⟨i,j⟩,k⟩⟩ := p
  · exact ⟨G.symm e,.inl (Pure.bare_rev h)⟩
  exact ⟨G.symm e,.inr ⟨v,⟨i,k⟩,j⟩⟩

private def clear (G : Host) (x : V) : Host where
  adj u v := zeros G x u ∧ zeros G x v ∧ u ≠ v ∧ ¬ pair G x u v
  symm := fun h => ⟨h.2.1,h.1,Ne.symm h.2.2.1,fun e => h.2.2.2 (reverse e)⟩
  loopless := fun _ h => h.2.2.1 rfl

private theorem edge (cap : Cap G) (d : Reduction.bareDegree G x = 11)
    (ab : (clear G x).adj a b) (bc : (clear G x).adj b c)
    (ca : (clear G x).adj c a) : G.adj a b := by
  apply Classical.byContradiction
  intro miss
  let S : Set67 := fun i => i = a ∨ i = b ∨ i = c
  have size : 3 ≤ count S := by
    have p : count (fun i => i = a) < count (fun i => i = a ∨ i = b) :=
      count_lt (fun _ h => .inl h) (v := b) (.inr rfl) (Ne.symm ab.2.2.1)
    have q : count (fun i => i = a ∨ i = b) < count S :=
      count_lt (fun i h => h.imp_right Or.inl) (v := c) (.inr (.inr rfl))
        (fun h => h.elim ca.2.2.1 (Ne.symm bc.2.2.1))
    rw [count_singleton] at p
    omega
  have z : ∀ i, S i → zeros G x i := by
    rintro i (rfl|rfl|rfl)
    · exact ab.1
    · exact bc.1
    exact ca.1
  have no : ∀ i j, S i → S j → ¬ pair G x i j := by
    rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) h <;>
      first | exact G.loopless _ h.1 | exact ab.2.2.2 h | exact bc.2.2.2 h |
        exact ca.2.2.2 h | exact ab.2.2.2 (reverse h) | exact bc.2.2.2 (reverse h) |
        exact ca.2.2.2 (reverse h)
  have safe : Reduction.Safe G S := by
    refine ⟨?_,fun i hi j hj h => no i j hi hj ⟨h.1,.inl h⟩⟩
    rintro i (rfl|rfl|rfl) j (rfl|rfl|rfl) k (rfl|rfl|rfl) t <;>
      first | exact G.loopless _ t.1 | exact G.loopless _ t.2.1 |
        exact G.loopless _ t.2.2 | exact miss t.1 | exact miss t.2.1 | exact miss t.2.2 |
        exact miss (G.symm t.1) | exact miss (G.symm t.2.1) | exact miss (G.symm t.2.2)
  have h := combine cap (Pure.indep_bare G x) safe
    (fun i hi si => (z i si).2.1 hi.1)
    (fun i j hi sj b => (z j sj).2.2 ⟨i,hi,b⟩)
    (fun i j k hi sj sk t => no j k sj sk
      ⟨t.2.1,.inr ⟨i,⟨hi,G.symm t.1⟩,t.2.2⟩⟩)
  unfold Reduction.bareDegree at d
  omega

theorem zeroPairs (k : K4Free G) (cap : Cap G) (d : Reduction.bareDegree G x = 11) :
    (noContact G x : Int) * (noContact G x - 1 : Int) -
      2 * ((noContact G x : Int) * noContact G x / 3) ≤ pairs G x (zeros G x) (zeros G x) := by
  let H := clear G x
  let Z := zeros G x
  have free : K4Free H := by
    intro v i j l vi vj vl t
    exact k v i j l (edge cap d vi t.1 (H.symm vj))
      (edge cap d vj t.2.1 (H.symm vl)) (edge cap d vl t.2.2 (H.symm vi))
      ⟨edge cap d t.1 t.2.1 t.2.2,edge cap d t.2.1 t.2.2 t.1,edge cap d t.2.2 t.1 t.2.1⟩
  have lim := peelTuran free Z
  change (count Z : Int) * ((count Z : Int) - 1) - 2 * ((count Z : Int) * count Z / 3) ≤ pairs G x Z Z
  suffices (count Z : Int) * ((count Z : Int) - 1) ≤ pairs G x Z Z + mass H Z Z by omega
  rw [← total_keep,pairs,mass,← total_add]
  apply Exterior41.total_le
  intro u
  by_cases hu : Z u
  · have t : count Z ≤ count (fun v => v = u) + count (fun v => Z v ∧ v ≠ u) :=
      count_cover_le fun v h => by
        by_cases eq : v = u
        · exact .inl eq
        exact .inr ⟨h,eq⟩
    have s : count (fun v => Z v ∧ v ≠ u) ≤ count (fun v => Z v ∧ pair G x u v) + into H Z u :=
      count_cover_le fun v h => by
        by_cases p : pair G x u v
        · exact .inl ⟨h.1,p⟩
        exact .inr ⟨h.1,hu,h.1,Ne.symm h.2,p⟩
    rw [count_singleton] at t
    simp only [keep,if_pos hu]
    omega
  simp [keep,hu]

end Erdos151.Order67.Master.Conflict37
