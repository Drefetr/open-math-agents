import order67_lean.master.LargeTwelve38

/-! At 128 edges a ten-centre with at most two heavy positions still
has fewer than 65 edges outside its closed star. If one position could
survive after deleting the root, its lost contacts would reduce the
ordered link bound by at least four. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41 PathRank SmallStar
open Price20 (heavy)
open scoped Classical
variable {Q : Host} {x v : V} {S : Set67}

theorem link_cap (k : K4Free Q) (m : Minimal Q) (x : V) :
    linkPairs Q x ≤ (degree Q x:Int)*4 + excess Q x := by
  rw [link_into,← neighbours_const,excess,← neighbours_add]
  apply neighbours_le
  intro i e
  rw [incident_weight e]
  have := link_gap k m e
  omega

theorem light_high (k : K4Free Q) (m : Minimal Q)
    (d : degree Q x = 10)
    (high : 34 + 2 * excess Q x ≤ linkPairs Q x) :
    ∃ i, Q.adj x i ∧ degree Q i = 8 ∧ 4 ≤ into Q (Q.adj x) i := by
  by_contra bad
  have cap : linkPairs Q x ≤ (degree Q x:Int)*3 + excess Q x + count (heavy Q x) := by
    rw [link_into,← neighbours_const,excess,← indicator,← neighbours_add]
    unfold neighbours
    rw [← total_add]
    apply total_le
    intro i
    by_cases e : Q.adj x i
    · have := link_gap k m e
      have no : degree Q i = 8 → ¬ 4 ≤ into Q (Q.adj x) i := fun h hc => bad ⟨i,e,h,hc⟩
      simp [keep,e,heavy,incident_weight e]
      split <;> omega
    simp [keep,e,heavy]
  have := heavy_size k m x
  omega

theorem no_remainder128 (k : K4Free Q) (m : Minimal Q)
    (d : degree Q x = 10) (few : count (heavy Q x) ≤ 2)
    (high : 34 + 2 * excess Q x ≤ linkPairs Q x)
    (sub : ∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y)
    (need : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (i : V) (si : S i) : False := by
  have xi := (sub i si).1
  have card : count S ≤ 2 := Nat.le_trans
    (count_mono fun y h => And.intro (sub y h).1 (show degree Q y ≠ 8 by
      have := (sub y h).2.2
      omega)) few
  have bound : into Q S i < count S := count_lt (fun _ t => t.1) si (fun h => Q.loopless i h.2)
  have cover : into Q (Q.adj x) i ≤ into Q S i + into Q (fun z => Q.adj x z ∧ ¬ S z) i := by
    apply count_cover_le
    intro j h
    by_cases sj : S j
    · exact Or.inl ⟨sj,h.2⟩
    exact Or.inr ⟨⟨h.1,sj⟩,h.2⟩
  have val := need i si
  have cost : linkPairs Q x + (count (fun y => y = i):Int)*4 ≤
      (degree Q x:Int)*4 + excess Q x := by
    rw [link_into,← total_keep,← neighbours_const,excess,← neighbours_add]
    unfold neighbours
    rw [← total_add]
    apply total_le
    intro j
    by_cases ji : j = i
    · subst j
      simp [keep,xi,incident_weight xi]
      omega
    by_cases xj : Q.adj x j
    · have := link_gap k m xj
      simp [keep,ji,xj,incident_weight xj]
      omega
    simp [keep,ji,xj]
  rw [count_singleton] at cost
  exact no_remainder k m (by omega) sub need i si

theorem rem_small128 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (d : 10 ≤ degree Q x) (few : count (heavy Q x) ≤ 2) :
    edges (cut Q (PathRank.residual Q x)) < 65 := by
  by_contra size
  have bound := link_cap k m x
  have paid : edges (cut Q (PathRank.residual Q x)) =
      edges Q - 8 * degree Q x - excess Q x + edges (cut Q (Q.adj x)) :=
    Floor125.rem_edges Q x
  have pos := heavy_size k m x
  have eq : linkPairs Q x = 2 * edges (cut Q (Q.adj x)) := twice_edges _
  have dx : degree Q x = 10 := by omega
  have high : 34 + 2 * excess Q x ≤ linkPairs Q x := by omega
  obtain ⟨i,e,di,hit⟩ := light_high k m dx high
  have small : count (prescribed Q x i) ≤ 3 := by
    let S := fun j => Q.adj i j ∧ j ≠ x
    have up : count S < degree Q i := count_lt (fun _ h => h.1) (Q.symm e) (fun h => h.2 rfl)
    have lo : count (prescribed Q x i) + into Q (Q.adj x) i ≤ count S :=
      count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩)
        (fun _ h => ⟨h.2,fun t => Q.loopless x (t ▸ h.1)⟩) (fun _ h u => h.2.2 u.1)
    omega
  have bad : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i) := by
    apply NineStart.forced k m e
    · intro H sub p sx
      have g := initial e sub
      have cover : into Q (Q.adj x) i + count (fun j => j = i) ≤
          count (gone Q H x) + count (heavy Q x) := by
        let T := fun j => Q.adj x j ∧ Q.adj i j ∨ j = i
        have lo : into Q (Q.adj x) i + count (fun j => j = i) ≤ count T :=
          count_disjoint_le (fun _ h => Or.inl h) (fun _ h => Or.inr h)
            (fun _ h u => Q.loopless i (u ▸ h.2))
        apply Nat.le_trans lo
        apply count_cover_le
        rintro j (⟨xj,ij⟩|rfl)
        · by_cases dj : degree Q j = 8
          · exact Or.inl (light_loss sub p g xj ij dj)
          exact Or.inr ⟨xj,dj⟩
        exact Or.inl g
      have := heavy_size k m x
      have := size_loss sub x
      have := p.eight (show Failure.free H (prescribed Q x i) x from ⟨sx,fun h => h.2.1 rfl⟩)
      rw [count_singleton] at cover
      omega
    exact fun _ h u => no_remainder128 k m dx few high h u
  have charge := (closure_cost a k m e (by omega) bad).2 (by omega)
  omega

end Erdos151.Order67.Master.LargeStar
