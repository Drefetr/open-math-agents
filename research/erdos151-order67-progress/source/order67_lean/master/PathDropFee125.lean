import order67_lean.master.PathTest125
import order67_lean.master.PathTest124

/-! Translate the two-bit price to the actual loss on removing
the centre and the two named neighbours. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank Price124
open scoped Classical
open private fast transport from order67_lean.pathrank.SeedSlack
variable {Q H : Host} {x y b t : V} {g : Group} {m z : Nat}

theorem map_sum_le {n : Nat} {f g : Fin n → Int} (le : ∀ i, f i ≤ g i) :
    ((List.finRange n).map f).sum ≤ ((List.finRange n).map g).sum := by
  induction List.finRange n with
  | nil => exact Int.le_refl _
  | cons i s ih => exact Int.add_le_add (le i) ih

theorem chart_sum (c : Chart Q x g m) (S : Set67) (sub : ∀ i, S i → Q.adj x i)
    (f : V → Int) :
    Exterior41.total (fun j => keep (S j) (f j)) =
      ((List.finRange g.rows.length).map (fun i => keep (S (c.f i)) (f (c.f i)))).sum := by
  have h := transport c (fun j => keep (S j) (f j))
  simp only [Function.comp_def] at h
  rw [h]
  unfold neighbours
  apply total_congr
  intro i
  by_cases s : S i
  · simp [keep,s,sub i s]
  simp [keep,s]

private theorem exact_sum (c : Chart Q x g m) (r : PathCore Q H x y b t)
    (safe : sound H c z) (size : count (omitted Q H) = 3)
    (two : 2 ≤ fast g.rows.length z) :
    loss Q H = 20 + 2*((g.rows.length : Int)-8) +
      Exterior41.total (fun i => keep (names c z i)
        (2*weight Q i - (into Q (names c z) i : Int))) := by
  have ox : omitted Q H x := ⟨⟨_,r.path.vx⟩,r.centre⟩
  obtain ⟨n,edges⟩ := ComparisonFloors.erase_identity ox Q
  have no : ¬ names c z x := fun h => Q.loopless x (names_adj c _ h)
  have same : ComparisonFloors.without (omitted Q H) x = names c z := by
    funext i
    apply propext
    refine ⟨?_,fun h => ⟨safe i h,fun e => no (e ▸ h)⟩⟩
    intro oi
    by_contra bad
    have : count (names c z) < count (ComparisonFloors.without (omitted Q H) x) :=
      count_lt (fun j h => ⟨safe j h,fun e => no (e ▸ h)⟩) oi bad
    rw [names_size c] at two
    omega
  rw [same] at n edges
  have deg : into Q (omitted Q H) x = count (names c z) := by
    apply Nat.le_antisymm
    · rw [← same]
      exact count_mono fun _ u => ⟨u.1,fun e => Q.loopless x (e ▸ u.2)⟩
    exact count_mono fun j h => ⟨safe j h,names_adj c _ h⟩
  rw [mass_eq Q (omitted Q H),deg] at edges
  have weights : omittedExcess Q H =
      Exterior41.total (fun j => keep (names c z j) (weight Q j)) + weight Q x := by
    have card : weight Q x = Exterior41.total (fun j => keep (j = x) (weight Q x)) := by
      rw [total_keep,count_singleton,Int.natCast_one,Int.one_mul]
    rw [card,← total_add]
    unfold omittedExcess
    apply total_congr
    intro j
    by_cases h : j = x
    · subst j
      simp [keep,no,ox]
    rw [← same]
    simp [keep,ComparisonFloors.without,h]
  have price : Exterior41.total (fun i => keep (names c z i)
        (2*weight Q i - (into Q (names c z) i : Int))) =
      2 * Exterior41.total (fun i => keep (names c z i) (weight Q i)) -
        mass Q (names c z) (names c z) := by
    rw [← total_mul,mass,← total_sub]
    apply total_congr
    intro i
    by_cases a : names c z i <;> simp [keep,a]
  have wx : weight Q x = (g.rows.length : Int)-8 := by
    simp [weight,keep,ox.1,c.size]
  rw [loss,weights,wx,price]
  unfold omittedEdges
  omega

theorem drop_price (c : Chart Q x g m) (r : PathCore Q H x y b t)
    (safe : sound H c z) (size : count (omitted Q H) = 3)
    (two : 2 ≤ fast g.rows.length z)
    (l : Vec g) (lo : ∀ i, 8 + l i ≤ degree Q (c.f i)) :
    dropFee g l z ≤ loss Q H := by
  rw [exact_sum c r safe size two,chart_sum c (names c z) (names_adj c)]
  unfold dropFee
  apply Int.add_le_add (Int.le_refl _)
  apply map_sum_le
  intro i
  have named : names c z (c.f i) ↔ z.testBit i.val = true :=
    ⟨fun ⟨j,e,h⟩ => c.inj e ▸ h,fun h => ⟨i,rfl,h⟩⟩
  have si : support Q (c.f i) := ⟨_,Q.symm (c.adj i)⟩
  have := lo i
  simp only [keep,named,weight,si,if_true,names_row c]
  split <;> omega

end Erdos151.Order67.Master.Price125
