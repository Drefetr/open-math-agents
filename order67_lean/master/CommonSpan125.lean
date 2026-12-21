import order67_lean.master.Span125

/-! The two masks bound the number of common neighbours of degree
at least ten. Separate these from the eights and nines in the link. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open Price124 (Vec hdeg pdeg)
open scoped Classical
open private fast_eq from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem mask_bit (l : Vec g) (i : Fin g.rows.length) :
    (mask (g := g) l).testBit i.val = true ↔ 2 ≤ l i := by
  suffices aux : ∀ L : List (Fin g.rows.length),
      (L.foldr (fun j t => if 2 ≤ l j then t ||| (2^j.val) else t) (0 : Nat)).testBit i.val = true ↔
        i ∈ L ∧ 2 ≤ l i by
    simpa only [mask,List.mem_finRange,true_and] using aux (List.finRange g.rows.length)
  intro L
  induction L with
  | nil => simp
  | cons j L ih =>
    by_cases h : i = j
    · subst j
      by_cases b : 2 ≤ l i <;> simp [b,Nat.testBit_or,ih]
    have ne : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
    by_cases b : 2 ≤ l j <;> simp [h,b,Nat.testBit_or,ne,ih]

private theorem shared_eq (c : Chart Q x g m) (l : Vec g) (i : Fin g.rows.length) :
    shared g l i = joint Q x (c.f i) (fun y => ∃ z, c.f z = y ∧ 2 ≤ l z) := by
  rw [shared,fast_eq,bits,List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply List.Perm.length_eq
  apply c.perm _ _ (fun _ h => h.1)
  intro j
  simp only [Nat.testBit_and,Bool.and_eq_true,c.row,c.adj,true_and,mask_bit]
  constructor
  · exact fun h => ⟨h.1,j,rfl,h.2⟩
  rintro ⟨e,t,k,h⟩
  exact ⟨e,c.inj k ▸ h⟩

theorem common_span (eight : MinEight Q) (c : Chart Q x g m) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (i : Fin g.rows.length) :
    let j := hdeg g m i
    let h := joint Q x (c.f i) (fun z => 10 ≤ degree Q z)
    shared g l i ≤ h ∧ h ≤ shared g u i ∧
      pdeg g i - j = joint Q x (c.f i) (fun z => degree Q z = 8) ∧
      j - h = joint Q x (c.f i) (fun z => degree Q z = 9) := by
  dsimp only
  rw [shared_eq c l i,shared_eq c u i,hdeg,pdeg,fast_eq,fast_eq,c.codegree,c.commonHeavy eight]
  refine ⟨?_,?_,?_,?_⟩
  · apply count_mono
    rintro _ ⟨a,b,j,rfl,h⟩
    exact ⟨a,b,by have := lo j; omega⟩
  · apply count_mono
    rintro y ⟨a,b,h⟩
    obtain ⟨j,rfl⟩ := c.onto _ a
    exact ⟨a,b,j,rfl,by have := hi j; omega⟩
  · have eq : joint Q x (c.f i) (fun _ => True) =
        joint Q x (c.f i) (fun z => degree Q z = 8) +
        joint Q x (c.f i) (fun z => degree Q z ≠ 8) := by
      apply Nat.le_antisymm
      · apply count_cover_le
        rintro y ⟨a,b,_⟩
        by_cases d : degree Q y = 8
        · exact .inl ⟨a,b,d⟩
        exact .inr ⟨a,b,d⟩
      exact count_disjoint_le (fun _ h => ⟨h.1,h.2.1,trivial⟩) (fun _ h => ⟨h.1,h.2.1,trivial⟩)
        (fun _ h k => k.2.2 h.2.2)
    omega
  have eq : joint Q x (c.f i) (fun z => degree Q z ≠ 8) =
      joint Q x (c.f i) (fun z => degree Q z = 9) +
      joint Q x (c.f i) (fun z => 10 ≤ degree Q z) := by
    apply Nat.le_antisymm
    · apply count_cover_le
      rintro y ⟨a,b,h⟩
      have := eight y ⟨x,Q.symm a⟩
      by_cases d : degree Q y = 9
      · exact .inl ⟨a,b,d⟩
      exact .inr ⟨a,b,by omega⟩
    apply count_disjoint_le
    · rintro y ⟨a,b,h⟩
      exact ⟨a,b,by omega⟩
    · rintro y ⟨a,b,h⟩
      exact ⟨a,b,by omega⟩
    rintro y ⟨_,_,s⟩ ⟨_,_,h⟩
    omega
  omega

end Erdos151.Order67.Master.Price125
