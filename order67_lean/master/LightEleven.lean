import order67_lean.pathrank.Eleven
import order67_lean.master.CaseData

/-! The light positions of a light link induce a matching.
A heavy position may see at most one end of each matching edge.
In the two-heavy case their common light positions number at most two. -/
namespace Erdos151.Order67.Master.LightInside
open Reduction Exterior41 PathRank
open scoped Classical
open private Eleven.split Eleven.cap Eleven.pick Eleven.zero Eleven.zeroEdges from order67_lean.pathrank.Eleven
variable {Q : Host} {v x y : V} {L S : Set67}

private theorem matching (diamond : LightDiamond Q) (d : degree Q v = 8)
    (onL : ∀ i, L i → Q.adj v i) (li : ∀ i, L i → degree Q i = 8) :
    ∀ i, L i → into Q L i ≤ 1 := by
  intro i h
  by_cases ex : ∃ j, L j ∧ Q.adj i j
  · obtain ⟨j,l,e⟩ := ex
    rw [← count_singleton j]
    exact count_mono fun t z =>
      diamond v i t j d (li _ h) (li _ z.1) (li _ l) (onL _ h) (onL _ z.1) (onL _ l) z.2 e
  have : into Q L i = 0 := count_empty fun j h => ex ⟨j,h⟩
  omega

private theorem avoid (k : K4Free Q) (onL : ∀ i, L i → Q.adj v i)
    (one : ∀ i, L i → into Q L i ≤ 1) (e : Q.adj v x) :
    edges (cut Q L) + into Q L x ≤ count L := by
  let A := fun i => L i ∧ Q.adj x i
  let R := fun i => L i ∧ ¬ Q.adj x i
  obtain ⟨sz,eq⟩ := Eleven.split (P := L) (A := R) (B := A) Q (fun _ h => h.1)
    (fun _ h => h.1) (fun _ h a => h.2 a.2) (fun i h => by
      by_cases hi : Q.adj x i
      · exact .inr ⟨h,hi⟩
      exact .inl ⟨h,hi⟩)
  have off : edges (cut Q A) = 0 := Eleven.zeroEdges fun i a j b ij =>
    k v x i j e (onL _ a.1) (onL _ b.1) ⟨a.2,ij,Q.symm b.2⟩
  have le : mass Q R R + mass Q R A ≤ (count R : Int) := by
    unfold mass
    rw [← total_add,← indicator]
    apply total_le
    intro i
    by_cases h : R i
    · have s : into Q R i + into Q A i ≤ into Q L i :=
        count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩) (fun _ t => ⟨t.1.1,t.2⟩)
          (fun _ a b => a.1.2 b.1.2)
      have := one i h.1
      simp only [keep,if_pos h]
      omega
    simp [keep,h]
  rw [mass_eq] at le
  have nn : 0 ≤ edges (cut Q R) := Int.natCast_nonneg _
  change edges (cut Q L) + (count A : Int) ≤ _
  omega

private theorem meet (k : K4Free Q) (pd : PairDegree Q)
    (onL : ∀ i, L i → Q.adj v i) (li : ∀ i, L i → degree Q i = 8)
    (d : degree Q v = 8) (hx : 9 ≤ degree Q x) (hy : 9 ≤ degree Q y)
    (vx : Q.adj v x) (vy : Q.adj v y) (ne : x ≠ y) :
    (into Q L x : Int) + into Q L y ≤ (count L : Int) + if Q.adj x y then 0 else 2 := by
  let C := fun j => L j ∧ Q.adj x j ∧ Q.adj y j
  have sum : (into Q L x : Int) + into Q L y ≤ (count L : Int) + count C := by
    unfold into
    rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add]
    apply total_le
    intro i
    by_cases l : L i <;> by_cases e : Q.adj x i <;> by_cases g : Q.adj y i <;>
      simp [keep,l,e,g,C]
  split
  · next xy =>
    have : count C = 0 := count_empty fun i h =>
      k v x y i vx vy (onL _ h.1) ⟨xy,h.2.2,Q.symm h.2.1⟩
    omega
  have u : count C ≤ 2 := Nat.le_trans (count_mono fun i h =>
      ⟨onL _ h.1,h.2.1,h.2.2,li _ h.1⟩) (pd v x y d hx hy ne vx vy)
  omega

private theorem num {n l h : Nat} {t : Int}
    (sz : n = l+h) (top : n ≤ 8)
    (z : h = 0 → 2*t ≤ l) (one : h = 1 → t ≤ l)
    (two : h = 2 → 2*t ≤ 3*(l : Int)+2)
    (many : 6 ≤ n → 2*t ≤ 4*(n:Int)-8)
    (cap : 2*t ≤ 2*(((n:Int)*n)/4)) :
    2*t + 4*(l:Int) ≤ 2*((n:Int)-5)*((n:Int)-5)+28 := by
  have opt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem lightShift (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (pd : PairDegree Q) (dl : DenseLinks Q) (d : degree Q v = 8)
    (sub : ∀ j, S j → Q.adj v j)
    (mantel : twice (cut Q S) ≤ 2*(((count S:Int)*count S)/4)) :
    twice (cut Q S) + 4 * (count (fun j => S j ∧ degree Q j = 8) : Int) ≤
      2 * ((count S : Int)-5) * ((count S : Int)-5) + 28 := by
  let L := fun j => S j ∧ degree Q j = 8
  let R := fun j => S j ∧ 9 ≤ degree Q j
  have onL : ∀ i, L i → Q.adj v i := fun i h => sub i h.1
  have li : ∀ i, L i → degree Q i = 8 := fun _ h => h.2
  obtain ⟨sz,eq⟩ := Eleven.split (A := L) (B := R) (P := S) Q (fun _ h => h.1)
    (fun _ h => h.1) (fun _ a b => by have := a.2; have := b.2; omega)
    (fun i h => by
      have := eight i ⟨v,Q.symm (sub i h)⟩
      by_cases u : degree Q i = 8
      · exact .inl ⟨h,u⟩
      exact .inr ⟨h,by omega⟩)
  rw [mass_symm Q L R] at eq
  have mat := matching diamond d onL li
  have ma := Eleven.cap Q L L 1 mat
  rw [mass_eq] at ma
  have size : count S ≤ degree Q v := count_mono sub
  rw [twice_edges] at mantel ⊢
  refine num (l := count L) sz (by omega) ?_ ?_ ?_ ?_ mantel
  · intro z
    obtain ⟨a,b,_⟩ := Eleven.zero Q R L z
    omega
  · intro o
    obtain ⟨x,U,q,_,_,n,a,b,_⟩ := Eleven.pick Q R L (by omega)
    obtain ⟨a',b',u⟩ := Eleven.zero Q U L (by omega)
    rw [u] at a
    have := avoid k onL mat (sub _ q.1)
    omega
  · intro two
    obtain ⟨x,U,q,us,off,n,a,b,_⟩ := Eleven.pick Q R L (by omega)
    obtain ⟨y,W,r,_,_,n',a',b',p⟩ := Eleven.pick Q U L (by omega)
    obtain ⟨a'',b'',u⟩ := Eleven.zero Q W L (by omega)
    rw [u] at a'
    rw [p,u] at a
    have vx := sub _ q.1
    have vy := sub _ (us _ r).1
    have := meet k pd onL li d q.2 (us _ r).2 vx vy (fun e => off (e.symm ▸ r))
    have := avoid k onL mat vx
    have := avoid k onL mat vy
    by_cases xy : Q.adj x y <;> simp only [xy,if_neg,if_pos,not_false_eq_true] at * <;> omega
  intro lo
  rw [← twice_edges]
  exact dl v d S sub lo

end Erdos151.Order67.Master.LightInside
