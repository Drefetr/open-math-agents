import order67_lean.master.Loss125
import order67_lean.master.Star125

/-! A lower bound for the cost of the actual positions reached by
successive forced deletions from one failed prescription. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank Price124
open scoped Classical
open private avoids add_safe from order67_lean.master.Start124
open private transport_le from order67_lean.master.StarRemainder20
variable {Q H : Host} {x v : V} {g : Group} {m : Nat}

theorem pay (a : Local) (mi : Minimal Q) (M : edges Q ≤ 125) (dv : degree Q v ≤ 12)
    (e : Q.adj x v) (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (root : ¬ support H x) (c : Chart Q x g m) (l : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (z : Nat) (no : avoids c (support H) z) :
    lost g l z ≤ 120 := by
  let Z := names c z
  let F := fun i => keep (Z i) (2*((degree Q i:Int)-1) - into Q Z i)
  have abs : ∀ i, Z i → ¬ support H i := by
    rintro _ ⟨j,rfl,h⟩
    exact no j h
  have cap := SmallStar.star125 a mi M dv e sub p root (names_adj c) abs
  have eq : neighbours Q F x = Exterior41.total F := by
    apply total_congr
    intro i
    by_cases zi : Z i
    · exact if_pos (names_adj c i zi)
    simp [keep,F,zi]
  have line (i : Fin g.rows.length) : item g l z i ≤ F (c.f i) := by
    have mem : Z (c.f i) ↔ z.testBit i.val = true :=
      ⟨fun ⟨j,h,b⟩ => c.inj h ▸ b,fun b => ⟨i,rfl,b⟩⟩
    have := lo i
    simp only [F,item,keep,mem,names_row c z i]
    unfold Z
    split <;> omega
  unfold lost
  have sz := c.size
  have t := transport_le c (item g l z) F line
  rw [eq] at t
  unfold F Z at t
  omega

theorem grow_safe (c : Chart Q x g m) (u : Vec g)
    (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (bound : ∀ i, Q.adj x i → support H i →
      9 + into Q (fun z => Q.adj x z ∧ ¬ support H z) i ≤ degree Q i)
    (z n : Nat) (ok : avoids c (support H) z) : avoids c (support H) (grow g u z n) := by
  have one (b) (js : List (Fin g.rows.length)) (hb : avoids c (support H) b) :
      avoids c (support H) (js.foldl (step g u) b) := by
    induction js generalizing b with
    | nil => exact hb
    | cons i js ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      split
      · exact hb
      split
      · rename_i test
        apply add_safe hb
        intro si
        have nr := names_row c b i
        have sub : into Q (names c b) (c.f i) ≤
            into Q (fun j => Q.adj x j ∧ ¬ support H j) (c.f i) := by
          apply count_mono
          rintro y ⟨⟨j,rfl,bj⟩,h⟩
          exact ⟨⟨c.adj j,hb j bj⟩,h⟩
        have := bound _ (c.adj i) si
        have := hi i
        omega
      exact hb
  induction n generalizing z with
  | zero => exact ok
  | succ n ih =>
    rw [grow]
    split
    · exact ok
    exact ih _ (one z _ ok)

end Erdos151.Order67.Master.Price125
