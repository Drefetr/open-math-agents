import order67_lean.exterior41.Exterior41

/-! Counting in the single witness Q. The retained set S need not be an
entire support. The first bound works even for a subset of the omissions. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

noncomputable def loss (Q : Host) (x : V) (Z : Set67) : Int :=
  (degree Q x : Int) + total (fun y => keep (Z y) ((degree Q y : Int) - 1)) -
    twice (cut Q Z) / 2

variable {Q R : Host} {Z S : Set67} {x y : V}

/-- Charge the degrees in Z and the incidences into Z from its complement.
Internal edges have then contributed twice, as have all crossing edges. -/
private theorem removed (sub : Sub R Q) (off : ∀ i, Z i → ∀ j, ¬ R.adj i j) :
    2 * total (fun i => keep (Z i) (degree Q i : Int)) ≤
      twice Q - twice R + twice (cut Q Z) := by
  have partition : total (fun i => keep (Z i) (degree Q i : Int)) =
      twice (cut Q Z) + mass Q (complement Z) Z := by
    rw [mass_symm,← sum_degree]
    unfold mass
    rw [← total_add]
    apply total_congr
    intro i
    by_cases zi : Z i
    · have := partition_degree Q Z i
      simp only [keep,zi,if_true,inside_degree zi]
      omega
    · have zero : degree (cut Q Z) i = 0 := count_empty fun _ e => zi e.2.1
      simp [keep,zi,zero]
  have charge : total (fun i => keep (Z i) (degree Q i : Int)) +
      mass Q (complement Z) Z + twice R ≤ twice Q := by
    rw [← sum_degree,← sum_degree]
    unfold mass
    rw [← total_add,← total_add]
    apply total_le
    intro i
    by_cases zi : Z i
    · have zero : degree R i = 0 := count_empty (off i zi)
      simp [keep,complement,zi,zero]
    · have h : into Q Z i + degree R i ≤ degree Q i :=
        count_disjoint_le (fun _ a => a.2) (fun _ b => sub b)
          (fun _ a b => off _ a.1 _ (R.symm b))
      simp only [keep,complement,zi,not_false_eq_true,if_true,if_false]
      omega
  omega

/-- The endpoint x is removed first. This avoids charging the spokes to Z
twice. The remaining loss is bounded below by deleting just Z. -/
theorem loss_le (sub : ∀ y, Z y → Q.adj x y) (dis : ∀ y, Z y → ¬ S y)
    (out : ¬ S x) (budget : twice Q - twice (cut Q S) ≤ 116) :
    loss Q x Z ≤ 58 := by
  have first := removed (Z := fun i => i = x) (R := minus Q x) (Q := Q)
    (cut_sub ..) (fun _ eq _ e => e.2.1 eq)
  have star : total (fun i => keep (i = x) (degree Q i : Int)) = (degree Q x : Int) := by
    calc
      _ = total (fun i => keep (i = x) (degree Q x : Int)) := by
        apply total_congr
        intro i
        by_cases h : i = x <;> simp [keep,h]
      _ = _ := by rw [total_keep,count_singleton]; simp
  have zero : twice (cut Q (fun i => i = x)) = 0 := by
    rw [← sum_degree,← total_zero]
    apply total_congr
    intro i
    have d : degree (cut Q (fun i => i = x)) i = 0 := by
      apply count_empty
      rintro j ⟨e,rfl,h⟩
      exact Q.loopless _ (h ▸ e)
    simp [d]
  rw [star,zero] at first
  have le : Sub (cut Q S) (minus Q x) := fun _ _ e =>
    ⟨e.1,fun h => out (h ▸ e.2.1),fun h => out (h ▸ e.2.2)⟩
  have second := removed (Z := Z) le (fun i hi _ e => dis i hi e.2.1)
  have fewer := twice_mono (G := cut Q Z) (Q := cut (minus Q x) Z)
    (fun _ _ e => ⟨e.1.1,e.2⟩)
  have costs : total (fun y => keep (Z y) ((degree Q y : Int) - 1)) ≤
      total (fun y => keep (Z y) (degree (minus Q x) y : Int)) := by
    apply total_le
    intro i
    by_cases zi : Z i
    · have ne : i ≠ x := fun h => Q.loopless x (h ▸ sub i zi)
      have h : degree Q i ≤ degree (minus Q x) i + count (fun j => j = x) := by
        apply count_cover_le
        intro j e
        by_cases hx : j = x
        · exact .inr hx
        · exact .inl ⟨e,ne,hx⟩
      rw [count_singleton] at h
      simp only [keep,zi,if_true]
      omega
    · simp [keep,zi]
  unfold loss
  omega

def keptAt (Q : Host) (x : V) (S : Set67) (y : V) : Prop := Q.adj x y ∧ S y
def lostAt (Q : Host) (x : V) (S : Set67) (y : V) : Prop := Q.adj x y ∧ ¬ S y
def heavyAt (Q : Host) (x y : V) : Prop := Q.adj x y ∧ 9 ≤ degree Q y
def linkLimit (d : Nat) : Int :=
  if d = 12 then 4 else if d = 11 then 12 else if d = 10 then 13 else 15

structure Preliminary (Q : Host) (x : V) (S : Set67) : Prop where
  heavy : ∀ y, keptAt Q x S y → heavyAt Q x y
  crossing : mass Q (keptAt Q x S) (lostAt Q x S) ≤
    linkLimit (degree Q x) - (count (heavyAt Q x) : Int)
  room : (count (heavyAt Q x) : Int) ≤
    58 - (degree Q x : Int) - 7 * (count (lostAt Q x S) : Int) +
    edges (cut Q (lostAt Q x S)) + (count (keptAt Q x S) : Int)

/-- A retained position loses x and each of its neighbours in Z. -/
theorem retained_bound (out : ¬ S x) (sub : ∀ z, Z z → Q.adj x z)
    (dis : ∀ z, Z z → ¬ S z) (xy : Q.adj x y) (sy : S y)
    (eight : 8 ≤ degree (cut Q S) y) : 9 + into Q Z y ≤ degree Q y := by
  have missing : count (fun z => z = x) + into Q Z y ≤ into Q (complement S) y := by
    apply count_disjoint_le
    · rintro _ rfl
      exact ⟨out,Q.symm xy⟩
    · exact fun _ h => ⟨dis _ h.1,h.2⟩
    · rintro _ rfl h
      exact Q.loopless _ (sub _ h.1)
  rw [count_singleton] at missing
  rw [inside_degree sy] at eight
  have := partition_degree Q S y
  omega

theorem excess_le_limit (caps : AllCaps Q) (x : V) : excess Q x ≤ linkLimit (degree Q x) := by
  by_cases hx : support Q x
  · obtain ⟨⟨lo,hi⟩,a,b,c,d,e⟩ := caps x hx
    unfold linkLimit
    split <;> first | omega | (split <;> first | omega | (split <;> omega))
  · have no (y) : ¬ Q.adj x y := fun e => hx ⟨y,e⟩
    simp [excess,neighbours,keep,no,isolated hx,linkLimit]

/-- The two mask tests in Gen.cpp. The retained subset here comes from
a single failure and may differ for different starts. -/
theorem preliminary (caps : AllCaps Q) (out : ¬ S x)
    (budget : twice Q - twice (cut Q S) ≤ 116)
    (eight : ∀ y, Q.adj x y → S y → 8 ≤ degree (cut Q S) y) :
    Preliminary Q x S := by
  let Z := lostAt Q x S
  let U := keptAt Q x S
  let H := heavyAt Q x
  have sub (z) (hz : Z z) := hz.1
  have dis (z) (hz : Z z) := hz.2
  have lost (y) (xy : Q.adj x y) (sy : S y) :=
    retained_bound out sub dis xy sy (eight y xy sy)
  constructor
  · intro y h
    have := lost y h.1 h.2
    exact ⟨h.1,by omega⟩
  · have bound : mass Q U Z + (count H : Int) ≤ excess Q x := by
      unfold mass excess neighbours
      rw [← indicator,← total_add]
      apply total_le
      intro i
      by_cases xi : Q.adj x i
      · have lo := (caps i ⟨x,Q.symm xi⟩).range.1
        rw [incident_weight xi]
        by_cases si : S i
        · have := lost i xi si
          simp only [U,keptAt,H,heavyAt,keep,xi,si,true_and,if_true]
          split <;> omega
        · simp only [U,keptAt,H,heavyAt,keep,xi,si,true_and,if_false,if_true]
          split <;> omega
      · simp [U,keptAt,H,heavyAt,keep,xi]
    have := excess_le_limit caps x
    change mass Q U Z ≤ linkLimit (degree Q x) - (count H : Int)
    omega
  · have cost := loss_le sub dis out budget
    unfold loss at cost
    rw [twice_edges] at cost
    have bound : 7 * (count Z : Int) + (count H : Int) ≤
        total (fun y => keep (Z y) ((degree Q y : Int) - 1)) + (count U : Int) := by
      rw [← indicator,← indicator,← indicator,← total_mul,← total_add,← total_add]
      apply total_le
      intro i
      by_cases xi : Q.adj x i
      · have lo := (caps i ⟨x,Q.symm xi⟩).range.1
        by_cases si : S i <;>
          simp only [U,keptAt,Z,lostAt,H,heavyAt,keep,xi,si,true_and,not_true_eq_false,
            not_false_eq_true,if_false,if_true] <;> split <;> omega
      · simp [U,keptAt,Z,lostAt,H,heavyAt,keep,xi]
    change (count H : Int) ≤
      58 - (degree Q x : Int) - 7 * (count Z : Int) + edges (cut Q Z) + (count U : Int)
    omega

private theorem mass_self (Q : Host) (T : Set67) : mass Q T T = 2 * edges (cut Q T) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro i
  by_cases ti : T i
  · simp [keep,ti,inside_degree ti]
  · have zero : degree (cut Q T) i = 0 := count_empty fun _ e => ti e.2.1
    simp [keep,ti,zero]

/-- The generator computes crossing edges by subtracting both internal costs. -/
theorem crossing_edges (Q : Host) (x : V) (S : Set67) :
    mass Q (keptAt Q x S) (lostAt Q x S) =
      edges (cut Q (Q.adj x)) - edges (cut Q (lostAt Q x S)) - edges (cut Q (keptAt Q x S)) := by
  let U := keptAt Q x S
  let Z := lostAt Q x S
  have splitAt (T : Set67) : mass Q (Q.adj x) T = mass Q U T + mass Q Z T := by
    unfold mass
    rw [← total_add]
    apply total_congr
    intro i
    by_cases si : S i <;> by_cases xi : Q.adj x i <;> simp [keep,U,Z,keptAt,lostAt,si,xi]
  have h := splitAt (Q.adj x)
  rw [mass_symm Q U _,mass_symm Q Z _,splitAt U,splitAt Z,mass_symm Q Z U,
      mass_self,mass_self,mass_self] at h
  change mass Q U Z = edges (cut Q (Q.adj x)) - edges (cut Q Z) - edges (cut Q U)
  omega

/-- The integer tested by good(s) at M = 123, using Nat excess labels. -/
theorem loss_eq_cost (caps : AllCaps Q) (sub : ∀ y, Z y → Q.adj x y) :
    loss Q x Z = (degree Q x : Int) - edges (cut Q Z) +
      total (fun y => keep (Z y) (7 + ((degree Q y - 8 : Nat) : Int))) := by
  have cost : total (fun y => keep (Z y) ((degree Q y : Int) - 1)) =
      total (fun y => keep (Z y) (7 + ((degree Q y - 8 : Nat) : Int))) := by
    apply total_congr
    intro i
    by_cases zi : Z i
    · have := (caps i ⟨x,Q.symm (sub i zi)⟩).range.1
      simp only [keep,zi,if_true]
      omega
    · simp [keep,zi]
  unfold loss
  rw [cost,twice_edges]
  omega

end Erdos151.Order67.R13
