import order67_lean.witness.Core

/-! Independent type checks. Explicit order floors in examples are hypotheses. -/

open Erdos151.Order67.Reduction Erdos151.Order67.WitnessCore

section

variable {V : Type} {n q : Nat} {G Q : Graph (Fin n)} {S : Fin n → Prop} {v : Fin n}

example : (¬ Colourable (inherited G S)) ↔
    ∃ J, Witness G J ∧ ∀ x, (∃ y, J.adj x y) → S x :=
  noncolourable_inherited_iff

example (D : Fin n → Prop) : Colourable (inherited G (fun x => ¬ D x)) ↔
    ∀ J, Witness G J → ∃ x, support J x ∧ D x :=
  colourable_compl_iff_hit

example {J : Graph V} {a : V} {c : V → V → Bool} (hc : Good (withoutVertex J a) c)
    (cut : ∃ b, OneInside J (J.adj a) b) :
    ∃ f, Good J f ∧ ∀ i j, (withoutVertex J a).adj i j → f i j = c i j :=
  restore_vertex hc cut

example (tf : ∀ i j k, S i → S j → S k → ¬ Tri G i j k) (size : count S ≤ 7) :
    ∃ b : Fin n → Bool, OneInside G S b :=
  split_of_le_seven tf size

example (h4 : K4Free Q) (m : Minimal Q) (pos : 0 < degree Q v) : 8 ≤ degree Q v :=
  minimum_positive_degree h4 m pos

example (h4 : K4Free G) (cap : Cap G) (w : Witness G Q) (hv : support Q v) :
    8 ≤ degree Q v ∧ bareDegree G v ≤ 5 ∧ count (support Q) ≤ count (active G) ∧
      count (active G) ≤ n - highCount G :=
  ⟨witness_degree h4 w hv,lowSupport h4 cap Q w v hv,order_bounds h4 cap w⟩

example (h4 : K4Free G) (cap : Cap G) (floor : ∀ J, Witness G J → q ≤ count (support J))
    (few : count (fun x => S x ∧ bareDegree G x ≤ 5) < q) :
    ∃ c, Good (pull (marked G) (@Subtype.val (Fin n) S)) c :=
  good_on_subset h4 cap (q := q) floor few

end

section

variable {H : Graph (Fin 67)} {S : Fin 67 → Prop} {q : Nat}

example (h4 : K4Free H) (cap : Cap H) (bad : ¬ Colourable (marked H))
    (floor : ∀ J, Witness H J → q ≤ count (support J)) : q + highCount H ≤ 67 :=
  floor_add_highCount67 h4 cap floor bad

-- An exterior with ≤ 15 lows only needs the supplied floor 16.
example (h4 : K4Free H) (cap : Cap H) (floor : OrderFloor H 16)
    (few : lowsIn H S ≤ 15) : Colourable (inherited H S) :=
  colourable_of_few_lows h4 cap floor (Nat.lt_succ_of_le few)

example (h4 : K4Free H) (cap : Cap H) (floor : OrderFloor H 21)
    (few : lowsIn H S ≤ 15) : Colourable (inherited H S) :=
  colourable_of_few_lows h4 cap floor (by omega)

example (h4 : K4Free H) (cap : Cap H) (bad : ¬ Colourable (marked H))
    (floor : OrderFloor H 27) : highCount H ≤ 40 := by
  have := floor_add_highCount67 h4 cap floor bad
  omega

example (h4 : K4Free H) (cap : Cap H) (bad : ¬ Colourable (marked H))
    (floor : OrderFloor H 28) : highCount H ≤ 39 := by
  have := floor_add_highCount67 h4 cap floor bad
  omega

-- Transport only the labelled witnesses. Count highs afresh in the new host.
example (h4 : K4Free H) (cap : Cap H) (bad : ¬ Colourable (marked H))
    (floor : OrderFloor H q) :
    ∃ F : Graph (Fin 67), highCount H ≤ highCount F ∧ q + highCount F ≤ 67 := by
  obtain ⟨F,k,c,no,_,_,_,h,_,_,eq,_⟩ := reduce67 H h4 cap bad
  exact ⟨F,h,floor_add_highCount67 k c ((orderFloor_iff_of_witness_iff eq).mpr floor) no⟩

end
