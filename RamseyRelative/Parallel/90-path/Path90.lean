import Init

/-! Finite site implications and the simultaneous counting lemma of 90.
The graph interpretation and the Ramsey constructions are in README.md. -/
namespace Path90

/-- A selected edge of the eleven-site graph, listing only larger neighbours. -/
def clash (a b c d e f g h i j k : Bool) : Bool :=
  (a && (e || h || i)) || (b && (d || e || i || j || k)) ||
  (c && (e || i || j)) || (d && (g || h)) || (e && g) ||
  (f && (g || k)) || (g && j) || (h && j)

def weight (a b c d e f g h i j k : Bool) : Nat :=
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat +
    g.toNat + h.toNat + i.toNat + j.toNat + k.toNat

/-- The arguments after n record the full endpoint rows, full R and S
rows and the special site 1 (carrying smaller S rows on both sides). -/
def plan (n : Nat) (lc ld rc rd lr rr ls rs one : Bool) : Bool :=
  let base := 1 + (lc || ld).toNat + (rc || rd).toNat
  let bothL := lc && ld
  let bothR := rc && rd
  let gainL := bothL && ((lr && rr) || ((ls || one) && rs))
  let gainR := bothR && ((lr && rr) || ((rs || one) && ls))
  decide (n ≤ base) ||
  ((gainL || gainR) && decide (n ≤ base + 1)) ||
  (bothL && bothR && lr && rr && decide (n ≤ 5))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem port_split : ∀ a b c d e f g h i j k : Bool,
    (clash a b c d e f g h i j k ||
      plan (weight a b c d e f g h i j k)
        (c || d || k) (e || f || h) (g || i || k) (a || f || j)
        (i || j) (d || e) (a || g) (c || h) b) = true := by
  decide +kernel

/-- Outside the ambiguous matched pairs the counts are l,r.
Putting all t of those pairs on one side gives its ordinary bound.
At t=1 at least one receiving side has the stronger bound, since
the two mates cannot both occur as sole contacts of critical sets. -/
theorem simultaneous (p q l r t : Nat)
    (leftMiss : l + 2 ≤ p) (rightMiss : r + 2 ≤ q)
    (allLeft : l + t + 1 ≤ p) (allRight : r + t + 1 ≤ q)
    (one : t = 1 → l + 3 ≤ p ∨ r + 3 ≤ q) :
    l + r + t + 4 ≤ p + q := by
  omega

/-- The final count, leaving the graph-derived refill bounds explicit. -/
theorem count (n old p q : Nat) (lc ld rc rd lr rr ls rs one : Bool)
    (ok : plan n lc ld rc rd lr rr ls rs one = true)
    (basic : old + (lc || ld).toNat + (rc || rd).toNat ≤ p + q)
    (left : (lc && ld && ((lr && rr) || ((ls || one) && rs))) = true →
      old + 2 + (rc || rd).toNat ≤ p + q)
    (right : (rc && rd && ((lr && rr) || ((rs || one) && ls))) = true →
      old + 2 + (lc || ld).toNat ≤ p + q)
    (joint : (lc && ld && rc && rd && lr && rr) = true → old + 4 ≤ p + q) :
    old + n ≤ p + q + 1 := by
  simp only [plan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at left right joint
  rcases ok with ((h | ⟨h | h, b⟩) | ⟨h, b⟩)
  · omega
  · have z := left h
    have m : (lc || ld).toNat ≤ 1 := by cases lc <;> cases ld <;> decide
    omega
  · have z := right h
    have m : (rc || rd).toNat ≤ 1 := by cases rc <;> cases rd <;> decide
    omega
  · have z := joint (by simp_all)
    omega

#print axioms port_split
#print axioms simultaneous
#print axioms count

/- A graph on an exterior V with two distinguished vertices. The tests
below only use lists of independent old vertices. The joined argument
of cap says whether the two distinguished vertices are joined. -/
section
variable {V : Type} (E : V → V → Prop)

def free (s : List V) : Prop :=
  s.Nodup ∧ s.Pairwise (fun u v => ¬ E u v)

def avoids (s : List V) (A : V → Prop) : Prop := ∀ x ∈ s, ¬ A x

def cap (p : Nat) (joined : Prop) (A B : V → Prop) : Prop :=
  ∀ s, free E s →
    s.length ≤ p ∧
    (avoids s A → s.length + 1 ≤ p) ∧
    (avoids s B → s.length + 1 ≤ p) ∧
    (¬ joined → avoids s A → avoids s B → s.length + 2 ≤ p)

/-- Exact cap test when erasing the middle edge and extending its two rows.
The independent-row hypothesis for triangle freedom is separate. -/
theorem erase_middle (p : Nat) (A B U W : V → Prop)
    (base : cap E p True A B) :
    cap E p False (fun x => A x ∨ U x) (fun x => B x ∨ W x) ↔
    ∀ s, free E s → s.length + 1 = p → avoids s A → avoids s B →
      ∃ x ∈ s, U x ∨ W x := by
  constructor
  · intro after s hs sz a b
    apply Classical.byContradiction
    intro miss
    have h := (after s hs).2.2.2 (fun f => f)
      (fun x hx => fun h => h.elim (a x hx) (fun u => miss ⟨x, hx, .inl u⟩))
      (fun x hx => fun h => h.elim (b x hx) (fun w => miss ⟨x, hx, .inr w⟩))
    omega
  · intro hit s hs
    obtain ⟨h, ha, hb, _⟩ := base s hs
    have subA : avoids s (fun x => A x ∨ U x) → avoids s A :=
      fun m x hx ax => m x hx (.inl ax)
    have subB : avoids s (fun x => B x ∨ W x) → avoids s B :=
      fun m x hx bx => m x hx (.inl bx)
    refine ⟨h, fun a => ha (subA a), fun b => hb (subB b), ?_⟩
    intro _ a b
    have lim := ha (subA a)
    by_cases eq : s.length + 1 = p
    · obtain ⟨x, hx, u | w⟩ := hit s hs eq (subA a) (subB b)
      · exact (a x hx (.inr u)).elim
      · exact (b x hx (.inr w)).elim
    · omega
end

#print axioms erase_middle
end Path90
