import Init

/-! Simultaneous returns in ambient safety, followed by the arithmetic of
the domain estimates. No dependency on a graph library or external checker. -/
namespace Erdos151.RamseyRelative.Deficit83

section Graph
variable {V : Type} (E : V → V → Prop)

def Bare (x y : V) : Prop := E x y ∧ ¬ ∃ z, E z x ∧ E z y

def Safe (A : V → Prop) : Prop :=
  (∀ x y, A x → A y → ¬ Bare E x y) ∧
  (∀ x y z, A x → A y → A z → E x y → E y z → E z x → False)

variable {E} {A B : V → Prop}

/-- The two sets can share a separator point. Only the differences
need be anticomplete. All prohibitions have their ambient meaning. -/
theorem join_safe (sym : ∀ {x y}, E x y → E y x)
    (a : Safe E A) (b : Safe E B)
    (sep : ∀ x y, A x → ¬ B x → B y → ¬ A y → ¬ E x y) :
    Safe E (fun x => A x ∨ B x) := by
  have step {x y} (hx : A x) (nx : ¬ B x) (hy : A y ∨ B y) (e : E x y) : A y := by
    apply Classical.byContradiction
    intro n
    exact sep x y hx nx (hy.resolve_left n) n e
  constructor
  · intro x y hx hy bad
    by_cases bx : B x
    · by_cases by' : B y
      · exact b.1 x y bx by' bad
      exact a.1 x y (step (hy.resolve_right by') by' hx (sym bad.1))
        (hy.resolve_right by') bad
    exact a.1 x y (hx.resolve_right bx) (step (hx.resolve_right bx) bx hy bad.1) bad
  · intro x y z hx hy hz xy yz zx
    by_cases bx : B x
    · by_cases by' : B y
      · by_cases bz : B z
        · exact b.2 x y z bx by' bz xy yz zx
        have az := hz.resolve_right bz
        exact a.2 x y z (step az bz hx zx) (step az bz hy (sym yz)) az xy yz zx
      have ay := hy.resolve_right by'
      exact a.2 x y z (step ay by' hx (sym xy)) ay (step ay by' hz yz) xy yz zx
    have ax := hx.resolve_right bx
    exact a.2 x y z ax (step ax bx hy xy) (step ax bx hz (sym zx)) xy yz zx

/-- The retained row is A. The simultaneous replacements B lie
in the link of u. At retained points not in this link their contact
sets must be independent. -/
theorem star_safe {u : V} (sym : ∀ {x y}, E x y → E y x)
    (link : ∀ x y z, E u x → E u y → E u z → E x y → E y z → E z x → False)
    (a : Safe E A) (inLink : ∀ x, B x → E u x)
    (marked : ∀ x y, B x → A y → E x y → ∃ z, E z x ∧ E z y)
    (one : ∀ x y z, B x → A y → A z → E x y → E y z → E z x → False)
    (groups : ∀ x y z, B x → B y → A z → ¬ E u z → E y z → E z x → ¬ E x y) :
    Safe E (fun x => A x ∨ B x) := by
  have two {x y z} (hx : B x) (hy : B y) (hz : A z)
      (xy : E x y) (yz : E y z) (zx : E z x) : False := by
    by_cases uz : E u z
    · exact link x y z (inLink x hx) (inLink y hy) uz xy yz zx
    exact groups x y z hx hy hz uz yz zx xy
  constructor
  · rintro x y (hx|hx) (hy|hy) bad
    · exact a.1 x y hx hy bad
    · obtain ⟨z, zy, zx⟩ := marked y x hy hx (sym bad.1)
      exact bad.2 ⟨z, zx, zy⟩
    · exact bad.2 (marked x y hx hy bad.1)
    · exact bad.2 ⟨u, inLink x hx, inLink y hy⟩
  · rintro x y z (hx|hx) (hy|hy) (hz|hz) xy yz zx
    · exact a.2 x y z hx hy hz xy yz zx
    · exact one z x y hz hx hy zx xy yz
    · exact one y z x hy hz hx yz zx xy
    · exact two hy hz hx yz zx xy
    · exact one x y z hx hy hz xy yz zx
    · exact two hz hx hy zx xy yz
    · exact two hx hy hz xy yz zx
    · exact link x y z (inLink x hx) (inLink y hy) (inLink z hz) xy yz zx

end Graph

/-- Fractional assignments counted twice. The third case supplies a
nonempty marked witness, the last two cases cover larger contacts. -/
theorem point_charge (a t j l z : Nat)
    (cases : (l = 1 ∧ (z = 1 ∨ (t = 1 ∧ 2 ≤ j) ∨ 2 ≤ t)) ∨
             (1 ≤ a ∧ (1 ≤ t ∨ 2 ≤ a ∨ 2 ≤ j)) ∨
             (t = 2 ∧ 4 ≤ j) ∨ (t = 3 ∧ 2 ≤ j) ∨ 4 ≤ t) :
    8 ≤ 6*a + 2*t + j + 4*l + 4*z := by omega

/-- Local incidence budgets. Links and degrees have already been
restricted to the chosen row domain. -/
theorem row_bound {N h m r s B T J L Z pen extra : Nat}
    (count : 8*(N-h-1) ≤ 6*B + 2*T + J + 4*L + 4*Z)
    (contact : T + 2*m + B ≤ (r-1)*h + extra)
    (stars : J ≤ 2*(s+1)*h + pen) (pos : 1 ≤ r) :
    8*N + 4*m ≤ 8 + 2*(4+r+s)*h + 4*(L+Z) + 4*B + 2*extra + pen := by
  rw [Nat.sub_mul, Nat.one_mul] at contact
  have := Nat.mul_le_mul_right h pos
  simp only [Nat.one_mul] at this
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at stars ⊢
  omega

/-- Entries bound the sum of the number of extensions and the
number among them without a contact. Only b ≤ s ≤ 4 is used. -/
def extensions (s b : Nat) : Nat :=
  ([[0], [4,4], [13,10,10], [26,20,18,16],
    [46,36,31,27,26]] : List (List Nat))[s]!.getD b 0

def debit (r b : Nat) : Nat :=
  4*b + (if r-b ≥ 9 then 1 else 0) + (if r-b ≥ 12 then 1 else 0)

def ceiling (r : Nat) : Nat :=
  if r = 9 then 232 else if r = 10 then 320 else if r = 11 then 408 else 512

def slope (r : Nat) : Nat := if r = 11 then 27 else 35

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- Ordinary row after moving the neighbour sum back to its source
and taking account of the sum of link sizes. -/
theorem ordinary (r h b : Nat) (hr : 9 ≤ r) (top : r ≤ 12)
    (lo : 8 ≤ h) (room : h+b ≤ r) :
    8 + 2*(4+r+(r-h))*h + 4*extensions (r-h) b + h*debit r b + slope r*(h-8)
      ≤ ceiling r + 6*h := by
  have table : ∀ a < 4, ∀ i < 5, ∀ j < 5, i+j ≤ a+1 →
      8 + 2*(4+(9+a)+(9+a-(8+i)))*(8+i) + 4*extensions (9+a-(8+i)) j +
        (8+i)*debit (9+a) j + slope (9+a)*(8+i-8)
        ≤ ceiling (9+a) + 6*(8+i) := by decide +kernel
  obtain ⟨a,ha,rfl⟩ : ∃ a, a < 4 ∧ r = 9+a := ⟨r-9, by omega, by omega⟩
  obtain ⟨i,hi,rfl⟩ : ∃ i, i < 5 ∧ h = 8+i := ⟨h-8, by omega, by omega⟩
  exact table a ha i hi b (by omega) (by omega)

/-- Delete one of three compulsory neighbours, losing at most h−4
link edges. D is the local degree cap, either 11 or 12. -/
theorem shifted (D h b : Nat) (hd : 11 ≤ D) (hi : D ≤ 12)
    (lo : 8 ≤ h) (room : h+b ≤ D) :
    8 + 2*(15+(12-h))*(h-1) + 4*(h-4) + 4*extensions (12-h) b +
      h*(debit D b + 2*(D-11)) + 27*(h-8) ≤ 408 + 6*h + 42 + 48*(D-11) := by
  have table : ∀ a < 2, ∀ i < 5, ∀ j < 5, i+j ≤ 3+a →
      8 + 2*(15+(12-(8+i)))*(8+i-1) + 4*(8+i-4) + 4*extensions (12-(8+i)) j +
      (8+i)*(debit (11+a) j + 2*(11+a-11)) + 27*(8+i-8)
        ≤ 408 + 6*(8+i) + 42 + 48*(11+a-11) := by decide +kernel
  obtain ⟨a,ha,rfl⟩ : ∃ a, a < 2 ∧ D = 11+a := ⟨D-11, by omega, by omega⟩
  obtain ⟨i,hh,rfl⟩ : ∃ i, i < 5 ∧ h = 8+i := ⟨h-8, by omega, by omega⟩
  exact table a ha i hh b (by omega) (by omega)

/-- Bounds on the ambient domain size from the summed rows.
The support and excess inputs are not axioms about graphs. -/
theorem domain {N q exc r : Nat} (hr : 9 ≤ r) (top : r ≤ 12)
    (sub : q ≤ N) (floor : 16 ≤ exc)
    (rows : 8*N*q + slope r*exc ≤ ceiling r*q) :
    N ≤ (if r = 9 then 26 else if r = 10 then 38 else if r = 11 then 49 else 62) := by
  have aux (a t : Nat) (rows' : 8*N*q + t ≤ a*q)
      (ht : 0 < t) (b : Nat) (step : a ≤ 8*(b+1)) : N ≤ b := by
    apply Classical.byContradiction
    intro bad
    have high : a ≤ 8*N := by omega
    have := Nat.mul_le_mul_right q high
    omega
  unfold ceiling slope at rows
  by_cases e9 : r = 9
  · simp [e9] at rows ⊢
    have := aux 232 (35*exc) rows (by omega) 28 (by omega)
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right q (show 216 ≤ 8*N by omega)
    omega
  by_cases e10 : r = 10
  · simp [e10] at rows ⊢
    have := aux 320 (35*exc) rows (by omega) 39 (by omega)
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right q (show 312 ≤ 8*N by omega)
    omega
  by_cases e11 : r = 11
  · simp [e11] at rows ⊢
    have := aux 408 (27*exc) rows (by omega) 50 (by omega)
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right q (show 400 ≤ 8*N by omega)
    omega
  have e12 : r = 12 := by omega
  simp [e12] at rows ⊢
  have := aux 512 (35*exc) rows (by omega) 63 (by omega)
  apply Classical.byContradiction
  intro bad
  have := Nat.mul_le_mul_right q (show 504 ≤ 8*N by omega)
  omega

theorem compulsory {N q exc k H : Nat} (order : 51 ≤ N) (floor : 16 ≤ exc)
    (common : k ≤ 7) (rows : 8*N*q + 27*exc ≤ 408*q + 42*k + 90*H) :
    2 ≤ H := by
  have := Nat.mul_le_mul_right q (show 408 ≤ 8*N by omega)
  omega

theorem two_shores {t m j da db : Nat}
    (small : 9 ≤ m)
    (merge : m + 2 + 4*j + da + db ≤ t)
    (deficit : (if m = 9 then 13 else if m = 10 then 7 else if m = 11 then 2 else 0)
        + (if j = 0 then 1 else 0) ≤ da + db) :
    15 ≤ t ∧ (t = 15 → m = 12 ∧ j = 0 ∧ da + db = 1) := by
  by_cases h : j = 0 <;> simp [h] at deficit ⊢ <;> repeat' first | omega | split at deficit

#print axioms join_safe
#print axioms star_safe
#print axioms point_charge
#print axioms row_bound
#print axioms ordinary
#print axioms shifted
#print axioms domain
#print axioms compulsory
#print axioms two_shores
end Erdos151.RamseyRelative.Deficit83
