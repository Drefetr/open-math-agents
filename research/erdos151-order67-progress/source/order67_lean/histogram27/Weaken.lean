import order67_lean.histogram27.Row

/-! A comparison population may be restricted to any smaller histogram.
If only the four prefix bounds are available, some of the retained
weights must increase. This preserves lower bounds on independent sets. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41
open scoped Classical

private theorem parts {A B C D : Set67} {j : V → Nat}
    (ha : ∀ x, A x → j x = 0) (hb : ∀ x, B x → j x = 1)
    (hc : ∀ x, C x → j x = 2) (hd : ∀ x, D x → j x = 3) :
    hist j (fun x => A x ∨ B x ∨ C x ∨ D x) =
      ⟨count A, count B, count C, count D⟩ := by
  unfold hist
  congr 2 <;> funext x <;> apply propext <;> unfold bin <;> grind

theorem select_fits {k : V → Nat} {P : Set67} {q : Row} (h : q.fits (hist k P)) :
    ∃ T : Set67, (∀ x, T x → P x) ∧ (∀ x, T x → k x ≤ 3) ∧ hist k T = q := by
  obtain ⟨A, a, na⟩ := select (P := bin k P 0) h.1
  obtain ⟨B, b, nb⟩ := select (P := bin k P 1) h.2.1
  obtain ⟨C, c, nc⟩ := select (P := bin k P 2) h.2.2.1
  obtain ⟨D, d, nd⟩ := select (P := bin k P 3) h.2.2.2
  refine ⟨fun x => A x ∨ B x ∨ C x ∨ D x, ?_, ?_, ?_⟩
  · rintro x (h|h|h|h)
    · exact (a x h).1
    · exact (b x h).1
    · exact (c x h).1
    · exact (d x h).1
  · rintro x (h|h|h|h)
    · rw [(a x h).2]; decide
    · rw [(b x h).2]; decide
    · rw [(c x h).2]; decide
    · exact Nat.le_of_eq (d x h).2
  · rw [parts (j := k) (fun x h => (a x h).2) (fun x h => (b x h).2)
      (fun x h => (c x h).2) (fun x h => (d x h).2), na, nb, nc, nd]

private def upto (k : V → Nat) (P : Set67) (i : Nat) : Set67 :=
  fun x => P x ∧ k x ≤ i

private theorem extend_upto (k : V → Nat) (P : Set67) (i : Nat) :
    count (upto k P i) + count (bin k P (i+1)) ≤ count (upto k P (i+1)) :=
  count_disjoint_le (fun _ h => ⟨h.1, Nat.le_succ_of_le h.2⟩)
    (fun _ h => ⟨h.1, Nat.le_of_eq h.2⟩)
    (fun _ h g => Nat.not_succ_le_self _ (g.2 ▸ h.2))

private theorem take_fresh {P U : Set67} {n : Nat} (h : count U + n ≤ count P) :
    ∃ T : Set67, (∀ x, T x → P x ∧ ¬ U x) ∧ count T = n := by
  have cov := count_cover_le (U := P) (S := U) (T := fun x => P x ∧ ¬ U x)
    (fun x hx => (Classical.em (U x)).imp_right fun no => ⟨hx,no⟩)
  exact select (Nat.le_of_add_le_add_left (Nat.le_trans h cov))

theorem weaken {k : V → Nat} {P : Set67} {q : Row} (small : ∀ x, P x → k x ≤ 3)
    (h : q.under (hist k P)) :
    ∃ (T : Set67) (j : V → Nat), (∀ x, T x → P x) ∧ (∀ x, T x → k x ≤ j x) ∧
      (∀ x, T x → j x ≤ 3) ∧ hist j T = q := by
  have e₀ : count (bin k P 0) ≤ count (upto k P 0) :=
    count_mono fun _ hx => ⟨hx.1,Nat.le_of_eq hx.2⟩
  have e₁ := extend_upto k P 0
  have e₂ := extend_upto k P 1
  have e₃ := extend_upto k P 2
  simp only [Nat.reduceAdd] at e₁ e₂ e₃
  have top : count (upto k P 3) ≤ count P := count_mono fun _ hx => hx.1
  simp only [Row.under, Row.size, hist] at h
  obtain ⟨A, a, na⟩ := select (P := bin k P 0) h.1
  obtain ⟨B, b, nb⟩ := take_fresh (P := upto k P 1) (U := A) (n := q.b) (by omega)
  let AB := fun x => A x ∨ B x
  have ab := count_cover_le (U := AB) (S := A) (T := B) (fun _ hx => hx)
  obtain ⟨C, c, nc⟩ := take_fresh (P := upto k P 2) (U := AB)
    (n := q.c) (by omega)
  let ABC := fun x => AB x ∨ C x
  have abc := count_cover_le (U := ABC)
    (S := AB) (T := C) (fun _ hx => hx)
  obtain ⟨D, d, nd⟩ := take_fresh (P := P) (U := ABC)
    (n := q.d) (by omega)
  let j := fun x => if A x then 0 else if B x then 1 else if C x then 2 else 3
  have ja (x) (hx : A x) : j x = 0 := by simp [j,hx]
  have jb (x) (hx : B x) : j x = 1 := by simp [j,hx,(b x hx).2]
  have jc (x) (hx : C x) : j x = 2 := by
    have no := not_or.mp (c x hx).2
    simp [j,hx,no.1,no.2]
  have jd (x) (hx : D x) : j x = 3 := by
    have no := not_or.mp (d x hx).2
    have nab := not_or.mp no.1
    simp [j,no.2,nab.1,nab.2]
  refine ⟨fun x => A x ∨ B x ∨ C x ∨ D x, j, ?_, ?_, ?_, ?_⟩
  · rintro x (hx|hx|hx|hx)
    · exact (a x hx).1
    · exact (b x hx).1.1
    · exact (c x hx).1.1
    · exact (d x hx).1
  · rintro x (hx|hx|hx|hx)
    · rw [ja x hx]; exact Nat.le_of_eq (a x hx).2
    · rw [jb x hx]; exact (b x hx).1.2
    · rw [jc x hx]; exact (c x hx).1.2
    · rw [jd x hx]; exact small x (d x hx).1
  · intro x _
    unfold j
    split <;> try split <;> try split
    all_goals decide
  · rw [parts ja jb jc jd,na,nb,nc,nd]

end Erdos151.Order67.Weighted27
