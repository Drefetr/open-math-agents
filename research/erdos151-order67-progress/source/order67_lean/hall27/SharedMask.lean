import order67_lean.hall27.Ten

/-! Lower bounds on edges from an independent mask to the unused positions. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {U M : Set67}

/-- A saturated mask meets every unused position. No two such positions
can have the same sole contact. The common contact would make the
positions independent, so they could replace it in the mask. -/
theorem mask_mass_full (tf : ∀ i j k, ¬ Tri F i j k)
    (a : SmallAlpha F (fun y => U y ∨ M y) (count M))
    (sep : ∀ y, U y → ¬ M y) (ind : Independent F M) :
    2 * (count U : Int) - count M ≤ mass F U M := by
  have positive (y) (u : U y) : 0 < into F M y := by
    apply Classical.byContradiction
    intro no
    have miss (b) (m : M b) : ¬ F.adj y b := by
      intro e
      have t : count (fun i => i = b) ≤ into F M y := count_mono fun _ eq => eq.symm ▸ And.intro m e
      rw [count_singleton] at t
      omega
    have too := a (fun i => i = y ∨ M i)
      (fun i k => k.elim (fun e => .inl (e.symm ▸ u)) (fun m => .inr m)) (by
        rintro i j (rfl|m) (rfl|b)
        · exact F.loopless _
        · exact miss j b
        · exact fun e => miss i m (F.symm e)
        · exact ind i j m b)
    have low := count_lt (S := M) (T := fun i => i = y ∨ M i) (v := y)
      (fun _ hy => .inr hy) (.inl rfl) (sep y u)
    exact Nat.not_lt_of_ge too low
  let K := fun b y => U y ∧ F.adj y b ∧ into F M y = 1
  have small (b : V) (mb : M b) : count (K b) ≤ 1 := by
    let D := fun i => M i ∧ i ≠ b
    have sub := count_cover_le (U := M) (S := D) (T := fun i => i = b)
      (fun i m => (Classical.em (i = b)).symm.imp_left (fun ne => ⟨m,ne⟩))
    rw [count_singleton] at sub
    have avoid (j) (k : K b j) (t) (n : M t) (e : F.adj j t) : t = b :=
      one (A := L F M j) (Nat.le_of_eq k.2.2) ⟨n,e⟩ ⟨mb,k.2.1⟩
    have cap := a (fun i => K b i ∨ D i)
      (fun i e => e.imp (fun k => k.1) (fun d => d.1)) (by
        rintro i j (ki|di) (kj|dj) e
        · exact tf b i j ⟨F.symm ki.2.1,e,kj.2.1⟩
        · exact dj.2 (avoid i ki j dj.1 e)
        · exact di.2 (avoid j kj i di.1 (F.symm e))
        · exact ind i j di.1 dj.1 e)
    have low := count_disjoint_le (S := K b) (T := D) (U := fun i => K b i ∨ D i)
      (fun _ c => .inl c) (fun _ d => .inr d) (fun i k d => sep i k.1 d.1)
    have := Nat.le_trans low cap
    omega
  have singles : (count (inFibres M K) : Int) ≤ count M := by
    rw [← sum_fibres M K (fun b c mb mc y k l =>
      one (A := L F M y) (Nat.le_of_eq k.2.2) ⟨mb,k.2.1⟩ ⟨mc,l.2.1⟩),← indicator M]
    apply total_le
    intro b
    by_cases mb : M b
    · have := small b mb
      simp only [keep,if_pos mb]
      omega
    · simp [keep,mb]
  have low : 2 * (count U : Int) - count (inFibres M K) ≤ mass F U M := by
    rw [← indicator,← indicator,← total_mul,← total_sub]
    apply total_le
    intro y
    by_cases u : U y
    · have := positive y u
      by_cases single : into F M y = 1
      · have hit : ∃ b, M b ∧ F.adj y b := by
          apply Classical.byContradiction
          intro no
          have zero : into F M y = 0 := count_empty fun b e => no ⟨b,e⟩
          omega
        obtain ⟨b,m,e⟩ := hit
        have i : inFibres M K y := ⟨b,m,u,e,single⟩
        simp [keep,u,i,single]
      · simp only [keep,if_pos u]
        split <;> omega
    · simp only [keep,if_neg u]
      split <;> omega
  omega

theorem mask_mass_spare (tf : ∀ i j k, ¬ Tri F i j k)
    (a : SmallAlpha F (fun y => U y ∨ M y) (count M + 1))
    (sep : ∀ y, U y → ¬ M y) (ind : Independent F M) :
    (count U : Int) - 2 ≤ mass F U M := by
  have cap : count (missed F U M) ≤ 2 := by
    apply alpha_one tf
    intro R sub ir
    have e := a (fun i => R i ∨ M i)
      (fun i b => b.elim (fun c => .inl (sub i c).1) (fun m => .inr m)) (by
        rintro i j (r|m) (s|n)
        · exact ir i j r s
        · exact fun f => (sub i r).2 j n (F.symm f)
        · exact (sub j s).2 i m
        · exact ind i j m n)
    have low := count_disjoint_le (S := R) (T := M) (U := fun i => R i ∨ M i)
      (fun _ u => .inl u) (fun _ m => .inr m) (fun i r => sep i (sub i r).1)
    have := Nat.le_trans low e
    omega
  have low : (count U : Int) - count (missed F U M) ≤ mass F U M := by
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro i
    by_cases u : U i
    · by_cases m : missed F U M i
      · simp [keep,u,m]
      · have pos : 0 < into F M i := by
          apply Classical.byContradiction
          intro no
          apply m
          refine ⟨u,fun t tt e => ?_⟩
          have p : count (fun z => z = t) ≤ into F M i :=
            count_mono (fun _ eq => eq.symm ▸ And.intro tt (F.symm e))
          rw [count_singleton] at p
          omega
        simp only [keep,if_pos u,if_neg m]
        omega
    · simp [keep,u,missed]
  omega

variable {W T : Set67}

/-- Aggregate a linear charge on the individual masks. -/
theorem mask_aggregate {c p : Int} (bonus : V → Int) (no : ¬ ∃ y, W y ∧ 2 ≤ into F T y)
    (cost : ∀ t, T t → c * (count (L F W t) : Int) - p + bonus t ≤ mass F (missed F W T) (L F W t)) :
    c * ((count W : Int) - count (missed F W T)) - (count T : Int) * p +
      total (fun t => keep (T t) (bonus t)) +
      mass F (missed F W T) (missed F W T) ≤ mass F (missed F W T) W := by
  let D := missed F W T
  let mask := L F W
  have unique (b t) (tb : T b) (tt : T t) (y) (m : mask b y) (n : mask t y) : b = t :=
    one (A := L F T y) (show into F T y ≤ 1 from Nat.le_of_not_lt (fun a => no ⟨y,m.1,a⟩))
      ⟨tb,F.symm m.2⟩ ⟨tt,F.symm n.2⟩
  have decomp (P : Set67) :
      total (fun t => keep (T t) (count (fun i => mask t i ∧ P i) : Int)) +
        (count (fun i => D i ∧ P i) : Int) = (count (fun i => W i ∧ P i) : Int) := by
    let B := fun t i => mask t i ∧ P i
    rw [show Exterior41.total (fun t => keep (T t) (count (B t) : Int)) = (count (inFibres T B) : Int) from
      sum_fibres T B (fun b t tb tt y m n => unique b t tb tt y m.1 n.1)]
    have lo := count_disjoint_le (S := inFibres T B) (T := fun i => D i ∧ P i)
      (U := fun i => W i ∧ P i) (by rintro _ ⟨_,_,m,p⟩; exact ⟨m.1,p⟩)
      (fun _ h => ⟨h.1.1,h.2⟩) (by rintro _ ⟨t,tt,m,_⟩ h; exact h.1.2 t tt m.2)
    have hi := count_cover_le (S := inFibres T B) (T := fun i => D i ∧ P i)
      (U := fun i => W i ∧ P i) (by
        rintro i ⟨wi,p⟩
        by_cases meet : ∃ t, T t ∧ F.adj t i
        · obtain ⟨t,tt,e⟩ := meet
          exact .inl ⟨t,tt,⟨wi,e⟩,p⟩
        · exact .inr ⟨⟨wi,fun t tt e => meet ⟨t,tt,e⟩⟩,p⟩)
    omega
  have size := decomp (fun _ => True)
  simp only [and_true] at size
  change total (fun t => keep (T t) (count (mask t) : Int)) + (count D : Int) = count W at size
  have masses : total (fun t => keep (T t) (mass F D (mask t))) + mass F D D = mass F D W := by
    unfold mass
    simp only [take_out]
    rw [transpose,← total_add]
    apply total_congr
    intro y
    by_cases dy : D y
    · simp only [keep,if_pos dy]
      exact decomp (F.adj y)
    · simp [keep,dy]
  have lower : c * total (fun t => keep (T t) (count (mask t) : Int)) - (count T : Int) * p +
      total (fun t => keep (T t) (bonus t)) ≤
      total (fun t => keep (T t) (mass F D (mask t))) := by
    rw [← total_mul,← total_keep,← total_sub,← total_add]
    apply total_le
    intro t
    by_cases tt : T t
    · simp only [keep,if_pos tt]
      exact cost t tt
    · simp [keep,tt]
  rw [show (count W : Int) - count (missed F W T) =
      total (fun t => keep (T t) (count (mask t) : Int)) by change (count W : Int) - count D = _; omega]
  change _ + mass F D D ≤ mass F D W
  omega

end Erdos151.Order67.LocalHall
