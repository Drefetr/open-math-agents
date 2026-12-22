import order67_lean.selection32.JoinBits

/-! In parity mode both comparisons may use the smaller active colour.
For at most four crossings use opposite sides of a proper conflict cut.
Otherwise each copy can pay at most the rounded-up half independently.
This argument also suffices for plain mode at even crossing count. -/
namespace Erdos151.Order67.Selection32.Conflict
open Reduction Exterior41
open scoped Classical
noncomputable section

variable {G : Host} {x : V} {a b f : Paint} {c : Triple} {row : PriceCase}

private theorem nested (A B : Prop) : keep A (keep B 1) = keep (A ∧ B) 1 := by
  by_cases h : A <;> simp [keep,h]

theorem spent_eq (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (d : Labels (Cross G)) (p : V → Bool) (j : Joined G x a b)
    (agree : ∀ u v, Cross G u v → j.bits u v = p (d.tag u v)) :
    j.spent = (Link.size d.L p : Int) := by
  rw [d.account]
  unfold Joined.spent crossed mass into tally
  apply total_congr
  intro u
  rw [← indicator, take_out]
  apply total_congr
  intro v
  rw [nested]
  apply congrArg (fun a => keep a 1)
  apply propext
  constructor
  · rintro ⟨au,ov,⟨m,_,_⟩,t⟩
    have pair : Cross G u v := ⟨au,ov,m⟩
    exact ⟨pair,(agree u v pair).symm.trans t⟩
  · rintro ⟨h,t⟩
    have nu : u ≠ x := fun e => h.2.1 (five_crossing_free k cap hx (e ▸ h.2.2))
    have nv : v ≠ x := fun e => h.2.1 (e.symm ▸ hx.1)
    exact ⟨h.1,h.2.1,⟨h.2.2,nu,nv⟩,(agree u v h).trans t⟩

theorem paid_join (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (d : Labels (Cross G)) (ha : Good (inherited G (inner G x)) a)
    (hb : Good (inherited G (outside G)) b) (p : V → Bool)
    (valid : ∀ i j, d.L i → d.L j → (graph d).adj i j →
      ¬ (p i = chord d a b i j ∧ chord d a b i j = p j)) :
    ∃ j : Joined G x a b, j.spent = (Link.size d.L p : Int) ∧
      ∀ u v, Cross G u v → j.bits u v = p (d.tag u v) := by
  obtain ⟨j,h⟩ := joined k cap hx d ha hb p valid
  exact ⟨j,spent_eq k cap hx d p j h,h⟩

/-- Both active prescriptions are allowed to be arbitrary here. -/
theorem pair_budget (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (seven : crossings G ≤ 7) (d : Labels (Cross G)) (ha : Good (inherited G (inner G x)) a)
    (hf : Good (inherited G (inner G x)) f) (hb : Good (inherited G (outside G)) b) :
    ∃ j : Joined G x a b, ∃ l : Joined G x f b,
      j.spent + l.spent ≤ crossings G + (if 4 < crossings G then crossings G % 2 else 0) := by
  have eq := card_cross d
  by_cases big : 4 < crossings G
  · obtain ⟨p,hp,ok⟩ := single k d seven ha.1 hb.1
    obtain ⟨q,hq,ok'⟩ := single k d seven hf.1 hb.1
    obtain ⟨j,jc,_⟩ := paid_join k cap hx d ha hb p ok
    obtain ⟨l,lc,_⟩ := paid_join k cap hx d hf hb q ok'
    exact ⟨j,l,by rw [if_pos big]; omega⟩
  · obtain ⟨p,proper⟩ := bip_four k d (by omega)
    obtain ⟨j,jc,_⟩ := paid_join k cap hx d ha hb p (fun i l hi hl e t =>
      proper i l hi hl e (t.1.trans t.2))
    obtain ⟨l,lc,_⟩ := paid_join k cap hx d hf hb (Link.flip p) (fun i l hi hl e t =>
      proper i l hi hl e (by simpa [Link.flip] using t.1.trans t.2))
    have := Link.partition d.L p
    exact ⟨j,l,by rw [if_neg big]; omega⟩

theorem cheap_six (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (seven : crossings G ≤ 7) (ha : Good (inherited G (inner G x)) a)
    (ad : Admissible G (outside G) c) {mode : Mode}
    (cheap : mode = .parity ∨ crossings G ≤ 4 ∨ crossings G % 2 = 0) :
    ∃ s : Six G x mode c a, s.spent ≤ crossingLimit G mode := by
  obtain ⟨d⟩ := labels_cross seven
  have h (i : Fin 3) := pair_budget k cap hx seven d ha (second_good ha mode) (ad i)
  let s : Six G x mode c a := ⟨fun i => Classical.choose (h i),
    fun i => Classical.choose (Classical.choose_spec (h i))⟩
  have pair (i : Fin 3) : (s.first i).spent + (s.second i).spent ≤ crossings G +
      (if 4 < crossings G then crossings G % 2 else 0) :=
    Classical.choose_spec (Classical.choose_spec (h i))
  refine ⟨s,?_⟩
  have bnd0 := pair 0
  have bnd1 := pair 1
  have bnd2 := pair 2
  unfold Six.spent crossingLimit
  by_cases m : 4 < crossings G
  · simp only [m,if_true,and_true] at bnd0 bnd1 bnd2 ⊢
    split
    · omega
    · rename_i no
      have := cheap.resolve_left no
      omega
  · simp only [m,if_false,and_false] at bnd0 bnd1 bnd2 ⊢
    omega

theorem cheap (ns : row.mode ≠ .slack)
    (h : row.mode = .parity ∨ crossings G ≤ 4 ∨ crossings G % 2 = 0) :
    CrossingExtension G row c := by
  intro k cap _ ad _ seven x hx a ha
  obtain ⟨s,budget⟩ := cheap_six k cap hx seven ha ad h
  exact ⟨s,budget,fun hs => (ns hs).elim⟩

theorem parity (h : row.mode = .parity) : CrossingExtension G row c :=
  cheap (by simp [h]) (.inl h)

theorem sparse (h : row.mode ≠ .slack) (small : crossings G ≤ 4) :
    CrossingExtension G row c := cheap h (.inr (.inl small))

end
end Erdos151.Order67.Selection32.Conflict
