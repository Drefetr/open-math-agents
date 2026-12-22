import order67_lean.hall27.NineTools

/-! Three missed positions at nine anchors. Every mask is full.
An edge of the missed triple fixes a distinct single in each mask
at each endpoint. The third position doubles one mask. -/
namespace Erdos151.Order67.LocalHall.NineData
open Reduction Exterior41

variable {F : Host} {W T R : Set67} {a b c r s t u v x y : V}

theorem elem (e : 1 ≤ count R) : ∃ i, R i := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := R) (fun i r => no ⟨i,r⟩)
  omega

theorem third {A : Set67} (n : count A = 3) (a b : V) : ∃ c, A c ∧ a ≠ c ∧ b ≠ c := by
  apply Classical.byContradiction
  intro no
  have e := count_cover_le (U := A) (S := fun i => i = a) (T := fun i => i = b)
    (fun i p => (Classical.em (i = a)).imp_right fun h =>
      Classical.byContradiction fun k => no ⟨i,p,Ne.symm h,Ne.symm k⟩)
  rw [count_singleton,count_singleton] at e
  omega

theorem triple_cover {A : Set67} (size : count A = 3)
    (ax : A x) (ay : A y) (ab : A b) (xy : x ≠ y) (xb : x ≠ b) (yb : y ≠ b)
    (au : A u) : u = x ∨ u = y ∨ u = b := by
  let X := fun i => i = x ∨ i = y ∨ i = b
  have lt : count (fun i => i = b) < count (fun i => i = y ∨ i = b) :=
    count_lt (v := y) (fun _ e => .inr e) (.inl rfl) yb
  rw [count_singleton] at lt
  have hi : count (fun i => i = y ∨ i = b) < count X :=
    count_lt (v := x) (fun _ e => .inr e) (.inl rfl) (fun e => e.elim xy xb)
  apply Classical.byContradiction
  intro outside
  have e := count_lt (S := X) (T := A)
    (fun _ z => z.elim (fun e => e.symm ▸ ax) (fun p => p.elim (fun e => e.symm ▸ ay)
      (fun e => e.symm ▸ ab))) au outside
  omega

theorem two_count {A : Set67} (ax : A x) (ay : A y) (xy : x ≠ y) (n : count A = 2)
    (au : A u) : u = x ∨ u = y := by
  apply Classical.byContradiction
  intro no
  have lo : count (fun i => i = y) < count (fun i => i = x ∨ i = y) :=
    count_lt (v := x) (fun _ e => .inr e) (.inl rfl) xy
  rw [count_singleton] at lo
  have hi := count_lt (S := fun i => i = x ∨ i = y)
    (fun _ z => z.elim (fun e => e.symm ▸ ax) (fun e => e.symm ▸ ay)) au no
  omega

variable (h : NineData F W T)
include h

theorem parts (tr : T r) (ts : T s) (tt : T t) (rs : r ≠ s) (rt : r ≠ t)
    (st : s ≠ t) (P : Set67) :
    count (fun i => missed F W T i ∧ P i) + count (fun i => L F W r i ∧ P i) +
      count (fun i => L F W s i ∧ P i) + count (fun i => L F W t i ∧ P i) =
        count (fun i => W i ∧ P i) := by
  have e : (count (fun i => missed F W T i ∧ P i) : Int) + count (fun i => L F W r i ∧ P i) +
      count (fun i => L F W s i ∧ P i) + count (fun i => L F W t i ∧ P i) =
        count (fun i => W i ∧ P i) := by
    simp only [← indicator,← total_add]
    apply total_congr
    intro i
    by_cases wi : W i
    · by_cases m : missed F W T i
      · by_cases pi : P i <;> simp [pi,keep,m,wi,L,m.2 r tr,m.2 s ts,m.2 t tt]
      · have hit : ∃ z, T z ∧ F.adj z i := Classical.byContradiction
          (fun n => m ⟨wi,fun z e a => n ⟨z,e,a⟩⟩)
        obtain ⟨z,tz,zi⟩ := hit
        have offm (j) (tj : T j) (ne : z ≠ j) : ¬ L F W j i :=
          fun p => h.mask_diff tz tj ne ⟨wi,zi⟩ p rfl
        rcases triple_cover h.n tr ts tt rs rt st tz with eq|eq|eq
        · subst z
          by_cases pi : P i <;> simp [pi,keep,m,wi,show L F W r i from ⟨wi,zi⟩,offm _ ts rs,offm _ tt rt]
        · subst z
          by_cases pi : P i <;> simp [pi,keep,m,wi,show L F W s i from ⟨wi,zi⟩,offm _ tr rs.symm,offm _ tt st]
        · subst z
          by_cases pi : P i <;> simp [pi,keep,m,wi,show L F W t i from ⟨wi,zi⟩,offm _ tr rt.symm,offm _ ts st.symm]
    · simp [keep,missed,L,wi]
  omega

theorem full (q : count (missed F W T) = 3) (tr : T r) : count (L F W r) = 3 := by
  obtain ⟨s,ts,rs,_⟩ := third h.n r r
  obtain ⟨t,tt,rt,st⟩ := third h.n r s
  have p := h.parts tr ts tt rs rt st (fun _ => True)
  simp only [and_true] at p
  change count (missed F W T) + count (L F W r) + count (L F W s) + count (L F W t) = count W at p
  rw [q,h.twelve] at p
  have := h.mask_size tr
  have := h.mask_size ts
  have := h.mask_size tt
  omega

end Erdos151.Order67.LocalHall.NineData
