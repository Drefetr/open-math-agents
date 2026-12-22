import order67_lean.failure65.Stars

/-! An actual row of degree nine can never incur the extra-contact
charge. The two-way check after the scan only concerns one mask. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

theorem reject_sound {c L : Nat} (ok : ∀ i : Fin 11, L.testBit i.val = true →
    possible8 (sig c L i) = true)
    (l : List (Fin 11)) (r : Nat) (enough : (l.map (need c L)).sum ≤ r) :
    reject c L l r = false := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons] at enough
    rw [reject]
    by_cases h : L.testBit i.val = true
    · rw [if_pos h,ok i h,ih r (by omega)]
      rfl
    · rw [if_neg h,decide_eq_false (show ¬ r < need c L i by omega),ih _ (by omega)]
      rfl

variable {K : Host} {X : Set67} {f : Fin 11 → V} {c : Nat}

theorem costs (book : StarCoverage) (m : Small K X) (s : Closed K X)
    (n : count (free K X) = 11)
    (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) :
    let L := mask (lamps K f)
    (∀ i : Fin 11, L.testBit i.val = true → possible8 (sig c L i) = true) ∧
      ((bill (width c) (lamps K f) + ((List.finRange 11).map (need c L)).sum : Nat) : Int) ≤
        mass K (free K X) X := by
  let L := mask (lamps K f)
  have hv (i) : free K X (f i) := (ran _).mpr ⟨i,rfl⟩
  have h (i) := book K X m s n _ (hv i)
  have eq (i) := (project inj ran link).1 i
  constructor
  · intro i hl
    have d := (lamp_iff K f i).mp ((mask_bit _ _).mp hl)
    obtain ⟨r,mem,fit⟩ := (h i).1 d
    have test := List.all_eq_true.mp eight_table r mem
    rw [valid8,Bool.and_eq_true] at test
    have ok := test.1
    rw [Int.ofNat_inj.mp ((eq i).symm.trans fit.value)]
    exact ok
  · apply (charge_bound m.toCritical s inj ran link).2
    · intro i
      unfold need
      (repeat' split) <;> decide
    intro i pos
    change 0 < need c L i at pos
    unfold need at pos
    by_cases hi : L.testBit i.val = true
    · simp [hi] at pos
    by_cases w : width c i ≤ 7
    case neg => simp [w] at pos
    have heavy := mt (mask_bit (lamps K f) i).mpr hi
    refine ⟨Bool.eq_false_iff.mpr heavy,w,?_⟩
    have ne := mt (lamp_iff K f i).mpr heavy
    have low := m.toCritical.eight (hv i)
    by_cases d : degree K (f i) = 9
    · obtain ⟨r,mem,fit⟩ := (h i).2 d
      have test := List.all_eq_true.mp nine_table r mem
      rw [valid9,Bool.and_eq_true,Bool.and_eq_true] at test
      have ok := test.1.1
      have same : sig c L i = r / 16 := Int.ofNat_inj.mp ((eq i).symm.trans fit.value)
      simp [hi,w,same,ok] at pos
    · omega

theorem check_sound (book : StarCoverage) (m : Small K X) (s : Closed K X)
    (n : count (free K X) = 11)
    (real : Realizes K (free K X) c) (pass : checkCode c = true) : False := by
  obtain ⟨f,inj,ran,link⟩ := real
  change ∀ i j, K.adj (f i) (f j) ↔ arc c i j at link
  have front := m.toCritical.frontier s m.few n
  rw [(transport inj ran link).2.2] at front
  have cap : mass K (free K X) X ≤ (limit c : Int) := by
    unfold limit
    split <;> omega
  obtain ⟨ok,sum⟩ := costs book m s n inj ran link
  have narrow := (charge_bound m.toCritical s inj ran link).1
  have cb := explore_sound (d := width c) (check := screen c) (limit := limit c)
    pass (lamps K f) narrow (by omega)
  rw [screen,reject_sound ok _ _ (by omega),Bool.or_false,Bool.and_eq_true,
    beq_iff_eq,beq_iff_eq] at cb
  obtain ⟨rfl,lampsEq⟩ := cb
  have base : baseEdges 4477199927680392 = 32 := by decide +kernel
  rw [base] at front
  exact last m.toCritical s (reverse_of_stars book m s n) inj ran link lampsEq (by omega)

end Erdos151.Order67.Failure
