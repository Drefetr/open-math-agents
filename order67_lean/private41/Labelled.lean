import order67_lean.private41.Cost

/-! The labelled four-position test. Bit order is 01,02,03,12,13,23.
Every labelling is tested, including all relabellings of one base. -/
namespace Erdos151.Order67.Private41.Labelled
open Reduction Exterior41

def mixed (a b c : Bool) : Bool := (a || b || c) && !(a && b && c)

def allowed (m : Nat) : Bool :=
  let b := m.testBit
  mixed (b 0) (b 1) (b 3) && mixed (b 0) (b 2) (b 4) &&
  mixed (b 1) (b 2) (b 5) && mixed (b 3) (b 4) (b 5)

def size (m : Nat) : Nat :=
  let b := fun i => (m.testBit i).toNat
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5

def accepted : List Nat := (List.range 64).filter allowed

theorem noDuplicates : accepted.Nodup := by decide

theorem census :
    accepted.length = 18 ∧
    (accepted.filter (fun m => size m == 2)).length = 3 ∧
    (accepted.filter (fun m => size m == 3)).length = 12 ∧
    (accepted.filter (fun m => size m == 4)).length = 3 ∧
    accepted.all (fun m => decide (2 ≤ size m ∧ size m ≤ 4)) = true := by decide

/-- An explicit labelling of the comparison base. -/
structure Four (W : Set67) (p i j k : V) : Prop where
  first : W p
  rest : Rows.Three (fun y => W y ∧ y ≠ p) i j k

variable {F : Host} {A W : Set67} {D : V → Set67} {p i j k : V}

theorem label (z : count W = 4) : ∃ p i j k, Four W p i j k := by
  obtain ⟨u,wu⟩ := Eighteen.pick (S := W) (by omega)
  have n := Rows.more wu
  rw [z] at n
  obtain ⟨v,w,x,t⟩ := Rows.trio (Nat.succ.inj n)
  exact ⟨u,v,w,x,wu,t⟩

theorem Four.exhaust (l : Four W p i j k) (u : V) :
    W u ↔ u = p ∨ u = i ∨ u = j ∨ u = k := by
  constructor
  · intro h
    by_cases e : u = p
    · exact .inl e
    right
    by_cases a : u = i
    · exact .inl a
    right
    exact (Classical.em (u = j)).imp_right (l.rest.rest ⟨h,e⟩ a)
  · rintro (rfl|rfl|rfl|rfl)
    · exact l.first
    · exact l.rest.ti.1
    · exact l.rest.tj.1
    · exact l.rest.tk.1

open scoped Classical

noncomputable def bit (F : Host) (u v : V) : Bool := decide (F.adj u v)

def Represents (F : Host) (p i j k : V) (m : Nat) : Prop :=
  m.testBit 0 = bit F p i ∧ m.testBit 1 = bit F p j ∧ m.testBit 2 = bit F p k ∧
  m.testBit 3 = bit F i j ∧ m.testBit 4 = bit F i k ∧ m.testBit 5 = bit F j k

private theorem pack (a b c d e g : Bool) :
    ∃ m, m < 64 ∧ m.testBit 0 = a ∧ m.testBit 1 = b ∧ m.testBit 2 = c ∧
      m.testBit 3 = d ∧ m.testBit 4 = e ∧ m.testBit 5 = g := by
  refine ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*g.toNat,?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

private theorem checkThree (f : Family F A W D) (a : count A = 11)
    (wi : W i) (wj : W j) (wk : W k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    mixed (bit F i j) (bit F i k) (bit F j k) = true := by
  have pos : F.adj i j ∨ F.adj i k ∨ F.adj j k := by
    apply Classical.byContradiction
    intro no
    let S := fun u => u = i ∨ u = j ∨ u = k
    have free : Independent F S := by
      rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) h
      · exact F.loopless _ h
      · exact no (.inl h)
      · exact no (.inr (.inl h))
      · exact no (.inl (F.symm h))
      · exact F.loopless _ h
      · exact no (.inr (.inr h))
      · exact no (.inr (.inl (F.symm h)))
      · exact no (.inr (.inr (F.symm h)))
      · exact F.loopless _ h
    have up := f.base S (fun _ s => s.elim (fun e => e.symm ▸ wi)
      (fun t => t.elim (fun e => e.symm ▸ wj) (fun e => e.symm ▸ wk))) free
    have low := count_disjoint_le (S := fun u => u = j) (T := fun u => u = k)
      (U := fun u => u = j ∨ u = k) (fun _ e => .inl e) (fun _ e => .inr e)
      (fun _ b c => jk (b.symm.trans c))
    have lo := count_lt (S := fun u => u = j ∨ u = k) (T := S)
      (fun _ h => .inr h) (v := i) (.inl rfl) (fun h => h.elim ij ik)
    rw [count_singleton,count_singleton] at low
    omega
  have neg : ¬ (F.adj i j ∧ F.adj i k ∧ F.adj j k) :=
    fun h => f.tf i j k ⟨h.1,h.2.2,F.symm h.2.1⟩
  simp only [mixed,bit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  grind

/-- Every labelling of any actual four-position family appears among
the eighteen accepted words, with all six bits matching its edges. -/
theorem coverage (f : Family F A W D) (a : count A = 11) (l : Four W p i j k) :
    ∃ m ∈ accepted, Represents F p i j k m := by
  obtain ⟨m,small,h⟩ := pack (bit F p i) (bit F p j) (bit F p k)
    (bit F i j) (bit F i k) (bit F j k)
  refine ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr small,?_⟩,h⟩
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h
  have t := l.rest
  simp only [allowed,a0,a1,a2,a3,a4,a5,Bool.and_eq_true]
  exact ⟨⟨⟨checkThree f a l.first t.ti.1 t.tj.1 (Ne.symm t.ti.2) (Ne.symm t.tj.2) t.ij,
    checkThree f a l.first t.ti.1 t.tk.1 (Ne.symm t.ti.2) (Ne.symm t.tk.2) t.ik⟩,
    checkThree f a l.first t.tj.1 t.tk.1 (Ne.symm t.tj.2) (Ne.symm t.tk.2) t.jk⟩,
    checkThree f a t.ti.1 t.tj.1 t.tk.1 t.ij t.ik t.jk⟩

theorem Four.sum (l : Four W p i j k) (g : V → Int) :
    over W g = g p + (g i + g j + g k) := by
  have h : total (fun v => keep (v = p) (g p)) = g p := by
    rw [total_keep,count_singleton]
    simp
  rw [← l.rest.sum,← h]
  unfold over
  rw [← total_add]
  apply total_congr
  intro v
  by_cases e : v = p
  · simp [keep,e,l.first]
  · simp [keep,e]

private theorem degreeSum (l : Four W p i j k) (F : Host) (u : V) :
    (into F W u : Int) = (bit F u p).toNat +
      ((bit F u i).toNat + (bit F u j).toNat + (bit F u k).toNat : Int) := by
  have e : (into F W u : Int) = over W (fun v => ((bit F u v).toNat : Int)) := by
    unfold into over
    rw [← indicator]
    apply total_congr
    intro v
    by_cases w : W v <;> by_cases a : F.adj u v <;> simp [keep,w,bit,a]
  rw [e,l.sum]

theorem edgeCount (l : Four W p i j k) {m : Nat} (h : Represents F p i j k m) :
    edges (cut F W) = (size m : Int) := by
  have sym (u v) : bit F u v = bit F v u := by
    simp [bit]
    exact ⟨fun e => F.symm e,fun e => F.symm e⟩
  have diag (u) : bit F u u = false := by simp [bit,F.loopless]
  have e := countIntoSum F W
  rw [l.sum] at e
  simp only [degreeSum l,diag,Bool.toNat_false,sym i p,sym j p,sym k p,
    sym j i,sym k i,sym k j] at e
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h
  simp only [size,a0,a1,a2,a3,a4,a5]
  omega

/-- The charge budget is 4, 2 or 0 in the three accepted classes. -/
theorem extract (f : Family F A W D) (a : count A = 11) (z : count W = 4) :
    ∃ p i j k m, Four W p i j k ∧ m ∈ accepted ∧ Represents F p i j k m ∧
      edges (cut F W) = (size m : Int) ∧ 2 ≤ size m ∧ size m ≤ 4 ∧
      over A (fun x => cost F W (D x)) ≤ 8 - 2 * (size m : Int) ∧
      budget A D ≤ 30 - 2 * (size m : Int) := by
  obtain ⟨p,i,j,k,l⟩ := label z
  obtain ⟨m,mem,h⟩ := coverage f a l
  have e := edgeCount l h
  have b := of_decide_eq_true (List.all_eq_true.mp census.2.2.2.2 m mem)
  have c := charges f
  have price := charged_budget f (elevenCost f a (Nat.le_of_eq z.symm))
  rw [deficit_eq,a,z,e] at c price
  exact ⟨p,i,j,k,m,l,mem,h,e,b.1,b.2,by omega,by omega⟩

theorem bound26 (f : Family F A W D) (a : count A = 11) (z : count W = 4) :
    budget A D ≤ 26 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := extract f a z
  omega

end Erdos151.Order67.Private41.Labelled
