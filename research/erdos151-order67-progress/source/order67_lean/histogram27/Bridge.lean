import order67_lean.histogram27.Visit

/-! Restricting a population, changing weights upward, and fixing one
more independent vertex. The latter operation permits removal of a
larger neighbourhood provided its row separately satisfies the floors. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

variable {s w : Nat} {p q : Row} {F G : Host} {P : Set67} {k : V → Nat}

theorem Real.weaken (r : Real s w p) (h : q.under p) : Real s w q := by
  obtain ⟨F,P,k,v,rfl⟩ := r
  obtain ⟨T,j,sub,le,sm,e⟩ := Weighted27.weaken v.small h
  refine ⟨F,T,j,⟨v.tf,sm,?_⟩,e⟩
  intro A inc ind
  obtain ⟨cap,five,six⟩ := v.good A (fun x hx => sub x (inc x hx)) ind
  have mono : cost k A ≤ cost j A := by
    apply total_le
    intro x
    by_cases hx : A x
    · simpa [keep,hx] using le x (inc x hx)
    · simp [keep,hx]
  exact ⟨cap,fun eq => Int.le_trans (five eq) (Int.add_le_add_left mono _),
    fun eq => Int.le_trans (six eq) (Int.add_le_add_left mono _)⟩

def rest (G : Host) (P : Set67) (x : V) : Set67 :=
  fun y => P y ∧ y ≠ x ∧ ¬ G.adj x y

theorem partition_bin (G : Host) (k : V → Nat) (x : V) (hx : P x) (i : Nat) :
    count (bin k P i) = count (bin k (nbr G P x) i) + count (bin k (rest G P x) i) +
      (if k x = i then 1 else 0) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_add, ← indicator, ← indicator, ← indicator]
  have single : ((if k x = i then 1 else 0 : Nat) : Int) =
      total (fun y => keep (y = x) ((if k x = i then 1 else 0 : Nat) : Int)) := by
    rw [total_keep,count_singleton,Int.natCast_one,Int.one_mul]
  rw [single,← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : y = x
  · subst y
    by_cases ki : k x = i <;> simp [keep,bin,rest,nbr,hx,G.loopless,ki]
  · by_cases g : G.adj x y <;> by_cases hy : P y <;> by_cases ki : k y = i <;>
      simp [keep,bin,rest,nbr,e,g,hy,ki]

theorem valid_rest {x : V} (v : Valid F P k s w) (hx : P x) (sub : Sub F G) :
    Valid F (rest G P x) k (s+1) (w + k x) := by
  refine ⟨v.tf,fun _ h => v.small _ h.1,?_⟩
  intro A inc ind
  let B := fun y => y = x ∨ A y
  have dis (y) (hy : A y) : y ≠ x := (inc y hy).2.1
  have avoid (y) (hy : A y) : ¬ F.adj x y := fun e => (inc y hy).2.2 (sub e)
  have sB : ∀ y, B y → P y := fun y h => h.elim (fun e => e.symm ▸ hx) (fun hy => (inc y hy).1)
  have iB : Independent F B := by
    rintro y z (rfl|hy) (rfl|hz)
    · exact F.loopless _
    · exact avoid _ hz
    · exact fun e => avoid _ hy (F.symm e)
    · exact ind _ _ hy hz
  have nB : count B = 1 + count A := by
    have lo := count_disjoint_le (S := fun y => y = x) (T := A) (U := B)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun y e hy => dis y hy e)
    have hi := count_cover_le (S := fun y => y = x) (T := A) (U := B) (fun _ h => h)
    rw [count_singleton] at lo hi
    exact Nat.le_antisymm hi lo
  have cB : cost k B = (k x : Int) + cost k A := by
    have single : (k x : Int) = total (fun y => keep (y = x) (k y : Int)) := by
      have eq := total_keep (fun y => y = x) (k x)
      rw [count_singleton, Int.natCast_one, Int.one_mul] at eq
      refine eq.symm.trans (total_congr fun y => ?_)
      by_cases e : y = x <;> simp [keep,e]
    unfold cost
    rw [single, ← total_add]
    apply total_congr
    intro y
    by_cases e : y = x
    · subst y
      have no : ¬ A x := fun a => dis x a rfl
      simp [keep,B,no]
    · by_cases ay : A y <;> simp [keep,B,e,ay]
  have floors := v.good B sB iB
  rw [nB,cB,← Nat.add_assoc,← Int.add_assoc,← Int.natCast_add] at floors
  exact floors

theorem visit_super (v : Valid F P k s w) (x : V) (hx : P x) (sub : Sub F G)
    (a : Allowed s w (hist k (nbr G P x))) :
    Visit s w (hist k P) (k x) (hist k (nbr G P x)) := by
  have parts := partition_bin G k x hx
  have a₀ := parts 0
  have a₁ := parts 1
  have a₂ := parts 2
  have a₃ := parts 3
  refine ⟨?_,?_,a,F,rest G P x,k,valid_rest v hx sub,?_⟩
  · have := v.small x hx
    have cases : k x = 0 ∨ k x = 1 ∨ k x = 2 ∨ k x = 3 := by omega
    rcases cases with e|e|e|e <;>
      simp [Row.get,hist,e] at a₀ a₁ a₂ a₃ ⊢ <;> omega
  · simp only [Row.fits,Row.drop,hist]
    omega
  · simp only [Row.drop,Row.sub,hist]
    congr 1 <;> omega

theorem visit (v : Valid F P k s w) (x : V) (hx : P x) :
    Visit s w (hist k P) (k x) (hist k (nbr F P x)) := by
  apply visit_super v x hx (fun _ _ h => h)
  apply allowed (fun _ h => v.small _ h.1)
  intro A inc
  apply v.good _ (fun y hy => (inc y hy).1)
  exact fun y z hy hz e => v.tf x y z ⟨(inc y hy).2,e,F.symm (inc z hz).2⟩

end Erdos151.Order67.Weighted27
