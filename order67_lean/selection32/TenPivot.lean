import order67_lean.selection32.Ten
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Small
open scoped Classical

namespace Small
variable {F : Host} {Y A : Set67}

theorem three_low {v} (few : into F Y v ≤ 2)
    (rest : Three F (fun x => Y x ∧ x ≠ v)) : Three F Y := by
  obtain ⟨c,hc⟩ := rest
  have free : ∃ a, ∀ x, Nbr F Y v x → c x ≠ a := by
    apply Classical.byContradiction
    intro none
    have hit (i : Fin 3) : ∃ x, Nbr F Y v x ∧ c x = i :=
      Classical.byContradiction fun miss => none ⟨i,fun x hx e => miss ⟨x,hx,e⟩⟩
    obtain ⟨x,hx,a⟩ := hit 0
    obtain ⟨y,hy,b⟩ := hit 1
    obtain ⟨z,hz,d⟩ := hit 2
    exact Nat.not_le_of_gt (Nat.lt_succ_of_le few) (triple_size hx hy hz
      (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega))
  obtain ⟨a,ha⟩ := free
  refine ⟨fun t => if t = v then a else c t,?_⟩
  intro x y hx hy xy eq
  by_cases xv : x = v <;> by_cases yv : y = v
  · exact ne_edge xy (xv.trans yv.symm)
  · exact ha y ⟨hy,xv ▸ xy⟩ (by simpa [xv,yv] using eq.symm)
  · exact ha x ⟨hx,yv ▸ F.symm xy⟩ (by simpa [xv,yv] using eq)
  · exact hc _ _ ⟨hx,xv⟩ ⟨hy,yv⟩ xy (by simpa [xv,yv] using eq)

theorem split_mass (F : Host) (A Y Z : Set67) (sa : ∀ x, A x → Y x) :
    mass F Y Z = mass F A Z + mass F (Minus Y A) Z := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro x
  by_cases h : A x
  · simp [keep,h,sa x h,Minus]
  · simp [keep,h,Minus]

theorem split_ind (F : Host) (A Y : Set67) (sa : ∀ x, A x → Y x) (ia : Independent F A) :
    mass F (Minus Y A) Y = mass F (Minus Y A) (Minus Y A) + mass F A Y := by
  have zero : mass F A A = 0 := by
    apply Eq.trans _ total_zero
    apply total_congr
    intro v
    by_cases av : A v
    · have h : into F A v = 0 := count_empty fun _ e => ia _ _ av e.1 e.2
      simp [keep,h]
    · simp [keep,av]
  rw [mass_symm F _ Y,split_mass F A Y _ sa,mass_symm F A Y,split_mass F A Y _ sa,
    zero,mass_symm F _ A]
  omega

theorem six_mass (k : K4Free F) (size : count Y = 6) (bad : ¬ Three F Y) :
    20 ≤ mass F Y Y := by
  have deg (v) (hv : Y v) : 3 ≤ into F Y v := by
    have lt := count_lt (S := fun x => Y x ∧ x ≠ v) (T := Y)
      (fun _ h => h.1) hv (fun h => h.2 rfl)
    rw [size] at lt
    exact Nat.lt_of_not_ge fun h => bad (three_low h (five_three k (Nat.le_of_lt_succ lt)))
  obtain ⟨v,hv,n,_⟩ := (classify k (Nat.le_of_eq size)).resolve_left bad
  have lower : total (fun x => keep (Y x) 3) + total (fun x => keep (x = v) 2) ≤ mass F Y Y := by
    rw [← total_add]
    apply total_le
    intro x
    by_cases eq : x = v
    · subst x
      change into F Y v = 5 at n
      simp [keep,hv,n]
    by_cases hx : Y x
    · simp [keep,hx,eq]
      have := deg _ hx; omega
    · simp [keep,hx,eq]
  rw [total_keep,total_keep,count_singleton,size] at lower
  omega

theorem seven_mass (k : K4Free F) (size : count Y = 7) (bad : ¬ Three F Y)
    (pos : ∀ v, Y v → 1 ≤ into F Y v) : 22 ≤ mass F Y Y := by
  by_cases low : ∃ v, Y v ∧ into F Y v ≤ 2
  · obtain ⟨v,hv,few⟩ := low
    let A := fun x => x = v
    have sa : ∀ x, A x → Y x := fun _ e => e.symm ▸ hv
    have n := size_diff sa
    have na : count A = 1 := count_singleton v
    have bound := six_mass (Y := Minus Y A) k (by omega) (fun t => bad (three_low few t))
    have l : total (fun x => keep (A x) 1) ≤ mass F A Y := by
      apply total_le
      intro x
      by_cases h : A x
      · simp [keep,h]; have := pos _ (sa _ h); omega
      · simp [keep,h]
    rw [indicator,na] at l
    have s := split_ind F A Y sa (by intro x y h g e; exact ne_edge e (Eq.trans h (Eq.symm g)))
    rw [split_mass F A Y Y sa]
    omega
  have b : total (fun x => keep (Y x) 3) ≤ mass F Y Y := by
    apply total_le
    intro x
    by_cases h : Y x
    · simp [keep,h]; have : 3 ≤ into F Y x := Nat.lt_of_not_ge fun d => low ⟨x,h,d⟩; omega
    · simp [keep,h]
  have eq : mass F Y Y = twice (cut F Y) := by
    rw [← sum_degree]
    apply total_congr
    intro x
    by_cases hx : Y x
    · simp [keep,hx,inside_degree hx]
    have z : degree (cut F Y) x = 0 := count_empty fun _ h => hx h.2.1
    simp [keep,hx,z]
  rw [total_keep,size] at b
  rw [twice_edges] at eq
  omega

def Light (F : Host) (Y : Set67) : Set67 := fun x => Y x ∧ into F Y x = 4
def TripleSet (F : Host) (Y A : Set67) : Prop :=
  (∀ x, A x → Y x) ∧ Independent F A ∧ count A = 3

theorem away_triple (k : K4Free F) (core : TenCore F Y) {v} (hv : Y v) :
    ∃ A, TripleSet F Y A ∧ ¬ A v := by
  have eq := size_diff (A := fun x => x = v) (Y := Y) (fun _ e => e.symm ▸ hv)
  rw [count_singleton,core.1] at eq
  obtain ⟨A,sa,ia,na⟩ := alpha_nine (Y := Minus Y (fun x => x = v)) k (by omega)
  have sub (x) (h : A x) := (sa _ h).1
  exact ⟨A,⟨sub,ia,Nat.le_antisymm (core.2.2.1 _ sub ia) na⟩,fun a => (sa _ a).2 rfl⟩

theorem narrow (k : K4Free F) (core : TenCore F Y) (no : ¬ FourOn F Y)
    (cap : ∀ x, Y x → into F Y x ≤ 5) (a : TripleSet F Y A) :
    count (Minus A (Light F Y)) + count (Minus (Light F Y) A) ≤ 1 := by
  obtain ⟨sa,ia,na⟩ := a
  let B := Minus Y A
  have n : count B = 7 := by
    have e := size_diff sa
    rw [na,core.1] at e
    unfold B
    omega
  have d (v) (hv : Y v) : 4 ≤ into F Y v := core.2.1 v hv
  have min : ∀ v, B v → 1 ≤ into F B v := by
    intro v hv
    have h := count_cover_le (S := A) (T := Nbr F B v) (U := Nbr F Y v) (by
      intro x hx
      by_cases ax : A x
      · exact .inl ax
      · exact .inr ⟨⟨hx.1,ax⟩,hx.2⟩)
    have g := core.2.1 v hv.1
    change 1 ≤ count (Nbr F B v)
    omega
  have m := seven_mass k n (fun h => no (plus ia h)) min
  have e := split_ind F A Y sa ia
  have left : total (fun x => keep (A x) 4) + total (fun x => keep (Minus A (Light F Y) x) 1)
      ≤ mass F A Y := by
    rw [← total_add]
    apply total_le
    intro x
    by_cases hx : A x
    · have := d x (sa _ hx)
      simp only [keep,Light,hx,sa x hx,Minus,true_and,if_true]
      split <;> omega
    · simp [keep,hx,Minus]
  have right : mass F B Y + total (fun x => keep (Minus (Light F Y) A x) 1)
      ≤ total (fun x => keep (B x) 5) := by
    unfold mass
    rw [← total_add]
    apply total_le
    intro x
    by_cases hx : Y x <;> by_cases ax : A x
    · simp [B,Minus,keep,ax]
    · have := cap x hx
      simp only [B,Minus,keep,Light,hx,ax,true_and,not_false_eq_true,and_true,if_true]
      split <;> omega
    · simp [B,Minus,keep,hx,Light]
    · simp [B,Minus,keep,hx,Light]
  rw [indicator,total_keep,na] at left
  rw [indicator,total_keep,n] at right
  change mass F B Y = mass F B B + _ at e
  omega

/-- With maximum degree five, omitting a vertex of degree four in a
    triple forces exactly three other vertices of degree four. Each can
    also be omitted, so their union would be an independent four-set. -/
theorem has_six (k : K4Free F) (tight : TightTen F Y) (no : ¬ FourOn F Y) :
    ∃ v, Y v ∧ count (Nbr F Y v) = 6 := by
  have core := tight.1
  apply Classical.byContradiction
  intro none
  have cap (x) (hx : Y x) : into F Y x ≤ 5 := by
    have := tight.2.1 x hx
    have ne : count (Nbr F Y x) ≠ 6 := fun e => none ⟨x,hx,e⟩
    change count (Nbr F Y x) ≤ 5
    omega
  let L := Light F Y
  obtain ⟨u,hu⟩ := exists_mem (Y := Y) (by rw [core.1]; decide)
  obtain ⟨T,ht,_⟩ := away_triple k core hu
  have val := narrow k core no cap ht
  have any : ∃ v, L v := by
    apply Classical.byContradiction
    intro noL
    have le := count_mono (S := T) (T := Minus T (Light F Y)) (fun x h => ⟨h,fun e => noL ⟨x,e⟩⟩)
    have := ht.2.2
    omega
  have avoid (v) (hv : L v) : ∃ A, TripleSet F Y A ∧ ¬ A v ∧ (∀ x, A x → L x) ∧
      ∀ x, L x → x ≠ v → A x := by
    obtain ⟨A,ha,nv⟩ := away_triple k core hv.1
    have n := narrow k core no cap ha
    have r : Minus (Light F Y) A v := ⟨hv,nv⟩
    have lo := count_mono (S := fun t => t = v) (fun _ e => e.symm ▸ r)
    rw [count_singleton] at lo
    refine ⟨A,ha,nv,?_,?_⟩
    · intro x hx
      apply Classical.byContradiction
      intro bad
      have pos := count_mono (S := fun t => t = x) (T := Minus A (Light F Y))
        (fun _ e => e.symm ▸ (show Minus A (Light F Y) x from ⟨hx,bad⟩))
      rw [count_singleton] at pos
      omega
    · intro x hx xv
      apply Classical.byContradiction
      intro bad
      have := pair_size (Y := Minus (Light F Y) A) ⟨hx,bad⟩ r xv
      omega
  obtain ⟨v,hv⟩ := any
  obtain ⟨A,ha,nv,sa,_⟩ := avoid v hv
  have gt := count_lt (S := A) (T := L) sa hv nv
  rw [ha.2.2] at gt
  have il : Independent F L := by
    intro i j hi hj ij
    have spare : ∃ z, L z ∧ i ≠ z ∧ j ≠ z := by
      apply Classical.byContradiction
      intro noZ
      have b := count_cover_le (S := fun x => x = i) (T := fun x => x = j) (U := L) (by
        intro t ht
        by_cases ti : t = i
        · exact .inl ti
        · exact .inr (Classical.byContradiction fun tj => noZ ⟨t,ht,Ne.symm ti,Ne.symm tj⟩))
      rw [count_singleton,count_singleton] at b
      omega
    obtain ⟨z,hz,iz,jz⟩ := spare
    obtain ⟨B,hb,_,_,all⟩ := avoid z hz
    exact hb.2.1 _ _ (all i hi iz) (all j hj jz) ij
  exact Nat.not_le_of_gt gt (core.2.2.1 L (fun _ h => h.1) il)
end Small

theorem ten_pivot {G : Host} (hk : K4Free G)
    (remaining : ∀ Y, TightTen (marked G) Y → ∀ v, Y v →
      count (Nbr (marked G) Y v) = 6 → Four G Y) :
    ∀ Y : Set67, count Y = 10 → Four G Y := by
  apply ten_start hk
  intro Y tight
  apply Classical.byContradiction
  intro no
  obtain ⟨v,hv,d⟩ := has_six (hk.mono (marked_sub G)) tight (fun h => no (four_iff.mpr h))
  exact no (remaining Y tight v hv d)

end Erdos151.Order67.Selection32
