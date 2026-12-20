import order67_lean.exterior41.Exterior41

/-! An edge-to-triangle assignment at triangle equality. Elimination on
the remaining rows supplies an incident pivot for the first row. Deleting
its column preserves the trivial kernel on the remaining rows. -/

namespace Erdos151.Order67.Floor125
open Reduction Exterior41

/-- Both the endpoints and the triangle are listed in increasing order. -/
def OnTriangle (e : V × V) (t : Index3) : Prop :=
  e = (t.1,t.2.1) ∨ e = (t.2.1,t.2.2) ∨ e = (t.1,t.2.2)

inductive Paired : List (V × V) → List Index3 → Prop where
  | nil : Paired [] []
  | cons {e t es ts} : OnTriangle e t → Paired es ts → Paired (e :: es) (t :: ts)

/-- Every increasing edge occurs exactly once, aligned with a containing
triangle in the complete increasing triangle list. -/
def Assignment (Q : Host) : Prop :=
  ∃ es : List (V × V), es.Nodup ∧ (∀ x y, (x,y) ∈ es ↔ edgeMask Q x y) ∧
    Paired es (triangleList Q)

theorem listed_triangle {Q : Host} {t : Index3} (ht : t ∈ triangleList Q) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ Tri Q t.1 t.2.1 t.2.2 := by
  unfold triangleList collect at ht
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hy
  split at hz
  · rename_i h
    have e := List.mem_singleton.mp hz
    subst t
    exact h
  · contradiction

private def TrivialKernel (S : Coordinates) (ts : List Index3) : Prop :=
  ∀ f, supportedOn S f → nonzero f → (∀ t ∈ ts, equation t f = 0) → False

/-- As in triangle_rank, a nonzero solution would sign its support. -/
private theorem minimal_kernel {Q : Host} (m : Minimal Q) :
    TrivialKernel (edgeMask Q) (triangleList Q) := by
  rintro f hf ⟨x,y,ne⟩ solution
  have xy : edgeMask Q x y := Classical.byContradiction fun n => ne (hf x y n)
  have yx : f y x = 0 := hf y x (fun h => Nat.lt_irrefl _ (Nat.lt_trans xy.2 h.2))
  let s := fun a b => encode (value f a b)
  have some_edge : ∃ b, s x y = some b := by
    by_cases h : f x y < 0
    · exact ⟨false,(negative _).mpr (by unfold value; omega)⟩
    · exact ⟨true,(positive _).mpr (by unfold value; omega)⟩
  obtain ⟨b,hit⟩ := some_edge
  have signing : Admissible Q s := by
    refine ⟨fun i j => by simp only [s,value,Int.add_comm],?_,?_,⟨x,y,b,hit⟩⟩
    · intro i j col h
      apply Classical.byContradiction
      intro no
      have a := hf i j (fun e => no e.1)
      have d := hf j i (fun e => no (Q.symm e.1))
      simp [s,value,a,d,encode] at h
    · intro i j k t
      have := all_triangles solution t
      simp only [Has,s,negative,positive]
      omega
  have z := m.avoids (fun _ _ h => h) signing xy.1
  rw [hit] at z
  contradiction

private theorem pivot_exists {S : Coordinates} (inc : ∀ x y, S x y → x < y)
    {t : Index3} (lt : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    {p : Exterior41.Vector} (hp : supportedOn S p) (rn : equation t p ≠ 0) :
    ∃ x y, OnTriangle (x,y) t ∧ p x y ≠ 0 := by
  obtain ⟨x,y,z⟩ := t
  change x < y ∧ y < z at lt
  have rev (a b : V) (ab : a < b) : p b a = 0 :=
    hp b a fun h => Nat.lt_irrefl _ (Nat.lt_trans ab (inc _ _ h))
  by_cases xy : p x y = 0
  · by_cases yz : p y z = 0
    · refine ⟨x,z,.inr (.inr rfl),fun xz => rn ?_⟩
      simp [equation,value,xy,yz,xz,rev x y lt.1,rev y z lt.2,rev x z (Nat.lt_trans lt.1 lt.2)]
    · exact ⟨y,z,.inr (.inl rfl),yz⟩
  · exact ⟨x,y,.inl rfl,xy⟩

private theorem remove_pivot {S : Coordinates} {t : Index3} {ts : List Index3}
    (orig : TrivialKernel S (t :: ts)) {p : Exterior41.Vector}
    (hp : supportedOn S p) (zero : ∀ u ∈ ts, equation u p = 0)
    (rn : equation t p ≠ 0) {x y : V} (pivot : p x y ≠ 0) :
    TrivialKernel (fun a b => S a b ∧ ¬ (a = x ∧ b = y)) ts := by
  intro f hf nf zf
  refine orig (combine (equation t p) (equation t f) f p) ?_ ?_ ?_
  · intro a b out
    have z := hf a b (fun e => out e.1)
    simp [combine,z,hp a b out]
  · by_cases skip : equation t f = 0
    · obtain ⟨a,b,neq⟩ := nf
      refine ⟨a,b,?_⟩
      simpa [combine,skip] using Int.mul_ne_zero rn neq
    · have z := hf x y (fun e => e.2 ⟨rfl,rfl⟩)
      refine ⟨x,y,?_⟩
      simpa [combine,z] using Int.mul_ne_zero skip pivot
  · intro u hu
    rw [equation_linear u]
    rcases List.mem_cons.mp hu with rfl|mem
    · rw [Int.mul_comm,Int.sub_self]
    · simp [zero u mem,zf u mem]

private theorem match_rows (ts : List Index3) (S : Coordinates)
    (inc : ∀ x y, S x y → x < y)
    (sorted : ∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (size : (ts.length : Int) ≤ dimension S) (orig : TrivialKernel S ts) :
    ∃ es : List (V × V), es.Nodup ∧ (∀ x y, (x,y) ∈ es ↔ S x y) ∧ Paired es ts := by
  induction ts generalizing S with
  | nil =>
    refine ⟨[],.nil,?_,.nil⟩
    intro x y
    have empty : ¬ S x y := fun h => orig (fun a b => keep (S a b) 1)
      (fun _ _ no => by simp [keep,no]) ⟨x,y,by simp [keep,h]⟩ (by simp)
    simp [empty]
  | cons t ts ih =>
    have less : (ts.length : Int) < dimension S := by
      rw [List.length_cons,Int.natCast_add,Int.natCast_one] at size
      omega
    obtain ⟨p,hp,np,zero⟩ := kernel ts S equation equation_linear less
    have rn : equation t p ≠ 0 := by
      intro z
      apply orig p hp np
      intro u hu
      rcases List.mem_cons.mp hu with rfl|mem
      · exact z
      · exact zero _ mem
    obtain ⟨x,y,hit,pivot⟩ := pivot_exists inc (sorted t (List.mem_cons_self ..)) hp rn
    have xy : S x y := Classical.byContradiction fun no => pivot (hp x y no)
    have bound := remove_coordinate S x y
    obtain ⟨es,nd,cov,pa⟩ := ih _ (fun i j h => inc i j h.1)
      (fun _ h => sorted _ (List.mem_cons_of_mem t h)) (by omega)
      (remove_pivot orig hp zero rn pivot)
    refine ⟨(x,y) :: es,List.nodup_cons.mpr ⟨?_,nd⟩,?_,.cons hit pa⟩
    · exact fun h => ((cov x y).mp h).2 ⟨rfl,rfl⟩
    · intro i j
      rw [List.mem_cons,cov,Prod.mk.injEq]
      constructor
      · rintro (⟨rfl,rfl⟩|h)
        · exact xy
        · exact h.1
      · intro h
        by_cases e : i = x ∧ j = y
        · exact .inl e
        · exact .inr ⟨h,e⟩

theorem assignment {Q : Host} (w : Minimal Q) (eq : triangles Q = edges Q) :
    Assignment Q := by
  refine match_rows _ _ (fun _ _ h => h.2) ?_ ?_ (minimal_kernel w)
  · intro t h
    have lt := listed_triangle h
    exact ⟨lt.1,lt.2.1⟩
  · rw [list_size,eq,edge_total]
    exact Int.le_refl _

private theorem collect_nodup {f : V → List Index3} (key : Index3 → V)
    (nd : ∀ x, (f x).Nodup) (loc : ∀ x, ∀ t ∈ f x, key t = x) : (collect f).Nodup := by
  unfold collect
  suffices ∀ l : List V, l.Nodup → (l.flatMap f).Nodup from this _ (List.nodup_finRange _)
  intro l
  induction l with
  | nil => exact fun _ => .nil
  | cons x l ih =>
    intro all
    obtain ⟨nx,nl⟩ := List.nodup_cons.mp all
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨nd x,ih nl,?_⟩
    rintro t ht u hu rfl
    obtain ⟨y,hy,mt⟩ := List.mem_flatMap.mp hu
    exact nx ((loc x t ht) ▸ (loc y t mt).symm ▸ hy)

theorem nodup_triangles (Q : Host) : (triangleList Q).Nodup := by
  unfold triangleList
  apply collect_nodup Prod.fst
  · intro x
    apply collect_nodup (fun t => t.2.1)
    · intro y
      apply collect_nodup (fun t => t.2.2)
      · intro z
        split <;> simp
      · intro z t h
        split at h
        · rw [List.mem_singleton.mp h]
        · contradiction
    · intro y t h
      obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
      split at hz
      · rw [List.mem_singleton.mp hz]
      · contradiction
  · intro x t h
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hy
    split at hz
    · rw [List.mem_singleton.mp hz]
    · contradiction

variable {es : List (V × V)} {ts : List Index3} {e : V × V} {t : Index3}

theorem Paired.row (p : Paired es ts) (h : (e,t) ∈ es.zip ts) :
    e ∈ es ∧ OnTriangle e t := by
  induction p with
  | nil => contradiction
  | cons on _ ih =>
    rw [List.zip_cons_cons,List.mem_cons] at h
    rcases h with h|rest
    · cases h
      exact ⟨List.mem_cons_self ..,on⟩
    · exact ⟨List.mem_cons_of_mem _ (ih rest).1,(ih rest).2⟩

theorem Paired.unique {u : Index3} (p : Paired es ts) (nd : es.Nodup)
    (ht : (e,t) ∈ es.zip ts) (hu : (e,u) ∈ es.zip ts) : t = u := by
  induction p with
  | nil => contradiction
  | cons _ rest ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    rw [List.zip_cons_cons,List.mem_cons] at ht hu
    rcases ht with a|a <;> rcases hu with b|b
    · exact (Prod.mk.inj a).2.trans (Prod.mk.inj b).2.symm
    · exact (notin ((Prod.mk.inj a).1 ▸ (rest.row b).1)).elim
    · exact (notin ((Prod.mk.inj b).1 ▸ (rest.row a).1)).elim
    · exact ih tail a b

theorem Paired.owner (p : Paired es ts) (h : t ∈ ts) : ∃ e, (e,t) ∈ es.zip ts := by
  induction p with
  | nil => contradiction
  | cons _ _ ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨_,List.mem_cons_self ..⟩
    obtain ⟨e,m⟩ := ih mem
    exact ⟨e,List.mem_cons_of_mem _ m⟩

/-- An alternating directed cycle would sign just its own edges, each
opposite its signed successor in its assigned triangle. -/
structure Alternation (Q : Host) (es : List (V × V)) (s : Sign V) : Prop where
  symm : SymmetricSign s
  support : ∀ ⦃x y b⦄, s x y = some b → Q.adj x y
  nonempty : ∃ x y b, s x y = some b
  opposite : ∀ e t, (e,t) ∈ es.zip (triangleList Q) →
    ∀ b, s e.1 e.2 = some b → Has s (!b) t.1 t.2.1 t.2.2

def NoAlternation (Q : Host) (es : List (V × V)) : Prop := ∀ s, ¬ Alternation Q es s

private theorem has_mono {s r : Sign V} (inc : ∀ x y b, s x y = some b → r x y = some b)
    {b x y z} (h : Has s b x y z) : Has r b x y z := by
  rcases h with h|h|h
  · exact .inl (inc _ _ _ h)
  · exact .inr (.inl (inc _ _ _ h))
  · exact .inr (.inr (inc _ _ _ h))

private theorem propagate {Q : Host} (nd : es.Nodup)
    (edges : ∀ x y, (x,y) ∈ es ↔ edgeMask Q x y) (p : Paired es (triangleList Q))
    (s : Sign V) (a : Alternation Q es s)
    (best : ∀ r, Alternation Q es r →
      ¬ pairs (fun x y => r x y = none) < pairs (fun x y => s x y = none))
    (own : (e,t) ∈ es.zip (triangleList Q)) (b : Bool)
    (hit : Has s b t.1 t.2.1 t.2.2) : Has s (!b) t.1 t.2.1 t.2.2 := by
  obtain ⟨mem,on⟩ := p.row own
  have xy := (edges _ _).mp mem
  cases h : s e.1 e.2 with
  | some c =>
    by_cases eq : c = b
    · subst c
      exact a.opposite e t own _ h
    have opp : c = !b := by cases c <;> cases b <;> simp_all
    rw [opp] at h
    rcases on with rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ((a.symm _ _).trans h))
  | none =>
    let r : Sign V := fun x y =>
      if (x,y) = e ∨ (y,x) = e then some (!b) else s x y
    have inc (x y c) (old : s x y = some c) : r x y = some c := by
      unfold r
      split
      · rename_i eq
        rcases eq with rfl|rfl
        · simp [old] at h
        · simp [a.symm y x,old] at h
      · exact old
    have ar : Alternation Q es r := by
      refine ⟨?_,?_,?_,?_⟩
      · intro i j
        simp only [r,a.symm i j,or_comm]
      · intro i j c hh
        unfold r at hh
        split at hh
        · rename_i eq
          rcases eq with rfl|rfl
          · exact xy.1
          · exact Q.symm xy.1
        · exact a.support hh
      · obtain ⟨x,y,c,hc⟩ := a.nonempty
        exact ⟨x,y,c,inc _ _ _ hc⟩
      · rintro ⟨i,j⟩ u row c hc
        have ij := (edges i j).mp (p.row row).1
        change r i j = some c at hc
        unfold r at hc
        split at hc
        · rename_i eq
          rcases eq with rfl|rfl
          · have tu := p.unique nd own row
            subst u
            cases hc
            rw [Bool.not_not]
            exact has_mono inc hit
          · exact (Nat.lt_irrefl _ (Nat.lt_trans ij.2 xy.2)).elim
        · exact has_mono inc (a.opposite _ _ row _ hc)
    exfalso
    apply best r ar
    refine pairs_lt (fun i j hr => ?_) h ?_
    · unfold r at hr
      split at hr
      · contradiction
      · exact hr
    · simp [r]

theorem no_alternation {Q : Host} (w : Minimal Q) (nd : es.Nodup)
    (edges : ∀ x y, (x,y) ∈ es ↔ edgeMask Q x y) (p : Paired es (triangleList Q)) :
    NoAlternation Q es := by
  intro init hi
  obtain ⟨s,a,best⟩ := minimise (fun r : Sign V => pairs (fun x y => r x y = none))
    (Alternation Q es) init hi
  have ordered (u : Index3) (hu : u ∈ triangleList Q) :
      Has s false u.1 u.2.1 u.2.2 ↔ Has s true u.1 u.2.1 u.2.2 := by
    obtain ⟨f,hf⟩ := p.owner hu
    exact ⟨propagate nd edges p s a best hf false,propagate nd edges p s a best hf true⟩
  have mix : Mixed Q s := by
    intro x y z t
    have ne (a b) (ab : Q.adj a b) : a.val ≠ b.val :=
      fun h => Q.loopless b (Fin.ext h ▸ ab)
    have := ne x y t.1
    have := ne y z t.2.1
    have := ne z x t.2.2
    have rev : Tri Q x z y := ⟨Q.symm t.2.2,Q.symm t.2.1,Q.symm t.1⟩
    have sort : (x,y,z) ∈ triangleList Q ∨ (y,z,x) ∈ triangleList Q ∨
        (z,x,y) ∈ triangleList Q ∨ (x,z,y) ∈ triangleList Q ∨
        (z,y,x) ∈ triangleList Q ∨ (y,x,z) ∈ triangleList Q := by
      by_cases xy : x.val < y.val
      · by_cases yz : y.val < z.val
        · exact .inl (in_list xy yz t)
        by_cases xz : x.val < z.val
        · exact .inr (.inr (.inr (.inl (in_list xz (by omega) rev))))
        exact .inr (.inr (.inl (in_list (by omega) xy t.rotate.rotate)))
      · by_cases zx : z.val < x.val
        · by_cases zy : z.val < y.val
          · exact .inr (.inr (.inr (.inr (.inl (in_list zy (by omega) rev.rotate)))))
          exact .inr (.inl (in_list (by omega) zx t.rotate))
        exact .inr (.inr (.inr (.inr (.inr (in_list (by omega) (by omega) rev.rotate.rotate)))))
    have sym := a.symm
    unfold SymmetricSign at sym
    rcases sort with h|h|h|h|h|h <;>
      simpa only [Has,sym,or_assoc,or_left_comm,or_comm] using ordered _ h
  have adm : Admissible Q s := ⟨a.symm,a.support,mix,a.nonempty⟩
  obtain ⟨x,y,c,h⟩ := a.nonempty
  have none := w.avoids (fun _ _ e => e) adm (a.support h)
  rw [h] at none
  contradiction

/-- A cyclic sequence of distinct columns. Each next column belongs to
the row assigned to its predecessor. Only positive lengths occur. -/
structure DirectedCycle (Q : Host) (es : List (V × V)) {n : Nat}
    (f : Fin (n+1) → V × V) : Prop where
  inject : ∀ i j, f i = f j → i = j
  arc : ∀ i, ∃ t, (f i,t) ∈ es.zip (triangleList Q) ∧ OnTriangle (f (i+1)) t

def OddCycles (Q : Host) (es : List (V × V)) : Prop :=
  es.Nodup → (∀ x y, (x,y) ∈ es ↔ edgeMask Q x y) → Paired es (triangleList Q) →
  ∀ {n : Nat} {f : Fin (n+1) → V × V}, DirectedCycle Q es f → (n+1) % 2 ≠ 0

open scoped Classical in
theorem no_even_cycle {Q : Host} (no : NoAlternation Q es) (nd : es.Nodup)
    (edges : ∀ x y, (x,y) ∈ es ↔ edgeMask Q x y) (p : Paired es (triangleList Q))
    {n : Nat} {f : Fin (n+1) → V × V} (cyc : DirectedCycle Q es f) :
    (n+1) % 2 ≠ 0 := by
  intro even
  have col (i) : edgeMask Q (f i).1 (f i).2 := by
    obtain ⟨_,own,_⟩ := cyc.arc i
    exact (edges _ _).mp (p.row own).1
  let r := fun x y i => (x,y) = f i ∨ (y,x) = f i
  have unique {x y i j} (hi : r x y i) (hj : r x y j) : i = j := by
    have li := (col i).2
    have lj := (col j).2
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact cyc.inject i j (hi.symm.trans hj)
    · rw [← hi] at li
      rw [← hj] at lj
      exact (Nat.lt_irrefl _ (Nat.lt_trans li lj)).elim
    · rw [← hi] at li
      rw [← hj] at lj
      exact (Nat.lt_irrefl _ (Nat.lt_trans li lj)).elim
    · exact cyc.inject i j (hi.symm.trans hj)
  let parity := fun i : Fin (n+1) => decide (i.val % 2 = 0)
  let s : Sign V := fun x y => if h : ∃ i, r x y i then some (parity h.choose) else none
  have hit {x y i} (h : r x y i) : s x y = some (parity i) := by
    unfold s
    rw [dif_pos (show ∃ j, r x y j from ⟨i,h⟩)]
    exact congrArg (fun j => some (parity j)) (unique (Exists.choose_spec _) h)
  have atSign {x y b} (h : s x y = some b) : ∃ i, r x y i ∧ parity i = b := by
    unfold s at h
    split at h
    · rename_i ex
      exact ⟨_,ex.choose_spec,Option.some.inj h⟩
    · contradiction
  apply no s
  refine ⟨?_,?_,⟨(f 0).1,(f 0).2,_,hit (i := 0) (.inl rfl)⟩,?_⟩
  · intro x y
    by_cases h : ∃ i, r x y i
    · obtain ⟨i,hi⟩ := h
      exact (hit hi).trans (hit (x := y) (y := x) (i := i) (Or.symm hi)).symm
    · have rev : ¬ ∃ i, r y x i := fun ⟨i,hi⟩ => h ⟨i,Or.symm hi⟩
      simp [s,h,rev]
  · intro x y b h
    obtain ⟨i,hi,_⟩ := atSign h
    have adj := (col i).1
    rcases hi with hi|hi <;> rw [← hi] at adj
    · exact adj
    · exact Q.symm adj
  · rintro ⟨x,y⟩ u row b h
    obtain ⟨i,hi,rfl⟩ := atSign h
    have eq : (x,y) = f i := by
      rcases hi with hi|hi
      · exact hi
      have lt := (col i).2
      rw [← hi] at lt
      exact (Nat.lt_irrefl _ (Nat.lt_trans lt ((edges _ _).mp (p.row row).1).2)).elim
    obtain ⟨t,own,next⟩ := cyc.arc i
    rw [eq] at row
    have ut := p.unique nd row own
    subst u
    have opp : parity (i+1) = !parity i := by
      unfold parity
      rw [Fin.val_add_one]
      split
      · rename_i last
        rw [last,Fin.val_last]
        simp
        omega
      · by_cases h0 : i.val % 2 = 0 <;> simp [h0] <;> omega
    rw [← opp]
    rcases next with a|a|a
    · exact .inl (hit (.inl a.symm))
    · exact .inr (.inl (hit (.inl a.symm)))
    · exact .inr (.inr (hit (.inr a.symm)))

theorem odd_cycles {Q : Host} {es : List (V × V)} (no : NoAlternation Q es) :
    OddCycles Q es := by
  intro nd edges p n f cycle
  exact no_even_cycle no nd edges p cycle

end Erdos151.Order67.Floor125
