import Ambient

namespace Erdos151.Closure127.Mixed
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two

variable {V : Type} {G : Graph V} {n C k d : Nat} {P : V → Prop} {l : List V}

/-- Order-only consequences of the two smaller-cap comparisons, and
minimum directed mark count at the original order and cap. -/
structure Failure (G : Graph V) (n C : Nat) : Prop where
  finite : ∃ vs, Enum (fun _ : V => True) vs ∧ vs.length = n
  free : NoFour G (fun _ => True)
  bound : Cap G (fun _ => True) C
  smaller : ∀ (A : Type) (K : Graph A) D labels, Enum D labels → NoFour K D →
    ∀ j : Nat, (j = 3 ∨ j = 4) → Cap K D (C-j) →
      labels.length + (if j = 3 then 14 else 19) ≤ n
  minimum : ∃ old : List (V × V), old.Nodup ∧
    (∀ x y, (x,y) ∈ old ↔ MarkedIn G (fun _ => True) x y) ∧
    ∀ (A : Type) (K : Graph A) (labels : List A), labels.Nodup → labels.length = n →
    NoFour K (fun x => x ∈ labels) → Cap K (fun x => x ∈ labels) C →
      ∃ new : List (A × A), new.Nodup ∧ old.length ≤ new.length ∧
        ∀ e ∈ new, e.1 ∈ labels ∧ e.2 ∈ labels ∧ MarkedIn K (fun x => x ∈ labels) e.1 e.2

/-- Root tests on the complement of P. -/
structure Cut (G : Graph V) (P : V → Prop) (l : List V) : Prop where
  nd : l.Nodup
  sub : ∀ x ∈ l, P x
  safe : Safe G (fun x => x ∈ l)
  spoke : ∀ x ∈ l, ∀ z, ¬ P z → G.adj x z → MarkedIn G (fun _ => True) x z
  clean : ∀ x ∈ l, ∀ y z, ¬ P y → ¬ P z → ¬ Triangle G x y z
  lost : ∃ x y, P x ∧ MarkedIn G (fun _ => True) x y

def AtLeast (P : V → Prop) (b : Nat) := ∀ W : List V, (∀ x, P x → x ∈ W) → b ≤ W.length

theorem enumSub (h : Failure G n C) (P : V → Prop) : ∃ L, Enum P L := by
  classical
  obtain ⟨vs,a,_⟩ := h.finite
  exact ⟨vs.filter (fun x => decide (P x)),a.1.sublist List.filter_sublist,
    by intro x; simp [a.2]⟩

theorem mapClean {A B : Type} (m : A → B) {xs : List A} (nd : xs.Nodup)
    (inj : ∀ x y, m x = m y → x = y) : (xs.map m).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun _ _ ne eq => ne (inj _ _ eq)) nd)

private theorem splitList {A B : Type} (xs : List (Sum A B)) (nd : xs.Nodup) :
    ∃ (a : List A) (b : List B), a.Nodup ∧ b.Nodup ∧ xs.length = a.length + b.length ∧
      (fun x => x ∈ xs) = parts (fun x => x ∈ a) (fun x => x ∈ b) := by
  induction xs with
  | nil => exact ⟨[],[],by simp,by simp,rfl,by funext x; cases x <;> simp [parts]⟩
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b,na,nb,len,eq⟩ := ih rest
    have mem : ∀ z, z ∈ xs ↔ parts (fun i => i ∈ a) (fun i => i ∈ b) z :=
      fun z => iff_of_eq (congrFun eq z)
    cases x with
    | inl x =>
      refine ⟨x::a,b,List.nodup_cons.mpr ⟨fun m => out ((mem _).mpr m),na⟩,nb,?_,?_⟩
      · simp; omega
      · funext z; cases z <;> simp [mem,parts]
    | inr x =>
      refine ⟨a,x::b,na,List.nodup_cons.mpr ⟨fun m => out ((mem _).mpr m),nb⟩,?_,?_⟩
      · simp; omega
      · funext z; cases z <;> simp [mem,parts]

/-- Each independent site selection can omit the listed exceptions.
All remaining two-root conflicts have a tip in a selected row. -/
structure Plan (G : Graph V) (P : V → Prop) (l : List V) (k d : Nat)
    (F : Graph (Fin k)) (U : Fin k → V → Prop) : Prop where
  legal : Legal G (fun x => ¬ P x) F U
  pay : ∀ b : List (Fin k), b.Nodup → (∀ i ∈ b, ∀ j ∈ b, ¬ F.adj i j) →
    ∃ bad : List V, b.length + d + bad.length ≤ l.length ∧
      ∀ x ∈ l, ∀ y ∈ l, ∀ z, ¬ P z → Triangle G x y z →
        x ∈ bad ∨ y ∈ bad ∨ ∃ i ∈ b, U i z

variable {F : Graph (Fin k)} {U : Fin k → V → Prop}

theorem Plan.capBound (h : Failure G n C) (c : Cut G P l) (p : Plan G P l k d F U) :
    Cap (output G F U) (domain (fun x => ¬ P x)) (C-d) := by
  classical
  intro xs nd ok
  obtain ⟨a,b,na,nb,len,eq⟩ := splitList xs nd
  rw [eq] at ok
  obtain ⟨old,ind,miss⟩ := JointRepair.project G _ F U p.legal ok
  obtain ⟨bad,cost,hit⟩ := p.pay b nb (fun i hi j hj => ind i j hi hj)
  let good := fun x => decide (x ∉ bad)
  let r := l.filter good
  have nr : r.Nodup := c.nd.sublist List.filter_sublist
  have mem : ∀ x, x ∈ r ↔ x ∈ l ∧ x ∉ bad := by simp [r,good]
  have small : (l.filter fun x => !good x).length ≤ bad.length := by
    apply List.Nodup.length_le_of_subset (c.nd.sublist List.filter_sublist)
    intro x hx
    simp [good] at hx
    exact hx.2
  have sum := (List.filter_append_perm good l).length_eq
  rw [List.length_append] at sum
  have pay : Covers G (fun x => ¬ P x) (fun x => x ∈ r) (fun _ z => z ∉ a) := by
    have sub : ∀ x ∈ r, x ∈ l := fun x m => ((mem x).mp m).1
    refine ⟨⟨fun _ _ => trivial,fun _ _ x y => c.safe.2.1 _ _ (sub _ x) (sub _ y),
      fun _ _ _ x y z => c.safe.2.2 _ _ _ (sub _ x) (sub _ y) (sub _ z)⟩,
      fun x z hx dz e _ => c.spoke x (sub x hx) z dz e,?_,?_⟩
    · exact fun x y z hx dy dz t => False.elim (c.clean x (sub x hx) y z dy dz t)
    · intro x y z hx hy dz t
      obtain ⟨i,hi,u⟩ := ((hit x (sub _ hx) y (sub _ hy) z dz t).resolve_left
        ((mem x).mp hx).2).resolve_left ((mem y).mp hy).2
      exact .inl (fun hz => miss i z hi hz u)
  have back := JointRepair.restore G _ pay (D := fun x => x ∈ r) old
    (fun _ x => x) (fun _ _ _ hz no => no hz)
  have clean : (a ++ r).Nodup := List.nodup_append.mpr
    ⟨na,nr,fun x hx y hy e => old.1 x hx (e ▸ c.sub y ((mem y).mp hy).1)⟩
  have le := h.bound (a ++ r) clean (by simp only [List.mem_append]; exact back)
  rw [List.length_append] at le
  change (l.filter good).length + _ = _ at sum
  unfold r at le
  omega

private theorem restrictCap {A : Type} {K : Graph A} {D E : A → Prop}
    (sub : ∀ x, E x → D x) (h : Cap K D C) : Cap K E C := by
  intro a nd ok
  refine h a nd ⟨fun x hx => sub x (ok.1 x hx),?_,ok.2.2⟩
  intro x y hx hy e
  obtain ⟨_,z,hz,xz,yz⟩ := ok.2.1 _ _ hx hy e
  exact ⟨e,z,sub z hz,xz,yz⟩

private theorem descent (h : Failure G n C) (c : Cut G P l) (p : Plan G P l k 0 F U)
    (labels : List (Sum V (Fin k))) (nd : labels.Nodup) (len : labels.length = n)
    (sub : ∀ x ∈ labels, domain (fun z => ¬ P z) x) : False := by
  classical
  let R := fun z => ¬ P z
  have free := JointRepair.no_four G R F U p.legal
    (fun _ _ _ _ _ _ _ _ => h.free _ _ _ _ trivial trivial trivial trivial)
  obtain ⟨old,_,enumOld,minimal⟩ := h.minimum
  have all := fun x y => (enumOld x y).mpr
  obtain ⟨new,nod,le,marks⟩ := minimal _ (output G F U) labels nd len
    (fun a b i j ha hb hi hj => free a b i j (sub _ ha) (sub _ hb) (sub _ hi) (sub _ hj))
    (restrictCap sub (p.capBound h c))
  let lift : V × V → Sum V (Fin k) × Sum V (Fin k) := fun e => (.inl e.1,.inl e.2)
  obtain ⟨x,y,px,lost⟩ := c.lost
  have fresh : lift (x,y) ∉ new := fun m => (show ¬ P x from sub _ (marks _ m).1) px
  have cover : lift (x,y) :: new ⊆ old.map lift := by
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · exact List.mem_map.mpr ⟨(x,y),all _ _ lost,rfl⟩
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,ab,z,hz,az,bz⟩ := marks (a,b) m
    have da := sub a ha
    have db := sub b hb
    have dz := sub z hz
    cases a with
    | inr s => exact False.elim (no_site_triangle G R F U p.legal s b z db dz ⟨ab,az,bz⟩)
    | inl a =>
      cases b with
      | inr s => exact False.elim (no_site_triangle G R F U p.legal s (.inl a) z da dz
          ⟨(output G F U).symm ab,bz,az⟩)
      | inl b =>
        cases z with
        | inr s => exact False.elim (p.legal.row s a b da db az bz ab)
        | inl z => exact List.mem_map.mpr ⟨(a,b),all _ _ ⟨ab,z,trivial,az,bz⟩,rfl⟩
  have bound := (List.nodup_cons.mpr ⟨fresh,nod⟩).length_le_of_subset cover
  simp at bound
  omega

def floorCost (k d : Nat) := k + (if d = 3 then 14 else if d = 4 then 19 else 1)

theorem price (h : Failure G n C) (c : Cut G P l) (p : Plan G P l k d F U)
    (mode : d = 0 ∨ d = 3 ∨ d = 4) : AtLeast P (floorCost k d) := by
  intro W cover
  obtain ⟨vs,ev,len⟩ := h.finite
  let R := fun x => ¬ P x
  obtain ⟨a,en⟩ := enumSub h R
  have count : n ≤ a.length + W.length := by
    rw [← len,← List.length_append]
    apply ev.1.length_le_of_subset
    intro x _
    rw [List.mem_append,en.2]
    exact Classical.or_iff_not_imp_left.mpr (fun e => cover x (Classical.byContradiction e))
  let labels : List (Sum V (Fin k)) :=
    a.map Sum.inl ++ (List.finRange k).map Sum.inr
  have nd : labels.Nodup := by
    refine List.nodup_append.mpr ⟨mapClean _ en.1 (by simp),
      mapClean _ (List.nodup_finRange k) (by simp),?_⟩
    intro x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    contradiction
  have eq : labels.length = a.length + k := by simp [labels]
  have dom : Enum (domain R) labels := by
    refine ⟨nd,?_⟩
    rintro (x|i) <;> simp [labels,domain,en.2]
  unfold floorCost
  rcases mode with rfl|pos
  · have short : labels.length < n := by
      apply Nat.lt_of_not_ge
      intro le
      exact descent h c p (labels.take n) (nd.sublist (List.take_sublist _ _))
        (by simp [Nat.min_eq_left le])
        (fun x hx => (dom.2 x).mp (List.take_subset _ _ hx))
    simp; omega
  · have free := JointRepair.no_four G R F U p.legal
      (fun _ _ _ _ _ _ _ _ => h.free _ _ _ _ trivial trivial trivial trivial)
    have lim := h.smaller _ _ _ _ dom free d pos (p.capBound h c)
    rcases pos with rfl|rfl <;> simp at lim ⊢ <;> omega

def emptyNet (k : Nat) : Graph (Fin k) where
  adj := fun _ _ => False
  symm := fun h => h
  loopless := fun _ h => h

/-- Owners need not be distinct. Unused sites may be padded. -/
theorem isolated (h : Failure G n C) (c : Cut G P l)
    (owner : Fin k → V) (mem : ∀ i, owner i ∈ l)
    (cover : ∀ x ∈ l, ∀ y ∈ l, ∀ z, ¬ P z → Triangle G x y z →
      ∃ i, owner i = x ∨ owner i = y)
    (len : k + d ≤ l.length) (mode : d = 3 ∨ d = 4) :
    AtLeast P (floorCost k d) := by
  let U := fun i z => G.adj (owner i) z
  apply price h c (F := emptyNet k) (U := U) _ (.inr mode)
  constructor
  · exact ⟨fun _ _ _ t => t.1,fun i x y dx dy ix iy xy =>
      c.clean _ (mem i) _ _ dx dy ⟨ix,iy,xy⟩,fun _ _ _ e => False.elim e⟩
  · intro b nb _
    let rest := (List.finRange k).filter fun i => decide (i ∉ b)
    have rem : ∀ i, i ∈ rest ↔ i ∉ b := by simp [rest]
    have nd : (b ++ rest).Nodup := by
      refine List.nodup_append.mpr ⟨nb,(List.nodup_finRange k).sublist List.filter_sublist,?_⟩
      rintro i hi _ hj rfl
      exact (rem i).mp hj hi
    have bound := nd.length_le_of_subset (show b ++ rest ⊆ List.finRange k from
      fun _ _ => List.mem_finRange _)
    simp only [List.length_append,List.length_finRange] at bound
    refine ⟨rest.map owner,by rw [List.length_map]; omega,?_⟩
    intro x hx y hy z dz t
    obtain ⟨i,hi⟩ := cover x hx y hy z dz t
    by_cases yes : i ∈ b
    · exact .inr (.inr ⟨i,yes,show G.adj (owner i) z from hi.elim (fun e => e ▸ t.2.1) (fun e => e ▸ t.2.2)⟩)
    · have m : owner i ∈ rest.map owner := List.mem_map.mpr ⟨i,(rem i).mpr yes,rfl⟩
      exact hi.elim (fun e => .inl (e ▸ m)) (fun e => .inr (.inl (e ▸ m)))

#print axioms Plan.capBound
#print axioms price
#print axioms isolated
end Erdos151.Closure127.Mixed
