import order67_lean.master.LateLocal

/-! Enumerate all common-position subsets at codegree at most three
and only the empty subset and singletons otherwise. Transport the whole
subset to the same start before counting the demand. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 Floor125 R13
open scoped Classical

variable {n : Nat} {Q : Host} {x : V} {L : Link n} {a : Numbering Q x L}
  {P : Set67} {s : Fin n → Prop} {i : Fin n}

abbrev Blocks (n : Nat) := Fin n → List (Fin n → Prop)

def GoodBlocks (L : Link n) (B : Blocks n) :=
  ∀ i, (B i).Nodup ∧ ∀ s, s ∈ B i ↔
    if count (L.adj i) ≤ 3 then ∀ j, s j → L.adj i j
    else s = (fun _ => False) ∨ ∃ j, L.adj i j ∧ s = (· = j)

def restrict (a : Numbering Q x L) (P : Set67) := fun j => P (a.f j)

noncomputable def takeBlocks (a : Numbering Q x L) : Blocks n :=
  fun i => (choices true Q x (a.f i)).map (restrict a)

theorem short (a : Numbering Q x L) (low : count (L.adj i) ≤ 3) :
    P ∈ choices true Q x (a.f i) ↔ ∀ z, P z → Q.adj x z ∧ Q.adj (a.f i) z := by
  have sz : (commons Q x (a.f i)).length = count (L.adj i) := (a.neighbours i).card
  simp only [choices,sz,low,if_true,and_self,in_subsets]
  simp [commons]

theorem long (a : Numbering Q x L) (high : ¬ count (L.adj i) ≤ 3) :
    P ∈ choices true Q x (a.f i) ↔
      P = (fun _ => False) ∨ ∃ z, (Q.adj x z ∧ Q.adj (a.f i) z) ∧ (· = z) = P := by
  have sz : (commons Q x (a.f i)).length = count (L.adj i) := (a.neighbours i).card
  simp only [choices,sz,high,and_false,if_false]
  simp [commons]

theorem pull (a : Numbering Q x L) (mem : P ∈ choices true Q x (a.f i)) :
    Image a P (restrict a P) := by
  refine ⟨?_,fun _ => Iff.rfl⟩
  by_cases low : count (L.adj i) ≤ 3
  · exact fun z p => ((short a low).mp mem z p).1
  rcases (long a low).mp mem with rfl|⟨z,e,rfl⟩
  · exact fun _ h => h.elim
  exact fun _ h => h.symm ▸ e.1

theorem goodBlocks (a : Numbering Q x L) : GoodBlocks L (takeBlocks a) := by
  intro i
  constructor
  · unfold takeBlocks
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (choices_nodup true Q x (a.f i)))
    intro A B ha hb ne eq
    apply ne
    funext z
    by_cases e : Q.adj x z
    · obtain ⟨j,rfl⟩ := a.onto z e
      exact congrFun eq j
    exact propext ⟨fun h => (e ((pull a ha).1 z h)).elim,fun h => (e ((pull a hb).1 z h)).elim⟩
  intro s
  rw [takeBlocks,List.mem_map]
  split
  · rename_i low
    constructor
    · rintro ⟨P,p,rfl⟩ j h
      exact (a.edge i j).mp (((short a low).mp p _ h).2)
    intro sub
    refine ⟨fun z => ∃ j, a.f j = z ∧ s j,(short a low).mpr ?_,?_⟩
    · rintro _ ⟨j,rfl,h⟩
      exact ⟨a.adj j,(a.edge i j).mpr (sub _ h)⟩
    funext j
    exact propext ⟨fun ⟨_,e,h⟩ => a.inj e ▸ h,fun h => ⟨j,rfl,h⟩⟩
  · rename_i high
    have eq (j) : restrict a (· = a.f j) = (· = j) :=
      funext fun _ => propext ⟨a.inj,congrArg a.f⟩
    constructor
    · rintro ⟨P,p,rfl⟩
      rcases (long a high).mp p with rfl|⟨z,e,rfl⟩
      · exact .inl rfl
      obtain ⟨j,rfl⟩ := a.onto z e.1
      exact .inr ⟨j,(a.edge _ _).mp e.2,eq j⟩
    rintro (rfl|⟨j,h,rfl⟩)
    · exact ⟨_,(long a high).mpr (.inl rfl),rfl⟩
    exact ⟨_,(long a high).mpr (.inr ⟨_,⟨a.adj j,(a.edge _ _).mpr h⟩,rfl⟩),eq j⟩

noncomputable def code (L : Link n) (i : Fin n) :=
  ((positions (L.adj i)).map fun j => 16 ^ L.w j).sum

noncomputable def entry (L : Link n) (B : Blocks n) (i : Fin n) : Ticket :=
  ⟨L.w i,code L i,count (L.adj i),
    (B i).countP fun s => decide (gives L i s),(B i).countP fun s => decide (needs L i s)⟩

noncomputable def enc (L : Link n) (B : Blocks n) : Raw :=
  ((List.finRange n).map (Floor125.pack ∘ entry L B)).mergeSort


theorem code_eq (a : Numbering Q x L) (i : Fin n) : label Q x (a.f i) = code L i := by
  have p := encode_perm ((a.neighbours i).perm.map fun y => degree Q y - 8)
  have eq : (fun y => degree Q y - 8) ∘ a.f = L.w := by
    funext j
    simp [a.label]
  rw [List.map_map,eq,R13.encode,R13.encode,List.map_map,List.map_map] at p
  exact p.symm

theorem entry_eq (a : Numbering Q x L) (i : Fin n) :
    ticket true Q x (a.f i) = entry L (takeBlocks a) i := by
  have ne : count (fun z => Q.adj x z ∧ Q.adj (a.f i) z) =
      count (L.adj i) := (a.neighbours i).card
  rw [ticket,a.label,Nat.add_sub_cancel_left,code_eq,ne,entry,takeBlocks,
    List.countP_map,List.countP_map]
  congr 1
  · apply List.countP_congr
    intro P h
    simp only [Function.comp_apply,decide_eq_true_eq]
    exact gives_iff (pull a h) i
  · apply List.countP_congr
    intro P h
    simp only [Function.comp_apply,decide_eq_true_eq]
    exact needs_iff (pull a h) i

theorem enc_perm (a : Numbering Q x L) :
    (enc L (takeBlocks a)).Perm ((tickets true Q x).map Floor125.pack) := by
  have p := a.all.perm.map (ticket true Q x)
  rw [List.map_map,show positions (fun _ : Fin n => True) = List.finRange n
      from by simp [positions],show ticket true Q x ∘ a.f = entry L (takeBlocks a)
        from funext (entry_eq a)] at p
  have q := p.map Floor125.pack
  rw [List.map_map] at q
  exact (List.mergeSort_perm _ _).trans q

end Erdos151.Order67.Master.Joint
