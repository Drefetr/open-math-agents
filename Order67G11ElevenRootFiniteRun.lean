import Order67G11ElevenRootFiniteRows

namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {s : State n} {P : Finset V}

def positive (D : Data n) := D.S.filter fun a => 0 < D.cost a

theorem pos_node (good : D.Valid g) {y : V} (hy : y ∈ D.S) {i : Fin n}
    (hi : D.belongs y i = true) : y ∈ positive D := by
  refine mem_filter.mpr ⟨hy,?_⟩
  have le := good.capacity y hy [i] (by simp) (by simpa using (D.nodes_iff y i).mpr hi)
  have lo : 1 ≤ D.cost y := by
    apply le
    intro e he hit
    simp [within] at hit
    have hp : e.1 < e.2 := by
      have hh := (List.mem_filter.mp he).1
      unfold G11Core.Excess.pairs at hh
      simp at hh
      obtain ⟨_,_,lt,rfl⟩ := hh
      exact lt
    exact (hp.ne (hit.1.trans hit.2.symm)).elim
  exact lo

structure Run (D : Data n) (g : Link n) (s : State n) (P : Finset V) : Prop where
  sub : P ⊆ positive D
  size : s.picked.length = P.card
  listed : ∀ y ∈ P, anchor D g y ∈ s.picked
  total : ∀ f : Row n → Nat, (s.picked.map f).sum = ∑ y ∈ P, f (anchor D g y)
  left : s.left = ∑ y ∈ positive D \ P, D.cost y
  due : ∀ t ∈ s.tickets, ∃ y ∈ positive D \ P, t &&& (anchor D g y).give ≠ 0
  once : ∀ e ∈ edges g, ∀ y ∈ D.supports e, y ∈ P → s.once.testBit (idx e.1 e.2) = true
  twice : ∀ e ∈ edges g, ∀ y ∈ D.supports e, y ∈ P →
    ∀ z ∈ D.supports e, z ∈ P → y ≠ z → s.twice.testBit (idx e.1 e.2) = true

theorem Run.beginning (good : D.Valid g) {bits budget : Nat} (cov : D.Covered bits)
    (num : (∑ y ∈ D.S, D.cost y) = budget) : Run D g (start g bits budget) ∅ := by
  have eq : (∑ y ∈ positive D, D.cost y) = budget := by
    rw [←num]
    exact sum_subset (filter_subset _ _) fun y hy h => by simp [positive,hy] at h; omega
  refine ⟨empty_subset _,by simp [start],by simp,by simp [start],by simp [start,eq],?_,
    by simp,by simp⟩
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hedge,hbit⟩ := List.mem_filter.mp he
  obtain ⟨y,hy⟩ := cov e.1 e.2 hbit
  obtain ⟨sy,hi,_⟩ := (D.supports_iff _ _).mp hy
  exact ⟨y,by simpa using pos_node good sy hi,bit_hit (by simp) (paid_bit hedge hy)⟩

theorem Run.pick (h : Run D g s P) (pos : 0 < s.left) :
    ∃ y ∈ positive D \ P, s.useful (anchor D g y) = true := by
  have each {y} (hy : y ∈ positive D \ P) : (anchor D g y).m ≤ s.left := by
    rw [h.left]
    exact single_le_sum (f := D.cost) (fun _ _ => Nat.zero_le _) hy
  cases ht : s.tickets with
  | nil =>
    obtain ⟨y,hy⟩ : (positive D \ P).Nonempty := by
      by_contra! none
      rw [h.left,none,sum_empty] at pos
      omega
    exact ⟨y,hy,by simp [State.useful,ht,each hy]⟩
  | cons t ts =>
    obtain ⟨y,hy,hit⟩ := h.due t (by simp [ht])
    exact ⟨y,hy,by simp [State.useful,ht,each hy,hit]⟩

theorem Run.step (h : Run D g s P) (good : D.Valid g) {y} (hy : y ∈ positive D \ P) :
    Run D g (s.take (anchor D g y)) (insert y P) := by
  obtain ⟨yp,ny⟩ := mem_sdiff.mp hy
  have sy := (mem_filter.mp yp).1
  refine ⟨insert_subset yp h.sub,by simp [State.take,h.size,ny],?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.listed _ ha)
  · intro f
    simp only [State.take,List.map_cons,List.sum_cons,h.total,sum_insert ny]
  · have e : positive D \ insert y P = (positive D \ P).erase y := by
      ext z; simp; tauto
    have eq := sum_erase_add (positive D \ P) D.cost hy
    change s.left - D.cost y = _
    rw [e,h.left]
    omega
  · intro t ht
    rcases List.mem_append.mp ht with old|fresh
    · obtain ⟨tmem,z⟩ := List.mem_filter.mp old
      obtain ⟨a,ha,hits⟩ := h.due t tmem
      have ne : a ≠ y := by rintro rfl; exact hits (eq_of_beq z)
      exact ⟨a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,by simp [ne,(mem_sdiff.mp ha).2]⟩,hits⟩
    · obtain ⟨ask,z⟩ := List.mem_filter.mp fresh
      obtain ⟨e,he,bit,a,ha,ne⟩ := force_other good sy ask
      obtain ⟨sa,ai,_⟩ := (D.supports_iff e _).mp ha
      have no : a ∉ P := fun ap => bit_hit bit (h.once e he a ha ap) (eq_of_beq z)
      exact ⟨a,mem_sdiff.mpr ⟨pos_node good sa ai,by simp [ne,no]⟩,bit_hit bit (paid_bit he ha)⟩
  · intro e he a ha ap
    simp only [State.take,Nat.testBit_or,Bool.or_eq_true]
    rcases mem_insert.mp ap with rfl|oldA
    · exact Or.inr (paid_bit he ha)
    · exact Or.inl (h.once e he _ ha oldA)
  · intro e he a ha ap b hb bp ne
    simp only [State.take,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    rcases mem_insert.mp ap with rfl|oldA <;> rcases mem_insert.mp bp with rfl|oldB
    · exact (ne rfl).elim
    · exact Or.inr ⟨h.once e he _ hb oldB,paid_bit he ha⟩
    · exact Or.inr ⟨h.once e he _ ha oldA,paid_bit he hb⟩
    · exact Or.inl (h.twice e he _ ha oldA _ hb oldB ne)

theorem Run.done (h : Run D g s P) (zero : s.left = 0) :
    P = positive D ∧ s.tickets = [] := by
  have eq : P = positive D := by
    refine Subset.antisymm h.sub ?_
    intro y hy
    by_contra no
    have e := single_le_sum (s:=positive D \ P) (f:=D.cost)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hy,no⟩)
    have := (mem_filter.mp hy).2
    rw [← h.left,zero] at e
    omega
  refine ⟨eq,?_⟩
  by_contra no
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ no
  obtain ⟨y,hy,_⟩ := h.due t ht
  simp [eq] at hy

theorem Run.finish (h : Run D g s P) (good : D.Valid g) {f : State n → Bool} {fuel : Nat}
    (ok : solve f (deck g) fuel s = true) :
    ∃ t : State n, Run D g t (positive D) ∧ t.tickets = [] ∧ f t = true := by
  induction fuel generalizing s P with
  | zero =>
    rw [solve,Bool.and_eq_true] at ok
    obtain ⟨rfl,tt⟩ := h.done (of_decide_eq_true ok.1)
    exact ⟨s,h,tt,ok.2⟩
  | succ k ih =>
    rw [solve] at ok
    split at ok
    · next z =>
      obtain ⟨rfl,tt⟩ := h.done (eq_of_beq z)
      exact ⟨s,h,tt,ok⟩
    next z =>
      obtain ⟨y,hy,use⟩ := h.pick (by simp at z; omega)
      obtain ⟨sy,pos⟩ := mem_filter.mp (mem_sdiff.mp hy).1
      have test := List.all_eq_true.mp ok _ (useful_mem (row_mem good sy pos) use)
      simp only [use,Bool.not_true,Bool.false_or] at test
      exact ih (h.step good hy) test

end Erdos151.Order67.G11.PureAnchor.Eleven
