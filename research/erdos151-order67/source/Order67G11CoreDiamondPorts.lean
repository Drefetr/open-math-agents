import Order67G11CoreDiamondMask
import Order67G11CoreExcessLight

/-! Use the least exterior common neighbour as the first port
at both ends of an edge, regardless of the link labellings. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {x y z w : Fin n} {O : Fin n → Prop}

noncomputable def common (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (x y : Fin n) :=
  univ.filter (fun t => O t ∧ Q.Adj x t ∧ Q.Adj y t)

theorem mem_common {i : Fin n} (oi : O i) (xi : Q.Adj x i) (yi : Q.Adj y i) :
    i ∈ common Q O x y := mem_filter.mpr ⟨mem_univ _,oi,xi,yi⟩

theorem common_swap (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (x y : Fin n) :
    common Q O x y = common Q O y x := by
  ext; simp [common,and_comm]

def first (S : Finset (Fin n)) (t : Fin n) := ∀ u ∈ S, t ≤ u

noncomputable def slot (S : Finset (Fin n)) (t : Fin n) : Nat := if first S t then 0 else 1

def Tracks (S : Finset (Fin n)) (f : Fin n → Bool) (k a : Nat) :=
  ∀ t ∈ S, f t = bit a (k + slot S t)

def Fan (Q : SimpleGraph (Fin n)) (O : Fin n → Prop) (x : Fin n)
    (c : Fin n → Fin n → Bool) (f : Fin n → Bool) :=
  ∀ u v, O u → O v → Q.Adj x u → Q.Adj x v → Q.Adj u v → ok (f u) (f v) (c u v) = true

def Exterior (ch : Chart Q x 8) (D : List V) (O : Fin n → Prop) :=
  ∀ i, i ∉ D ↔ O (ch.f i)

noncomputable abbrev R (ch : Chart Q x 8) := rel (Q.comap ch.f)

theorem at_R {ch : Chart Q x 8} {i j} : R ch i j = true ↔ Q.Adj (ch.f i) (ch.f j) := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem small_degree (core : Critical G Q) (ch : Chart Q x 8) (dx : Q.degree x = 8)
    (i) (di : Q.degree (ch.f i) = 8) : deg (R ch) i ≤ 3 := by
  by_contra! d
  have ge := d.trans_le (ch.degree i).le
  have eq := (ch.light_at.mate _ (ch.adj i) ge).1
  exact DegreeEight.no_codegree_four_core8 Q core.four core.oma_bad core.oma_del
    (ch.adj i) dx di ((DegreeEight.link_degree_eq_filter Q x ⟨_,ch.adj i⟩).trans eq)

theorem port_mem {A : Rel} {D : List V} {i j} :
    j ∈ ports A D i ↔ j ∉ D ∧ A i j = true := by
  simp [ports]

theorem port_count {A : Rel} {D : List V} {i j : V}
    (small : deg A i ≤ 3) (hj : j ∈ D) (ij : A i j = true) :
    (ports A D i).toFinset.card ≤ 2 ∧
      ∀ k ∈ D, j ≠ k → A i k = true → (ports A D i).toFinset.card ≤ 1 := by
  let S := (ports A D i).toFinset
  let T := univ.filter fun t => A i t = true
  rw [deg,count_eq] at small
  have sub : insert j S ⊆ T := insert_subset (mem_filter.mpr ⟨mem_univ _,ij⟩)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(port_mem.mp (List.mem_toFinset.mp h)).2⟩)
  have out (k) (hk : k ∈ D) : k ∉ S := fun h => (port_mem.mp (List.mem_toFinset.mp h)).1 hk
  have le := (card_le_card sub).trans small
  rw [card_insert_of_notMem (out j hj)] at le
  refine ⟨Nat.le_of_succ_le_succ le,?_⟩
  intro k hk ne e
  have b := (card_le_card (insert_subset (show k ∈ T from mem_filter.mpr ⟨mem_univ _,e⟩) sub)).trans small
  rw [card_insert_of_notMem (by simp [ne.symm,out k hk]),card_insert_of_notMem (out j hj)] at b
  exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ b)

theorem port_image {ch : Chart Q x 8} {D : List V} (ext : Exterior ch D O) (i) :
    (ports (R ch) D i).toFinset.image ch.f = common Q O x (ch.f i) := by
  ext t
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := port_mem.mp (List.mem_toFinset.mp hj)
    exact mem_filter.mpr ⟨mem_univ _,(ext j).mp u,ch.adj j,at_R.mp v⟩
  · intro h
    obtain ⟨u,v,w⟩ := (mem_filter.mp h).2
    obtain ⟨j,rfl⟩ := ch.onto t v
    exact mem_image.mpr ⟨j,List.mem_toFinset.mpr (port_mem.mpr ⟨(ext j).mpr u,at_R.mpr w⟩),rfl⟩

theorem pin_choice {ch : Chart Q x 8} {D : List V} (ext : Exterior ch D O) (i k) :
    let S := common Q O x (ch.f i)
    let L := ports (R ch) D i
    ∃ a ∈ choices L, ∀ j ∈ L, (j,k + slot S (ch.f j)) ∈ pins L a k := by
  intro S L
  by_cases h : L = []
  · simp [h,choices]
  have ne : S.Nonempty := by
    rw [show S = _ from (port_image ext i).symm]
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil L h
    exact ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hj)⟩
  obtain ⟨a,ha,eq⟩ := mem_image.mp (show S.min' ne ∈ (L.toFinset.image ch.f) from
    by rw [show L.toFinset.image ch.f = S from port_image ext i]; exact min'_mem S ne)
  refine ⟨a,by simpa [choices,h] using List.mem_toFinset.mp ha,?_⟩
  intro j hj
  apply List.mem_map.mpr
  refine ⟨j,hj,?_⟩
  have first_iff : first S (ch.f j) ↔ j = a := by
    have mem : ch.f j ∈ S := by
      rw [show S = _ from (port_image ext i).symm]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr hj)
    constructor
    · intro fst
      apply ch.inj
      rw [eq]
      exact le_antisymm (fst _ (min'_mem S ne)) (min'_le S _ mem)
    · rintro rfl t ht
      rw [eq]
      exact min'_le _ _ ht
  simp only [slot,first_iff,beq_iff_eq]
  split <;> simp_all only [Nat.add_zero]

theorem pin_info {L : List V} {a i : V} {k u : Nat}
    (h : (i,u) ∈ pins L a k) : i ∈ L ∧ u = if i == a then k else k+1 := by
  obtain ⟨j,hj,e⟩ := List.mem_map.mp h
  cases e
  exact ⟨hj,rfl⟩

theorem pin_unique {L : List V} (le : L.toFinset.card ≤ 2) {a} (ha : a ∈ choices L)
    (k : Nat) : Unique (pins L a k) := by
  intro i j u hi hj
  obtain ⟨li,ei⟩ := pin_info hi
  obtain ⟨lj,ej⟩ := pin_info hj
  have aL : a ∈ L := by
    have ne : L ≠ [] := by intro h; simp [h] at li
    simpa [choices,ne] using ha
  by_contra ne
  have ia : i ≠ a := by intro e; subst i; simp [Ne.symm ne] at ei ej; omega
  have ja : j ≠ a := by intro e; subst j; simp [ne] at ei ej; omega
  have sub : ({i,j,a} : Finset _) ⊆ L.toFinset := by
    simp [insert_subset_iff,li,lj,aL]
  have := (card_le_card sub).trans le
  simp [ne,ia,ja] at this

end Erdos151.Order67.G11Core.Diamond
