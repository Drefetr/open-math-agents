import Order67G11AnchorLimits

/-! Six low bare neighbours in an independent set of twelve force
equality in each term of the uncovered contact count. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 67)} {I L U : Finset (Fin 67)} {v : Fin 67}

def anchorCount (G : SimpleGraph (Fin 67)) (I L : Finset (Fin 67)) (x : Fin 67) : Nat :=
  ((I \ L).filter fun a => Bare G a x).card

def anchorZero (G : SimpleGraph (Fin 67)) (I L U : Finset (Fin 67)) :=
  U.filter fun x => anchorCount G I L x = 0

def anchorSingle (G : SimpleGraph (Fin 67)) (I L U : Finset (Fin 67)) :=
  U.filter fun x => anchorCount G I L x = 1

structure SixAnchor (G : SimpleGraph (Fin 67)) (I L U : Finset (Fin 67)) : Prop where
  ind : G.IsIndepSet I
  sub : L ⊆ I
  ic : I.card = 12
  lc : L.card = 6
  uc : U.card = 30
  dis : Disjoint I U
  miss : ∀ a ∈ L, ∀ x ∈ U, ¬ Bare G a x
  zero : (anchorZero G I L U).card = 3
  clique : ∀ a ∈ anchorZero G I L U, ∀ b ∈ anchorZero G I L U, a ≠ b → G.Adj a b
  twice : ∀ x ∈ U, anchorCount G I L x ≤ 2
  seven : ∀ a ∈ I \ L, (U.filter (Bare G a)).card = 7
  single : ∀ a ∈ I \ L, ((anchorSingle G I L U).filter (Bare G a)).card = 2

theorem six_anchor_equality (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (ind : G.IsIndepSet I) (sub : L ⊆ I) (notin : v ∉ I)
    (low : ∀ a ∈ L, bareDegree G a ≤ 5) (bare : ∀ a ∈ L, Bare G v a)
    (ic : I.card = 12) (lc : L.card = 6) :
    ∃ U, SixAnchor G I L U ∧
      U = (insert v I)ᶜ \ ((insert v I)ᶜ.filter fun x => ∃ a ∈ L, Bare G a x) := by
  let O := (insert v I)ᶜ
  let C := O.filter fun x => ∃ a ∈ L, Bare G a x
  let U := O \ C
  let B := I \ L
  let f (x : Fin 67) := (B.filter (fun a => Bare G a x)).card
  let Z := U.filter (fun x => f x = 0)
  let P := U.filter (fun x => f x = 1)
  have dis : Disjoint I U := by
    refine disjoint_left.mpr fun x hx hu => ?_
    exact mem_compl.mp (mem_sdiff.mp hu).1 (mem_insert_of_mem hx)
  have miss (a) (ha : a ∈ L) (x) (hx : x ∈ U) : ¬ Bare G a x := fun h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a,ha,h⟩)
  have cu : 66-I.card-4*L.card ≤ U.card := by
    have free : Disjoint C ({v} : Finset (Fin 67)) := by
      refine disjoint_left.mpr fun x hx hv => ?_
      obtain rfl := mem_singleton.mp hv
      exact mem_compl.mp (mem_filter.mp hx).1 (mem_insert_self _ _)
    have c : C.card + L.card ≤ 5 * L.card :=
      card_bare_touched_add_reserved_le Subset.rfl free low
        (fun a ha => ⟨v,mem_singleton_self _,⟨(bare a ha).1.symm, fun ⟨w,x,y⟩ => (bare a ha).2 ⟨w,y,x⟩⟩⟩)
        (fun _ hx => (mem_filter.mp hx).2)
    have cnt : O.card = 67-(I.card+1) := by
      rw [show O = (insert v I)ᶜ from rfl,card_compl,card_insert_of_notMem notin,Fintype.card_fin]
    unfold U
    rw [card_sdiff_of_subset (show C ⊆ O from filter_subset _ _)]
    omega
  have none (a) (ha : a ∈ I) (x) (hx : x ∈ Z) (h : Bare G a x) : False := by
    by_cases al : a ∈ L
    · exact miss a al x (mem_filter.mp hx).1 h
    have pos : 0 < f x := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,al⟩,h⟩⟩
    exact (Nat.ne_of_gt pos) (mem_filter.mp hx).2
  have clique (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (ne : x ≠ y) : G.Adj x y := by
    by_contra no
    have free : G.IsIndepSet ({x,y} : Finset _) := by
      intro a ha b hb ne' e
      simp at ha hb
      have := e.symm
      grind
    have inZ : ({x,y} : Finset _) ⊆ Z := by simp [insert_subset_iff,hx,hy]
    have ub := cap _ (safe_union_of_independent ind free (fun a ha z hz => none a ha z (inZ hz)))
    rw [card_union_of_disjoint (dis.mono_right (inZ.trans (filter_subset _ _))),ic] at ub
    simp [ne] at ub
  have zc : Z.card ≤ 3 := by
    by_contra! big
    obtain ⟨K,sub',size⟩ := exists_subset_card_eq (show 4 ≤ Z.card by omega)
    exact h4 K ⟨fun _ ha _ hb ne => clique _ (sub' ha) _ (sub' hb) ne,size⟩
  have priv (x) (hx : x ∈ P) : ∃ a ∈ B, Bare G a x ∧ ∀ y ∈ I.erase a, ¬Bare G y x := by
    obtain ⟨xu,eq⟩ := mem_filter.mp hx
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (B.filter fun y => Bare G y x).card = 1 from eq)
    obtain ⟨ab,ax⟩ := mem_filter.mp (ha.symm ▸ mem_singleton_self a :
      a ∈ B.filter (fun y => Bare G y x))
    refine ⟨a,ab,ax,?_⟩
    intro y hy b
    by_cases yl : y ∈ L
    · exact miss y yl x xu b
    have hy' : y ∈ B.filter (fun y => Bare G y x) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase hy,yl⟩,b⟩
    rw [ha,mem_singleton] at hy'
    exact ne_of_mem_erase hy hy'
  have pc := bare_private_card_le_anchor_subset cap ind (show B ⊆ I from sdiff_subset)
    (dis.mono_right (show P ⊆ U from filter_subset _ _)) priv
  have each (a : Fin 67) : (U.filter (Bare G a)).card ≤ 13-L.card := by
    let S := U.filter (Bare G a)
    have sl : G.IsIndepSet L := fun _ hx _ hy => ind (sub hx) (sub hy)
    have ss : G.IsIndepSet S := by
      intro x hx y hy _ e
      exact (mem_filter.mp hx).2.2 ⟨y,(mem_filter.mp hy).2.1.symm,e.symm⟩
    have h := cap _ (safe_union_of_independent sl ss
      (fun i hi x hx => miss i hi x (mem_filter.mp hx).1))
    rw [card_union_of_disjoint ((dis.mono_left sub).mono_right
      (show S ⊆ U from filter_subset _ _))] at h
    change S.card ≤ _
    omega
  have upper : (∑ x ∈ U, f x) ≤ B.card*(13-L.card) := by
    have eq : (∑ x ∈ U, f x) = ∑ a ∈ B, (U.filter (Bare G a)).card := by
      simp only [f,card_filter]
      rw [sum_comm]
    rw [eq,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun a _ => each a)
  have compare (x : Fin 67) (_ : x ∈ U) :
      2 ≤ f x + (if f x = 0 then 2 else 0) + (if f x = 1 then 1 else 0) := by
    split_ifs <;> omega
  have total := sum_le_sum compare
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at total
  change U.card*2 ≤ (∑ x ∈ U, f x) + Z.card*2 + P.card*1 at total
  have bc : B.card = 6 := by
    unfold B; rw [card_sdiff_of_subset sub,ic,lc]
  rw [ic,lc] at cu
  rw [bc,lc] at upper
  rw [bc,ic] at pc
  have ueq : U.card = 30 := by omega
  have peq : P.card = 12 := by omega
  refine ⟨U,⟨ind,sub,ic,lc,ueq,dis,miss,show Z.card = 3 by omega,clique,?_,?_,?_⟩,rfl⟩
  · have sums := (sum_eq_sum_iff_of_le compare).mp (by
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
        smul_eq_mul,smul_eq_mul,smul_eq_mul]
      change U.card*2 = (∑ x ∈ U, f x) + Z.card*2 + P.card*1
      omega)
    intro x hx
    have := sums x hx
    change f x ≤ 2
    omega
  · apply (sum_eq_sum_iff_of_le (s:=B) (fun a _ => show (U.filter (Bare G a)).card ≤ 7 by
      simpa [lc] using each a)).mp
    have eq : (∑ x ∈ U, f x) = ∑ a ∈ B, (U.filter (Bare G a)).card := by
      simp only [f,card_filter]; exact sum_comm
    rw [← eq,sum_const,smul_eq_mul];omega
  · have bound (a) (ha : a ∈ B) : (P.filter (Bare G a)).card ≤ 2 := by
      rw [show 2 = 14 - I.card by omega]
      apply bare_private_card_le cap ind (mem_sdiff.mp ha).1
        (dis.mono_right ((filter_subset _ P).trans (filter_subset _ U)))
      intro x hx
      obtain ⟨xp,ax⟩ := mem_filter.mp hx
      obtain ⟨b,bm,_,other⟩ := priv x xp
      have ab : a = b := by
        by_contra ne
        exact other a (mem_erase.mpr ⟨ne,(mem_sdiff.mp ha).1⟩) ax
      subst b;exact ⟨ax,other⟩
    apply (sum_eq_sum_iff_of_le bound).mp
    have eq : (∑ x ∈ P, f x) = ∑ a ∈ B, (P.filter (Bare G a)).card := by
      simp only [f,card_filter];exact sum_comm
    rw [← eq,sum_congr (s₂:=P) (g:=fun _ => 1) rfl (fun x hx => (mem_filter.mp hx).2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,peq,bc]

#print axioms six_anchor_equality
end
end Erdos151.Order67.G11
