import Order67PrivateGroups
import Order67Generalisation12SharedRoot

/-! A local obstruction from an independent set of neighbours. Each
low bare neighbour has already spent one contact on the root. On the
outsiders missed by all of them, count the remaining contacts twice. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {I L : Finset (Fin 67)} {v : Fin 67}

private theorem count_uncovered (cap : ∀ S, Safe G S → S.card ≤ 13)
    (ind : G.IsIndepSet I) (sub : L ⊆ I) (notin : v ∉ I)
    (low : ∀ a ∈ L, bareDegree G a ≤ 5) (bare : ∀ a ∈ L, Bare G v a)
    {z : Nat} (residual : ∀ R, Disjoint I R → (∀ i ∈ I, ∀ x ∈ R, ¬ Bare G i x) → R.card ≤ z) :
    2*(66-I.card-4*L.card) ≤
      (I.card-L.card)*(13-L.card) + 2*z + (14-I.card)*(I.card-L.card) := by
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
  have zc : Z.card ≤ z := by
    apply residual Z (dis.mono_right (filter_subset _ _))
    intro a ha x hx h
    by_cases al : a ∈ L
    · exact miss a al x (mem_filter.mp hx).1 h
    have pos : 0 < f x := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,al⟩,h⟩⟩
    exact (Nat.ne_of_gt pos) (mem_filter.mp hx).2
  have pc : P.card ≤ (14-I.card)*B.card := by
    refine bare_private_card_le_anchor_subset cap ind sdiff_subset
      (dis.mono_right (filter_subset _ _)) ?_
    intro x hx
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
  rw [← card_sdiff_of_subset sub]
  change _ ≤ B.card*_ + _ + _*B.card
  omega

theorem anchor_limits (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (ind : G.IsIndepSet I) (sub : L ⊆ I) (notin : v ∉ I)
    (low : ∀ a ∈ L, bareDegree G a ≤ 5) (bare : ∀ a ∈ L, Bare G v a) :
    (11 ≤ I.card → L.card ≤ 6) ∧ (13 ≤ I.card → L.card ≤ 5) := by
  constructor
  · intro hi
    by_contra! h
    obtain ⟨K,kl,k⟩ := exists_subset_card_eq (show 7 ≤ L.card by omega)
    obtain ⟨A,ka,ai,a⟩ := exists_subsuperset_card_eq (kl.trans sub) (by omega : K.card ≤ 11) hi
    have ia : G.IsIndepSet A := fun _ hx _ hy => ind (ai hx) (ai hy)
    have cost := count_uncovered cap ia ka (fun hv => notin (ai hv))
      (fun x hx => low x (kl hx)) (fun x hx => bare x (kl hx))
      (z := 8) (fun _ => bare_residual_card_le_eight_of_independent_eleven h4 cap ia a)
    rw [a,k] at cost
    exact (by decide : ¬ (2*(66-11-4*7) ≤ (11-7)*(13-7)+2*8+(14-11)*(11-7))) cost
  · intro hi
    by_contra! h
    obtain ⟨K,kl,k⟩ := exists_subset_card_eq (show 6 ≤ L.card by omega)
    obtain ⟨A,ka,ai,a⟩ := exists_subsuperset_card_eq (kl.trans sub) (by omega : K.card ≤ 13) hi
    have ia : G.IsIndepSet A := fun _ hx _ hy => ind (ai hx) (ai hy)
    have none (R : Finset (Fin 67)) (dis : Disjoint A R)
        (absent : ∀ i ∈ A, ∀ x ∈ R, ¬ Bare G i x) : R.card ≤ 0 := by
      by_contra! pos
      obtain ⟨x,hx⟩ := card_pos.mp pos
      obtain ⟨y,hy,b⟩ := bare_contact_of_independent_thirteen cap ia a
        (fun h => disjoint_left.mp dis h hx)
      exact absent y hy x hx b
    have cost := count_uncovered cap ia ka (fun hv => notin (ai hv))
      (fun x hx => low x (kl hx)) (fun x hx => bare x (kl hx)) none
    rw [a,k] at cost
    exact (by decide : ¬ (2*(66-13-4*6) ≤ (13-6)*(13-6)+2*0+(14-13)*(13-6))) cost

#print axioms anchor_limits
end Erdos151.Order67.G11
