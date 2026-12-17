import Order67G11CoreCover
import Order67G11LiveEight

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

open LiveEight
local notation "Mark" => markedGraph (labelOriginal G)
variable {L : Finset (Fin 67)}

private theorem fixed {x : Fin 67} {Q : SimpleGraph (Fin 67)}
    (q : Critical G Q) (inQ : x ∈ active Q) (small : insideMarked G (live G univ) x ≤ 8) :
    Q.degree x = 8 ∧ ∀ y ∈ live G univ, (Mark).Adj x y → Q.Adj x y := by
  have sub : Q.neighborFinset x ⊆ (live G univ).filter ((Mark).Adj x) := by
    intro y hy
    have e := (Q.mem_neighborFinset _ _).mp hy
    exact mem_filter.mpr ⟨q.live (subset_univ _) (active_of_adj e),q.sub e⟩
  have lo := q.positive _ inQ
  have eq := eq_of_subset_of_card_le sub (small.trans (lo.trans (Q.card_neighborFinset_eq_degree x).ge))
  refine ⟨le_antisymm ((q.degree_inside (q.live (subset_univ _)) x).trans small) lo,?_⟩
  intro y hy e
  exact (Q.mem_neighborFinset _ _).mp (eq.symm ▸ (mem_filter.mpr ⟨hy,e⟩ :
    y ∈ (live G univ).filter ((Mark).Adj x)))

private theorem no_four (sub : L ⊆ live G univ)
    (small : ∀ i ∈ L, insideMarked G (live G univ) i ≤ 8)
    {x y z w} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (hw : w ∈ L)
    (xy : (Mark).Adj x y) (xz : (Mark).Adj x z) (xw : (Mark).Adj x w)
    (yz : (Mark).Adj y z) (yw : (Mark).Adj y w) (diff : z ≠ w) : False := by
  obtain ⟨Q,q,_,ax⟩ := mem_live.mp (sub hx)
  obtain ⟨dx,xall⟩ := fixed q ax (small x hx)
  have a := xall y (sub hy) xy
  have b := xall z (sub hz) xz
  have c := xall w (sub hw) xw
  obtain ⟨dy,yall⟩ := fixed q (active_of_adj a) (small y hy)
  have dz := (fixed q (active_of_adj b) (small z hz)).1
  have dw := (fixed q (active_of_adj c) (small w hw)).1
  exact q.no_all_light_diamond dx dy dz dw a b c (yall z (sub hz) yz) (yall w (sub hw) yw) diff

private theorem small_degree (sub : L ⊆ live G univ)
    (small : ∀ i ∈ L, insideMarked G (live G univ) i ≤ 8)
    {x} (hx : x ∈ L) (off : ∀ y ∈ L, ∀ z ∈ L, (Mark).Adj x y →
      (Mark).Adj x z → ¬ (Mark).Adj y z) : insideMarked G L x ≤ 4 := by
  obtain ⟨Q,q,_,ax⟩ := mem_live.mp (sub hx)
  obtain ⟨dx,xall⟩ := fixed q ax (small x hx)
  let A := L.filter ((Mark).Adj x)
  have inc : A ⊆ Q.neighborFinset x := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact (Q.mem_neighborFinset _ _).mpr (xall y (sub a) b)
  have ind : Q.IsIndepSet A := by
    intro y hy z hz _ yz
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨c,d⟩ := mem_filter.mp hz
    exact off y a z c b d (q.sub yz)
  have cov := q.unselected_ge_four_of_indep ax ind
  rw [card_sdiff_of_subset inc,card_neighborFinset_eq_degree,dx] at cov
  change A.card ≤ 4
  omega

private def amount (n : Nat) := 4*n+(2*n-12)+(2*n-18)+(2*n-24)

private theorem volume (sub : L ⊆ live G univ)
    (small : ∀ i ∈ L, insideMarked G (live G univ) i ≤ 8) (few : L.card ≤ 13) :
    (∑ i ∈ L, insideMarked G L i) ≤ amount L.card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases f : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, (Mark).Adj x y → (Mark).Adj x z → ¬ (Mark).Adj y z
    · have le := sum_le_sum fun x hx => small_degree sub small hx (f x hx)
      rw [sum_const,smul_eq_mul,mul_comm] at le
      unfold amount
      omega
    push Not at f
    obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := f
    let T := ({x,y,z} : Finset (Fin 67))
    have num : T.card = 3 := card_eq_three.mpr ⟨x,y,z,a.ne,b.ne,c.ne,rfl⟩
    have part : T ⊆ L := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    let A := L \ T
    have inc : A ⊆ L := sdiff_subset
    have size : A.card + 3 = L.card := num ▸ card_sdiff_add_card_eq_card part
    have smaller := ih A (ssubset_iff_of_subset inc |>.mpr ⟨x,hx,fun h =>
      (mem_sdiff.mp h).2 (mem_insert_self _ _)⟩) (inc.trans sub) (fun i hi => small i (inc hi)) (by omega)
    have one (w) (hw : w ∈ A) : insideMarked G T w ≤ 1 := by
      obtain ⟨q,no⟩ := mem_sdiff.mp hw
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨p,e⟩ := mem_filter.mp hi
      obtain ⟨r,g⟩ := mem_filter.mp hj
      have wx : x ≠ w := fun eq => no (eq ▸ mem_insert_self _ _)
      have wy : y ≠ w := fun eq => no (by simp [T,← eq])
      have wz : z ≠ w := fun eq => no (by simp [T,← eq])
      simp only [T,mem_insert,mem_singleton] at p r
      rcases p with rfl | rfl | rfl <;> rcases r with rfl | rfl | rfl <;> first
        | rfl
        | exact (no_four sub small hx hy hz q a b e.symm c g.symm wz).elim
        | exact (no_four sub small hx hy hz q a b g.symm c e.symm wz).elim
        | exact (no_four sub small hx hz hy q b a e.symm c.symm g.symm wy).elim
        | exact (no_four sub small hx hz hy q b a g.symm c.symm e.symm wy).elim
        | exact (no_four sub small hy hz hx q c a.symm e.symm b.symm g.symm wx).elim
        | exact (no_four sub small hy hz hx q c a.symm g.symm b.symm e.symm wx).elim
    have two (w) (hw : w ∈ T) : insideMarked G T w ≤ 2 := by
      have le := card_le_card (show T.filter ((Mark).Adj w) ⊆ T.erase w from
        fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm,(mem_filter.mp hi).1⟩)
      rw [card_erase_of_mem hw,num] at le
      exact le
    have a1 := sum_le_sum one
    have a2 := sum_le_sum two
    rw [sum_const,smul_eq_mul,mul_one] at a1
    rw [sum_const,smul_eq_mul,num] at a2
    have left := sum_congr (s₁:=A) rfl (fun x _ => insideMarked_sdiff G L part x)
    have right := sum_congr (s₁:=T) rfl (fun x _ => insideMarked_sdiff G L part x)
    rw [sum_add_distrib] at left right
    change (∑ i ∈ T, insideMarked G A i) + _ = _ at right
    rw [insideMarked_cross] at right
    rw [←sum_sdiff part,←left,←right]
    unfold amount at *
    unfold A at *
    omega

theorem outside (sub : L ⊆ live G univ)
    (small : ∀ i ∈ L, insideMarked G (live G univ) i ≤ 8)
    (many : 9 ≤ L.card) :
    27 ≤ ∑ x ∈ L, insideMarked G (live G univ \ L) x := by
  by_cases few : L.card ≤ 13
  · have v := volume sub small few
    have left (x) (hx : x ∈ L) :
        8 ≤ insideMarked G (live G univ \ L) x + insideMarked G L x :=
      (live_degree (sub hx)).trans_eq (insideMarked_sdiff G _ sub x).symm
    have le := sum_le_sum left
    rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib] at le
    unfold amount at v
    omega
  have inc : heavy G univ ⊆ live G univ \ L :=
    fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h =>
      (not_le_of_gt (mem_filter.mp hx).2) (small x h)⟩
  have bound (x) (hx : x ∈ L) : 2 ≤ insideMarked G (live G univ \ L) x :=
    (two_internal (fun _ q {_ _ _ _} => q.no_all_light_diamond) (sub hx)
      (fun h => (not_le_of_gt (mem_filter.mp h).2) (small x hx))).trans (insideMarked_mono G inc x)
  have le := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at le
  omega

#print axioms outside
end Erdos151.Order67.G11.Frontier.Transfer.Lamp