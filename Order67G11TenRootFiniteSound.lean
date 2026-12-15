import Order67G11TenRootFiniteDual

/-! A supported pair of edges from a vertex to adjacent endpoints
uses two different anchors, since each individual anchor is triangle-free. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.Finite
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {bits : Nat}

theorem double_hit (good : D.Valid g) (cover : D.Covered bits) (i : Fin n)
    (ok : twice g bits i = true) : 2 ≤ incidence D i := by
  simp only [twice,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨j,_,⟨a,b⟩,k,_,⟨c,d⟩,e⟩ := ok
  obtain ⟨y,hy⟩ := cover i j a
  obtain ⟨z,hz⟩ := cover i k c
  obtain ⟨ys,yi,yj⟩ := (D.supports_iff _ _).mp hy
  obtain ⟨zs,zi,zk⟩ := (D.supports_iff _ _).mp hz
  have ne : y ≠ z := by
    rintro rfl
    have now : triangle g (D.nodes y) = true := by
      simp only [triangle,List.any_eq_true,Bool.and_eq_true,D.nodes_iff]
      exact ⟨i,yi,j,yj,b,k,zk,d,e⟩
    exact Bool.false_ne_true ((good.free y ys).symm.trans now)
  have sub : ({y,z} : Finset V) ⊆ D.S.filter (fun t => D.belongs t i) :=
    insert_subset (mem_filter.mpr ⟨ys,yi⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨zs,zi⟩))
  simpa only [incidence,card_pair ne] using card_le_card sub

private theorem count (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (univ.filter fun i => p i).card := by
  have nd := List.filter_sublist (p:=p) |>.nodup (List.nodup_finRange n)
  have eq : ((List.finRange n).filter p).toFinset = univ.filter fun i => p i := by
    ext i; simp
  rw [← eq,List.toFinset_card_of_nodup nd]

private theorem full_double (good : D.Valid g) (cover : D.Covered bits)
    (ok : full g bits = true) (i : Fin n) : 2 ≤ incidence D i :=
  double_hit good cover i (List.all_eq_true.mp ok i (List.mem_finRange _))

private theorem claim_sound (hn : 6 ≤ n) (hm : n ≤ 8)
    (p : Claim n) (good : D.Valid g) (cover : D.Covered p.bits)
    (ok : p.valid g = true) : Bounds D g := by
  unfold Claim.valid at ok
  split at ok
  · next six =>
      obtain ⟨num,bound⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨fun _ => ?_,fun _ cost i => ?_,by omega,by omega⟩
      · have t := of_decide_eq_true num
        rw [count] at t
        exact t.trans (card_le_card fun j hj => mem_filter.mpr
          ⟨mem_univ _,double_hit good cover j (mem_filter.mp hj).2⟩)
      · rcases Bool.or_eq_true_iff.mp bound with dense6|cheap
        · obtain ⟨f,d⟩ := Bool.and_eq_true_iff.mp dense6
          have h := of_decide_eq_true (List.all_eq_true.mp d i (List.mem_finRange _))
          rw [count] at h
          exact ⟨full_double good cover f i,h⟩
        · have h : 8 ≤ ∑ y ∈ D.S, D.cost y :=
            lower good cover p.cost (by simp) (by simp) cheap
          omega
  · next six =>
      obtain ⟨⟨f,c⟩,t⟩ := (show (_ ∧ _) ∧ _ from by
        simpa only [Bool.and_eq_true] using ok)
      have hc : (if n = 7 then 12 else 14) ≤ ∑ y ∈ D.S, D.cost y :=
        lower good cover p.cost (by simp) (by simp) c
      have ht := lower good cover p.total (on:=[]) (off:=[]) (by simp) (by simp) t
      rw [incidence_sum] at ht
      exact ⟨by omega,by omega,fun e => ⟨by subst n; simpa using hc,full_double good cover f,by subst n; simpa using ht⟩,
        fun e => ⟨by subst n; simpa using hc,full_double good cover f,by subst n; simpa using ht⟩⟩

theorem sound (hn : 6 ≤ n) (hm : n ≤ 8) (p : Cert n)
    (ok : p.valid = true) (good : D.Valid (adj n p.code)) : Bounds D (adj n p.code) := by
  obtain ⟨test,val⟩ := Bool.and_eq_true_iff.mp ok
  have budget : (∑ y ∈ D.S, D.cost y) ≤ 201 := by
    have b := sum_le_sum good.small
    rw [sum_const,smul_eq_mul] at b
    have c := card_le_univ D.S
    rw [Fintype.card_fin] at c
    omega
  obtain ⟨mask,mem,cover⟩ := Data.apply_check test (by omega) good budget
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact claim_sound hn hm p good cover (List.all_eq_true.mp val p hp)

#print axioms sound
end Erdos151.Order67.G11.PureAnchor.Ten.Finite
