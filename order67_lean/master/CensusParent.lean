import order67_lean.master.CensusConstruct

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem checkLevel_entries_aux (n : Nat) (children : List Nat) :
    ∀ ps cs P0,
      checkLevelAux n children ps cs = true → P0 ∈ ps →
      ∃ cert, cert ∈ cs ∧ entries n children cert.1 cert.2 P0 = true := by
  intro ps
  induction ps with
  | nil =>
    intro cs P0 h hm
    cases hm
  | cons P ps ih =>
    intro cs P0 h hm
    cases cs with
    | nil => simp [checkLevelAux] at h
    | cons cert cs =>
      rcases cert with ⟨chunks, cnt⟩
      simp only [checkLevelAux, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨(chunks,cnt), by simp, h.1⟩
      · obtain ⟨c', hc', he⟩ := ih cs P0 h.2 hmem
        exact ⟨c', by simp [hc'], he⟩

theorem checkLevel_entries {n : Nat} {parents : List Nat} {children : List Nat}
    {certs : List (Prod (List Nat) Nat)} {P0 : Nat}
    (h : checkLevel n parents children certs = true) (hmem : P0 ∈ parents) :
    ∃ cert, cert ∈ certs ∧ entries n children cert.1 cert.2 P0 = true := by
  unfold checkLevel at h
  exact checkLevel_entries_aux n children parents certs P0 h hmem

theorem packedGraph_degree_eq_popOf {n : Nat} {P : Nat} (hgood : PackedGood n P)
    (hn : n ≤ 13) (u : Fin n) :
    count ((packedGraph n P hgood).adj u) = popOf (rw P u.val) := by
  have hrow := hgood.2.2.2.2.2 u.val u.isLt
  have hset : count ((packedGraph n P hgood).adj u) =
      count (fun v : Fin n => (rw P u.val).testBit v.val = true) := by
    apply congrArg count
    funext v
    apply propext
    change ad P u.val v.val = true ↔ (rw P u.val).testBit v.val = true
    rw [ad_rw P u.val v.val (by have := v.isLt; omega)]
  rw [hset]
  exact count_maskSet_eq_popOf (by omega) hrow

noncomputable def labelInv {n : Nat} {P : Graph (Fin n)} {r : Rows}
    (L : Label P r) : Fin n → Fin n :=
  fun v => Classical.choose (L.onto v)

theorem labelInv_spec {n : Nat} {P : Graph (Fin n)} {r : Rows}
    (L : Label P r) (v : Fin n) : L.f (labelInv L v) = v :=
  Classical.choose_spec (L.onto v)

theorem labelInv_left {n : Nat} {P : Graph (Fin n)} {r : Rows}
    (L : Label P r) (i : Fin n) : labelInv L (L.f i) = i := by
  apply L.inj
  exact labelInv_spec L (L.f i)

noncomputable def labelBijection {n : Nat} {P : Graph (Fin n)} {r : Rows}
    (L : Label P r) : Bijection n where
  f := L.f
  g := labelInv L
  left := labelInv_left L
  right := labelInv_spec L

theorem label_adj_to_p0 {n : Nat} {P0 : Nat} {P : Graph (Fin n)}
    (hgood : PackedGood n P0) (hn : n ≤ 13)
    (L : Label P (toRows P0))
    {u v : Fin n} (h : P.adj u v) :
    ad P0 (labelInv L u).val (labelInv L v).val = true := by
  have hL := L.adj (labelInv L u) (labelInv L v) (by
    rw [labelInv_spec, labelInv_spec]
    exact h)
  have hrow := hL
  have hi : (labelInv L u).val < 14 := by have := (labelInv L u).isLt; omega
  rw [row_toRows P0 _ hi] at hrow
  have hj : (labelInv L v).val < 16 := by have := (labelInv L v).isLt; omega
  rw [ad_rw P0 (labelInv L u).val (labelInv L v).val hj]
  exact hrow

theorem label_adj_iff {n : Nat} {P0 : Nat} {P : Graph (Fin n)}
    (hgood : PackedGood n P0) (hsat : Saturated P) (hn : n ≤ 13)
    (L : Label P (toRows P0))
    (u v : Fin n) :
    P.adj u v ↔ ad P0 (labelInv L u).val (labelInv L v).val = true := by
  constructor
  · intro h
    exact label_adj_to_p0 hgood hn L h
  · intro had
    apply Classical.byContradiction
    intro hnot
    have hne : u ≠ v := by
      intro e
      subst v
      have hloop := hgood.2.2.2.1 (labelInv L u).val (labelInv L u).isLt
      rw [hloop] at had
      exact Bool.false_ne_true had
    obtain ⟨p, q, hup, hvp, huq, hvq, hpq⟩ := saturated_common hsat hne hnot
    have e_up := label_adj_to_p0 hgood hn L hup
    have e_vp := label_adj_to_p0 hgood hn L hvp
    have e_uq := label_adj_to_p0 hgood hn L huq
    have e_vq := label_adj_to_p0 hgood hn L hvq
    have e_pq := label_adj_to_p0 hgood hn L hpq
    have e_qv : ad P0 (labelInv L q).val (labelInv L v).val = true := by
      rw [hgood.2.2.1 (labelInv L q).val (labelInv L v).val
        (by have := (labelInv L q).isLt; omega)
        (by have := (labelInv L v).isLt; omega)]
      exact e_vq
    have hk := packedGraph_k4free n P0 hgood
    exact hk (labelInv L u) (labelInv L v) (labelInv L p) (labelInv L q)
      had e_up e_uq ⟨e_vp, e_pq, e_qv⟩

def liftFun {n : Nat} (f : Fin n → Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then Fin.castSucc (f ⟨i.val, h⟩) else Fin.last n

theorem liftFun_castSucc {n : Nat} (f : Fin n → Fin n) (j : Fin n) :
    liftFun f (Fin.castSucc j) = Fin.castSucc (f j) := by
  simp [liftFun, j.isLt]

theorem liftFun_last {n : Nat} (f : Fin n → Fin n) :
    liftFun f (Fin.last n) = Fin.last n := by
  simp [liftFun]

def liftBijection {n : Nat} (b : Bijection n) : Bijection (n + 1) where
  f := liftFun b.f
  g := liftFun b.g
  left := by
    intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have hf : liftFun b.f i = Fin.castSucc (b.f j) := by
        simp [liftFun, hi, j]
      rw [hf, liftFun_castSucc, b.left j]
      exact Fin.ext rfl
    · have hilast : i = Fin.last n := by
        apply Fin.ext
        have := i.isLt
        simp [Fin.val_last]
        omega
      subst i
      rw [liftFun_last, liftFun_last]
  right := by
    intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have hf : liftFun b.g i = Fin.castSucc (b.g j) := by
        simp [liftFun, hi, j]
      rw [hf, liftFun_castSucc, b.right j]
      exact Fin.ext rfl
    · have hilast : i = Fin.last n := by
        apply Fin.ext
        have := i.isLt
        simp [Fin.val_last]
        omega
      subst i
      rw [liftFun_last, liftFun_last]

theorem liftBijection_f_castSucc {n : Nat} (b : Bijection n) (j : Fin n) :
    (liftBijection b).f (Fin.castSucc j) = Fin.castSucc (b.f j) :=
  liftFun_castSucc b.f j

theorem liftBijection_f_last {n : Nat} (b : Bijection n) :
    (liftBijection b).f (Fin.last n) = Fin.last n :=
  liftFun_last b.f

theorem liftBijection_g_castSucc {n : Nat} (b : Bijection n) (j : Fin n) :
    (liftBijection b).g (Fin.castSucc j) = Fin.castSucc (b.g j) :=
  liftFun_castSucc b.g j

theorem liftBijection_g_last {n : Nat} (b : Bijection n) :
    (liftBijection b).g (Fin.last n) = Fin.last n :=
  liftFun_last b.g

end Erdos151.Order67.Master.Region14
