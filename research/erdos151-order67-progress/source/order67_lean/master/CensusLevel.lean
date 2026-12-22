import order67_lean.master.CensusSplit
import order67_lean.master.CensusDouble

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem level_sound (n : Nat) (hn2 : 2 ≤ n) (hn13 : n ≤ 13)
    (parents children : List Nat) (splits : List (List Seg))
    (hparents : ParentsGood n parents)
    (hcensus : Census n (parents.map toRows))
    (hall : AllParentsOK n children parents splits) :
    Census (n + 1) (children.map toRows) := by
  intro X hXsat hXcap
  -- Choose a minimum-degree vertex of X and move it to the last position.
  obtain ⟨v, hvmin⟩ := exists_min_degree (m := n + 1) (by omega) X
  let Z : Graph (Fin (n + 1)) := relabel (swapLast v) X
  have hZsat : Saturated Z := relabel_saturated (swapLast v) hXsat
  have hZcap : OrdinaryCap Z := relabel_ordinary (swapLast v) hXcap
  have hZmin : ∀ u : Fin (n + 1),
      count (Z.adj (Fin.last n)) ≤ count (Z.adj u) := by
    intro u
    have hlastf : (swapLast v).f (Fin.last n) = v := swapFun_last v
    rw [relabel_degree (swapLast v) X (Fin.last n),
      relabel_degree (swapLast v) X u, hlastf]
    exact hvmin _
  -- Remove the last vertex and complete the remainder to a saturated parent.
  have hYk : K4Free (restrictOld Z) := restrictOld_k4free hZsat.1
  have hYcap : OrdinaryCap (restrictOld Z) := restrictOld_ordinary hZcap
  obtain ⟨P, hYP, hPsat⟩ := saturate hYk
  have hPcap : OrdinaryCap P := upward hYP hYcap
  obtain ⟨r, hrM, hLne⟩ := hcensus P hPsat hPcap
  obtain ⟨L⟩ := hLne
  obtain ⟨P0, hP0mem, rfl⟩ := List.mem_map.mp hrM
  have hgood0 : PackedGood n P0 := parentsGood_mem parents hparents P0 hP0mem
  -- Reindex the child by the parent labelling.
  let E : Bijection (n + 1) := liftBijection (labelBijection L)
  let Z0 : Graph (Fin (n + 1)) := relabel E Z
  have hZ0sat : Saturated Z0 := relabel_saturated E hZsat
  have hZ0cap : OrdinaryCap Z0 := relabel_ordinary E hZcap
  have hZ0min : ∀ u : Fin (n + 1),
      count (Z0.adj (Fin.last n)) ≤ count (Z0.adj u) := by
    intro u
    rw [relabel_degree E Z (Fin.last n), relabel_degree E Z u,
      liftBijection_f_last]
    exact hZmin (E.f u)
  let S : Nat := neighborMask Z0
  have hSlt : S < 2 ^ n := neighborMask_lt Z0
  have hSlt14 : S < 16384 := by
    have hp : 2 ^ n ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hn13
    have h2 : 2 ^ 13 = 8192 := by decide
    rw [h2] at hp
    omega
  let d : Nat := popOf S
  have hddeg : d = count (Z0.adj (Fin.last n)) :=
    popOf_neighborMask hn13 Z0
  have hSneigh : ∀ u : Fin (n + 1), u.val < n →
      (S.testBit u.val = true ↔ Z0.adj u (Fin.last n)) := by
    intro u hu
    have htest := neighborMask_testBit Z0 hu
    have hEq : (⟨u.val, by omega⟩ : Fin (n + 1)) = u := Fin.ext rfl
    rw [hEq] at htest
    exact htest
  -- Old vertices of Z0 are edges of the packed parent P0.
  have hZ0old : ∀ i j : Fin n,
      Z0.adj (Fin.castSucc i) (Fin.castSucc j) →
        ad P0 i.val j.val = true := by
    intro i j h
    change Z.adj (E.f (Fin.castSucc i)) (E.f (Fin.castSucc j)) at h
    rw [liftBijection_f_castSucc, liftBijection_f_castSucc] at h
    have hy : (restrictOld Z).adj (L.f i) (L.f j) := h
    have hp : P.adj (L.f i) (L.f j) := hYP hy
    have had := label_adj_to_p0 hgood0 hn13 L hp
    rw [labelInv_left, labelInv_left] at had
    exact had
  -- The child graph is contained in the initial graph P0 + new vertex S.
  have hsub0 : ∀ i j : Fin (n + 1), Z0.adj i j →
      cadj n S (2 ^ n) P0 i.val j.val = true := by
    intro i j hij
    by_cases hin : i.val = n
    · by_cases hjn : j.val = n
      · have hsame : i = j := Fin.ext (hin.trans hjn.symm)
        subst j
        exact (Z0.loopless i hij).elim
      · have hjb : j.val < n := by have := j.isLt; omega
        have hbit : S.testBit j.val = true := by
          apply (hSneigh j hjb).mpr
          have ilast : i = Fin.last n := Fin.ext hin
          have hs := Z0.symm hij
          rwa [ilast] at hs
        simp only [cadj, hin, if_true, hjn, if_false]
        rw [shift_and_one_eq_testBit]
        exact hbit
    · by_cases hjn : j.val = n
      · have hib : i.val < n := by have := i.isLt; omega
        have hbit : S.testBit i.val = true := by
          apply (hSneigh i hib).mpr
          have jlast : j = Fin.last n := Fin.ext hjn
          rwa [jlast] at hij
        simp only [cadj, hin, if_false, hjn, if_true]
        rw [shift_and_one_eq_testBit]
        exact hbit
      · have hib : i.val < n := by have := i.isLt; omega
        have hjb : j.val < n := by have := j.isLt; omega
        let i' : Fin n := ⟨i.val, hib⟩
        let j' : Fin n := ⟨j.val, hjb⟩
        have hie : (Fin.castSucc i' : Fin (n + 1)) = i := Fin.ext rfl
        have hje : (Fin.castSucc j' : Fin (n + 1)) = j := Fin.ext rfl
        have hZ := hZ0old i' j' (by simpa [hie, hje] using hij)
        simpa [cadj, hin, hjn] using hZ
  -- The neighbourhood filtering conditions.
  have hfilt : (filtBits n P0).testBit S = true := by
    apply (filtBits_testBit n P0 S (by omega) hSlt14).mpr
    intro u hu
    by_cases hs : S.testBit u = true
    · exact Or.inl hs
    · right
      let U : Fin (n + 1) := ⟨u, by omega⟩
      let Last : Fin (n + 1) := Fin.last n
      have hUne : U ≠ Last := by
        intro e
        have := congrArg Fin.val e
        simp [U, Last, Fin.val_last] at this
        omega
      have hnotadj : ¬ Z0.adj U Last := fun h => hs ((hSneigh U hu).mpr h)
      obtain ⟨p, q, hup, hlp, huq, hlq, hpq⟩ := saturated_common hZ0sat hUne hnotadj
      have hpv : p.val < n := by
        apply Classical.byContradiction
        intro hge
        have hpn : p.val = n := by have := p.isLt; omega
        have hplast : p = Last := Fin.ext hpn
        rw [hplast] at hlp
        exact Z0.loopless Last hlp
      have hqv : q.val < n := by
        apply Classical.byContradiction
        intro hge
        have hqn : q.val = n := by have := q.isLt; omega
        have hqlast : q = Last := Fin.ext hqn
        rw [hqlast] at hlq
        exact Z0.loopless Last hlq
      let p' : Fin n := ⟨p.val, hpv⟩
      let q' : Fin n := ⟨q.val, hqv⟩
      have hUp : Z0.adj U p := hup
      have hUq : Z0.adj U q := huq
      have hpe : (Fin.castSucc (⟨u, hu⟩ : Fin n)) = U := Fin.ext rfl
      have hUp' : ad P0 u p.val = true := by
        have h := hZ0old ⟨u,hu⟩ p' (by simpa [hpe, p'] using hUp)
        simpa [p'] using h
      have hUq' : ad P0 u q.val = true := by
        have h := hZ0old ⟨u,hu⟩ q' (by simpa [hpe, q'] using hUq)
        simpa [q'] using h
      have hpq' : ad P0 p.val q.val = true := hZ0old p' q' hpq
      have hSp : S.testBit p.val = true := (hSneigh p hpv).mpr (Z0.symm hlp)
      have hSq : S.testBit q.val = true := (hSneigh q hqv).mpr (Z0.symm hlq)
      refine ⟨p.val, hpv, q.val, hqv, ?_, hSp, hSq⟩
      unfold seeStep
      simp only [Bool.and_eq_true]
      refine ⟨⟨hpq', ?_⟩, ?_⟩
      · rw [shift_and_one_eq_testBit, ← ad_rw P0 u p.val (by omega)]
        exact hUp'
      · rw [shift_and_one_eq_testBit, ← ad_rw P0 u q.val (by omega)]
        exact hUq'
  -- Degree identities for the packed parent and its saturation.
  have hrow0 : ∀ i, i < n → rw P0 i < 2 ^ n := by
    intro i hi
    exact hgood0.2.2.2.2.2 i hi
  have hsymm0 : ∀ i j, i < n → j < n → ad P0 i j = ad P0 j i := by
    intro i j hi hj
    exact hgood0.2.2.1 i j hi hj
  have hdegP0 : ∀ u : Fin n,
      count (P.adj (L.f u)) = popOf (rw P0 u.val) := by
    intro u
    have hfun : (packedGraph n P0 hgood0).adj u =
        (fun v : Fin n => P.adj (L.f u) (L.f v)) := by
      funext v
      apply propext
      change ad P0 u.val v.val = true ↔ P.adj (L.f u) (L.f v)
      have hiff := label_adj_iff hgood0 hPsat hn13 L (L.f u) (L.f v)
      rw [labelInv_left, labelInv_left] at hiff
      exact hiff.symm
    calc count (P.adj (L.f u))
        = count (fun v : Fin n => P.adj (L.f u) (L.f v)) := by
          exact (count_comp (P := fun p => P.adj (L.f u) p) L.f
            (labelInv L) (labelInv_left L) (labelInv_spec L)).symm
      _ = count ((packedGraph n P0 hgood0).adj u) := by rw [hfun]
      _ = popOf (rw P0 u.val) := packedGraph_degree_eq_popOf hgood0 hn13 u
  have hP0deg_le7 : ∀ u : Fin n, popOf (rw P0 u.val) ≤ 7 := by
    intro u
    rw [← hdegP0 u]
    exact degree_le_seven hPsat.1 hPcap (L.f u)
  have hd_le7 : d ≤ 7 := by
    rw [hddeg]
    exact degree_le_seven hZ0sat.1 hZ0cap (Fin.last n)
  have hd_ge2 : 2 ≤ d := by
    rw [hddeg]
    exact last_degree_ge_two hn2 hZ0sat
  have hdegBound : ∀ u (hu : u < n),
      d ≤ popOf (rw P0 u) + (if S.testBit u then 1 else 0) := by
    intro u hu
    have hminu := hZ0min ⟨u, by omega⟩
    rw [← hddeg] at hminu
    have hb := degree_le_pop_add (n := n) (S := S) (bitn := 2 ^ n)
      (g := P0) Z0 hn13 hSlt rfl hrow0 hsub0 hSneigh
      (⟨u, by omega⟩ : Fin (n + 1)) hu
    simpa using Nat.le_trans hminu hb
  have hdelta_le : d ≤ deltaOf n P0 + 1 := by
    obtain ⟨v, hvlt, hveq⟩ := (deltaOf_spec n P0 (by omega)).2
    have hb := hdegBound v hvlt
    by_cases hs : S.testBit v = true
    · have hif : (if S.testBit v then (1 : Nat) else 0) = 1 := by simp [hs]
      rw [hif] at hb
      omega
    · have hsf : S.testBit v = false := Bool.eq_false_iff.mpr hs
      have hif : (if S.testBit v then (1 : Nat) else 0) = 0 := by simp [hsf]
      rw [hif] at hb
      omega
  have hbottom : d = deltaOf n P0 + 1 →
      ∀ u, u < n → popOf (rw P0 u) = deltaOf n P0 → S.testBit u = true := by
    intro heq u hu hpop
    by_cases hs : S.testBit u = true
    · exact hs
    · have hsf : S.testBit u = false := Bool.eq_false_iff.mpr hs
      have hb := hdegBound u hu
      have hif : (if S.testBit u then (1 : Nat) else 0) = 0 := by simp [hsf]
      rw [hif, hpop] at hb
      omega
  have hZ_neighbor : ∀ v : Fin n, S.testBit v.val = true →
      Z.adj (Fin.castSucc (L.f v)) (Fin.last n) := by
    intro v hv
    have h := (hSneigh (Fin.castSucc v) v.isLt).mp hv
    change Z.adj (E.f (Fin.castSucc v)) (E.f (Fin.last n)) at h
    rw [liftBijection_f_castSucc, liftBijection_f_last] at h
    exact h
  have hS_inv : ∀ a : Fin n,
      (S.testBit (labelInv L a).val = true ↔
        Z.adj (Fin.castSucc a) (Fin.last n)) := by
    intro a
    have h := hSneigh (Fin.castSucc (labelInv L a)) (labelInv L a).isLt
    change (S.testBit (labelInv L a).val = true ↔
      Z.adj (E.f (Fin.castSucc (labelInv L a))) (E.f (Fin.last n))) at h
    rw [liftBijection_f_castSucc, liftBijection_f_last] at h
    change (S.testBit (labelInv L a).val = true ↔
      Z.adj (Fin.castSucc ((labelBijection L).f (labelInv L a))) (Fin.last n)) at h
    change (S.testBit (labelInv L a).val = true ↔
      Z.adj (Fin.castSucc (L.f (labelInv L a))) (Fin.last n)) at h
    rw [labelInv_spec] at h
    exact h
  have extra_edge : ∀ p a : Fin n,
      P.adj p a → ¬ (restrictOld Z).adj p a →
      ∃ c : Fin n,
        S.testBit (labelInv L a).val = true ∧
        S.testBit (labelInv L c).val = true ∧
        P.adj p c ∧ P.adj a c ∧
        Z.adj (Fin.castSucc a) (Fin.last n) ∧
        Z.adj (Fin.castSucc c) (Fin.last n) := by
    intro p a hpa hnotYa
    have hpane : p ≠ a := by
      intro e; subst a; exact P.loopless p hpa
    have hpane2 : (Fin.castSucc p : Fin (n + 1)) ≠ Fin.castSucc a := by
      intro e
      have hv : p.val = a.val := by
        simpa using congrArg (fun x : Fin (n + 1) => x.val) e
      exact hpane (Fin.ext hv)
    have hnotZa : ¬ Z.adj (Fin.castSucc p) (Fin.castSucc a) := hnotYa
    obtain ⟨x, y, hpx, hax, hpy, hay, hxy⟩ :=
      saturated_common hZsat hpane2 hnotZa
    have hlastxy : x.val = n ∨ y.val = n := by
      apply Classical.byContradiction
      intro hneither
      have hxne : x.val ≠ n := fun e => hneither (Or.inl e)
      have hyne : y.val ≠ n := fun e => hneither (Or.inr e)
      have hxlt : x.val < n := by have := x.isLt; omega
      have hylt : y.val < n := by have := y.isLt; omega
      let x' : Fin n := ⟨x.val, hxlt⟩
      let y' : Fin n := ⟨y.val, hylt⟩
      have hxeq : (Fin.castSucc x' : Fin (n + 1)) = x := Fin.ext rfl
      have hyeq : (Fin.castSucc y' : Fin (n + 1)) = y := Fin.ext rfl
      have hPpx : P.adj p x' := hYP (by
        change Z.adj (Fin.castSucc p) (Fin.castSucc x')
        rw [hxeq]; exact hpx)
      have hPpy : P.adj p y' := hYP (by
        change Z.adj (Fin.castSucc p) (Fin.castSucc y')
        rw [hyeq]; exact hpy)
      have hPax : P.adj a x' := hYP (by
        change Z.adj (Fin.castSucc a) (Fin.castSucc x')
        rw [hxeq]; exact hax)
      have hPxy : P.adj x' y' := hYP (by
        change Z.adj (Fin.castSucc x') (Fin.castSucc y')
        rw [hxeq, hyeq]; exact hxy)
      have hPya : P.adj y' a := P.symm (hYP (by
        change Z.adj (Fin.castSucc a) (Fin.castSucc y')
        rw [hyeq]; exact hay))
      exact hPsat.1 p a x' y' hpa hPpx hPpy ⟨hPax, hPxy, hPya⟩
    rcases hlastxy with hxl | hyl
    · have hxlast : x = Fin.last n := Fin.ext hxl
      have hylt : y.val < n := by
        apply Classical.byContradiction
        intro hyge
        have hyn : y.val = n := by have := y.isLt; omega
        have hylast : y = Fin.last n := Fin.ext hyn
        rw [hxlast, hylast] at hxy
        exact Z.loopless (Fin.last n) hxy
      let c : Fin n := ⟨y.val, hylt⟩
      have hceq : (Fin.castSucc c : Fin (n + 1)) = y := Fin.ext rfl
      have halast : Z.adj (Fin.castSucc a) (Fin.last n) := by
        rw [hxlast] at hax; exact hax
      have hclast : Z.adj (Fin.castSucc c) (Fin.last n) := by
        have h := Z.symm hxy
        rw [hxlast] at h
        rw [← hceq] at h
        exact h
      have hpc : P.adj p c := hYP (by
        change Z.adj (Fin.castSucc p) (Fin.castSucc c)
        rw [hceq]; exact hpy)
      have hac : P.adj a c := hYP (by
        change Z.adj (Fin.castSucc a) (Fin.castSucc c)
        rw [hceq]; exact hay)
      exact ⟨c, (hS_inv a).mpr halast, (hS_inv c).mpr hclast,
        hpc, hac, halast, hclast⟩
    · have hylast : y = Fin.last n := Fin.ext hyl
      have hxlt : x.val < n := by
        apply Classical.byContradiction
        intro hxge
        have hxn : x.val = n := by have := x.isLt; omega
        have hxlast : x = Fin.last n := Fin.ext hxn
        rw [hxlast, hylast] at hxy
        exact Z.loopless (Fin.last n) hxy
      let c : Fin n := ⟨x.val, hxlt⟩
      have hceq : (Fin.castSucc c : Fin (n + 1)) = x := Fin.ext rfl
      have hclast : Z.adj (Fin.castSucc c) (Fin.last n) := by
        rw [hceq]
        rw [hylast] at hxy
        exact hxy
      have halast : Z.adj (Fin.castSucc a) (Fin.last n) := by
        rw [hylast] at hay; exact hay
      have hpc : P.adj p c := hYP (by
        change Z.adj (Fin.castSucc p) (Fin.castSucc c)
        rw [hceq]; exact hpx)
      have hac : P.adj a c := hYP (by
        change Z.adj (Fin.castSucc a) (Fin.castSucc c)
        rw [hceq]; exact hax)
      exact ⟨c, (hS_inv a).mpr halast, (hS_inv c).mpr hclast,
        hpc, hac, halast, hclast⟩
  have get_extra : ∀ p : Fin n,
      Z.adj (Fin.castSucc p) (Fin.last n) →
      7 ≤ count (P.adj p) →
      ∃ a : Fin n, P.adj p a ∧ ¬ (restrictOld Z).adj p a := by
    intro p hps hge
    have hPle7 := degree_le_seven hPsat.1 hPcap p
    have hp7 : count (P.adj p) = 7 := by omega
    have hYle6 : count ((restrictOld Z).adj p) ≤ 6 := by
      let T : Fin n → Prop := fun v => (restrictOld Z).adj p v
      let Sext : Fin (n + 1) → Prop := fun v => ∃ h : v.val < n, T ⟨v.val,h⟩
      have hSext : count Sext = count T := count_castSucc T
      have hdisj : count Sext + count (fun v : Fin (n + 1) => v = Fin.last n) ≤
          count (Z.adj (Fin.castSucc p)) := by
        apply count_disjoint_le
        · intro v hv
          rcases hv with ⟨hvt, ht⟩
          have hveq : (Fin.castSucc (⟨v.val,hvt⟩ : Fin n) : Fin (n + 1)) = v :=
            Fin.ext rfl
          change Z.adj (Fin.castSucc p) (Fin.castSucc ⟨v.val,hvt⟩)
          rw [hveq]
          exact ht
        · intro v hv
          rw [show v = Fin.last n from hv]
          exact hps
        · intro v hv hvlast
          rcases hv with ⟨hvt, _⟩
          have hvn : v.val = n := by
            rw [show v = Fin.last n from hvlast]
            exact Fin.val_last n
          omega
      have hsingle : count (fun v : Fin (n + 1) => v = Fin.last n) = 1 :=
        count_singleton (n := n + 1) (v := Fin.last n)
      have hle7 := degree_le_seven hZsat.1 hZcap (Fin.castSucc p)
      rw [hSext, hsingle] at hdisj
      change count T + 1 ≤ count (Z.adj (Fin.castSucc p)) at hdisj
      change count T ≤ 6
      omega
    apply Classical.byContradiction
    intro hno
    have hsub : ∀ a, P.adj p a → (restrictOld Z).adj p a := by
      intro a hpa
      by_cases hya : (restrictOld Z).adj p a
      · exact hya
      · exact (hno ⟨a,hpa,hya⟩).elim
    have hle := count_mono (n := n) (S := P.adj p)
      (T := (restrictOld Z).adj p) hsub
    omega
  have hfilt3 : (filt3Bits n P0).testBit S = true := by
    apply (filt3Bits_testBit n P0 S (by omega) hSlt14).mpr
    intro u hu hdeg
    by_cases hs : S.testBit u = true
    · right
      let uFin : Fin n := ⟨u, hu⟩
      let p : Fin n := L.f uFin
      have hp7 : count (P.adj p) = 7 := by
        have hge : 7 ≤ popOf (rw P0 u) := hdeg
        have hle := hP0deg_le7 uFin
        have heq := hdegP0 uFin
        change 7 ≤ popOf (rw P0 uFin.val) at hge
        change count (P.adj (L.f uFin)) = 7
        omega
      have hps : Z.adj (Fin.castSucc p) (Fin.last n) := hZ_neighbor uFin hs
      have hYle6 : count ((restrictOld Z).adj p) ≤ 6 := by
        let T : Fin n → Prop := fun v => (restrictOld Z).adj p v
        let Sext : Fin (n + 1) → Prop := fun v => ∃ h : v.val < n, T ⟨v.val,h⟩
        have hSext : count Sext = count T := count_castSucc T
        have hdisj : count Sext + count (fun v : Fin (n + 1) => v = Fin.last n) ≤
            count (Z.adj (Fin.castSucc p)) := by
          apply count_disjoint_le
          · intro v hv
            rcases hv with ⟨hvt, ht⟩
            have hveq : (Fin.castSucc (⟨v.val,hvt⟩ : Fin n) : Fin (n + 1)) = v :=
              Fin.ext rfl
            change Z.adj (Fin.castSucc p) (Fin.castSucc ⟨v.val,hvt⟩)
            rw [hveq]
            exact ht
          · intro v hv
            rw [show v = Fin.last n from hv]
            exact hps
          · intro v hv hvlast
            rcases hv with ⟨hvt, _⟩
            have hvn : v.val = n := by
              rw [show v = Fin.last n from hvlast]
              exact Fin.val_last n
            omega
        have hsingle : count (fun v : Fin (n + 1) => v = Fin.last n) = 1 :=
          count_singleton (n := n + 1) (v := Fin.last n)
        have hle7 := degree_le_seven hZsat.1 hZcap (Fin.castSucc p)
        rw [hSext, hsingle] at hdisj
        change count T + 1 ≤ count (Z.adj (Fin.castSucc p)) at hdisj
        change count T ≤ 6
        omega
      have hex : ∃ a : Fin n, P.adj p a ∧ ¬ (restrictOld Z).adj p a := by
        apply Classical.byContradiction
        intro hno
        have hsub : ∀ a, P.adj p a → (restrictOld Z).adj p a := by
          intro a hpa
          by_cases hya : (restrictOld Z).adj p a
          · exact hya
          · exact (hno ⟨a,hpa,hya⟩).elim
        have hle := count_mono (n := n) (S := P.adj p)
          (T := (restrictOld Z).adj p) hsub
        omega
      obtain ⟨a, hpa, hnotYa⟩ := hex
      have mkSees : ∀ c : Fin n,
          Z.adj (Fin.castSucc c) (Fin.last n) →
          Z.adj (Fin.castSucc a) (Fin.last n) →
          P.adj p c → P.adj a c → Sees n P0 u S := by
        intro c hclast halast hpc hac
        let A : Fin n := labelInv L a
        let Cc : Fin n := labelInv L c
        have hSa : S.testBit A.val = true := (hS_inv a).mpr halast
        have hSc : S.testBit Cc.val = true := (hS_inv c).mpr hclast
        have hinvP : labelInv L p = uFin := labelInv_left L uFin
        have hUA : ad P0 u A.val = true := by
          have had := label_adj_to_p0 hgood0 hn13 L hpa
          simpa [A, hinvP, uFin] using had
        have hUC : ad P0 u Cc.val = true := by
          have had := label_adj_to_p0 hgood0 hn13 L hpc
          simpa [Cc, hinvP, uFin] using had
        have hAC : ad P0 A.val Cc.val = true := label_adj_to_p0 hgood0 hn13 L hac
        refine ⟨A.val, A.isLt, Cc.val, Cc.isLt, ?_, hSa, hSc⟩
        unfold seeStep
        simp only [Bool.and_eq_true]
        refine ⟨⟨hAC, ?_⟩, ?_⟩
        · rw [shift_and_one_eq_testBit, ← ad_rw P0 u A.val (by omega)]
          exact hUA
        · rw [shift_and_one_eq_testBit, ← ad_rw P0 u Cc.val (by omega)]
          exact hUC
      obtain ⟨c, hSa, hSc, hpc, hac, halast, hclast⟩ := extra_edge p a hpa hnotYa
      exact mkSees c hclast halast hpc hac
    · left
      exact Bool.eq_false_iff.mpr hs
  -- Incidence bound `2*(n-d) <= 5*d`.
  have hincidence : 2 * (n - d) ≤ 5 * d := by
    let SetS : Fin n → Prop := fun u => S.testBit u.val = true
    let Out : Fin n → Prop := fun u => S.testBit u.val = false
    let OutB : Fin n → Bool := fun u => !(S.testBit u.val)
    let SetS0 : Fin n → Prop := fun s =>
      SetS s ∧ ∃ t : Fin n, SetS t ∧ ad P0 s.val t.val = true
    let S0B : Fin n → Bool := fun s =>
      @decide (SetS0 s) (Classical.propDecidable (SetS0 s))
    let R : Fin n → Fin n → Prop := fun s u =>
      SetS0 s ∧ Out u ∧ ad P0 s.val u.val = true
    have hcountS : count SetS = d := by
      change count (fun u : Fin n => S.testBit u.val = true) = popOf S
      exact count_maskSet_eq_popOf (N := n) (by omega) hSlt
    have hsplit : count SetS + count Out = n := by
      apply Nat.le_antisymm
      · have h := count_disjoint_le (S := SetS) (T := Out)
          (U := fun _ : Fin n => True)
          (fun x _ => trivial) (fun x _ => trivial)
          (fun x hx hout => by
            have hfalse : S.testBit x.val = false := hout
            rw [hx] at hfalse
            exact Bool.false_ne_true hfalse.symm)
        rw [count_all n] at h
        exact h
      · have h := count_cover_le (S := SetS) (T := Out)
          (U := fun _ : Fin n => True)
          (fun x _ => by
            by_cases hb : S.testBit x.val = true
            · exact Or.inl hb
            · exact Or.inr (Bool.eq_false_iff.mpr hb))
        rw [count_all n] at h
        exact h
    have hcountOut : count Out = n - d := by
      rw [← hcountS]
      omega
    have hcountOutB : (List.filter OutB (List.finRange n)).length = count Out := by
      let decOut : Fin n → Bool := fun u =>
        @decide (Out u) (Classical.propDecidable (Out u))
      have hf : List.filter OutB (List.finRange n) =
          List.filter decOut (List.finRange n) := by
        apply List.filter_congr
        intro u _
        change (!(S.testBit u.val)) =
          @decide (S.testBit u.val = false) (Classical.propDecidable _)
        rw [decide_false_classical]
      rw [hf]
      unfold count
      rfl
    have hLowerTerm : ∀ u : Fin n,
        (if OutB u then (2 : Nat) else 0) ≤
          count (fun s : Fin n => R s u) := by
      intro u
      by_cases hu : Out u
      · have huFalse : S.testBit u.val = false := hu
        have houtB : OutB u = true := by simp [OutB, huFalse]
        simp only [houtB, if_true]
        have huS : S.testBit u.val = false := hu
        let U : Fin (n + 1) := Fin.castSucc u
        let Last : Fin (n + 1) := Fin.last n
        have hUne : U ≠ Last := by
          intro e
          have hv := congrArg (fun x : Fin (n + 1) => x.val) e
          simp [U, Last, Fin.val_last] at hv
          have := u.isLt
          omega
        have hnot : ¬ Z0.adj U Last := by
          intro h
          have hb : S.testBit u.val = true := (hSneigh U u.isLt).mpr h
          rw [huS] at hb
          exact Bool.false_ne_true hb
        obtain ⟨p, q, hup, hlp, huq, hlq, hpq⟩ :=
          saturated_common hZ0sat hUne hnot
        have hpv : p.val < n := by
          apply Classical.byContradiction
          intro hge
          have hpn : p.val = n := by have := p.isLt; omega
          have hplast : p = Last := Fin.ext hpn
          rw [hplast] at hlp
          exact Z0.loopless Last hlp
        have hqv : q.val < n := by
          apply Classical.byContradiction
          intro hge
          have hqn : q.val = n := by have := q.isLt; omega
          have hqlast : q = Last := Fin.ext hqn
          rw [hqlast] at hlq
          exact Z0.loopless Last hlq
        let p' : Fin n := ⟨p.val, hpv⟩
        let q' : Fin n := ⟨q.val, hqv⟩
        have hpeq : (Fin.castSucc p' : Fin (n + 1)) = p := Fin.ext rfl
        have hqeq : (Fin.castSucc q' : Fin (n + 1)) = q := Fin.ext rfl
        have hUeq : (Fin.castSucc u : Fin (n + 1)) = U := Fin.ext rfl
        have had_up : ad P0 u.val p'.val = true := by
          apply hZ0old u p'
          change Z0.adj (Fin.castSucc u) (Fin.castSucc p')
          rw [hUeq, hpeq]
          exact hup
        have had_uq : ad P0 u.val q'.val = true := by
          apply hZ0old u q'
          change Z0.adj (Fin.castSucc u) (Fin.castSucc q')
          rw [hUeq, hqeq]
          exact huq
        have had_pq : ad P0 p'.val q'.val = true := by
          apply hZ0old p' q'
          change Z0.adj (Fin.castSucc p') (Fin.castSucc q')
          rw [hpeq, hqeq]
          exact hpq
        have hSp : S.testBit p'.val = true := by
          apply (hSneigh p hpv).mpr
          apply Z0.symm
          exact hlp
        have hSq : S.testBit q'.val = true := by
          apply (hSneigh q hqv).mpr
          apply Z0.symm
          exact hlq
        have hS0p : SetS0 p' := ⟨hSp, q', hSq, had_pq⟩
        have had_qp : ad P0 q'.val p'.val = true := by
          rw [hgood0.2.2.1 q'.val p'.val (by have := q'.isLt; omega)
            (by have := p'.isLt; omega)]
          exact had_pq
        have hS0q : SetS0 q' := ⟨hSq, p', hSp, had_qp⟩
        have hR_p : R p' u := ⟨hS0p, hu, by
          rw [hsymm0 p'.val u.val p'.isLt u.isLt]
          exact had_up⟩
        have hR_q : R q' u := ⟨hS0q, hu, by
          rw [hsymm0 q'.val u.val q'.isLt u.isLt]
          exact had_uq⟩
        have hpq_ne : p' ≠ q' := by
          intro e
          have hv : p.val = q.val := by
            simpa [p', q'] using congrArg (fun x : Fin n => x.val) e
          have hpc : p = q := Fin.ext hv
          have hpp : Z0.adj p p := by simpa [hpc] using hpq
          exact Z0.loopless p hpp
        have h := count_disjoint_le (S := fun s : Fin n => s = p')
          (T := fun s : Fin n => s = q') (U := fun s : Fin n => R s u)
          (fun s hs => by rw [show s = p' from hs]; exact hR_p)
          (fun s hs => by rw [show s = q' from hs]; exact hR_q)
          (fun s hs ht => hpq_ne (hs.symm.trans ht))
        rw [count_singleton (n := n) (v := p'),
          count_singleton (n := n) (v := q')] at h
        omega
      · have houtB : OutB u = false := by
          have htrue : S.testBit u.val = true := by
            cases hb : S.testBit u.val with
            | true => rfl
            | false => exact (hu hb).elim
          simp [OutB, htrue]
        simp only [houtB, Bool.false_eq_true, if_false]
        exact Nat.zero_le _
    have hLower : 2 * count Out ≤ pairs R := by
      rw [pairs_transpose R]
      unfold pairs
      have hsum := sum_map_le_nat (List.finRange n)
        (fun u : Fin n => if OutB u then (2 : Nat) else 0)
        (fun u : Fin n => count (fun s : Fin n => R s u))
        (fun u _ => hLowerTerm u)
      have hleft : ((List.finRange n).map
          (fun u : Fin n => if OutB u then (2 : Nat) else 0)).sum = 2 * count Out := by
        rw [sum_map_bool_ite OutB 2 (List.finRange n), hcountOutB]
      exact hleft.symm ▸ hsum
    have hUpperTerm : ∀ s : Fin n,
        count (fun u : Fin n => R s u) ≤ (if S0B s then 5 else 0) := by
      intro s
      by_cases hs0 : SetS0 s
      · have hs0B : S0B s = true := by
          unfold S0B
          exact @decide_eq_true (SetS0 s) (Classical.propDecidable _) hs0
        simp only [hs0B, if_true]
        have hReq : (fun u : Fin n => R s u) =
            (fun u : Fin n => Out u ∧ ad P0 s.val u.val = true) := by
          funext u
          apply propext
          constructor
          · intro h
            exact ⟨h.2.1, h.2.2⟩
          · intro h
            exact ⟨hs0, h.1, h.2⟩
        rw [hReq]
        let N : Fin n → Prop := fun u => ad P0 s.val u.val = true
        have hNcount : count N = popOf (rw P0 s.val) :=
          packedGraph_degree_eq_popOf hgood0 hn13 s
        have hdegLe := hP0deg_le7 s
        let AdjOut : Fin n → Prop := fun u => Out u ∧ ad P0 s.val u.val = true
        by_cases hle6 : popOf (rw P0 s.val) ≤ 6
        · rcases hs0 with ⟨hsS, t, htS, hst⟩
          have hdisj : count AdjOut + count (fun u : Fin n => u = t) ≤ count N := by
            apply count_disjoint_le
            · intro u hu
              exact hu.2
            · intro u hu
              rw [show u = t from hu]
              exact hst
            · intro u hu hut
              rw [show u = t from hut] at hu
              have hfalse : S.testBit t.val = false := hu.1
              rw [htS] at hfalse
              exact Bool.false_ne_true hfalse.symm
          rw [count_singleton (n := n) (v := t), hNcount] at hdisj
          change count AdjOut ≤ 5
          omega
        · have hdeg7 : popOf (rw P0 s.val) = 7 := by omega
          rcases hs0 with ⟨hsS, t, htS, hst⟩
          let p : Fin n := L.f s
          have hPdeg : count (P.adj p) = 7 := by
            dsimp [p]
            rw [hdegP0 s]
            exact hdeg7
          have hpsZ : Z.adj (Fin.castSucc p) (Fin.last n) := hZ_neighbor s hsS
          obtain ⟨a, hpa, hnotYa⟩ := get_extra p hpsZ (by omega)
          obtain ⟨c, hSaPos, hScPos, hpc, hac, halast, hclast⟩ :=
            extra_edge p a hpa hnotYa
          let aPos : Fin n := labelInv L a
          let cPos : Fin n := labelInv L c
          have hspA : ad P0 s.val aPos.val = true := by
            have had := label_adj_to_p0 hgood0 hn13 L hpa
            have hinv : labelInv L p = s := labelInv_left L s
            simpa [p, aPos, hinv] using had
          have hspC : ad P0 s.val cPos.val = true := by
            have had := label_adj_to_p0 hgood0 hn13 L hpc
            have hinv : labelInv L p = s := labelInv_left L s
            simpa [p, cPos, hinv] using had
          have hne : aPos ≠ cPos := by
            intro e
            have hf : L.f aPos = L.f cPos := congrArg L.f e
            have hfa : L.f aPos = a := labelInv_spec L a
            have hfc : L.f cPos = c := labelInv_spec L c
            have heq : a = c := by rw [← hfa, ← hfc]; exact hf
            have hcc : P.adj a a := by simpa [heq] using hac
            exact P.loopless a hcc
          have htwo : count (fun u : Fin n => u = aPos ∨ u = cPos) = 2 :=
            count_two_eq aPos cPos hne
          have hdisj : count AdjOut +
              count (fun u : Fin n => u = aPos ∨ u = cPos) ≤ count N := by
            apply count_disjoint_le
            · intro u hu
              exact hu.2
            · intro u hu
              rcases hu with e | e
              · rw [show u = aPos from e]; exact hspA
              · rw [show u = cPos from e]; exact hspC
            · intro u hu hmem
              have hout : S.testBit u.val = false := hu.1
              rcases hmem with e | e
              · rw [show u = aPos from e] at hout
                rw [hSaPos] at hout
                exact Bool.false_ne_true hout.symm
              · rw [show u = cPos from e] at hout
                rw [hScPos] at hout
                exact Bool.false_ne_true hout.symm
          rw [htwo, hNcount] at hdisj
          change count AdjOut ≤ 5
          omega
      · have hs0B : S0B s = false := by
          unfold S0B
          exact @decide_eq_false (SetS0 s) (Classical.propDecidable _) hs0
        simp only [hs0B, Bool.false_eq_true, if_false]
        have hzero : count (fun u : Fin n => R s u) = 0 := by
          apply count_empty
          intro u hu
          exact hs0 hu.1
        rw [hzero]
        exact Nat.zero_le _
    have hUpper : pairs R ≤ 5 * d := by
      unfold pairs
      have hsum := sum_map_le_nat (List.finRange n)
        (fun s : Fin n => count (fun u : Fin n => R s u))
        (fun s : Fin n => if S0B s then 5 else 0)
        (fun s _ => hUpperTerm s)
      have hcountS0B : (List.filter S0B (List.finRange n)).length = count SetS0 := by
        rfl
      have hright : ((List.finRange n).map
          (fun s : Fin n => if S0B s then 5 else 0)).sum = 5 * count SetS0 := by
        rw [sum_map_bool_ite S0B 5 (List.finRange n), hcountS0B]
      rw [hright] at hsum
      have hS0le : count SetS0 ≤ d := by
        have hle := count_mono (n := n) (S := SetS0) (T := SetS)
          (fun s hs => hs.1)
        rw [hcountS] at hle
        exact hle
      exact Nat.le_trans hsum (Nat.mul_le_mul_left 5 hS0le)
    omega
  -- Need-bit coverage and the certificate entry.
  have hneed : (needBits n P0).testBit S = true := by
    apply needBits_covers (n := n) (P := P0) (S := S) (by omega) hSlt14
    · refine ⟨?_, hd_ge2, hd_le7, hdelta_le, hincidence⟩
      change d < 9
      omega
    · exact hfilt
    · exact hfilt3
    · exact hSlt
    · exact hbottom
  obtain ⟨stX, stY, htokS, hwalk⟩ :=
    AllParentsOK_find n children parents splits hall P0 hP0mem S hneed
  have hkeep0 : ∀ i j (hi : i < n) (hj : j < n),
      keepHas 0 i j = true → Z0.adj ⟨i, by omega⟩ ⟨j, by omega⟩ := by
    intro i j hi hj hk
    rw [keepHas_zero] at hk
    exact (Bool.false_ne_true hk).elim
  have hwalkres := walk_sound n hn13 S (2 ^ n) d children hSlt rfl Z0 hZ0sat hZ0cap
    (by intro i hi; rw [hddeg]; exact hZ0min ⟨i, by omega⟩) hSneigh
    4096 stY P0 0 0 hrow0 hsymm0 hsub0 hkeep0 (Or.inl rfl) hwalk
  obtain ⟨r, hr, hlabZ0⟩ := hwalkres
  have hlabZne : Nonempty (Label Z (toRows (children.getD r 0))) :=
    relabel_label E hlabZ0
  have hlabXne : Nonempty (Label X (toRows (children.getD r 0))) :=
    relabel_label (swapLast v) hlabZne
  have hget : children[r]'hr = children.getD r 0 :=
    List.getElem_eq_getD (h := hr) 0
  have hmem : toRows (children.getD r 0) ∈ children.map toRows := by
    apply List.mem_map.mpr
    exact ⟨children[r]'hr, List.getElem_mem hr, by rw [hget]⟩
  exact ⟨toRows (children.getD r 0), hmem, hlabXne⟩

end Erdos151.Order67.Master.Region14
