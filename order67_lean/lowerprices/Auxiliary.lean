import order67_lean.lowerprices.Columns
import order67_lean.lowerprices.Incidence

/-! The four local families in the lower price systems. Multiplicities are
integral. A missing column is allowed only when its multiplicity is zero. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41

noncomputable def aux (c : Book) (G : Host) (v : V) (a : Pay.Use) : Int :=
  slackBill c (key G v) * Pay.slack G v + bothBill (c.rates (key G v)) * a.both +
    rawBill (c.rates (key G v)) * a.raw + poolBill c (c.rates (key G v)) * a.pool +
    receiveBill c (c.rates (key G v)) * Pay.incoming G v

variable {G : Host} {k : V → Nat} {c : Book} {raw clip : V → Int}

private theorem aux_point (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    (b : Checked c) (a : Pay.Allocated G raw clip) (v : V) :
    vertexBill c (key G v) (degree G v) (k v) + aux c G v (Pay.repairs G raw clip v) ≤
    (c.f.vertex : Int) + (c.f.slack : Int) * Pay.slack G v +
      (c.f.repair : Int) * (Pay.repairs G raw clip v).size +
      (c.f.receive : Int) * Pay.incoming G v := by
  obtain ⟨group,variant⟩ := listed h4 cap p v
  have ok := b.single _ group
  simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨vertex,slack⟩,repair⟩,receive⟩ := ok
  have vert := vertex _ variant
  change vertexBill c (key G v) (degree G v) (k v) ≤ c.f.vertex at vert
  have rebate := Int.mul_le_mul_of_nonneg_right slack (a.slackPos v)
  let r := c.rates (key G v)
  let u := Pay.repairs G raw clip v
  have recBound : receiveBill c r * Pay.incoming G v ≤
      (c.f.receive : Int) * Pay.incoming G v := by
    by_cases e : 0 < Pay.incoming G v
    · have eligible : (key G v).b ≤ 8 := a.receiveEligible v e
      exact Int.mul_le_mul_of_nonneg_right
        (receive.resolve_left (Nat.not_lt.mpr eligible)) (a.receivePos v)
    · have h := a.receivePos v
      rw [show Pay.incoming G v = 0 by omega,Int.mul_zero,Int.mul_zero]
      exact Int.le_refl _
  have repBound : bothBill r * u.both + rawBill r * u.raw + poolBill c r * u.pool ≤
      (c.f.repair : Int) * u.size := by
    have loc : Pay.LocalRows G v (raw v) (clip v) u := a.localRows v
    obtain ⟨d,e,f⟩ := loc.positive
    by_cases h : 0 < u.size
    · obtain ⟨lo,mix⟩ := loc.eligible h
      have no : ¬ ((key G v).high = true ∨ (key G v).pure = true) := by
        rintro (hi|pure)
        · exact lo ((key_high G v).mp hi)
        · unfold key at pure
          exact mix (Eq.symm (beq_iff_eq.mp pure))
      obtain ⟨i,j,l⟩ := repair.resolve_left no
      rw [Pay.Use.size,Int.mul_add,Int.mul_add]
      exact Int.add_le_add (Int.add_le_add (Int.mul_le_mul_of_nonneg_right i d)
        (Int.mul_le_mul_of_nonneg_right j e)) (Int.mul_le_mul_of_nonneg_right l f)
    · unfold Pay.Use.size at h ⊢
      simp [show u.both = 0 by omega,show u.raw = 0 by omega,show u.pool = 0 by omega]
  unfold aux
  dsimp only [r,u] at recBound repBound
  omega

theorem aux_bound (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    (b : Checked c) (a : Pay.Allocated G raw clip) :
    Exterior41.total (fun v => vertexBill c (key G v) (degree G v) (k v) +
      aux c G v (Pay.repairs G raw clip v)) ≤
    67 * (c.f.vertex : Int) + 35912*c.f.slack + 67*c.f.repair + 175071*c.f.receive := by
  apply Int.le_trans (total_le (aux_point h4 cap p b a))
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul]
  have v : Exterior41.total (fun _ => (c.f.vertex : Int)) = 67 * (c.f.vertex : Int) := by
    simpa [keep,count_all] using total_keep (fun _ => True) (c.f.vertex : Int)
  rw [v,Int.mul_comm (c.f.slack : Int),Int.mul_comm (c.f.repair : Int),
    Int.mul_comm (c.f.receive : Int)]
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.le_refl _)
    (Int.mul_le_mul_of_nonneg_right a.slackMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.repairMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.receiveMass (Int.natCast_nonneg _))

end Erdos151.Order67.LowerPrices
