import Order67G11ElevenRootFiniteFivePay

/-! With five covered sites and a triangle-free link, the absence of
collisions already exceeds the contact budget. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.Five
open Finset ZeroCover
open scoped Classical
local notation "V" => Fin 67

variable {D : Data 5} {g : Link 5} {s : State 5} {P : Finset V} {L : List Request}

theorem collision (free : Test5.free g) (degs : degreeSum g = 10)
    (size : D.S.card = 11) (num : (∑ y ∈ D.S, D.cost y) = 6)
    (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {pay : V → Nat} (req : Test5.required D g pay) : ∃ i j, Test5.possible D g i j := by
  by_contra! no
  have mass := sum_le_sum (s:=D.S) (f:=fun _ => (7 : Nat))
    (g:=fun y => pay y + 4 * D.cost y) (by
      intro y hy
      by_cases full : D.cost y = 0
      · exact le_add_right ((req.2.2.1 y (mem_filter.mpr ⟨hy,full⟩)).2.2 no)
      by_cases one : D.cost y = 1
      · have := (req.2.1 y hy one).2 free
        omega
      omega)
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,←mul_sum,num] at mass
  have incidence := sum_le_sum (s:=univ) (f:=fun _ => (1 : Nat))
    (g:=fun i => (Test5.anchors D i).card) (by
      intro i _
      obtain ⟨a,ha,ai⟩ := cov i
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ai⟩⟩)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at incidence
  have cap := req.2.2.2.1
  rw [sum_add_distrib,total_nodes,← degreeSum_eq,degs] at cap
  omega

theorem apply_verify (good : D.Valid g) (size : D.S.card = 11)
    (num : (∑ y ∈ D.S, D.cost y) = 6) (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {pay : V → Nat} (req : Test5.required D g pay)
    {bits : Nat} (paid : D.Covered bits) (present : Present D g L)
    (ok : verify g L bits = true) : False := by
  obtain ⟨s,h,nil,ans⟩ := done (Run.beginning good paid num) good present ok
  exact close good h size cov req nil ans

theorem cert_sound (p : Certificate) (ok : p.valid = true) : Test5 p.code := by
  intro D good size num cov pay req
  obtain ⟨plan,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bits,hb,paid⟩ := Data.apply_check plan (by decide) good num.le
  exact apply_verify good size num cov req paid (has_visit good cov) (List.all_eq_true.mp all _ hb)

theorem free_sound (c : Nat) (free : triangle (adj 5 c) sites = false)
    (degs : degreeSum (adj 5 c) = 10)
    (checks : ∀ i : Fin 5, sites.all (fun j =>
      !(adj 5 c i j) || verify (adj 5 c) (ask i j) 0) = true) : Test5 c := by
  intro D good size num cov pay req
  obtain ⟨i,j,p⟩ := collision (free_of_check free) degs size num cov req
  have test := List.all_eq_true.mp (checks i) j (List.mem_finRange _)
  simp only [p.1,Bool.not_true,Bool.false_or] at test
  exact apply_verify good size num cov req (bits:=0) (by simp [Data.Covered,G11Core.Nine.atBit])
    (has_ask good cov p) test

end Erdos151.Order67.G11.PureAnchor.Eleven.Five
