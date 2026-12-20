import order67_lean.selection32.Restrict

/-! Compare two complementary pairs on the same vertex subset, excluding x.
Across the cut each selected crossing contributes two to the mass. The
unchanged exterior bits and complementary active bits fix all other costs. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
noncomputable section

private def localCopy (G : Host) (S : Set67) (t : Paint) (i j : V) : Int :=
  keep (S i ∧ S j ∧ (Bare G i j ∨ (marked G).adj i j ∧
    (active G i ↔ active G j) ∧ t i j = true)) 1

private def crossCopy (G : Host) (S : Set67) (t : Paint) (i j : V) : Int :=
  keep (active G i ∧ outside G j ∧ (marked G).adj i j ∧ S i ∧ S j ∧ t i j = true) 1

variable {G : Host} {x : V} {a a' b u v : Paint} {R : Set67}

private theorem decompose {S Y : Set67} {t : Paint}
    (good : Good (inherited G Y) t) (sub : ∀ i, S i → Y i) :
    mass (comparison G Y t good) S S =
      total (fun i => total (localCopy G S t i)) + 2 * crossAt G S t := by
  have eq : 2 * crossAt G S t =
      total (fun i => total (crossCopy G S t i)) +
      total (fun i => total fun j => crossCopy G S t j i) := by
    rw [← transpose (crossCopy G S t), Int.two_mul]
    rfl
  rw [eq, ← total_add, ← total_add]
  apply total_congr
  intro i
  unfold into
  rw [← indicator, take_out, ← total_add, ← total_add]
  apply total_congr
  intro j
  by_cases si : S i
  case neg => simp [localCopy,crossCopy,keep,si]
  by_cases sj : S j
  case neg => simp [localCopy,crossCopy,keep,sj]
  have rev : (marked G).adj j i ↔ (marked G).adj i j :=
    ⟨fun e => (marked G).symm e, fun e => (marked G).symm e⟩
  by_cases bare : Bare G i j
  · have no : ¬ (marked G).adj i j := fun h => bare.2 h.2
    simp [comparison,keep,localCopy,crossCopy,si,sj,sub i si,sub j sj,bare,rev,no]
  · by_cases m : (marked G).adj i j
    · by_cases ai : active G i <;> by_cases aj : active G j <;> cases p : t i j <;>
        simp [comparison,keep,localCopy,crossCopy,outside,complement,si,sj,sub i si,sub j sj,
          bare,rev,good.1 j i,ai,aj,m,p]
    · simp [comparison,keep,localCopy,crossCopy,bare,rev,m]

private theorem drop_five (k : K4Free G) (cap : Cap G) (hx : fives G x) (t : Paint) :
    crossAt G R t = crossAt G (fun w => R w ∧ remaining x w) t := by
  unfold crossAt
  apply total_congr
  intro i
  apply total_congr
  intro j
  apply congrArg (fun p => keep p 1)
  apply propext
  constructor
  · rintro ⟨ai,oj,m,ri,rj,p⟩
    have ni : i ≠ x := fun h => oj (five_crossing_free k cap hx (h ▸ m))
    have nj : j ≠ x := fun h => oj (h.symm ▸ hx.1)
    exact ⟨ai,oj,m,⟨ri,ni⟩,⟨rj,nj⟩,p⟩
  · rintro ⟨ai,oj,m,ri,rj,p⟩
    exact ⟨ai,oj,m,ri.1,rj.1,p⟩

private theorem same_local (d : Joined G x a b) (e : Joined G x (fun i j => !a i j) b)
    (ou : agrees G (outside G) u b) (ov : agrees G (outside G) v b)
    (au : agrees G (active G) u a') (av : agrees G (active G) v (fun i j => !a' i j))
    (R : Set67) :
    let S : Set67 := fun w => R w ∧ remaining x w
    total (fun i => total (localCopy G S u i)) + total (fun i => total (localCopy G S v i)) =
    total (fun i => total (localCopy G S d.bits i)) + total (fun i => total (localCopy G S e.bits i)) := by
  intro S
  rw [← total_add, ← total_add]
  apply total_congr
  intro i
  rw [← total_add, ← total_add]
  apply total_congr
  intro j
  by_cases si : S i
  case neg => simp [localCopy,keep,si]
  by_cases sj : S j
  case neg => simp [localCopy,keep,sj]
  by_cases m : (marked G).adj i j
  case neg => simp [localCopy,m]
  by_cases h : active G i ↔ active G j
  case neg => simp [localCopy,h]
  by_cases ai : active G i
  · have aj := h.mp ai
    have y : (inherited G (active G)).adj i j := ⟨m,ai,aj⟩
    have z : (inherited G (inner G x)).adj i j := ⟨m,⟨ai,si.2⟩,aj,sj.2⟩
    have nb : ¬ Bare G i j := fun hb => hb.2 m.2
    cases h1 : a i j <;> cases h2 : a' i j <;>
      simp [localCopy,keep,m,nb,si,sj,ai,aj,au i j y,av i j y,d.sameA i j z,
        e.sameA i j z,h1,h2]
  · have y : (inherited G (outside G)).adj i j := ⟨m,ai,fun aj => ai (h.mpr aj)⟩
    simp only [localCopy,ou i j y,ov i j y,d.sameO i j y,e.sameO i j y]

theorem restored_mass (k : K4Free G) (cap : Cap G) (hx : fives G x) (_rx : R x)
    (d : Joined G x a b) (e : Joined G x (fun i j => !a i j) b)
    (gu : Good (inherited G R) u) (gv : Good (inherited G R) v)
    (ou : agrees G (outside G) u b) (ov : agrees G (outside G) v b)
    (au : agrees G (active G) u a') (av : agrees G (active G) v (fun i j => !a' i j))
    (budget : crossAt G R u + crossAt G R v ≤ crossAt G R d.bits + crossAt G R e.bits) :
    let S : Set67 := fun w => R w ∧ remaining x w
    mass (comparison G R u gu) S S + mass (comparison G R v gv) S S ≤
    mass d.graph S S + mass e.graph S S := by
  intro S
  have lr : ∀ w, S w → R w := fun _ h => h.1
  have lx : ∀ w, S w → remaining x w := fun _ h => h.2
  have h := same_local d e ou ov au av R
  unfold Joined.graph
  rw [decompose gu lr,decompose gv lr,decompose d.good lx,decompose e.good lx]
  rw [drop_five k cap hx u,drop_five k cap hx v,drop_five k cap hx d.bits,
    drop_five k cap hx e.bits] at budget
  dsimp only [S] at h ⊢
  omega

end
end Erdos151.Order67.Selection32
