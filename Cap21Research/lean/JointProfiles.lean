import SurvivorProfiles

/-! Keep every original host, deletion label and inactive degree. Replace
    the detached d1 entries by two degrees on each surviving active row.
    A block can split a row's weight, but cannot borrow another row's width. -/
open Erdos151.Adaptive Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace Erdos151.Adaptive.Trial

structure Tag where
  count : ℕ
  index : ℕ
  left : ℕ
  right : ℕ

def Tag.degree (a : Tag) (i : Bool) := if i then a.right else a.left

def attached (rows : List (ℕ × CutRow)) (tags : List Tag) : Bool :=
  ((List.range rows.length).all fun j =>
    decide (((tags.filter fun a => a.index == j).map Tag.count).sum =
      (rows[j]?.map Prod.fst).getD 0)) &&
  tags.all fun a =>
    match rows[a.index]? with
    | none => false
    | some (_,x) => decide (0 < a.count ∧ x.live = true ∧
        2*(x.h : ℤ) + x.r ≤ (a.left : ℤ) + a.right ∧
        (a.left : ℤ) + a.right ≤ x.width)

end Erdos151.Adaptive.Trial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Erdos151.Cap20.Limit
open Role

def terminalSide (L : Profile) (tags : List Tag) (i : Bool) : Profile :=
  ((L.filter fun a => decide (a.2.role = idle)).map fun a =>
    (a.1,⟨d0,⟨0,0,0,0,false⟩,0,0,a.2.d⟩)) ++
  tags.map fun a => (a.count,⟨d1,⟨0,0,0,0,false⟩,0,0,a.degree i⟩)

def withTags (L : Profile) (tags : List Tag) : Profile :=
  (L.filter fun a => decide a.2.graph) ++
    terminalSide L tags false ++ terminalSide L tags true

def jointSide (n : ℕ) (D : ℤ) (P : Profile) : Prop :=
  count P d0 = ((n:ℤ)-70)*D ∧ count P d1 = 43*D ∧
  2 ∣ ws P (fun y => y.d) ∧ 0 ≤ ws P (fun y => y.z n)

def joint (n : ℕ) (D : ℤ) (L : Profile) (tags : List Tag) : Prop :=
  assigned L ∧ feasible n D (withTags L tags) ∧
  attached ((L.filter fun a => decide (a.2.role = stay)).map fun a => (a.1,a.2.x)) tags ∧
  Trial.parity (hostSum L) ∧ initialMax L ∧
  jointSide n D (terminalSide L tags false) ∧ jointSide n D (terminalSide L tags true)

instance (n : ℕ) (D : ℤ) (L : Profile) (tags : List Tag) : Decidable (joint n D L tags) := by
  unfold joint jointSide
  infer_instance

def tags160 : List Tag := [
  ⟨3,0,11,11⟩,
  ⟨9,0,11,12⟩,
  ⟨2,0,14,11⟩,
  ⟨6,0,14,12⟩,
  ⟨4,0,15,12⟩,
  ⟨4,1,11,12⟩,
  ⟨7,2,10,11⟩,
  ⟨5,3,9,11⟩,
  ⟨2,4,10,10⟩,
  ⟨1,4,11,9⟩]

theorem joint160 : joint 160 1 pairs160 tags160 := by decide +kernel

theorem joint_block160 (b : Bid) :
    Scalar.accepts (atOrder 160) b 70 26 (-18) = false :=
  obstruction joint160.2.1 b

#print axioms joint160
#print axioms joint_block160
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Role

def terminalSide (L : Profile) (tags : List Tag) (i : Bool) : Profile :=
  ((L.filter fun a => decide (a.2.role = idle)).map fun a =>
    (a.1,⟨d0,⟨0,0,0,0,false⟩,0,0,a.2.d⟩)) ++
  tags.map fun a => (a.count,⟨d1,⟨0,0,0,0,false⟩,0,0,a.degree i⟩)

def withTags (L : Profile) (tags : List Tag) : Profile :=
  (L.filter fun a => decide a.2.graph) ++
    terminalSide L tags false ++ terminalSide L tags true

def jointSide (n : ℕ) (D : ℤ) (P : Profile) : Prop :=
  count P d0 = ((n:ℤ)-94)*D ∧ count P d1 = 58*D ∧
  2 ∣ ws P (fun y => y.d) ∧ 0 ≤ ws P (fun y => y.z n)

def joint (n : ℕ) (D : ℤ) (L : Profile) (tags : List Tag) : Prop :=
  assigned L ∧ feasible n D (withTags L tags) ∧
  attached ((L.filter fun a => decide (a.2.role = stay)).map fun a => (a.1,a.2.x)) tags ∧
  Trial.parity (hostSum L) ∧ initialMax L ∧
  jointSide n D (terminalSide L tags false) ∧ jointSide n D (terminalSide L tags true)

instance (n : ℕ) (D : ℤ) (L : Profile) (tags : List Tag) : Decidable (joint n D L tags) := by
  unfold joint jointSide
  infer_instance

def tags173 : List Tag := [
  ⟨19,0,13,12⟩,
  ⟨8,1,11,12⟩,
  ⟨6,1,14,15⟩,
  ⟨1,2,11,11⟩,
  ⟨13,3,10,11⟩,
  ⟨9,3,11,10⟩,
  ⟨1,4,10,10⟩,
  ⟨1,4,10,11⟩]

theorem joint173 : joint 173 1 pairs173 tags173 := by decide +kernel

theorem joint_block173 (b : Bid) :
    Scalar.accepts (atOrder 173) b 94 35 (-20) = false :=
  obstruction joint173.2.1 b

#print axioms joint173
#print axioms joint_block173

def tags174 : List Tag := [
  ⟨24,0,13,12⟩,
  ⟨15,1,15,15⟩,
  ⟨10,2,8,7⟩,
  ⟨1,2,10,10⟩,
  ⟨8,2,10,11⟩]

theorem joint174 : joint 174 1 pairs174 tags174 := by decide +kernel

theorem joint_block174 (b : Bid) :
    Scalar.accepts (atOrder 174) b 94 35 (-20) = false :=
  obstruction joint174.2.1 b

#print axioms joint174
#print axioms joint_block174

def tags175 : List Tag := [
  ⟨15,0,12,11⟩,
  ⟨24,0,15,15⟩,
  ⟨1,1,11,12⟩,
  ⟨2,1,12,11⟩,
  ⟨16,2,11,11⟩]

theorem joint175 : joint 175 1 pairs175 tags175 := by decide +kernel

theorem joint_block175 (b : Bid) :
    Scalar.accepts (atOrder 175) b 94 35 (-20) = false :=
  obstruction joint175.2.1 b

#print axioms joint175
#print axioms joint_block175

def tags177 : List Tag := [
  ⟨2,0,14,14⟩,
  ⟨1,0,14,15⟩,
  ⟨1,0,15,14⟩,
  ⟨10,1,13,14⟩,
  ⟨11,1,14,13⟩,
  ⟨14,1,15,15⟩,
  ⟨1,2,12,12⟩,
  ⟨1,3,10,10⟩,
  ⟨9,3,10,11⟩,
  ⟨8,3,11,10⟩]

theorem joint177 : joint 177 1 pairs177 tags177 := by decide +kernel

theorem joint_block177 (b : Bid) :
    Scalar.accepts (atOrder 177) b 94 35 (-20) = false :=
  obstruction joint177.2.1 b

#print axioms joint177
#print axioms joint_block177
end Erdos151.Cap21.Limit
