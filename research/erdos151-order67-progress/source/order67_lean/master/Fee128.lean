import order67_lean.master.Path128

/-! Edge transfers at order 29 and excess at most 24. Only
eight–nine incidences depend on the common-neighbour counts. -/
namespace Erdos151.Order67.Master.Price128
open Reduction Exterior41 PathRank

def pair (p h : Nat) : Int :=
  if p = 2 ∧ h = 2 then 8 else
  if p = 3 then (if h = 1 then 10 else if h = 2 then 8 else if h = 3 then 7 else 0) else
  if p = 4 ∧ h = 4 then 3 else 0

def bill (a b p h : Nat) : Int :=
  if a = 8 then
    if b = 9 then pair p h else if b = 10 then 10 else if b = 11 then 13 else if b = 12 then 18 else 0
  else if a = 9 then
    if b = 8 then -pair p h else if b = 10 then 2 else if b = 11 then 12 else if b = 12 then 13 else 0
  else if a = 10 then
    if b = 8 then -10 else if b = 9 then -2 else if b = 11 ∨ b = 12 then 2 else 0
  else if a = 11 then
    if b = 8 then -13 else if b = 9 then -12 else if b = 10 then -2 else 0
  else if a = 12 then
    if b = 8 then -18 else if b = 9 then -13 else if b = 10 then -2 else 0
  else 0

noncomputable def rate (Q : Host) (x y : V) : Int :=
  bill (degree Q x) (degree Q y) (joint Q x y (fun _ => True)) (joint Q x y (fun z => degree Q z ≠ 8))

end Erdos151.Order67.Master.Price128
