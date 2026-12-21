import order67_lean.master.StrictRank38
import order67_lean.master.Star125

/-! Integer prices for a putative 125-edge witness on 28 vertices.
Every directed incidence is paid for by its reverse. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open scoped Classical

def A : Int := 92517
def B : Int := 100000
def tri : Int := -1671

def lf (l t : Nat) : Int := if 2 ≤ t then (l:Int) else -(l:Int)

def eight (d : Nat) : Int := if d = 10 then 18077 else if d = 11 then 25753 else 33013
def nine (d : Nat) : Int := if d = 10 then 9381 else if d = 11 then 18866 else 24922
def w (d : Nat) : Int := if d = 10 then 1359 else if d = 11 then 3637 else 4337
def v (d : Nat) : Int := if d = 10 then 136 else if d = 11 then 1024 else 898
def bump (d : Nat) : Int := if d = 10 then 432 else if d = 11 then 1069 else 0

def pair (p j h : Nat) : Int :=
  if p = 2 then
    if j = 1 then -1167 else if j = 2 then 8817-53*(h:Int) else 0
  else if p = 3 then
    if j = 1 then 25372 else if j = 2 then 6891+2925*(h:Int) else if j = 3 then 7036 else 0
  else if p = 4 ∧ j = 4 then 5592-1543*(h:Int) else 0

def forward (a b l n h : Nat) : Int :=
  if a = 8 then
    if b = 9 then pair (l+n+h) (n+h) h
    else eight b + tri*((l:Int)+n+h) + w b*n + v b*h +
      (if b = 10 then 501*lf l (n+h) else 0) + bump b*lf l h
  else if a = 9 then
    nine b + tri*((l:Int)+n+h) - w b*l + v b*h + (if b = 10 then 1276*(n:Int) else 0)
  else if a = 10 then (if b = 11 then 1807 else 7386) else 2695

def bill (a b l n h : Nat) : Int :=
  if a = b then 0 else if a < b then forward a b l n h else -forward b a l n h

noncomputable def rate (Q : Host) (x y : V) : Int :=
  bill (degree Q x) (degree Q y) (joint Q x y (fun i => degree Q i = 8))
    (joint Q x y (fun i => degree Q i = 9)) (joint Q x y (fun i => 10 ≤ degree Q i))

def bigCost (d a b n10 n11 n12 : Nat) (near : Int) : Int :=
  (a:Int)*eight d + (b:Int)*nine d -
    ((n10:Int)*bill d 10 0 0 0 + (n11:Int)*bill d 11 0 0 0 + (n12:Int)*bill d 12 0 0 0) +
    (v d-tri)*near + tri*3*d +
    (if d = 10 then 1276*2*((b*b/4 : Nat):Int) else 0) +
    2*(a:Int)*((if d = 10 ∧ 4 ≤ d-a then 501 else 0) +
      (if 4 ≤ d-a-b then bump d else 0))

noncomputable def counts (Q : Host) (x : V) (d : Nat) : Nat :=
  count (fun y => Q.adj x y ∧ degree Q y = d)

noncomputable def near (Q : Host) (x : V) : Int :=
  neighbours Q (fun y => keep (10 ≤ degree Q y) (joint Q x y (fun _ => True) : Int)) x

end Erdos151.Order67.Master.Price125
