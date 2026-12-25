import Close
import Conjugate
namespace Seven.Exit
open Wiring Diagram
-- An ordinary diagram for D, or a diagram at its actual cutoff index for S.
def valid (a : Nat) (r t : Int) : Prop :=
  (a=8 ∧ t=0) ∨ (20 ≤ a ∧ a ≤ 22 ∧ t%7+20=a ∧ gamma r t)
def bit (a : Nat) (t : Int) := if a=8 then false else decide (0 ≤ t)
def tag (r u : Nat) := if u<2 then 20 else if u=2 then 8 else if u=3 then 19+r else 20+r
def slot (j : Int) (q : Fin 3) : Nat :=
  if q.val=2 then 2 else if j%7=0 then q.val else if q.val=1 then 3 else 4
def idx (j : Int) (q : Fin 3) :=
  if q.val=1 then (if j%7=0 then -j else j-1) else j
def side (u : Nat) : Fin 3 := if u=1 ∨ u=3 then 1 else if u=2 then 2 else 0
def label (u : Nat) (t : Int) := if u=1 then -t else if u=3 then t+1 else t
abbrev allowed (r u : Nat) := u < 4 ∨ (r ≠ 3 ∧ u=4)
def rev (u : Nat) (r : Int) := if u=1 then -r else r

variable {i : Fin 7} (lo : 1 ≤ i.val) (hi : i.val ≤ 3)
include lo hi

theorem encode (r j : Int) (q : Fin 3) (a : selected i j)
    (b : member r j q) (e : ¬ (q.val=0 ∧ j%7=3)) :
    let u := slot j q
    let t := idx j q
    allowed i.val u ∧ valid (tag i.val u) (rev u r) t ∧
    side u = q ∧ label u t = j ∧
    xor (decide (u≠4)) (bit (tag i.val u) t) =
      (if (j%7).toNat=0 then primaryBit j q else !(primaryBit j q)) := by
  unfold selected at a
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;>
    by_cases h : j%7=0 <;>
    simp [slot,idx,h,allowed,valid,tag,rev,side,label,bit,primaryBit,member,gamma] at b e ⊢ <;>
    (repeat first | omega | split | apply And.intro | apply Bool.eq_iff_iff.mpr; simp <;> omega)

theorem decode (u : Nat) (r t : Int) (a : allowed i.val u)
    (b : valid (tag i.val u) r t) :
    let j := label u t
    let q := side u
    selected i j ∧ member (rev u r) j q ∧ ¬ (q.val=0 ∧ j%7=3) ∧
    slot j q=u ∧ idx j q=t := by
  unfold allowed at a
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [valid,tag,gamma,selected,member,rev,slot,idx,label,side] at * <;>
    (repeat first | omega | split)

theorem tags (u : Fin (boundary i.val).length) :
    allowed i.val u.val ∧
    (boundary i.val).get u = (decide (u.val≠4),tag i.val u.val,0,0) := by
  generalize i.val = r at *
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl <;>
    revert u <;> decide

theorem inRange (u : Nat) (a : allowed i.val u) : u < (boundary i.val).length := by
  unfold allowed at a
  by_cases h : i.val=3 <;> simp [boundary,h] <;> omega
end Seven.Exit
