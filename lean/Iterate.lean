import Convolution
namespace Seven.Four
open Packet
def foldCost (k : Nat) (L d : Int) := 14*(d*(11+k+7*L)+14*d*(d-1))

theorem foldNext (k : Nat) (L d : Int) :
    foldCost k L (d+1) = foldCost k L d + debt k (L+4*d) := by
  unfold foldCost debt; grind

variable {k : Nat} {L M N x y z : Int}
noncomputable def composeW (r : Rel (W k L x) (W k M y)) (s : Rel (W k M y) (W k N z)) :
    Rel (W k L x) (W k N z) :=
  gather _ (by rintro (p|p) <;> rfl) (fun w => rejoin w 0
    (Match.chain (endpoints r w 0) (endpoints s w 0)
      (listedSlot (finiteW _ _ _) w 0) (listedSlot (finiteW _ _ _) w 0)
      (listedSlot (finiteW _ _ _) w 0)))

def offsetW (r : Rel (W k L x) (W k M y)) (b : Int) :
    Rel (W k L (x+b)) (W k M (y+b)) := by
  let A := plus (W k L x) (neg (W k M y))
  let B := plus (W k L (x+b)) (neg (W k M (y+b)))
  have eq (p : A.Obj) : B.wt p = A.wt p + b := by
    rcases p with p|p <;> exact (Int.add_assoc _ _ _).symm
  exact {
    mate := r.mate
    back := r.back
    flip := r.flip
    weight := fun p => (eq _).trans ((congrArg (fun a => a+b) (r.weight p)).trans (eq _).symm)
    charge := r.charge }

def sameW (k : Nat) (L x : Int) : Rel (W k L x) (W k L x) where
  mate := Sum.swap
  back := by intro a; cases a <;> rfl
  flip := by
    intro a
    cases a with
    | inl _ => rfl
    | inr _ => exact (Bool.not_not _).symm
  weight := by intro a; cases a <;> rfl
  charge := by intro a; cases a <;> rfl

noncomputable def forwardW (k : Nat) (hk : k ≤ 2) (L : Int) (n : Nat) :
    Rel (W k L (foldCost k L n)) (W k (L+4*n) 0) := by
  induction n with
  | zero =>
    rw [show foldCost k L (0:Nat) = 0 by simp [foldCost],
        show L+4*((0:Nat):Int)=L by simp]
    exact sameW _ _ _
  | succ n ih =>
    let r := offsetW ih (debt k (L+4*n))
    rw [Int.natCast_succ,foldNext,show L+4*((n:Int)+1)=L+4*n+4 by omega]
    apply composeW r
    rw [Int.zero_add]
    exact shiftFour k hk _

noncomputable def iterateW (k : Nat) (hk : k ≤ 2) (L d : Int) :
    Rel (W k L (foldCost k L d)) (W k (L+4*d) 0) := by
  by_cases h : 0 ≤ d
  · have e : (d.toNat:Int) = d := by omega
    have r := forwardW k hk L d.toNat
    rw [e] at r
    exact r
  · have e : ((-d).toNat:Int) = -d := by omega
    have r := forwardW k hk (L+4*d) (-d).toNat
    rw [e,show L+4*d+4*(-d)=L by omega] at r
    have t := offsetW (swapRel r) (foldCost k L d)
    rw [Int.zero_add, show foldCost k (L+4*d) (-d)+foldCost k L d=0 by
      unfold foldCost; grind] at t
    exact t
end Seven.Four
