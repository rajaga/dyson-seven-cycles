import Bounded
namespace Seven.Reduction
open Bit Shift
def rayCharge {k b : Nat} (x : (Rays.node k b).Obj) : Int :=
  x.1 + (match x.2 with
    | .inl lo => -((lo.val.1:Int)+1)
    | .inr hi => (hi.val.2.1:Int))

def gapCharge {k n b : Nat} (x : (atGap k n b).Obj) : Int :=
  (x.1.s.n:Int) - x.2.2.1.n

def index (k b : Nat) : (reduced k b).Obj → Int
  | .inl (.inl x) => rayCharge x.1
  | .inl (.inr x) => gapCharge (k:=k) (n:=x.1.val) (b:=b) x.2
  | .inr x => gapCharge (k:=k) (n:=b) (b:=b) (ungroup x)

abbrev original (k b : Nat) : Packet :=
  {reduced k b with
    ch := index k b
    wt := fun x => (reduced k b).wt x+14*b*index k b x}

theorem lowOriginal (k b : Nat) (j : Int) (x : Rays.Low k) (z : inverseEuler.Obj) :
    (original k b).wt (.inl (.inl ((j,.inl x),z))) =
      7*tri j+2*x.val.2.size+inverseEuler.wt z := by
  change Evaluation.jc b j+Rays.lowCost k b x+inverseEuler.wt z+
    14*b*(j+ -((x.val.1:Int)+1)) = _
  unfold Evaluation.jc Rays.lowCost
  grind

theorem highOriginal (k b : Nat) (j : Int) (x : Rays.High k b) (z : inverseEuler.Obj) :
    (original k b).wt (.inl (.inl ((j,.inr x),z))) =
      7*tri j+2*x.val.2.2.size+Shift.term k x.val.2.1 x.val.1+inverseEuler.wt z := by
  change Evaluation.jc b j+Rays.highCost k b x+inverseEuler.wt z+
    14*b*(j+(x.val.2.1:Int)) = _
  unfold Evaluation.jc Rays.highCost Shift.term
  grind

theorem deletedOriginal (k n b : Nat) (x : (atGap k n b).Obj) :
    (atGap k n b).wt x+14*b*gapCharge (k:=k) (n:=n) (b:=b) x =
      ((packet n).times (extra k n)).wt (.inr x.1,x.2) := by
  have h := gapWeight k n b x.1 x.2
  change ((packet n).times (extra k n)).wt (.inr x.1,x.2) -
    14*b*((x.1.s.n:Int)+ -(x.2.2.1.n:Int)) = (atGap k n b).wt x at h
  unfold gapCharge
  grind

theorem originalSlice (k b : Nat) (hk : k ≤ 2) (w l : Int) :
    Listed {x : (original k b).Obj // (original k b).wt x = w ∧ (original k b).ch x = l} := by
  apply ((reducedProper k b hk).slice (w-14*b*l)).emb (fun x => ⟨x.val,by
    obtain ⟨h,t⟩ := x.property
    change (reduced k b).wt x.val+14*b*index k b x.val = w at h
    change index k b x.val = l at t
    rw [t] at h
    omega⟩)
  intro x y e; have u := congrArg Subtype.val e; exact Subtype.ext u
end Seven.Reduction
