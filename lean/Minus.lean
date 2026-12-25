import Actual
import Negative
namespace Seven.Four
open Reduction Packet Gaussian
abbrev Before (m : Nat) := {x : End (m+2) // (Rows.cost (m+2) x + m+1)%7 = 5}
abbrev priorPacket (m : Nat) (d : Int) : Packet where
  Obj := Before m
  sign x := sgn (m+2) x.val
  wt x := d+2*((Rows.cost (m+2) x.val:Int)+m+1)
  ch _ := 0

noncomputable def turnBefore (m : Nat) (d : Int) : (priorPacket m d).Cancel where
  mate x := ⟨Rows.route _ x.val,by rw [Rows.costEq]; exact x.property⟩
  back x := Subtype.ext (Rows.routeBack _ _)
  flip x := parity _ _
  weight x := congrArg (fun n : Nat => d+2*((n:Int)+m+1)) (Rows.costEq _ _)
  charge _ := rfl

abbrev Minus (m : Nat) := {x : Nat × Rows // (x.2.size+Rows.shift (m+2) x.1+m+1)%7=5}
abbrev reflectedTail (m : Nat) (d : Int) : Packet where
  Obj := Minus m
  sign x := decide (x.val.1%2=1)
  wt x := d+2*((x.val.2.size:Int)+Rows.shift (m+2) x.val.1+m+1)
  ch _ := 0

variable {m k : Nat} {v : Int}
theorem price (x : Minus m) (d : Int) :
    let n : Int := -(x.val.1:Int)-1
    (reflectedTail m d).wt x =
      d+2*x.val.2.size+Shift.pent n-2*m*n := by
  have h := Rows.negShift m x.val.1
  dsimp only [reflectedTail,Shift.pent] at *
  omega

theorem finiteMinus (m : Nat) (d : Int) : Proper (reflectedTail m d).wt := by
  have hp : Proper (fun i : Nat => (i:Int)) := ⟨⟨0,fun _ => by simp⟩,Rays.intBox⟩
  apply smaller (hp.add ordinaryProper) (fun x => x.val) (fun _ _ e => Subtype.ext e) (-d)
  intro x
  have h := Rows.formula (m+2) x.val.1
  change (x.val.1:Int)+x.val.2.size ≤ d+2*((x.val.2.size:Int)+Rows.shift (m+2) x.val.1+m+1)+ -d
  have ht := Nat.mul_le_mul_left x.val.1 (show 1 ≤ 3*x.val.1+1 by omega)
  simp only [Nat.mul_one] at ht
  omega

noncomputable def downCut (a : (k:Int)+7*v = -(m:Int)) (p : Cutoff k v) : Rows.Below m :=
  ⟨p.val,by rw [← a]; exact p.property.2⟩
noncomputable def upCut (a : (k:Int)+7*v = -(m:Int)) (x : Rows.Low (m+2))
    (h : (x.val.size+m+1)%7=5) : Cutoff k v :=
  ⟨(Rows.raiseNeg m x).val,by
    constructor
    · rw [Rows.negWeight]; exact h
    · rw [a]; exact (Rows.raiseNeg m x).property⟩

noncomputable def negativeRel (hm : 1 ≤ m) (a : (k:Int)+7*v = -(m:Int)) (d : Int) :
    Rel (reflectedTail m d) (U k v d) := by
  let z := Rows.negative m hm
  let X := plus (reflectedTail m d) (neg (U k v d))
  have h (p : Cutoff k v) :
      (z.f (downCut a p)).val.size+m+1 = p.val.size := by
    rw [← Rows.negWeight]
    exact congrArg (fun t => t.val.size) (z.gf (downCut a p))
  let f : X.Obj → Before m
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr p => ⟨.inr (z.f (downCut a p)),by
        change ((z.f (downCut a p)).val.size+m+1)%7=5
        rw [h]; exact p.property.1⟩
  let g : Before m → X.Obj
    | ⟨.inl x,t⟩ => .inl ⟨x,t⟩
    | ⟨.inr p,t⟩ => .inr (upCut a p t)
  apply pullCancel (p:=X) (turnBefore m d) f g
  · rintro (x|p)
    · rfl
    · apply congrArg Sum.inr
      have q := congrArg Subtype.val (z.gf (downCut a p))
      exact Subtype.ext q
  · rintro ⟨x|p,t⟩
    · rfl
    · apply Subtype.ext
      exact congrArg Sum.inr (z.fg p)
  · intro x; cases x <;> rfl
  · rintro (x|p)
    · change d+2*((x.val.2.size:Int)+Rows.shift (m+2) x.val.1+m+1) =
        d+2*((↑(x.val.2.size+Rows.shift (m+2) x.val.1):Int)+m+1)
      rw [Int.natCast_add]
    · change d+2*(p.val.size:Int) = d+2*(((z.f (downCut a p)).val.size:Int)+m+1)
      have := h p; omega
  · intro x; cases x <;> rfl
end Seven.Four
