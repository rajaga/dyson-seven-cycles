import Minus
namespace Seven.Four
open Shift Packet Gaussian

def bilateralCost (a : Int) (x : Int × Rows) := 2*(x.2.size:Int)+pent x.1+2*a*x.1
abbrev Whole (a : Int) := {x : Int × Rows // bilateralCost a x % 14 = 10}
abbrev allTerms (a d : Int) : Packet where
  Obj := Whole a
  sign x := color x.val.1
  wt x := d+bilateralCost a x.val
  ch _ := 0

variable {a d : Int}

def reflectTerm (t : Int) (h : 2*a+1 = 3*t) (x : Whole a) : Whole a :=
  ⟨(-x.val.1-t,x.val.2),by
    have e := (bilateralReflect a t x.val.1 h).1
    have q := x.property
    dsimp only [bilateralCost] at q ⊢
    omega⟩

def reflectAll (a d t : Int) (h : 2*a+1 = 3*t) : (allTerms a d).Cancel where
  mate := reflectTerm t h
  back x := by
    apply Subtype.ext
    change (-(-x.val.1-t)-t,x.val.2) = x.val
    rw [show -(-x.val.1-t)-t=x.val.1 by omega]
  flip x := (bilateralReflect a t x.val.1 h).2
  weight x := by
    have e := (bilateralReflect a t x.val.1 h).1
    dsimp only [reflectTerm,allTerms,bilateralCost]
    omega
  charge _ := rfl

variable {k m : Nat} {v : Int}

theorem natSection (a : (k:Int)+7*v = -(m:Int)) (n : Nat) (p : Rows) :
    bilateralCost (-(m:Int)) (Int.ofNat n,p)%14=10 ↔
    (2*(p.size:Int)+pent n+2*k*n)%14=10 := by
  rw [← a]
  change (2*(p.size:Int)+pent n+2*((k:Int)+7*v)*n)%14=10 ↔ _
  rw [show 2*(p.size:Int)+pent n+2*((k:Int)+7*v)*n =
    2*(p.size:Int)+pent n+2*k*n+14*(v*n) by grind]
  omega

theorem negPrice (m n : Nat) (p : Rows) :
    bilateralCost (-(m:Int)) (Int.negSucc n,p) =
      2*((p.size:Int)+Rows.shift (m+2) n+m+1) := by
  have h := Rows.negShift m n
  have r : Int.negSucc n = -(n:Int)-1 := by omega
  rw [r]
  dsimp only [bilateralCost,pent] at *
  grind

theorem negSection (m n : Nat) (p : Rows) :
    bilateralCost (-(m:Int)) (Int.negSucc n,p)%14=10 ↔
    (p.size+Rows.shift (m+2) n+m+1)%7=5 := by rw [negPrice]; omega

def separate (a : (k:Int)+7*v = -(m:Int)) (d : Int)
    (c : (allTerms (-(m:Int)) d).Cancel) :
    Rel (S k v d) (reflectedTail m d) := by
  let X := plus (S k v d) (neg (reflectedTail m d))
  let f : X.Obj → Whole (-(m:Int))
    | .inl x => ⟨(Int.ofNat x.val.1,x.val.2),(natSection a _ _).mpr x.property⟩
    | .inr x => ⟨(Int.negSucc x.val.1,x.val.2),(negSection _ _ _).mpr x.property⟩
  let g : Whole (-(m:Int)) → X.Obj
    | ⟨(.ofNat n,p),h⟩ => .inl ⟨(n,p),(natSection a _ _).mp h⟩
    | ⟨(.negSucc n,p),h⟩ => .inr ⟨(n,p),(negSection _ _ _).mp h⟩
  apply pullCancel (p:=X) c f g
  · intro x; cases x <;> rfl
  · rintro ⟨⟨n|n,p⟩,h⟩ <;> rfl
  · rintro (x|x)
    · rfl
    · change (!(decide (x.val.1%2=1))) = color (Int.negSucc x.val.1)
      unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
  · rintro (x|x)
    · change d+base v x = d+(2*(x.val.2.size:Int)+pent x.val.1+2*(-(m:Int))*x.val.1)
      rw [← a]; unfold base Shift.term; grind
    · change d+2*((x.val.2.size:Int)+Rows.shift (m+2) x.val.1+m+1) =
        d+bilateralCost (-(m:Int)) (Int.negSucc x.val.1,x.val.2)
      rw [negPrice]
  · intro x; cases x <;> rfl

noncomputable def finishNegative (hm : 1 ≤ m) (a : (k:Int)+7*v = -(m:Int)) (d w : Int)
    (c : (allTerms (-(m:Int)) d).Cancel) :
    Match.Bound (tone (S k v d) w 0) (tone (U k v d) w 0) :=
  Match.chain (endpoints (separate a d c) w 0) (endpoints (negativeRel hm a d) w 0)
    (listedSlot (finiteS k v d) w 0) (listedSlot (finiteMinus m d) w 0)
    (listedSlot (finiteU k v d) w 0)
end Seven.Four
