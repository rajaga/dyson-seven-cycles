import GapEnd
namespace Seven.Reduction
open Packet Shift Four
abbrev belowZero (k : Nat) : Packet where
  Obj := Rays.Low k
  sign _ := false
  wt x := 2*x.val.2.size
  ch x := -((x.val.1:Int)+1)
abbrev nonneg (k : Nat) : Packet where
  Obj := Nat × Four.Series k
  sign x := color x.2.val.1
  wt x := Four.base x.1 x.2
  ch x := x.1
abbrev input (k : Nat) := ProductJ.series.times (((belowZero k).plus (nonneg k)).times inverseEuler)

def separate (k b : Nat) : (input k).Obj → (before k b).Obj
  | (j,.inl x,z) => .inl ((j,.inl x),z)
  | (j,.inr (v,⟨(n,p),h⟩),z) =>
    if e : n ≤ b then .inr ⟨⟨n,by omega⟩,j,v,⟨p,h⟩,z⟩
    else .inl ((j,.inr ⟨(n,v,p),by omega,h⟩),z)
def unify (k b : Nat) : (before k b).Obj → (input k).Obj
  | .inl ((j,.inl x),z) => (j,.inl x,z)
  | .inl ((j,.inr ⟨(n,v,p),_,h⟩),z) => (j,.inr (v,⟨(n,p),h⟩),z)
  | .inr ⟨n,j,v,⟨p,h⟩,z⟩ => (j,.inr (v,⟨(n.val,p),h⟩),z)

def splitIso (k b : Nat) : Iso (before k b) (input k) where
  f := unify k b
  g := separate k b
  gf := by
    rintro (⟨⟨j,x|⟨⟨n,v,p⟩,t,h⟩⟩,z⟩|⟨n,j,v,⟨p,h⟩,z⟩)
    · rfl
    · simp [unify,separate,show ¬n≤b by omega]
    · simp [unify,separate,show n.val≤b by omega]
  fg := by
    rintro ⟨j,x|⟨v,⟨⟨n,p⟩,h⟩⟩,z⟩
    · rfl
    · rw [separate]; split <;> rfl
  color := by
    rintro (⟨⟨j,x|x⟩,z⟩|⟨n,j,v,p,z⟩)
    · change xor (xor (color j) false) false = xor (color j) (xor false false)
      exact Bool.xor_assoc _ _ _
    · exact Bool.xor_assoc _ _ _
    · change xor (color j) (color n.val) = xor (color j) (xor (color n.val) false)
      simp
  cost := by
    rintro (⟨⟨j,x|x⟩,z⟩|⟨n,j,v,p,z⟩)
    · exact (lowOriginal k b j x z).trans (Int.add_assoc _ _ _)
    · rw [show (before k b).wt (.inl ((j,.inr x),z)) =
        7*tri j+2*x.val.2.2.size+Shift.term k x.val.2.1 x.val.1+inverseEuler.wt z from highOriginal k b j x z]
      change _ = 7*tri j+(2*(x.val.2.2.size:Int)+Shift.term k x.val.2.1 x.val.1+inverseEuler.wt z)
      omega
    · rfl
  deg := by
    rintro (⟨⟨j,x|x⟩,z⟩|⟨n,j,v,p,z⟩)
    · change j+ -((x.val.1:Int)+1)=j+(-((x.val.1:Int)+1)+0)
      rw [Int.add_zero]
    · change j+(x.val.2.1:Int)=j+((x.val.2.1:Int)+0)
      rw [Int.add_zero]
    · change j+(v:Int)=j+((v:Int)+0)
      rw [Int.add_zero]
noncomputable def inputRel (k b : Nat) : Rel (input k) (original k b) :=
  Iso.transport (splitIso k b).rev (Iso.idIso _) (reduceGaps k b)
end Seven.Reduction
