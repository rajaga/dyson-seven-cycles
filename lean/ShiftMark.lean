import Dot
import Actual
namespace Seven.Gaussian
open Packet Shift
-- Move a mark without changing its ordinal.
def carry {a b : Int} (h : a=b) (k : Fin a.natAbs) : Fin b.natAbs :=
  ⟨k.val,by rw [← h]; exact k.isLt⟩
theorem carryHEq {a b : Int} (e : a=b) (k : Fin a.natAbs) :
    HEq (carry e k) k := by subst b; rfl

abbrev shiftBoard (i : Int) :=
  plus (plus (normalized (i+7)).marked (normalized i).marked) (neg (passive (normalized i)))

def toZero (i : Int) : (shiftBoard i).Obj → (DerivZero (normalized (i+7))).Obj
  | .inl (.inl ⟨j,k⟩) => .inl ⟨(false,j),k⟩
  | .inl (.inr ⟨j,k⟩) => .inl ⟨(true,j-1),carry (Int.sub_add_cancel j 1).symm k⟩
  | .inr j => .inr (j-1)

def ofZero (i : Int) : (DerivZero (normalized (i+7))).Obj → (shiftBoard i).Obj
  | .inl ⟨(false,j),k⟩ => .inl (.inl ⟨j,k⟩)
  | .inl ⟨(true,j),k⟩ => .inl (.inr ⟨j+1,k⟩)
  | .inr j => .inr (j+1)

theorem fromShift (i : Int) (x : (shiftBoard i).Obj) : ofZero i (toZero i x) = x := by
  rcases x with (⟨j,k⟩|⟨j,k⟩)|j
  · rfl
  · apply congrArg Sum.inl; apply congrArg Sum.inr
    exact Sigma.ext (Int.sub_add_cancel j 1) (carryHEq (Int.sub_add_cancel j 1).symm k)
  · exact congrArg Sum.inr (Int.sub_add_cancel j 1)

theorem backShift (i : Int) (x : (DerivZero (normalized (i+7))).Obj) :
    toZero i (ofZero i x) = x := by
  rcases x with ⟨⟨_|_,j⟩,k⟩|j
  · rfl
  · apply congrArg Sum.inl
    exact Sigma.ext (Prod.ext rfl (Int.add_sub_cancel j 1)) (carryHEq (Int.sub_add_cancel (j+1) 1).symm k)
  · exact congrArg Sum.inr (Int.add_sub_cancel j 1)

theorem translatedColor (j : Int) : color (j-1) = !(color j) := by
  unfold color; apply Bool.eq_iff_iff.mpr; simp; omega

theorem translatedCost (i j : Int) : G (i+7) (j-1) = G i j := by unfold G; grind

noncomputable def shiftDerivative (i : Int) : (shiftBoard i).Cancel := by
  apply pullCancel (p:=shiftBoard i) (markedZero (normalized (i+7)))
    (toZero i) (ofZero i) (fromShift i) (backShift i)
  · rintro ((⟨j,k⟩|⟨j,k⟩)|j)
    · change xor (color j) (decide (j<0)) = xor (xor (color j) false) (decide (j<0))
      cases color j <;> rfl
    · change xor (color j) (decide (j<0)) =
        xor (xor (color (j-1)) true) (decide (j-1+1 < 0))
      rw [translatedColor,Int.sub_add_cancel]; cases color j <;> rfl
    · exact (translatedColor _).symm
  · rintro ((⟨j,k⟩|⟨j,k⟩)|j)
    · rfl
    · exact (translatedCost i j).symm
    · exact (translatedCost i j).symm
  · rintro ((x|x)|x) <;> rfl
end Seven.Gaussian
