import DropZero
import ShiftMark
namespace Seven.Exit.Differential
open Packet Gaussian Shift
theorem reflColor (j : Int) : color (1-j) = !(color j) := by
  unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
theorem reflCost (i j : Int) : G i (1-j) = G (-i) j := by
  unfold G; grind
theorem revInt (x : Int) : 1-(1-x)=x := by omega
def reflection (i : Int) : Iso (U (-i)) (U i).neg where
  f j := 1-j
  g j := 1-j
  gf j := revInt j
  fg j := revInt j
  color j := by change color j= !(color (1-j)); rw [reflColor,Bool.not_not]
  cost j := (reflCost i j).symm
  deg _ := rfl

abbrev pair (i : Int) := factors (J i) (J (-i))
abbrev square (i : Int) := (U i).times (U i)
abbrev diff (i : Int) := (pair i).plus (square i)
abbrev rhs (i : Int) := (shiftBoard (-i)).times (U i)
def route (i : Int) : (diff i).Obj → (rhs i).Obj
  | .inl (.inl (d,j)) => (.inl (.inl (mirrorDot d)),1-j)
  | .inl (.inr (j,d)) => (.inl (.inr d),j)
  | .inr (k,j) => (.inr (1-k),j)
def undo (i : Int) : (rhs i).Obj → (diff i).Obj
  | (.inl (.inl d),j) => .inl (.inl (mirrorDot d,1-j))
  | (.inl (.inr d),j) => .inl (.inr (j,d))
  | (.inr k,j) => .inr (1-k,j)

def paired (i : Int) : Iso (diff i) (rhs i) where
  f := route i
  g := undo i
  gf := by rintro ((⟨d,j⟩|⟨j,d⟩)|⟨k,j⟩) <;> simp [route,undo,mirrorBack,revInt]
  fg := by rintro ⟨(d|d)|k,j⟩ <;> simp [route,undo,mirrorBack,revInt]
  color := by
    rintro ((⟨d,j⟩|⟨j,d⟩)|⟨k,j⟩)
    · change xor ((D i).sign d) (color j) =
        xor ((D (-i+7)).sign (mirrorDot d)) (color (1-j))
      rw [reflColor,dotSign i (-i+7) d]
      cases (D i).sign d <;> cases color j <;> rfl
    · exact Bool.xor_comm _ _
    · change xor (color k) (color j) = xor (!(color (1-k))) (color j)
      rw [reflColor,Bool.not_not]
  cost := by
    rintro ((⟨d,j⟩|⟨j,d⟩)|⟨k,j⟩)
    · change G i d.1 + G (-i) j = G (-i+7) (-d.1)+G i (1-j)
      rw [show -i+7=7-i by omega,dotCost,reflCost]
    · exact Int.add_comm _ _
    · change G i k+G i j=G (-i) (1-k)+G i j
      rw [Gaussian.reflect]
  deg := by rintro ((x|x)|x) <;> rfl

noncomputable def opposite (i : Int) : Cancel (diff i) :=
  (paired i).pull (spectator (shiftDerivative (-i)) (U i))
def twice (p : Packet) : Iso p.neg.neg p := by
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => Bool.not_not _,fun _ => rfl,fun _ => rfl⟩
noncomputable def oppRel (i : Int) : Rel (pair i) (square i).neg :=
  ((Iso.idIso (pair i)).join (twice (square i))).pull (opposite i)
end Seven.Exit.Differential
