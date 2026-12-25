import SignedRow0
import SignedRow1
import SignedRow2
import LogZero
import GammaRead
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize
open Mark
def fourDots (p q r u : Packet) :
    Iso (p.plus (q.plus (r.plus u))).marked
      (p.marked.plus (q.marked.plus (r.marked.plus u.marked))) :=
  (Mark.distribute _ _).rev.thenIso ((idIso _).join
    ((Mark.distribute _ _).rev.thenIso ((idIso _).join (Mark.distribute _ _).rev)))

noncomputable def conclude {k : Nat} (hk : k ≤ 2) {p q : Packet}
    (m : Rel (Wfold k) p) (r : Rel p.marked q) (hp : Proper p.marked.wt) (hq : Proper q.wt) :
    Cancel ((threshold k).marked.neg.plus q) := by
  let a := through (swapRel (leftSide k hk)) (derive m) (thFinite k)
    (markedProper (p:=Wfold k) (foldFinite k hk)) hp
  exact (Readout.swapPlus _ _).pull (swapRel (through a r (thFinite k) hp hq))

abbrev result0 := dots0.plus ((scaledOut (termsB false)).plus (scaledOut (termsA true)))
noncomputable def right0 : Rel rhs0.marked result0 :=
  transport (fourDots _ _ _ _) (idIso _) (parallelRel row00 (parallelRel row01 (addCancelled loss02 row03)))
theorem finiteR0 : Proper rhs0.marked.wt :=
  (fourDots s00.summand s01.summand s02.summand s03.summand).finite
    ((sumFinite s00).union ((sumFinite s01).union ((sumFinite s02).union (sumFinite s03))))
theorem finiteResult0 : Proper result0.wt :=
  ((markedDFinite x1).union ((markedDFinite x2).union ((markedDFinite x3).union (markedDFinite x2)))).union
    ((scaledFinite (termsB false)).union (scaledFinite (termsA true)))
noncomputable def close0 : Cancel ((threshold 0).marked.neg.plus result0) :=
  conclude (by decide) interpolate0 right0 finiteR0 finiteResult0

abbrev result1 := dots1.plus ((scaledOut (termsB false)).plus (scaledOut (termsC true)))
noncomputable def right1 : Rel rhs1.marked result1 :=
  transport (fourDots _ _ _ _) (idIso _) (parallelRel row10 (addCancelled loss11 (parallelRel row12 row13)))
theorem finiteR1 : Proper rhs1.marked.wt :=
  (fourDots s10.summand s11.summand s12.summand s13.summand).finite
    ((sumFinite s10).union ((sumFinite s11).union ((sumFinite s12).union (sumFinite s13))))
theorem finiteResult1 : Proper result1.wt :=
  ((markedDFinite x1).union ((markedDFinite x2).union ((markedDFinite x3).union (markedDFinite x1)))).union
    ((scaledFinite (termsB false)).union (scaledFinite (termsC true)))
noncomputable def close1 : Cancel ((threshold 1).marked.neg.plus result1) :=
  conclude (by decide) interpolate1 right1 finiteR1 finiteResult1

abbrev result2 := dots2.plus ((scaledOut (termsC false)).plus (scaledOut (termsA true)))
noncomputable def right2 : Rel rhs2.marked result2 :=
  transport (fourDots _ _ _ _) (idIso _) (parallelRel row20 (parallelRel row21 (addCancelled loss22 row25)))
theorem finiteR2 : Proper rhs2.marked.wt :=
  (fourDots s20.summand s21.summand s22.summand s25.summand).finite
    ((sumFinite s20).union ((sumFinite s21).union ((sumFinite s22).union (sumFinite s25))))
theorem finiteResult2 : Proper result2.wt :=
  ((markedDFinite x1).union ((markedDFinite x2).union ((markedDFinite x2).union (markedDFinite x2)))).union
    ((scaledFinite (termsC false)).union (scaledFinite (termsA true)))
noncomputable def close2 : Cancel ((threshold 2).marked.neg.plus result2) :=
  conclude (by decide) interpolate2 right2 finiteR2 finiteResult2
end Seven.Reduction.Kernel
