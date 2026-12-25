import EmitMark
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize
noncomputable def row21 : Rel s21.summand.marked (scaledOut (termsC false)) := by
  let a := (tintedPair ((asX 2).thenIso (falseTint _)) (tintedPair (((turnUnit 2).thenIso (asX _)).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair (((turnUnit 1).thenIso (asX _)).thenIso (falseTint _)) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x1)) (tintedPair (falseTint (invX x1)) (tintedPair (falseTint (invX x3)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x2)) (falseTint one))))))
  let p := Pos [x2,x2,x1]
  let q := Exit.Differential.Plan.Inv [x1,x1,x3,x2]
  exact emitMark s21 1 (by decide) (by decide) 2 5 6 (firstOnly 2 5 6)
    (pack 1 p q a b)
    (simplifyWord false 0 1 (p++q) [0,1,5,4,3,2,1] [0,1,2,3,0,1,4,3,2,1] (by unfold p q; decide)) (emitC false)

noncomputable def row25 : Rel s25.summand.marked (scaledOut (termsA true)) := by
  let a := (tintedPair ((asX 1).thenIso (falseTint _)) (tintedPair ((asX 2).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair ((shiftUnit 3).thenIso (((asX 3).flipSign).thenIso (trueTint _))) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x2)) (tintedPair (trueTint (invX x3)) (tintedPair (trueTint (invX x3)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x2)) (falseTint one))))))
  let p := Pos [x1,x2,x3]
  let q := Exit.Differential.Plan.Inv [x2,x3,x3,x2]
  exact emitMark s25 4 (by decide) (by decide) 1 2 10 (firstOnly 1 2 10)
    (pack 4 p q a b)
    (simplifyWord true 2 4 (p++q) [1,2,1,1] [0,1,2,3,0,1,3,2,1] (by unfold p q; decide)) (emitA true)
end Seven.Reduction.Kernel
