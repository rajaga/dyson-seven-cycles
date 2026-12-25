import EmitMark
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize
noncomputable def row01 : Rel s01.summand.marked (scaledOut (termsB false)) := by
  let a := (tintedPair ((asX 2).thenIso (falseTint _)) (tintedPair ((asX 3).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair (((turnUnit 1).thenIso (asX _)).thenIso (falseTint _)) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x1)) (tintedPair (falseTint (invX x1)) (tintedPair (falseTint (invX x2)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x2)) (falseTint one))))))
  let p := Pos [x2,x3,x1]
  let q := Exit.Differential.Plan.Inv [x1,x1,x2,x2]
  exact emitMark s01 3 (by decide) (by decide) 2 3 6 (firstOnly 2 3 6)
    (pack 3 p q a b)
    (simplifyWord false 1 3 (p++q) [0,1,4,3,2,1] [0,1,2,3,0,1,2,0,3,2,1] (by unfold p q; decide)) (emitB false)

noncomputable def row03 : Rel s03.summand.marked (scaledOut (termsA true)) := by
  let a := (tintedPair ((asX 1).thenIso (falseTint _)) (tintedPair ((asX 2).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair ((shiftUnit 1).thenIso (((asX 1).flipSign).thenIso (trueTint _))) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x3)) (tintedPair (trueTint (invX x2)) (tintedPair (trueTint (invX x1)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x2)) (falseTint one))))))
  let p := Pos [x1,x2,x1]
  let q := Exit.Differential.Plan.Inv [x3,x2,x1,x2]
  exact emitMark s03 4 (by decide) (by decide) 1 2 8 (firstOnly 1 2 8)
    (pack 4 p q a b)
    (simplifyWord true 2 4 (p++q) [0,1,4,3,2,0,2,1,1] [0,1,2,3,0,1,3,2,1] (by unfold p q; decide)) (emitA true)
end Seven.Reduction.Kernel
