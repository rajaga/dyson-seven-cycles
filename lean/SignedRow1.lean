import EmitMark
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize
noncomputable def row12 : Rel s12.summand.marked (scaledOut (termsB false)) := by
  let a := (tintedPair ((asX 1).thenIso (falseTint _)) (tintedPair ((asX 3).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair ((shiftUnit 1).thenIso (((asX 1).flipSign).thenIso (trueTint _))) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x2)) (tintedPair (trueTint (invX x1)) (tintedPair (falseTint (invX x1)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x1)) (falseTint one))))))
  let p := Pos [x1,x3,x1]
  let q := Exit.Differential.Plan.Inv [x2,x1,x1,x1]
  exact emitMark s12 3 (by decide) (by decide) 1 3 8 (firstOnly 1 3 8)
    (pack 3 p q a b)
    (simplifyWord false 1 3 (p++q) [0,1,3,2,2,1,1] [0,1,2,3,0,1,2,0,3,2,1] (by unfold p q; decide)) (emitB false)

noncomputable def row13 : Rel s13.summand.marked (scaledOut (termsC true)) := by
  let a := (tintedPair ((asX 1).thenIso (falseTint _)) (tintedPair ((asX 2).thenIso (falseTint _)) ((insertEnd _).thenIso (tintedPair ((shiftUnit 2).thenIso (((asX 2).flipSign).thenIso (trueTint _))) (falseTint one)))))
  let b := (tintedPair (trueTint (invX x3)) (tintedPair (trueTint (invX x2)) (tintedPair (trueTint (invX x1)) ((insertEnd _).thenIso (tintedPair (falseTint (invX x1)) (falseTint one))))))
  let p := Pos [x1,x2,x2]
  let q := Exit.Differential.Plan.Inv [x3,x2,x1,x1]
  exact emitMark s13 1 (by decide) (by decide) 1 2 9 (firstOnly 1 2 9)
    (pack 1 p q a b)
    (simplifyWord true 0 1 (p++q) [0,1,4,3,2,0,2,1,1] [0,1,2,3,0,1,4,3,2,1] (by unfold p q; decide)) (emitC true)
end Seven.Reduction.Kernel
