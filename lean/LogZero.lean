import LogProduct
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7
noncomputable def basic (a : Quint.A) : LogTerm (J a.val) (smallUnit a) (ell a) :=
  ⟨(dFinite a.val).add (invProper a),reflRel _⟩
noncomputable def reflected (a : Quint.A) :
    LogTerm (J (7-a.val)) ((smallUnit a).move (turnUnit a.val)) (ell a).neg :=
  ⟨(dFinite a.val).add (invProper a),
    transport (((turnDot a.val).tensor (idIso (invX a))).thenIso (negTimes _ _))
      (idIso _) (reflRel _)⟩
def wrapFour (p a b c d : Packet) :
    Iso (p.times (a.plus (b.plus (c.plus d))))
      ((p.times a).plus ((p.times b).plus ((p.times c).plus (p.times d)))) :=
  (distribute _ _ _).thenIso ((idIso _).join
    ((distribute _ _ _).thenIso ((idIso _).join (distribute _ _ _))))
abbrev dots0 := (markedD x1).plus ((markedD x2).plus ((markedD x3).plus (markedD x2).neg))
abbrev dots1 := (markedD x1).plus ((markedD x2).plus ((markedD x3).plus (markedD x1).neg))
abbrev dots2 := (markedD x1).plus ((markedD x2).plus ((markedD x2).neg.plus (markedD x2).neg))
noncomputable def row00 : Rel s00.summand.marked dots0 := by
  have m := (basic x1).prod ((basic x2).prod ((basic x3).prod (reflected x2)))
  let z := (wrapFour d5 (ell x1) (ell x2) (ell x3) (ell x2).neg).thenIso ((idIso _).join ((idIso _).join
    ((idIso _).join (rightNeg _ _))))
  exact transport (moveOut s00 5 (by decide) (by decide)) z.rev (Normalize.prepend m.link d5)
noncomputable def row10 : Rel s10.summand.marked dots1 := by
  have m := (basic x1).prod ((basic x2).prod ((basic x3).prod (reflected x1)))
  let z := (wrapFour d5 (ell x1) (ell x2) (ell x3) (ell x1).neg).thenIso ((idIso _).join ((idIso _).join
    ((idIso _).join (rightNeg _ _))))
  exact transport (moveOut s10 5 (by decide) (by decide)) z.rev (Normalize.prepend m.link d5)
noncomputable def row20 : Rel s20.summand.marked dots2 := by
  have m := (basic x1).prod ((basic x2).prod ((reflected x2).prod (reflected x2)))
  let z := (wrapFour d5 (ell x1) (ell x2) (ell x2).neg (ell x2).neg).thenIso ((idIso _).join ((idIso _).join
    ((rightNeg _ _).join (rightNeg _ _))))
  exact transport (moveOut s20 5 (by decide) (by decide)) z.rev (Normalize.prepend m.link d5)
end Seven.Reduction.Kernel
