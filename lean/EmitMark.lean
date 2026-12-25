import PackMark
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize
open Wiring (Terms Letter)
abbrev termsB (s : Bool) := Wiring.expand s 3 [Letter.B]
abbrev termsA (s : Bool) := Wiring.expand s 4 [Letter.A]
abbrev termsC (s : Bool) := Wiring.expand s 1 [Letter.C]
def emitB (s : Bool) : Rel (output 1 3 s) (scaledOut (termsB s)) :=
  timesRel (transport (singletonIso (a:=0) (b:=1) (idIso WB) s 3) (idIso _) (reflRel _)) residual
def emitA (s : Bool) : Rel (output 2 4 s) (scaledOut (termsA s)) :=
  timesRel (transport (singletonIso (a:=1) (b:=0) (idIso WA) s 4) (idIso _) (reflRel _)) residual
noncomputable def emitC (s : Bool) : Rel (output 0 1 s) (scaledOut (termsC s)) := by
  let e := ((tintSum s (WB.times (z 1)) (WA.times (z 1))).thenIso
    ((singletonIso (a:=0) (b:=1) (idIso WB) s 1).join
      (singletonIso (a:=1) (b:=0) (idIso WA) s 1))).thenIso (append _ _)
  exact timesRel (transport (idIso _) e.rev (tintRel s (fromC (z 1)))) residual
theorem outProper (v : Fin 3) (i : Nat) (s : Bool) : Proper (output v i s).wt :=
  ((wordProper _).add (zProper _)).add residualProper

noncomputable def emitMark {k j : Nat} (a : Spec k j) (i : Nat) (hi : i<7)
    (e : ((i:Int)+Shift.eta k j)%7=5) (c d f : Int)
    (m : Rel a.numerator.marked (kept c d f))
    {s : Bool} {l : List Token} {v : Fin 3} {t : Terms}
    (b : Iso ((diagrams i).times ((kept c d f).times a.denom.inv)) (wrap s i l))
    (w : Rel (wrap s i l) (output v i s)) (y : Rel (output v i s) (scaledOut t)) :
    Rel a.summand.marked (scaledOut t) := by
  have g := (sector k j i hi e).rev.finite (outsideFinite k j)
  have r := transport (moveOut a i hi e) b.rev (prepend (timesRel m a.denom.inv) (diagrams i))
  have u := b.rev.finite (g.add ((kFinite c d f).add a.denom.finite))
  exact through r (through w y u (outProper v i s) (scaledFinite t))
    (sumFinite a) u (scaledFinite t)
end Seven.Reduction.Kernel
