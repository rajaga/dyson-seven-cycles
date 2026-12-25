import CubicShape
namespace Seven.Exit.Differential.Plan
open Packet Iso Quint.Rows7 Quint.Rows7.Normalize Quint.Cross Gaussian
def asX (i : Int) : Iso (U i) (X i) :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun j => Gaussian.expand i j,fun _ => rfl⟩
def twist {p q : Packet} (a : Iso p q.neg) (r : Packet) :
    Iso (p.times r) (q.times r).neg :=
  ((a.tensor (idIso r)).thenIso (commute _ _)).thenIso
    ((rightNeg _ _).thenIso (commute _ _).flipSign)

def insertEnd (p : Packet) : Iso p (p.times one) := ((commute p one).thenIso (unit _)).rev
def put4 (a b c d : Quint.A) :
    Iso (product4 (U a.val) (U b.val) (U c.val) (U d.val))
      (readWord (Pos [a,b,c,d])) :=
  (asX _).tensor ((asX _).tensor ((asX _).tensor ((asX _).thenIso (insertEnd _))))
def put3 (a b c : Quint.A) :
    Iso ((U a.val).times ((U b.val).times (U c.val))) (readWord (Pos [a,b,c])) :=
  (asX _).tensor ((asX _).tensor ((asX _).thenIso (insertEnd _)))
abbrev num (i : Fin 3) (j : Fin 4) := readWord (numerator i j)
abbrev iVal (i : Fin 3) := (baseIndex i).val
abbrev vVal (i : Fin 3) := (tripled i).val
abbrev mA (i : Fin 3) := (num i 0).times (D (iVal i))
abbrev mB (i : Fin 3) := (num i 1).times (D (vVal i))
abbrev mC (i : Fin 3) := (num i 3).times Concrete.normalizer
abbrev const (i : Fin 3) := (num i 2).times one

def A1 : Iso (sideA 1) (mA 0) := (put4 x3 x1 x1 x1).tensor (idIso _)
def A2 : Iso (sideA 2) (mA 1) :=
  ((turnUnit 1).tensor (idIso _)).thenIso (put4 x1 x2 x2 x2) |>.tensor (idIso _)
def A3 : Iso (sideA 3) (mA 2).neg :=
  twist (twist ((shiftUnit 2).thenIso (asX 2).flipSign) _ |>.thenIso
    ((idIso (X 2)).tensor (put3 x3 x3 x3)).flipSign) _
def putC (a : Int) (i : Fin 3) (b : Iso (U (2*a)) (U (doubled i).val))
    (h : a=iVal i) : Iso (sideC a) (mC i) := by
  subst a
  exact ((b.tensor (b.tensor (b.tensor (idIso _)))).thenIso
    (put4 (doubled i) (doubled i) (doubled i) (baseIndex i))).tensor (idIso _)

noncomputable def B0 (i : Fin 3) :
    Iso ((num i 1).times (U (vVal i))) (const i) := by
  let b := tripled i
  let p := (num i 1)
  have f : Iso (p.times (U b.val)) (num i 2) := by
    let g := ((asX b.val).thenIso (insertEnd _))
    exact ((idIso p).tensor g).thenIso (separate (numerator i 1) (Pos [b])).rev
  exact f.thenIso (insertEnd _)
noncomputable def B1 : Iso (sideB 1) ((mB 0).plus (const 0)).neg :=
  (((put4 x1 x1 x1 x1).tensor (idIso (pairAt 3))).thenIso
    ((distribute _ _ _).thenIso ((idIso _).join (B0 0)))).flipSign
noncomputable def B2 : Iso (sideB 2) ((mB 1).neg.plus (const 1)).neg :=
  (((put4 x2 x2 x2 x2).tensor (idIso ((D 1).neg.plus (U 1)))).thenIso
    ((distribute _ _ _).thenIso ((rightNeg _ _).join (B0 1)))).flipSign
def B3 : Iso (sideB 3) (mB 2) :=
  ((((put4 x3 x3 x3 x3).tensor (idIso (D 2).neg)).thenIso (rightNeg _ _)).flipSign).thenIso (twice _)
end Seven.Exit.Differential.Plan
