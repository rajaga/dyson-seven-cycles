import SignedInputs
namespace Seven.Exit.Differential.Plan
open Packet Iso Gaussian Quint.Rows7
theorem ellFinite (a : Quint.A) : Proper (Concrete.ell a).wt :=
  (dFinite a.val).add (invProper a)
theorem ellZero (a : Quint.A) (x : (Concrete.ell a).Obj) : (Concrete.ell a).ch x=0 := by
  have h := Normalize.neutral (Inv [a]) (x.2,())
  change (invX a).ch x.2+0=0 at h
  change (0:Int)+(invX a).ch x.2=0
  omega
theorem eCfinite (i : Fin 3) : Proper (eC i).wt :=
  (Normalize.bounded _).add (Concrete.markedProper (p:=J 0) (proper _))
theorem eCzero (i : Fin 3) (x : (eC i).Obj) : (eC i).ch x=0 := by
  change (Normalize.readWord (destination i 3)).ch x.1+0=0
  rw [Normalize.neutral]; rfl

theorem threeP {p : Packet} (h : Proper p.wt) : Proper (copies3 p.neg).wt :=
  h.union (h.union h)
theorem p1finite {a b c d : Packet} (ha : Proper a.wt) (hb : Proper b.wt)
    (hc : Proper c.wt) (hd : Proper d.wt) : Proper (P1 a b c d).wt :=
  (threeP (p:=a) ha).union ((hb.union hc).union hd)
theorem p3finite {a b d : Packet} (ha : Proper a.wt) (hb : Proper b.wt)
    (hd : Proper d.wt) : Proper (P3 a b d).wt :=
  (threeP (p:=a) ha).union (hb.union hd)
theorem aFinite (i : Fin 3) : Proper (mA i).wt := (Normalize.bounded _).add (dFinite _)
theorem bFinite (i : Fin 3) : Proper (mB i).wt := (Normalize.bounded _).add (dFinite _)
theorem kFinite (i : Fin 3) : Proper (const i).wt := (Normalize.bounded _).add singleProper
theorem cFinite (i : Fin 3) : Proper (mC i).wt := (Normalize.bounded _).add (dFinite _)

abbrev Q1 := P1 (eA 0) (eB 0) one (eC 0)
abbrev Q2 := P2 (eA 1) (eB 1) one (eC 1)
abbrev Q3 := P3 (eA 2) (eB 2) (eC 2)
theorem fin1 : Proper Q1.wt :=
  p1finite (ellFinite _) (ellFinite _) singleProper (eCfinite _)
theorem fin2 : Proper Q2.wt :=
  p1finite (a:=eA 1) (b:=(eB 1).neg) (c:=one) (d:=eC 1)
    (ellFinite _) (ellFinite _) singleProper (eCfinite _)
theorem fin3 : Proper Q3.wt :=
  p3finite (ellFinite _) (ellFinite _) (eCfinite _)

noncomputable def q1 : Cancel Q1 := by
  let m := parallelRel (r3 (negate (sA 0)))
    (parallelRel (parallelRel (sB 0) (sK 0)) (negate (sC 0)))
  have f : Proper (P1 (mA 0) (mB 0) (const 0) (mC 0)).wt :=
    p1finite (aFinite _) (bFinite _) (kFinite _) (cFinite _)
  apply follow (underneath (denP 0) input1) (transport (dist1 _ _ _ _ _) (idIso _) m)
    ((Normalize.bounded _).add f) fin1
  rintro ((x|x|x)|(x|x)|x)
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · rfl
  · exact eCzero _ x
noncomputable def q2 : Cancel Q2 := by
  let m := parallelRel (r3 (negate (sA 1)))
    (parallelRel (parallelRel (negate (sB 1)) (sK 1)) (negate (sC 1)))
  have f : Proper (P2 (mA 1) (mB 1) (const 1) (mC 1)).wt :=
    p1finite (a:=mA 1) (b:=(mB 1).neg) (c:=const 1) (d:=mC 1)
      (aFinite _) (bFinite _) (kFinite _) (cFinite _)
  apply follow (underneath (denP 1) input2) (transport (dist2 _ _ _ _ _) (idIso _) m)
    ((Normalize.bounded _).add f) fin2
  rintro ((x|x|x)|(x|x)|x)
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · rfl
  · exact eCzero _ x
noncomputable def q3 : Cancel Q3 := by
  let m := parallelRel (r3 (negate (sA 2))) (parallelRel (sB 2) (sC 2))
  have f : Proper (P3 (mA 2) (mB 2) (mC 2)).wt :=
    p3finite (aFinite _) (bFinite _) (cFinite _)
  apply follow (underneath (denP 2) input3) (transport (dist3 _ _ _ _) (idIso _) m)
    ((Normalize.bounded _).add f) fin3
  rintro ((x|x|x)|x|x)
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · exact ellZero _ x
  · exact eCzero _ x
end Seven.Exit.Differential.Plan
