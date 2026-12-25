import SquareC
namespace Seven.Exit.Differential.Plan
open Packet Iso Gaussian Quint.Rows7 Quint.Rows7.Normalize Concrete
def trueTint (p : Packet) : Iso p.neg (tint true p) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x; change (!(p.sign x))=xor true (p.sign x)
  cases p.sign x <;> rfl
def falseTint (p : Packet) : Iso p (tint false p) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x; change p.sign x=xor false (p.sign x)
  cases p.sign x <;> rfl
def negTimes (p q : Packet) : Iso (p.neg.times q) (p.times q).neg :=
  twist (idIso p.neg) q

abbrev d5 := diagrams 5
noncomputable def tail1 : Rel (d5.times (eC 0)).neg (scaledOut (cterms true)) := by
  let a := ((commute d5 _).thenIso (unpackEC 0)).flipSign
  let f := (a.thenIso (negTimes _ _).rev).thenIso ((trueTint _).tensor (idIso _))
  exact transport f (idIso _) (timesRel (cExpand true) residual)
noncomputable def tail2 : Rel (d5.times (eC 1)).neg (scaledOut (bterms true)) := by
  let a := ((commute d5 _).thenIso (unpackEC 1)).flipSign
  let f := (a.thenIso (negTimes _ _).rev).thenIso ((trueTint _).tensor (idIso _))
  exact transport f (idIso _) (timesRel (bExpand true) residual)
noncomputable def tail3 : Rel (d5.times (eC 2)) (scaledOut (aterms false)) := by
  let a := (commute d5 _).thenIso (unpackEC 2)
  let f := a.thenIso ((falseTint _).tensor (idIso _))
  exact transport f (idIso _) (timesRel (aExpand false) residual)
def collapse : Rel (d5.times one) d5 :=
  transport (insertEnd _).rev (idIso _) (reflRel _)

abbrev H1 := (copies3 (markedD x1).neg).plus (((markedD x3).plus d5).plus (scaledOut (cterms true)))
abbrev H2 := (copies3 (markedD x2).neg).plus (((markedD x1).neg.plus d5).plus (scaledOut (bterms true)))
abbrev H3 := (copies3 (markedD x3).neg).plus ((markedD x2).plus (scaledOut (aterms false)))

theorem dFinite5 : Proper d5.wt := by
  apply Reduction.smaller Reduction.ordinaryProper (fun x => x.val) _ 0
  · intro x; change (x.val.size:Int) ≤ 2*(x.val.size:Int)+0; omega
  · intro x y e; exact Subtype.ext e
theorem scaledFinite (t : Wiring.Terms) : Proper (scaledOut t).wt :=
  (outFinite t).add residualProper
theorem markZero (a : Quint.A) (x : (markedD a).Obj) : (markedD a).ch x=0 := by
  change 0+(ell a).ch x.2=0
  rw [ellZero]; rfl
theorem scaledZero (t : Wiring.Terms) (x : (scaledOut t).Obj) : (scaledOut t).ch x=0 := by
  have h := Normalize.neutral (Inv [x1,x2,x3])
  unfold Inv at h
  rw [inverseWord] at h
  change (out t).ch x.1+((invWord [x1,x2,x3]).ch x.2.1+0)=0
  rw [zeroOut,h]; rfl

noncomputable def h1 : Cancel H1 := by
  let m := parallelRel (reflRel (copies3 (markedD x1).neg))
    (parallelRel (parallelRel (reflRel (markedD x3)) collapse) tail1)
  have f : Proper H1.wt := (threeP (p:=markedD x1) (markedDFinite _)).union
    (((markedDFinite _).union dFinite5).union (scaledFinite _))
  apply follow (underneath d5 q1) (transport (dist1 _ _ _ _ _) (idIso _) m)
    (dFinite5.add fin1) f
  rintro ((x|x|x)|(x|x)|x)
  · exact markZero x1 x
  · exact markZero x1 x
  · exact markZero x1 x
  · exact markZero x3 x
  · rfl
  · exact scaledZero _ x
noncomputable def h2 : Cancel H2 := by
  let m := parallelRel (reflRel (copies3 (markedD x2).neg))
    (parallelRel (parallelRel (reflRel (markedD x1).neg) collapse) tail2)
  have f : Proper H2.wt := (threeP (p:=markedD x2) (markedDFinite _)).union
    (((markedDFinite _).union dFinite5).union (scaledFinite _))
  apply follow (underneath d5 q2) (transport (dist2 _ _ _ _ _) (idIso _) m)
    (dFinite5.add fin2) f
  rintro ((x|x|x)|(x|x)|x)
  · exact markZero x2 x
  · exact markZero x2 x
  · exact markZero x2 x
  · exact markZero x1 x
  · rfl
  · exact scaledZero _ x
noncomputable def h3 : Cancel H3 := by
  let m := parallelRel (reflRel (copies3 (markedD x3).neg))
    (parallelRel (reflRel (markedD x2)) tail3)
  have f : Proper H3.wt := (threeP (p:=markedD x3) (markedDFinite _)).union
    ((markedDFinite _).union (scaledFinite _))
  apply follow (underneath d5 q3) (transport (dist3 _ _ _ _) (idIso _) m)
    (dFinite5.add fin3) f
  rintro ((x|x|x)|x|x)
  · exact markZero x3 x
  · exact markZero x3 x
  · exact markZero x3 x
  · exact markZero x2 x
  · exact scaledZero _ x
end Seven.Exit.Differential.Plan
