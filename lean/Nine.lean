import CombineCubic
namespace Seven.Exit.Differential
open Packet Gaussian Quint.Rows7.Normalize
def shiftUnit (i : Int) : Iso (U (i+7)) (U i).neg where
  f j := j+1
  g j := j-1
  gf j := Int.add_sub_cancel j 1
  fg j := Int.sub_add_cancel j 1
  color j := by
    have h := translatedColor (j+1)
    rw [Int.add_sub_cancel] at h
    exact h
  cost j := Gaussian.shift i j 1
  deg _ := rfl

def turnUnit (i : Int) : Iso (U (7-i)) (U i) where
  f j := -j
  g j := -j
  gf j := Int.neg_neg j
  fg j := Int.neg_neg j
  color j := by
    change Shift.color j=Shift.color (-j)
    unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp
  cost j := by change G (7-i) j=G i (-j); unfold G; grind
  deg _ := rfl

def turnDot (i : Int) : Iso (D (7-i)) (D i).neg where
  f := mirrorDot
  g := mirrorDot
  gf := mirrorBack
  fg := mirrorBack
  color x := by
    change (D (7-i)).sign x= !((D i).sign (mirrorDot x))
    rw [dotSign (7-i) i x,Bool.not_not]
  cost x := by change G (7-i) x.1=G i (-x.1); unfold G; grind
  deg _ := rfl

abbrev pairAt (j : Int) := (D j).plus (U j)
def reorder3 (p q r : Packet) : Iso ((p.plus q).plus r) ((p.plus r).plus q) :=
  (plusAssoc p q r).thenIso (((Iso.idIso p).join
    (⟨Sum.swap,Sum.swap,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl,
      by intro x; cases x <;> rfl,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl⟩ :
      Iso (q.plus r) (r.plus q))).thenIso (plusAssoc p r q).rev)
noncomputable def shiftPair (i : Int) : Rel (pairAt (i+7)) (D i).neg := by
  let h := ((Iso.idIso (D (i+7))).join (shiftUnit i)).join (twice (D i))
  exact (h.thenIso (reorder3 _ _ _)).pull (shiftDerivative i)

abbrev standard (i : Int) := if i=1 then pairAt 3 else if i=2 then (D 1).neg.plus (U 1) else (D 2).neg
noncomputable def standardize (i : Int) (h : 1 ≤ i ∧ i ≤ 3) :
    Rel (pairAt (3*i)) (standard i) := by
  by_cases e : i=1
  · subst i; exact reflRel (pairAt 3)
  by_cases f : i=2
  · subst i; exact Iso.transport ((turnDot 1).join (turnUnit 1)) (Iso.idIso _) (reflRel _)
  · have a : i=3 := by omega
    subst i; exact shiftPair 2

abbrev standardB (i : Int) := block i i ((standard i).times (square i)).neg
abbrev last (i : Int) := (Aterm i).plus ((standardB i).plus (Cterm i).neg)
theorem standardProper (i : Int) : Proper (standard i).wt := by
  by_cases a : i=1
  · rw [standard,ite_eq_left a]; exact (dFinite 3).union (proper 3)
  by_cases b : i=2
  · rw [standard,ite_eq_right a,ite_eq_left b]; exact (dFinite 1).union (proper 1)
  · rw [standard,ite_eq_right a,ite_eq_right b]; exact dFinite 2
theorem lastProper (i : Int) : Proper (last i).wt :=
  (blockProper _ _ (p:=expanded _ _ _) (expFinite _ _ _)).union
    ((blockProper i i (p:=((standard i).times (square i)).neg)
      ((standardProper i).add ((proper i).add (proper i)))).union
      (blockProper _ _ (p:=first _ _ _) ((dFinite _).add ((proper _).add (proper _)))))

theorem neutral (i : Int) (x : (standard i).Obj) : (standard i).ch x=0 := by
  revert x
  by_cases a : i=1
  · rw [standard,ite_eq_left a]; intro x; cases x <;> rfl
  by_cases b : i=2
  · rw [standard,ite_eq_right a,ite_eq_left b]; intro x; cases x <;> rfl
  · rw [standard,ite_eq_right a,ite_eq_right b]; intro x; rfl

noncomputable def normalizedMarks (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : Cancel (last i) := by
  let d : Iso (double i) (((pairAt (3*i)).times (square i)).neg) :=
    (negPair _ _).thenIso (splitLast _ _ _).rev.flipSign
  let m := Iso.transport d (Iso.idIso _) (negate (timesRel (standardize i hi) (square i)))
  let n : Rel (simpleB i) (standardB i) := prepend (prepend m (U i)) (U i)
  apply follow (combine i hi) (parallelRel (reflRel _) (parallelRel n (reflRel _)))
    (simpleProper i) (lastProper i)
  rintro (⟨_,_,_|⟨_,_|_⟩⟩|⟨a,b,x,y⟩|_) <;> try rfl
  change (0:Int)+(0+((standard i).ch x+(0+0)))=0
  rw [neutral]; rfl
end Seven.Exit.Differential
