import AddEval
namespace Seven.Reduction.Kernel
open Packet
def s00 : Spec 0 0 := ⟨1,2,3,5,by decide,by decide⟩
def s01 : Spec 0 1 := ⟨0,2,3,6,by decide,by decide⟩
def s02 : Spec 0 2 := ⟨0,1,3,7,by decide,by decide⟩
def s03 : Spec 0 3 := ⟨0,1,2,8,by decide,by decide⟩
noncomputable abbrev rhs0 := (s00.summand).plus ((s01.summand).plus ((s02.summand).plus (s03.summand)))
noncomputable def acts0 : FourAction 0 rhs0 :=
  (s00.acts).plus ((s01.acts).plus ((s02.acts).plus (s03.acts)))
noncomputable def n00 : Rel (rhs0.eval (14*(0:Nat))) (value 0 0) :=
  keepLeft (s00.diagonal) (vanishPair (s01.away 0 (by decide)) (vanishPair (s02.away 0 (by decide)) (s03.away 0 (by decide))))
noncomputable def n01 : Rel (rhs0.eval (14*(1:Nat))) (value 0 1) :=
  keepRight (s00.away 1 (by decide)) (keepLeft (s01.diagonal) (vanishPair (s02.away 1 (by decide)) (s03.away 1 (by decide))))
noncomputable def n02 : Rel (rhs0.eval (14*(2:Nat))) (value 0 2) :=
  keepRight (s00.away 2 (by decide)) (keepRight (s01.away 2 (by decide)) (keepLeft (s02.diagonal) (s03.away 2 (by decide))))
noncomputable def n03 : Rel (rhs0.eval (14*(3:Nat))) (value 0 3) :=
  keepRight (s00.away 3 (by decide)) (keepRight (s01.away 3 (by decide)) (keepRight (s02.away 3 (by decide)) (s03.diagonal)))
noncomputable def interpolate0 : Rel (Wfold 0) rhs0 :=
  FourAction.interp0 ((foldedAction 0 (by decide)).plus acts0.neg)
    (node acts0 (by decide) (j:=0) (by decide) n00)
    (node acts0 (by decide) (j:=1) (by decide) n01)
    (node acts0 (by decide) (j:=2) (by decide) n02)
    (node acts0 (by decide) (j:=3) (by decide) n03)

def s10 : Spec 1 0 := ⟨1,2,3,6,by decide,by decide⟩
def s11 : Spec 1 1 := ⟨0,2,3,7,by decide,by decide⟩
def s12 : Spec 1 2 := ⟨0,1,3,8,by decide,by decide⟩
def s13 : Spec 1 3 := ⟨0,1,2,9,by decide,by decide⟩
noncomputable abbrev rhs1 := (s10.summand).plus ((s11.summand).plus ((s12.summand).plus (s13.summand)))
noncomputable def acts1 : FourAction 1 rhs1 :=
  (s10.acts).plus ((s11.acts).plus ((s12.acts).plus (s13.acts)))
noncomputable def n10 : Rel (rhs1.eval (14*(0:Nat))) (value 1 0) :=
  keepLeft (s10.diagonal) (vanishPair (s11.away 0 (by decide)) (vanishPair (s12.away 0 (by decide)) (s13.away 0 (by decide))))
noncomputable def n11 : Rel (rhs1.eval (14*(1:Nat))) (value 1 1) :=
  keepRight (s10.away 1 (by decide)) (keepLeft (s11.diagonal) (vanishPair (s12.away 1 (by decide)) (s13.away 1 (by decide))))
noncomputable def n12 : Rel (rhs1.eval (14*(2:Nat))) (value 1 2) :=
  keepRight (s10.away 2 (by decide)) (keepRight (s11.away 2 (by decide)) (keepLeft (s12.diagonal) (s13.away 2 (by decide))))
noncomputable def n13 : Rel (rhs1.eval (14*(3:Nat))) (value 1 3) :=
  keepRight (s10.away 3 (by decide)) (keepRight (s11.away 3 (by decide)) (keepRight (s12.away 3 (by decide)) (s13.diagonal)))
noncomputable def interpolate1 : Rel (Wfold 1) rhs1 :=
  FourAction.interp1 ((foldedAction 1 (by decide)).plus acts1.neg)
    (node acts1 (by decide) (j:=0) (by decide) n10)
    (node acts1 (by decide) (j:=1) (by decide) n11)
    (node acts1 (by decide) (j:=2) (by decide) n12)
    (node acts1 (by decide) (j:=3) (by decide) n13)

def s20 : Spec 2 0 := ⟨1,2,5,5,by decide,by decide⟩
def s21 : Spec 2 1 := ⟨0,2,5,6,by decide,by decide⟩
def s22 : Spec 2 2 := ⟨0,1,5,7,by decide,by decide⟩
def s25 : Spec 2 5 := ⟨0,1,2,10,by decide,by decide⟩
noncomputable abbrev rhs2 := (s20.summand).plus ((s21.summand).plus ((s22.summand).plus (s25.summand)))
noncomputable def acts2 : FourAction 2 rhs2 :=
  (s20.acts).plus ((s21.acts).plus ((s22.acts).plus (s25.acts)))
noncomputable def n20 : Rel (rhs2.eval (14*(0:Nat))) (value 2 0) :=
  keepLeft (s20.diagonal) (vanishPair (s21.away 0 (by decide)) (vanishPair (s22.away 0 (by decide)) (s25.away 0 (by decide))))
noncomputable def n21 : Rel (rhs2.eval (14*(1:Nat))) (value 2 1) :=
  keepRight (s20.away 1 (by decide)) (keepLeft (s21.diagonal) (vanishPair (s22.away 1 (by decide)) (s25.away 1 (by decide))))
noncomputable def n22 : Rel (rhs2.eval (14*(2:Nat))) (value 2 2) :=
  keepRight (s20.away 2 (by decide)) (keepRight (s21.away 2 (by decide)) (keepLeft (s22.diagonal) (s25.away 2 (by decide))))
noncomputable def n25 : Rel (rhs2.eval (14*(5:Nat))) (value 2 5) :=
  keepRight (s20.away 5 (by decide)) (keepRight (s21.away 5 (by decide)) (keepRight (s22.away 5 (by decide)) (s25.diagonal)))
noncomputable def interpolate2 : Rel (Wfold 2) rhs2 :=
  FourAction.interp2 ((foldedAction 2 (by decide)).plus acts2.neg)
    (node acts2 (by decide) (j:=0) (by decide) n20)
    (node acts2 (by decide) (j:=1) (by decide) n21)
    (node acts2 (by decide) (j:=2) (by decide) n22)
    (node acts2 (by decide) (j:=5) (by decide) n25)
end Seven.Reduction.Kernel
