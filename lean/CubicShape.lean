import CubicPlans
namespace Seven.Exit.Differential
open Packet Iso Gaussian
abbrev copies3 (p : Packet) := p.plus (p.plus p)
def swapOuter (p q r : Packet) : Iso (p.times (q.times r)) (q.times (p.times r)) :=
  ((assoc _ _ _).rev.thenIso ((commute _ _).tensor (idIso r))).thenIso (assoc _ _ _)

def leibniz3 (i : Int) : Iso (expanded i i i) (copies3 (first i i i)) := by
  let p := U i
  let d := D i
  let a := swapOuter p d p
  let b := ((idIso p).tensor (commute p d)).thenIso a
  exact (idIso _).join ((distribute p (d.times p) (p.times d)).thenIso (a.join b))

def spread (p q : Packet) : Iso (p.times (copies3 q)) (copies3 (p.times q)) :=
  (distribute _ _ _).thenIso ((idIso _).join (distribute _ _ _))

def adjoin (p q r : Packet) : Iso (p.times (q.times r)) ((p.times r).times q) :=
  ((idIso p).tensor (commute q r)).thenIso (assoc p r q).rev

abbrev product4 (a b c d : Packet) := a.times (b.times (c.times d))
abbrev sideA (i : Int) := (product4 (U (3*i)) (U i) (U i) (U i)).times (D i)
abbrev sideB (i : Int) := ((product4 (U i) (U i) (U i) (U i)).times (standard i)).neg
abbrev sideC (i : Int) := (product4 (U (2*i)) (U (2*i)) (U (2*i)) (U i)).times Concrete.normalizer

def moveA (i : Int) : Iso (Aterm i) (copies3 (sideA i)) := by
  let p := U (3*i)
  let q := U i
  let a := ((idIso p).tensor (((idIso q).tensor (leibniz3 i)).thenIso (spread q _))).thenIso (spread p _)
  let b := ((idIso p).tensor (adjoin q (D i) (square i))).thenIso (assoc _ _ _).rev
  exact a.thenIso (b.join (b.join b))

def moveB (i : Int) : Iso (standardB i) (sideB i) := by
  let q := U i
  let t := standard i
  let a := ((idIso q).tensor (rightNeg q (t.times (square i)))).thenIso (rightNeg q _)
  let b := ((idIso q).tensor (adjoin q t (square i))).thenIso (assoc _ _ _).rev
  exact a.thenIso b.flipSign

def moveC (i : Int) : Iso (Cterm i).neg (sideC i) := by
  let q := U (2*i)
  let p := U i
  let d := D 0
  let a := ((idIso q).tensor (adjoin q d (p.times q))).thenIso (assoc _ _ _).rev
  let b := (idIso q).tensor ((idIso q).tensor (commute p q))
  exact ((a.thenIso (b.tensor (idIso d))).flipSign).thenIso (rightNeg _ d).rev

abbrev shape (i : Int) := (copies3 (sideA i)).plus ((sideB i).plus (sideC i))
def regroup (i : Int) : Iso (last i) (shape i) :=
  (moveA i).join ((moveB i).join (moveC i))
noncomputable def shaped (i : Int) (h : 1 ≤ i ∧ i ≤ 3) : Cancel (shape i) :=
  (regroup i).rev.pull (normalizedMarks i h)
end Seven.Exit.Differential
