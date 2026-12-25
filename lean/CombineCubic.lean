import Opposite
namespace Seven.Exit.Differential
open Packet Iso Gaussian Quint.Rows7.Normalize
def rightNeg (p q : Packet) : Iso (p.times q.neg) (p.times q).neg := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x
  change xor (p.sign x.1) (!(q.sign x.2)) = !(xor (p.sign x.1) (q.sign x.2))
  cases p.sign x.1 <;> cases q.sign x.2 <;> rfl

abbrev double (i : Int) := ((D (3*i)).times (square i)).neg.plus
  ((U (3*i)).times (square i)).neg
noncomputable def pairStep (i : Int) : Rel (expanded (3*i) i (-i)) (double i) := by
  let u := U i
  let d := D (3*i)
  let a := ((idIso d).tensor (((idIso u).tensor (reflection i)).thenIso (rightNeg u u))).thenIso
    (rightNeg d (square i))
  let b := rightNeg (U (3*i)) (square i)
  exact parallelRel (transport a (idIso _) (reflRel _))
    (transport (idIso _) b.rev (prepend (oppRel i) _))

abbrev simpleB (i : Int) := block i i (double i)
abbrev simple (i : Int) := (Aterm i).plus ((simpleB i).plus (Cterm i).neg)
theorem simpleProper (i : Int) : Proper (simple i).wt := by
  have b : Proper (square i).wt := (proper i).add (proper i)
  have d : Proper (double i).wt := ((dFinite _).add b).union ((proper _).add b)
  exact (blockProper _ _ (p:=expanded _ _ _) (expFinite _ _ _)).union
    ((blockProper i i (p:=double i) d).union
      (blockProper _ _ (p:=first _ _ _) ((dFinite _).add ((proper _).add (proper _)))))

noncomputable def combine (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : Cancel (simple i) := by
  let m : Rel (Bterm i) (simpleB i) := prepend (prepend (pairStep i) (U i)) (U i)
  exact follow (reduced i hi) (parallelRel (reflRel _) (parallelRel m (reflRel _)))
    (keepProper i) (simpleProper i)
    (by rintro (⟨_,_,_|⟨_,_|_⟩⟩|⟨_,_,_|_⟩|_) <;> rfl)
end Seven.Exit.Differential
