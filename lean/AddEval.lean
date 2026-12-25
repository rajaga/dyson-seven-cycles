import KernelTerms
import ThreeLeft
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian
variable {p q r : Packet} {k j : Nat}
def together (p q : Packet) (b : Int) :
    Iso ((p.plus q).eval b) ((p.eval b).plus (q.eval b)) where
  f := id
  g := id
  gf _ := rfl
  fg _ := rfl
  color := by intro x; cases x <;> rfl
  cost := by intro x; cases x <;> rfl
  deg := by intro x; cases x <;> rfl

def vanishPair {b : Int} (m : Cancel (p.eval b)) (n : Cancel (q.eval b)) :
    Cancel ((p.plus q).eval b) :=
  (together p q b).pull (combine m n)
def keepRight {b : Int} (m : Cancel (p.eval b)) (n : Rel (q.eval b) r) :
    Rel ((p.plus q).eval b) r :=
  transport (together p q b) (idIso _) (addCancelled m n)
def keepLeft {b : Int} (m : Rel (p.eval b) r) (n : Cancel (q.eval b)) :
    Rel ((p.plus q).eval b) r :=
  transport ((together p q b).thenIso (Exit.Concrete.Readout.swapPlus _ _)) (idIso _)
    (addCancelled n m)

theorem evalProper (a : FourAction k p) (j : Nat) : Proper (p.eval (14*j)).wt := by
  apply smaller (a.finite j) id (fun _ _ h => h) (adjust k j)
  intro x; exact Int.le_refl _

noncomputable def node (a : FourAction k p) (hk : k ≤ 2) (hj : j ≤ 6)
    (m : Rel (p.eval (14*j)) (value k j)) :
    Cancel (((Wfold k).plus p.neg).eval (14*j)) := by
  have r := Exit.Differential.through (Wnode k j hk hj) (swapRel m)
    (evalProper (foldedAction k hk) j) (valueProper _ _) (evalProper a j)
  exact (together (Wfold k) p.neg _).pull r
end Seven.Reduction.Kernel
