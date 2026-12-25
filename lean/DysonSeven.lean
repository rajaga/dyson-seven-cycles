import CloseCuts
namespace Seven.Exit.Concrete
open Packet Wiring Differential Differential.Plan Reduction.Kernel Reduction.Mark
namespace Readout

def dotsRead0 (N : Nat) : Readout N dots0 (markSlots 0 false) :=
  (pos N 11 (by decide)).join ((pos N 12 (by decide)).join ((pos N 13 (by decide)).join ((neg N 12 (by decide)))))
def read0 {N : Nat} (h : N%7=5) :
    Readout N ((threshold 0).marked.neg.plus result0) (u0 false) :=
  (gammaRead h (k:=0) (by decide)).join ((dotsRead0 N).join
    ((small N (termsB false) (by decide)).join (small N (termsA true) (by decide))))

def dotsRead1 (N : Nat) : Readout N dots1 (markSlots 1 false) :=
  (pos N 11 (by decide)).join ((pos N 12 (by decide)).join ((pos N 13 (by decide)).join ((neg N 11 (by decide)))))
def read1 {N : Nat} (h : N%7=5) :
    Readout N ((threshold 1).marked.neg.plus result1) (u1 false) :=
  (gammaRead h (k:=1) (by decide)).join ((dotsRead1 N).join
    ((small N (termsB false) (by decide)).join (small N (termsC true) (by decide))))

def dotsRead2 (N : Nat) : Readout N dots2 (markSlots 2 false) :=
  (pos N 11 (by decide)).join ((pos N 12 (by decide)).join ((neg N 12 (by decide)).join ((neg N 12 (by decide)))))
def read2 {N : Nat} (h : N%7=5) :
    Readout N ((threshold 2).marked.neg.plus result2) (u2 false) :=
  (gammaRead h (k:=2) (by decide)).join ((dotsRead2 N).join
    ((small N (termsC false) (by decide)).join (small N (termsA true) (by decide))))
end Readout
noncomputable def cutoffs {N : Nat} (h : N%7=5) : Cutoffs N :=
  ⟨(Readout.read0 h).close close0,(Readout.read1 h).close close1,(Readout.read2 h).close close2⟩
end Seven.Exit.Concrete

namespace Seven.Dyson
open Diagram Exit.Concrete
noncomputable def construction (n : Nat) : Remaining (7*n+5) :=
  assembleCuts (cutoffs (by omega))

noncomputable def rotate {n : Nat} (p : Diagram (7*n+5)) (k : Nat) :=
  Diagram.action (construction n) p k

theorem sevenCycle {n : Nat} (p : Diagram (7*n+5)) :
    (rotate p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, rotate p k = p ↔ 7 ∣ k :=
  Diagram.seven (construction n) p

noncomputable def coordinates (n : Nat) :=
  (Diagram.triple (joinCuts (inner (construction n)))).chart

theorem rankAt {n : Nat} (p : Diagram (7*n+5)) (k : Nat) :
    (rotate p k).residue.val = (p.residue.val+k)%7 := by
  let c := coordinates n
  change (c.rank (c.walk p k)).val = ((c.rank p).val + k)%7
  rw [c.iterate,Chart.advance,c.residue]

theorem compose {n : Nat} (p : Diagram (7*n+5)) (j k : Nat) :
    rotate (rotate p j) k = rotate p (j+k) := by
  let c := coordinates n
  change c.walk (c.walk p j) k = c.walk p (j+k)
  rw [c.iterate,c.iterate,c.iterate,c.compose]

abbrev ClassAt (n : Nat) (i : Fin 7) := Fiber (@Diagram.residue (7*n+5)) i
noncomputable def equidistribution (n : Nat) (i j : Fin 7) : Pairing (ClassAt n i) (ClassAt n j) := by
  let c := coordinates n
  let f (a b : Fin 7) (x : Fiber c.rank a) : Fiber c.rank b :=
    ⟨c.entry (c.seed x.val) b,c.residue _ _⟩
  have h (a b : Fin 7) (x : Fiber c.rank a) : f b a (f a b x) = x := by
    apply Subtype.ext
    change c.entry (c.seed (c.entry (c.seed x.val) b)) a = x.val
    rw [c.recover]
    exact (congrArg (c.entry (c.seed x.val)) x.property.symm).trans (c.cover x.val)
  exact ⟨f i j,f j i,h i j,h j i⟩

theorem rankBijection (n : Nat) (i j : Fin 7) :
    ∃ (f : ClassAt n i → ClassAt n j) (g : ClassAt n j → ClassAt n i),
      (∀ x, g (f x)=x) ∧ (∀ y, f (g y)=y) :=
  let m := equidistribution n i j
  ⟨m.f,m.g,m.gf,m.fg⟩
end Seven.Dyson
