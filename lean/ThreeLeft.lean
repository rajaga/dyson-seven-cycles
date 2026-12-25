import ReadMarks
namespace Seven.Exit.Concrete
open Packet Wiring Quint.Rows7 Differential Differential.Plan
namespace Readout
def swapPlus (p q : Packet) : Iso (p.plus q) (q.plus p) :=
  ⟨Sum.swap,Sum.swap,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl,
   by intro x; cases x <;> rfl,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl⟩
def swapFirst (p q r : Packet) : Iso (p.plus (q.plus r)) (q.plus (p.plus r)) :=
  ((plusAssoc _ _ _).rev.thenIso ((swapPlus _ _).join (Iso.idIso r))).thenIso (plusAssoc _ _ _)

def tripleNeg (N a : Nat) (h : 11 ≤ a ∧ a ≤ 13) :
    Readout N (copies3 (markedD (markIndex (keyAt a))).neg) (copies 3 true a []) :=
  (neg N a h).join ((neg N a h).join (neg N a h))

def cubic1 (N : Nat) (h : N%7=5) : Readout N H1 c1 :=
  (tripleNeg N 11 (by decide)).join (((pos N 13 (by decide)).join (plain N h)).join
    (small N (cterms true) (by decide)))
def cubic2 (N : Nat) (h : N%7=5) : Readout N H2 c2 := by
  let a := copies3 (markedD x2).neg
  let b := (markedD x1).neg
  let c := d5
  let d := scaledOut (bterms true)
  let e := ((Iso.idIso a).join (plusAssoc b c d)).thenIso (swapFirst a b (c.plus d))
  exact ((neg N 11 (by decide)).join ((tripleNeg N 12 (by decide)).join
    ((plain N h).join (small N (bterms true) (by decide))))).transport e
def cubic3 (N : Nat) : Readout N H3 c3 :=
  ((pos N 12 (by decide)).join ((tripleNeg N 13 (by decide)).join
    (small N (aterms false) (by decide)))).transport (swapFirst _ _ _)
end Readout

structure Cutoffs (N : Nat) where
  cut0 : Closed (actualSign N) (u0 false)
  cut1 : Closed (actualSign N) (u1 false)
  cut2 : Closed (actualSign N) (u2 false)

noncomputable def completeRows {N : Nat} (h : N%7=5) (m : Cutoffs N) : GoalRows N :=
  ⟨m.cut0,m.cut1,m.cut2,(Readout.cubic1 N h).close h1,(Readout.cubic2 N h).close h2,
    (Readout.cubic3 N).close h3⟩

noncomputable def assembleCuts {n : Nat} (m : Cutoffs (7*n+5)) : Diagram.Remaining (7*n+5) :=
  finish (completeRows (by omega) m)
theorem orbitFromCuts {n : Nat} (m : Cutoffs (7*n+5)) (p : Diagram (7*n+5)) :
    (Diagram.action (assembleCuts m) p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, Diagram.action (assembleCuts m) p k = p ↔ 7 ∣ k :=
  Diagram.seven _ _
end Seven.Exit.Concrete
