import Threshold
import ThreeLeft
namespace Seven.Exit.Concrete.Readout
open Reduction.Mark Diagram Packet Wiring
variable {N k : Nat}
def ordinal (t : Int) := if t<0 then (-1-t/7).toNat else (t/7).toNat
def labelAt (k : Nat) (p : Rows) (i : Nat) : Int :=
  if start k p<0 then k-7*((i:Int)+1) else k+7*(i:Int)
theorem indexLaw (p : Rows) (t : Int) (h : valid (20+k) p.rank t) :
    ordinal t < (start k p).natAbs ∧ labelAt k p (ordinal t)=t ∧
    decide (0≤t) = !(decide (start k p<0)) := by
  unfold valid gamma at h
  unfold ordinal labelAt start
  split <;> split <;> refine ⟨by omega,by omega,?_⟩ <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> omega
theorem labelLaw (hk : k≤2) (p : Rows) (i : Fin (start k p).natAbs) :
    valid (20+k) p.rank (labelAt k p i) ∧ ordinal (labelAt k p i)=i.val := by
  have h := i.isLt
  unfold start at h
  unfold valid gamma ordinal labelAt start
  split <;> split <;> omega

def gammaIn (h : N%7=5) (k : Nat) :
    Actual N (keyAt (20+k)) → Wt N (threshold k).marked
  | ⟨.inl (p,t),e⟩ =>
    ⟨⟨⟨p.rows,by rw [p.sizeRows,h]⟩,⟨ordinal t,(indexLaw (k:=k) p.rows t e).1⟩⟩,
      by change 2*(p.rows.size:Int)=_; rw [p.sizeRows]⟩
  | ⟨.inr _,e⟩ => False.elim (by change 20+k≠8 ∧ 20+k<20 at e; omega)

theorem wtSize (x : Wt N (threshold k).marked) : x.val.1.val.size=N := by
  have e : 2*(x.val.1.val.size:Int)=2*(N:Int) := x.property
  omega

def gammaOut (N : Nat) (hk : k≤2) (x : Wt N (threshold k).marked) :
    Actual N (keyAt (20+k)) :=
  ⟨.inl (x.val.1.val.diagram (wtSize x),labelAt k x.val.1.val x.val.2.val),by
    change valid (20+k) (x.val.1.val.diagram (wtSize x)).rank _
    rw [← rankRows,Rows.roundtrip]
    exact (labelLaw hk x.val.1.val x.val.2).1⟩

theorem leftGamma (h : N%7=5) (hk : k≤2) (x : Actual N (keyAt (20+k))) :
    gammaOut N hk (gammaIn h k x)=x := by
  rcases x with ⟨⟨p,t⟩|y,e⟩
  · apply Subtype.ext
    apply congrArg Sum.inl
    apply Prod.ext
    · exact Diagram.roundtrip p
    · exact (indexLaw (k:=k) p.rows t e).2.1
  · change 20+k≠8 ∧ 20+k<20 at e; omega

theorem markExt {p : Packet} (x y : p.marked.Obj) (h : x.1=y.1) (t : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  change x=y at h
  subst y
  exact congrArg (Sigma.mk x) (Fin.ext t)

theorem rightGamma (h : N%7=5) (hk : k≤2) (x : Wt N (threshold k).marked) :
    gammaIn h k (gammaOut N hk x)=x := by
  apply Subtype.ext
  apply markExt (p:=threshold k)
  · exact Subtype.ext (Rows.roundtrip _ (wtSize x))
  · exact (labelLaw hk x.val.1.val x.val.2).2

theorem signGamma (h : N%7=5) (k : Nat) (x : Actual N (keyAt (20+k))) :
    xor false (actualSign N (keyAt (20+k)) x) = (threshold k).marked.neg.sign (gammaIn h k x).val := by
  rcases x with ⟨⟨p,t⟩|y,e⟩
  · change xor false (bit (20+k) t) = !(xor false (decide (start k p.rows<0)))
    have r := (indexLaw (k:=k) p.rows t e).2.2
    unfold bit
    rw [ite_eq_right (show 20+k≠8 by omega),r]
    cases decide (start k p.rows<0) <;> rfl
  · change 20+k≠8 ∧ 20+k<20 at e; omega

def gammaRead (h : N%7=5) (hk : k≤2) :
    Readout N (threshold k).marked.neg (Wiring.atom false (20+k)) :=
  singleton (p:=(threshold k).marked.neg) false (keyAt (20+k)) (gammaIn h k) (gammaOut N hk)
    (leftGamma h hk) (rightGamma h hk) (signGamma h k)
end Seven.Exit.Concrete.Readout
