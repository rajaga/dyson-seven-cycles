import FoldMark
namespace Seven.Reduction.Mark
open Packet Gaussian Bit Exit.Differential
open Exit.Concrete (markedProper)

def swapBC (t : Bit.Triple) : Bit.Triple := (t.2.1,t.1,t.2.2)
theorem swapCharge (t : Bit.Triple) : charged.ch (swapBC t) = -charged.ch t := by
  change (t.2.1.1.n:Int)-t.1.1.n= -((t.1.1.n:Int)-t.2.1.1.n)
  omega
noncomputable def swapOrdinal (x : charged.marked.Obj) : charged.marked.Obj :=
  ⟨swapBC x.1,⟨x.2.val,by rw [swapCharge,Int.natAbs_neg]; exact x.2.isLt⟩⟩
noncomputable def paired : Cancel charged.marked where
  mate := swapOrdinal
  back _ := rfl
  flip := by
    rintro ⟨t,i⟩
    have h := i.isLt
    have e : decide (charged.ch (swapBC t)<0) = !(decide (charged.ch t<0)) := by
      rw [swapCharge]
      have aux (v : Int) (z : 0 < v.natAbs) : decide (-v<0) = !(decide (v<0)) := by
        apply Bool.eq_iff_iff.mpr; simp; omega
      exact aux _ (Nat.zero_lt_of_lt h)
    have s : charged.sign (swapBC t)=charged.sign t := by
      change xor (signE t.2.1) (xor (signE t.1) (signE t.2.2)) =
        xor (signE t.1) (xor (signE t.2.1) (signE t.2.2))
      cases signE t.1 <;> cases signE t.2.1 <;> cases signE t.2.2 <;> rfl
    change xor (charged.sign (swapBC t)) (decide (charged.ch (swapBC t)<0)) =
      !(xor (charged.sign t) (decide (charged.ch t<0)))
    rw [s,e]
    cases charged.sign t <;> cases decide (charged.ch t<0) <;> rfl
  weight := by
    rintro ⟨t,i⟩
    change 14*((costE t.2.1+(costE t.1+costE t.2.2):Nat):Int) =
      14*((costE t.1+(costE t.2.1+costE t.2.2):Nat):Int)
    omega
  charge _ := rfl

theorem thFinite (k : Nat) : Proper (threshold k).marked.wt :=
  markedProper (p:=threshold k) Exit.Differential.Plan.dFinite5

noncomputable def stripDerivative (k : Nat) : Rel (stripped k).marked (threshold k).marked := by
  let t := (threshold k).marked
  have h : Rel (three.obj.times t) t :=
    Iso.transport (Iso.idIso _) (Iso.unit t).rev (timesRel three.rel t)
  have f : Proper (factors charged (threshold k)).wt :=
    ((markedProper (p:=charged) chargedFinite).add Exit.Differential.Plan.dFinite5).union
      (chargedFinite.add (thFinite k))
  exact through (swapRel (leibniz charged (threshold k)))
    (addCancelled (spectator paired (passive (threshold k))) h)
    (markedProper (p:=stripped k) (strippedFinite k)) f (thFinite k)

noncomputable def leftSide (k : Nat) (hk : k ≤ 2) : Rel (Wfold k).marked (threshold k).marked :=
  through (derive (reduceW k hk)) (stripDerivative k)
    (markedProper (p:=Wfold k) (foldFinite k hk)) (markedProper (p:=stripped k) (strippedFinite k))
    (thFinite k)
end Seven.Reduction.Mark
