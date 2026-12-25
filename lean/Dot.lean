import ThetaPackets
import ZeroMark
namespace Seven.Gaussian
open Packet Shift

abbrev Dot := (j : Int) × Fin j.natAbs
def mirrorDot (x : Dot) : Dot := ⟨-x.1,⟨x.2.val,by simp⟩⟩
theorem mirrorBack (x : Dot) : mirrorDot (mirrorDot x) = x := by
  rcases x with ⟨j,i⟩
  apply Sigma.ext (Int.neg_neg j)
  have aux (m n : Nat) (e : m=n) (i : Fin n) (h : i.val < m) :
      HEq (⟨i.val,h⟩ : Fin m) i := by subst m; rfl
  exact aux _ _ (congrArg Int.natAbs (Int.neg_neg j)) i _
theorem dotSign (i a : Int) (x : Dot) :
    (normalized a).marked.sign (mirrorDot x) = !((normalized i).marked.sign x) := by
  have e : color (-x.1) = color x.1 := by
    unfold color; apply Bool.eq_iff_iff.mpr; simp
  have u : decide (-x.1<0) = !(decide (x.1<0)) := by
    have := x.2.isLt
    apply Bool.eq_iff_iff.mpr; simp; omega
  change xor (color (-x.1)) (decide (-x.1<0)) = !(xor (color x.1) (decide (x.1<0)))
  rw [e,u]; cases color x.1 <;> cases decide (x.1<0) <;> rfl

theorem dotCost (i j : Int) : G (7-i) (-j) = G i j := by unfold G; grind

def reflectedMarks (i : Int) :
    ((normalized i).marked.plus (normalized (7-i)).marked).Cancel where
  mate := Sum.elim (fun x => .inr (mirrorDot x)) (fun x => .inl (mirrorDot x))
  back := by intro x; cases x <;> simp [mirrorBack]
  flip := by
    rintro (x|x)
    · exact dotSign i (7-i) x
    · exact dotSign (7-i) i x
  weight := by
    rintro (x|x)
    · exact dotCost i x.1
    · have e := dotCost (7-i) x.1
      rw [show 7-(7-i)=i by omega] at e; exact e
  charge := by intro x; cases x <;> rfl

-- j(x) and j(Qx) both vanish at the evaluation node before marking.
def zeroSum (i : Int) (hi : i=0 ∨ i=7) : (passive (normalized i)).Cancel where
  mate j := (if i=0 then 1 else -1) - j
  back j := by
    have aux (c x : Int) : c-(c-x)=x := by omega
    exact aux (if i=0 then 1 else -1) j
  flip j := by
    change color ((if i=0 then 1 else -1)-j) = !(color j)
    unfold color; apply Bool.eq_iff_iff.mpr; simp; split <;> omega
  weight j := by
    change G i ((if i=0 then 1 else -1)-j) = G i j
    rcases hi with rfl|rfl <;> simp [G] <;> grind
  charge _ := rfl

def twiceZero (p q : Packet) (hp : (passive p).Cancel) (hq : (passive q).Cancel) :
    (factors p q).Cancel := by
  let a : (times p.marked (passive q)).Cancel := {
    mate := fun x => (x.1,hq.mate x.2)
    back := by rintro ⟨x,y⟩; simp [hq.back]
    flip := by
      intro x
      change xor (p.marked.sign x.1) ((passive q).sign (hq.mate x.2)) =
        !(xor (p.marked.sign x.1) ((passive q).sign x.2))
      rw [hq.flip]; cases p.marked.sign x.1 <;> cases (passive q).sign x.2 <;> rfl
    weight := fun x => congrArg (fun z => p.marked.wt x.1 + z) (hq.weight x.2)
    charge := fun _ => rfl }
  let b := spectator hp q.marked
  exact {
    mate := Sum.map a.mate b.mate
    back := by intro x; cases x <;> simp [Match.back]
    flip := by rintro (x|x); exact a.flip x; exact b.flip x
    weight := by rintro (x|x); exact a.weight x; exact b.weight x
    charge := by rintro (x|x); exact a.charge x; exact b.charge x }

def exceptional := twiceZero (normalized 0) (normalized 7)
  (zeroSum 0 (.inl rfl)) (zeroSum 7 (.inr rfl))
end Seven.Gaussian
