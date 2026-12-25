import MarkedEnd
import Leibniz
namespace Seven.Exit.Differential
open Packet Gaussian Shift Quint.Rows7.Normalize
open Concrete (markedProper)

noncomputable def through {p q r : Packet} (a : Rel p q) (b : Rel q r)
    (hp : Proper p.wt) (hq : Proper q.wt) (hr : Proper r.wt) : Rel p r :=
  Packet.assemble (fun w k => Match.chain (endpoints a w k) (endpoints b w k)
    (listedSlot hp w k) (listedSlot hq w k) (listedSlot hr w k))
abbrev J := Gaussian.normalized
abbrev U (i : Int) := passive (J i)
abbrev D (i : Int) := (J i).marked
abbrev prod (r s t : Int) := (J r).times ((J s).times (J t))
abbrev first (r s t : Int) := (D r).times ((U s).times (U t))
abbrev expanded (r s t : Int) := (first r s t).plus ((U r).times (factors (J s) (J t)))

theorem dFinite (r : Int) : Proper (D r).wt := markedProper (p:=J r) (proper r)
theorem prodFinite (r s t : Int) : Proper (prod r s t).marked.wt :=
  markedProper (p:=prod r s t) ((proper r).add ((proper s).add (proper t)))
theorem expFinite (r s t : Int) : Proper (expanded r s t).wt :=
  ((dFinite r).add ((proper s).add (proper t))).union
    ((proper r).add (((dFinite s).add (proper t)).union ((proper s).add (dFinite t))))
noncomputable def triple (r s t : Int) : Rel (prod r s t).marked (expanded r s t) := by
  let mid := factors (J r) ((J s).times (J t))
  have h : Proper mid.wt := ((dFinite r).add ((proper s).add (proper t))).union
    ((proper r).add (markedProper (p:=(J s).times (J t)) ((proper s).add (proper t))))
  exact through (swapRel (leibniz _ _))
    (parallelRel (reflRel _) (prepend (swapRel (leibniz _ _)) (U r)))
    (prodFinite r s t) h (expFinite r s t)

abbrev block (u v : Int) (p : Packet) := (U u).times ((U v).times p)
abbrev T (i : Int) (f : Int → Int → Int → Packet) :=
  (block (3*i) i (f i i i)).plus
    ((block i i (f (3*i) i (-i))).plus (block (2*i) (2*i) (f 0 i (2*i))).neg)
abbrev whole (r s t : Int) := (prod r s t).marked

theorem bounded (i : Int) (f : Int → Int → Int → Packet)
    (h : ∀ r s t, Proper (f r s t).wt) : Proper (T i f).wt :=
  ((proper _).add ((proper _).add (h _ _ _))).union
    (((proper _).add ((proper _).add (h _ _ _))).union ((proper _).add ((proper _).add (h _ _ _))))

def negate {p q : Packet} (m : Rel p q) : Rel p.neg q.neg where
  mate := m.mate
  back := m.back
  flip := by
    have e (x : (p.plus q.neg).Obj) :
        (p.neg.plus q.neg.neg).sign x = !((p.plus q.neg).sign x) := by cases x <;> rfl
    intro x
    rw [e,e]
    exact congrArg Bool.not (m.flip x)
  weight := m.weight
  charge := m.charge

noncomputable def expandAll (i : Int) : Rel (T i whole) (T i expanded) :=
  let h (u v r s t : Int) := prepend (prepend (triple r s t) (U v)) (U u)
  parallelRel (h (3*i) i i i i)
    (parallelRel (h i i (3*i) i (-i)) (negate (h (2*i) (2*i) 0 i (2*i))))

abbrev orig (i : Int) := (Cubic.difference i).marked
abbrev leftIdx (x : Int × Int × Int) := Fin (x.1+x.2.1+x.2.2).natAbs
abbrev rightIdx (x : Int × Int × Int) := Fin (x.1+(x.2.1+x.2.2)).natAbs
def leftMark (x : Int × Int × Int) (m : rightIdx x) : leftIdx x :=
  ⟨m.val,by rw [Int.add_assoc]; exact m.isLt⟩
def rightMark (x : Int × Int × Int) (m : leftIdx x) : rightIdx x :=
  ⟨m.val,by rw [← Int.add_assoc]; exact m.isLt⟩
def putMark (i : Int) : (T i whole).Obj → (orig i).Obj
  | .inl (a,b,⟨x,m⟩) => ⟨.inl (a,b,x),leftMark x m⟩
  | .inr (.inl (a,b,⟨x,m⟩)) => ⟨.inr (.inl (a,b,x)),leftMark x m⟩
  | .inr (.inr (a,b,⟨x,m⟩)) => ⟨.inr (.inr (a,b,x)),leftMark x m⟩
def getMark (i : Int) : (orig i).Obj → (T i whole).Obj
  | ⟨.inl (a,b,x),m⟩ => .inl (a,b,⟨x,rightMark x m⟩)
  | ⟨.inr (.inl (a,b,x)),m⟩ => .inr (.inl (a,b,⟨x,rightMark x m⟩))
  | ⟨.inr (.inr (a,b,x)),m⟩ => .inr (.inr (a,b,⟨x,rightMark x m⟩))

theorem parity (a b x y z : Int) :
    xor (color a) (xor (color b) (xor (xor (color x) (xor (color y) (color z)))
      (decide (x+(y+z)<0)))) =
    xor (color (0+a+b+x+y+z)) (decide (x+y+z<0)) := by
  simp [Int.add_assoc,Quint.Rows7.addColor]

theorem negativeParity (a b x y z : Int) :
    (!(xor (color a) (xor (color b) (xor (xor (color x) (xor (color y) (color z)))
      (decide (x+(y+z)<0)))))) =
    xor (color (1+a+b+x+y+z)) (decide (x+y+z<0)) := by
  rw [parity]
  have h : color (1+a+b+x+y+z) = !(color (0+a+b+x+y+z)) := by
    unfold color; apply Bool.eq_iff_iff.mpr; simp; omega
  rw [h]; cases color (0+a+b+x+y+z) <;> cases decide (x+y+z<0) <;> rfl

noncomputable def base (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : Cancel (T i whole) := by
  apply pullCancel (p:=T i whole) (mark (Cubic.cancelled i hi)) (putMark i) (getMark i)
  · rintro (x|x|x) <;> rfl
  · rintro ⟨x|x|x,m⟩ <;> rfl
  · rintro (⟨a,b,⟨⟨x,y,z⟩,m⟩⟩|⟨a,b,⟨⟨x,y,z⟩,m⟩⟩|⟨a,b,⟨⟨x,y,z⟩,m⟩⟩)
    · exact parity a b x y z
    · exact parity a b x y z
    · exact negativeParity a b x y z
  · rintro (⟨a,b,⟨⟨x,y,z⟩,m⟩⟩|⟨a,b,⟨⟨x,y,z⟩,m⟩⟩|⟨a,b,⟨⟨x,y,z⟩,m⟩⟩) <;>
      dsimp only [putMark,Cubic.difference,Cubic.energy,Sum.elim_inl,Sum.elim_inr,Cubic.term] <;>
      simp only [Int.sub_zero] <;> rfl
  · rintro (x|x|x) <;> rfl

noncomputable def distributed (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : Cancel (T i expanded) :=
  follow (base i hi) (expandAll i) (bounded i whole prodFinite) (bounded i expanded expFinite)
    (by rintro (⟨_,_,_|⟨_,_|_⟩⟩|⟨_,_,_|⟨_,_|_⟩⟩|⟨_,_,_|⟨_,_|_⟩⟩) <;> rfl)
end Seven.Exit.Differential
