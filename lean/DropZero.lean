import ThreeMarks
import Dot
namespace Seven.Exit.Differential
open Packet Iso Gaussian
abbrev Aterm (i : Int) := block (3*i) i (expanded i i i)
abbrev Bterm (i : Int) := block i i (expanded (3*i) i (-i))
abbrev Cterm (i : Int) := block (2*i) (2*i) (first 0 i (2*i))
abbrev keep (i : Int) := (Aterm i).plus ((Bterm i).plus (Cterm i).neg)
abbrev drop (i : Int) := block (2*i) (2*i) ((U 0).times (factors (J i) (J (2*i))))

def splitBlock (u v : Int) (p q : Packet) :
    Iso (block u v (p.plus q)) ((block u v p).plus (block u v q)) :=
  ((idIso _).tensor (distribute _ _ _)).thenIso (distribute _ _ _)
def negPair (p q : Packet) : Iso (p.neg.plus q.neg) (p.plus q).neg := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  all_goals intro x; cases x <;> rfl
def plusAssoc (p q r : Packet) : Iso ((p.plus q).plus r) (p.plus (q.plus r)) where
  f
    | .inl (.inl x) => .inl x
    | .inl (.inr x) => .inr (.inl x)
    | .inr x => .inr (.inr x)
  g
    | .inl x => .inl (.inl x)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr x) => .inr x
  gf := by rintro ((x|x)|x) <;> rfl
  fg := by rintro (x|x|x) <;> rfl
  color := by rintro ((x|x)|x) <;> rfl
  cost := by rintro ((x|x)|x) <;> rfl
  deg := by rintro ((x|x)|x) <;> rfl

def splitZero (i : Int) : Iso ((keep i).plus (drop i).neg) (T i expanded) := by
  let a := Aterm i
  let b := Bterm i
  let c := Cterm i
  let d := drop i
  let f := splitBlock (2*i) (2*i) (first 0 i (2*i)) ((U 0).times (factors (J i) (J (2*i))))
  exact (plusAssoc a (b.plus c.neg) d.neg).thenIso ((idIso a).join
    ((plusAssoc b c.neg d.neg).thenIso ((idIso b).join ((negPair c d).thenIso f.rev.flipSign))))

def underneath (p : Packet) {q : Packet} (m : Cancel q) : Cancel (p.times q) :=
  (commute _ _).pull (spectator m p)
def discarded (i : Int) : Cancel (drop i) :=
  underneath _ (underneath _ (spectator (zeroSum 0 (.inl rfl)) _))

theorem blockProper (u v : Int) {p : Packet} (h : Proper p.wt) : Proper (block u v p).wt :=
  (proper u).add ((proper v).add h)
theorem keepProper (i : Int) : Proper (keep i).wt :=
  (blockProper _ _ (p:=expanded _ _ _) (expFinite _ _ _)).union
    ((blockProper _ _ (p:=expanded _ _ _) (expFinite _ _ _)).union
      (blockProper _ _ (p:=first _ _ _) ((dFinite _).add ((proper _).add (proper _)))))
theorem dropProper (i : Int) : Proper (drop i).wt :=
  blockProper _ _ (p:=(U 0).times (factors (J i) (J (2*i))))
    ((proper 0).add (((dFinite _).add (proper _)).union ((proper _).add (dFinite _))))

noncomputable def reduced (i : Int) (hi : 1 ≤ i ∧ i ≤ 3) : Cancel (keep i) :=
  let m : Rel (keep i) (drop i) := (splitZero i).pull (distributed i hi)
  follow (discarded i) (swapRel m) (dropProper i) (keepProper i)
    (by rintro (⟨_,_,_|⟨_,_|_⟩⟩|⟨_,_,_|⟨_,_|_⟩⟩|_) <;> rfl)
end Seven.Exit.Differential
