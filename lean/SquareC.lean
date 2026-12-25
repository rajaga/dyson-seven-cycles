import CubicReduced
namespace Seven.Exit.Differential.Plan
open Packet Iso Gaussian Wiring Quint.Rows7 Quint.Rows7.Normalize
theorem wpA : Proper WA.wt := wordProper _
theorem wpB : Proper WB.wt := wordProper _
theorem wpC : Proper WC.wt := wordProper _
abbrev blocks := ((WB.times WB).plus (WB.times WA)).plus ((WA.times WB).plus (WA.times WA))
noncomputable def cc : Rel (WC.times WC) blocks := by
  let a := (splitLast WB WA WC).rev
  let m := transport (idIso _) a (timesRel expandC WC)
  exact through m (parallelRel (withC WB) (withC WA)) (wpC.add wpC)
    ((wpB.add wpC).union (wpA.add wpC))
    (((wpB.add wpB).union (wpB.add wpA)).union ((wpA.add wpB).union (wpA.add wpA)))

abbrev cterms (h : Bool) := Wiring.expand h 5 [Letter.C,Letter.C]
abbrev bterms (h : Bool) := Wiring.expand h 5 [Letter.B,Letter.B]
abbrev aterms (h : Bool) := Wiring.expand h 5 [Letter.A,Letter.A]

noncomputable def fourBlocks (s : Bool) :
    Iso (tint s (blocks.times (z 5))) (out (cterms s)) := by
  let BB : Terms := [(s,5,0,2)]
  let AB : Terms := [(s,5,1,1)]
  let AA : Terms := [(s,5,2,0)]
  have hb : Iso (WB.times WB) (word (letters 0 2)) := words [x1,x3,x3,x3] [x1,x3,x3,x3]
  have ha : Iso (WA.times WA) (word (letters 2 0)) := words [x1,x1,x1,x2] [x1,x1,x1,x2]
  have hab : Iso (WA.times WB) (word (letters 1 1)) := words [x1,x1,x1,x2] [x1,x3,x3,x3]
  let p := WB.times WB
  let q := WB.times WA
  let r := WA.times WB
  let t := WA.times WA
  let f (u v : Packet) := (retint s (splitLast u v (z 5))).thenIso (tintSum _ _ _)
  let left := (f p q).thenIso (((singletonIso hb s 5).join
    (singletonIso (swapBA.thenIso hab) s 5)).thenIso (append BB AB))
  let right := (f r t).thenIso (((singletonIso hab s 5).join
    (singletonIso ha s 5)).thenIso (append AB AA))
  exact (f (p.plus q) (r.plus t)).thenIso ((left.join right).thenIso (append (BB++AB) (AB++AA)))

noncomputable def cExpand (s : Bool) :
    Rel (Normalize.raw s WC WC 5) (out (cterms s)) :=
  transport (idIso _) (fourBlocks s).rev (tintRel s (timesRel cc (z 5)))
noncomputable def bExpand (s : Bool) :
    Rel (Normalize.raw s WB WB 5) (out (bterms s)) :=
  emitOne (a:=0) (b:=2) (words [x1,x3,x3,x3] [x1,x3,x3,x3]) s 5
noncomputable def aExpand (s : Bool) :
    Rel (Normalize.raw s WA WA 5) (out (aterms s)) :=
  emitOne (a:=2) (b:=0) (words [x1,x1,x1,x2] [x1,x1,x1,x2]) s 5

abbrev pairWord (i : Fin 3) := (word (glyph i)).times (word (glyph i))
noncomputable def unpackWord (i : Fin 3) :
    Iso (Normalize.readWord (destination i 3))
      (((pairWord i).times (invWord (den 5))).times (invWord [x1,x2,x3])) := by
  let a := Pos (glyph i ++ glyph i)
  let b := Inv (den 5)
  let c := Inv [x1,x2,x3]
  have f : Iso (Normalize.readWord a) (pairWord i) := by
    unfold a Pos; rw [directWord]; exact (words _ _).rev
  have g : Iso (Normalize.readWord b) (invWord (den 5)) := by
    unfold b Inv; rw [inverseWord]; exact idIso _
  have h : Iso (Normalize.readWord c) (invWord [x1,x2,x3]) := by
    unfold c Inv; rw [inverseWord]; exact idIso _
  exact (separate (a++b) c).thenIso (((separate a b).thenIso (f.tensor g)).tensor h)

abbrev scaledOut (t : Terms) := (out t).times Concrete.residual
abbrev sub (i : Fin 3) := (eC i).times (diagrams 5)
noncomputable def unpackEC (i : Fin 3) :
    Iso (sub i) (((pairWord i).times (z 5)).times Concrete.residual) := by
  let p := pairWord i
  let q := invWord (den 5)
  let r := Concrete.residual
  let d := diagrams 5
  let a := ((unpackWord i).tensor (idIso Concrete.normalizer)).thenIso (assoc _ _ _)
  exact (((a.tensor (idIso d)).thenIso (assoc (p.times q) r d)).thenIso
    ((idIso _).tensor (commute r d))).thenIso
    ((assoc (p.times q) d r).rev.thenIso ((assoc p q d).tensor (idIso r)))
end Seven.Exit.Differential.Plan
