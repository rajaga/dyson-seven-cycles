import ZeroOnly
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Differential.Plan Exit.Concrete Quint.Rows7 Quint.Rows7.Normalize

variable {p q r u : Packet} {s t : Bool}
def tintedPair (a : Iso p (tint s q)) (b : Iso r (tint t u)) :
    Iso (p.times r) (tint (xor s t) (q.times u)) := by
  apply (a.tensor b).thenIso
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x
  change xor (xor s (q.sign x.1)) (xor t (u.sign x.2)) = xor (xor s t) (xor (q.sign x.1) (u.sign x.2))
  cases s <;> cases t <;> cases q.sign x.1 <;> cases u.sign x.2 <;> rfl
def tintedLeft (s : Bool) (p q : Packet) :
    Iso ((tint s p).times q) (tint s (p.times q)) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun x => Bool.xor_assoc _ _ _,fun _ => rfl,fun _ => rfl⟩

abbrev wrap (s : Bool) (i : Nat) (l : List Token) :=
  (tint s ((readWord l).times (diagrams i))).times normalizer

noncomputable def pack (i : Nat) (l r : List Token)
    (a : Iso p (tint s (readWord l))) (b : Iso q (tint t (readWord r))) :
    Iso ((diagrams i).times (((Exit.Differential.D 0).times p).times q)) (wrap (xor (xor true s) t) i (l++r)) := by
  let h := (twice (Exit.Differential.D 0)).rev.thenIso (trueTint normalizer)
  let f := ((tintedPair (tintedPair h a) b).thenIso
    (retint _ ((assoc _ _ _).thenIso ((idIso _).tensor (Normalize.separate l r).rev))))
  let d := diagrams i
  let z := readWord (l++r)
  let g := ((commute normalizer z).tensor (idIso d)).thenIso
    (((assoc z normalizer d).thenIso ((idIso z).tensor (commute _ _))).thenIso (assoc _ _ _).rev)
  exact (((commute _ _).thenIso (f.tensor (idIso d))).thenIso (tintedLeft _ _ _)).thenIso
    ((retint _ g).thenIso (tintedLeft _ _ _).rev)

abbrev target (v : Fin 3) (i : Nat) := Pos (glyph v) ++ Exit.Differential.Plan.Inv (den i) ++ Exit.Differential.Plan.Inv [x1,x2,x3]
abbrev output (v : Fin 3) (i : Nat) (s : Bool) :=
  (tint s ((word (glyph v)).times (z i))).times residual
noncomputable def unpack (s : Bool) (v : Fin 3) (i : Nat) :
    Iso (wrap s i (target v i)) (output v i s) := by
  let a := Pos (glyph v)
  let b := Exit.Differential.Plan.Inv (den i)
  let c := Exit.Differential.Plan.Inv [x1,x2,x3]
  have f : Iso (readWord a) (word (glyph v)) := by
    unfold a Pos; rw [directWord]; exact idIso _
  have g : Iso (readWord b) (invWord (den i)) := by
    unfold b Exit.Differential.Plan.Inv; rw [inverseWord]; exact idIso _
  have h : Iso (readWord c) (invWord [x1,x2,x3]) := by
    unfold c Exit.Differential.Plan.Inv; rw [inverseWord]; exact idIso _
  let m := (Normalize.separate (a++b) c).thenIso (((Normalize.separate a b).thenIso (f.tensor g)).tensor h)
  let p := word (glyph v)
  let q := invWord (den i)
  let r := invWord [x1,x2,x3]
  let d := diagrams i
  let w := (((m.tensor (idIso d)).thenIso (assoc (p.times q) r d)).thenIso
    ((idIso _).tensor (commute r d))).thenIso
    ((assoc (p.times q) d r).rev.thenIso ((assoc p q d).tensor (idIso r)))
  exact (((retint s w).thenIso (tintedLeft _ _ _).rev).tensor (idIso normalizer)).thenIso
    (assoc _ _ _)

noncomputable def simplifyWord (s : Bool) (v : Fin 3) (i : Nat) (l : List Token)
    (a b : List Nat) (h : run l a=run (target v i) b) :
    Rel (wrap s i l) (output v i s) :=
  transport (idIso _) (unpack s v i).rev
    (timesRel (tintRel s (timesRel (Normalize.compare l _ a b h) (diagrams i))) normalizer)
end Seven.Reduction.Kernel
