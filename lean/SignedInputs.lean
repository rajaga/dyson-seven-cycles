import Numerators
namespace Seven.Exit.Differential.Plan
open Packet Iso Gaussian Quint.Rows7
abbrev P1 (a b c d : Packet) := (copies3 a.neg).plus ((b.plus c).plus d.neg)
abbrev P2 (a b c d : Packet) := P1 a b.neg c d
abbrev P3 (a b d : Packet) := (copies3 a.neg).plus (b.plus d)

def map3 {p q : Packet} (m : Iso p q) : Iso (copies3 p) (copies3 q) :=
  m.join (m.join m)
def r3 {p q : Packet} (m : Rel p q) : Rel (copies3 p) (copies3 q) :=
  parallelRel m (parallelRel m m)
def neg3 (p : Packet) : Iso (copies3 p.neg) (copies3 p).neg :=
  ((idIso _).join (negPair p p)).thenIso (negPair _ _)
def negateCancel {p : Packet} (m : Cancel p) : Cancel p.neg :=
  ⟨⟨m.mate,m.back,fun x => congrArg Bool.not (m.flip x)⟩,m.weight,m.charge⟩
def turnSigns (a b c : Packet) :
    Iso ((copies3 a.neg).plus (b.plus c.neg)) ((copies3 a).plus (b.neg.plus c)).neg :=
  ((neg3 a).join (((twice b).rev.join (idIso _)).thenIso (negPair _ _))).thenIso (negPair _ _)
noncomputable def input1 : Cancel (P1 (mA 0) (mB 0) (const 0) (mC 0)) :=
  (turnSigns _ _ _).pull (negateCancel (((map3 A1).join
    (B1.join (putC 1 0 (idIso _) rfl))).rev.pull (shaped 1 (by decide))))
noncomputable def input2 : Cancel (P2 (mA 1) (mB 1) (const 1) (mC 1)) :=
  (turnSigns _ _ _).pull (negateCancel (((map3 A2).join
    (B2.join (putC 2 1 (turnUnit 3) rfl))).rev.pull (shaped 2 (by decide))))
noncomputable def input3 : Cancel (P3 (mA 2) (mB 2) (mC 2)) :=
  ((map3 A3).join (B3.join (putC 3 2 (turnUnit 1) rfl))).rev.pull (shaped 3 (by decide))

def negDist (p a : Packet) : Iso (p.times a.neg) (p.times a).neg := rightNeg _ _
def dist1 (p a b c d : Packet) :
    Iso (p.times (P1 a b c d)) (P1 (p.times a) (p.times b) (p.times c) (p.times d)) :=
  (distribute _ _ _).thenIso (((spread _ _).thenIso (map3 (negDist _ _))).join
    ((distribute _ _ _).thenIso ((distribute _ _ _).join (negDist _ _))))
def dist2 (p a b c d : Packet) :
    Iso (p.times (P2 a b c d)) (P2 (p.times a) (p.times b) (p.times c) (p.times d)) :=
  (dist1 p a b.neg c d).thenIso ((idIso _).join (((negDist _ _).join (idIso _)).join (idIso _)))
def dist3 (p a b d : Packet) :
    Iso (p.times (P3 a b d)) (P3 (p.times a) (p.times b) (p.times d)) :=
  (distribute _ _ _).thenIso (((spread _ _).thenIso (map3 (negDist _ _))).join (distribute _ _ _))

abbrev denP (i : Fin 3) := Normalize.readWord (denominator i)
abbrev dst (i : Fin 3) (j : Fin 4) (q : Packet) := (Normalize.readWord (destination i j)).times q
noncomputable def step (i : Fin 3) (j : Fin 4) (q : Packet) :
    Rel ((denP i).times ((num i j).times q)) (dst i j q) :=
  transport (assoc _ _ _).rev (idIso _) (timesRel (convert i j) q)

def eraseOne (a : Quint.A) (q : Packet) :
    Iso (((invX a).times one).times q) (q.times (invX a)) :=
  (((insertEnd _).rev.tensor (idIso _))).thenIso (commute _ _)
abbrev eA (i : Fin 3) := Concrete.ell (baseIndex i)
abbrev eB (i : Fin 3) := Concrete.ell (tripled i)
abbrev eC (i : Fin 3) := dst i 3 Concrete.normalizer

noncomputable def sA (i : Fin 3) : Rel ((denP i).times (mA i)) (eA i) :=
  transport (idIso _) (eraseOne (baseIndex i) _).rev (step i 0 _)
noncomputable def sB (i : Fin 3) : Rel ((denP i).times (mB i)) (eB i) :=
  transport (idIso _) (eraseOne (tripled i) _).rev (step i 1 _)
noncomputable def sK (i : Fin 3) : Rel ((denP i).times (const i)) one :=
  transport (idIso _) (unit one).rev (step i 2 _)
noncomputable def sC (i : Fin 3) : Rel ((denP i).times (mC i)) (eC i) := step i 3 _
end Seven.Exit.Differential.Plan
