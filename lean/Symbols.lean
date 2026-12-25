import Normalized
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Gaussian

def tint (b : Bool) (p : Packet) : Packet := {p with sign := fun x => xor b (p.sign x)}
def retint (b : Bool) {p q : Packet} (a : Iso p q) : Iso (tint b p) (tint b q) :=
  ⟨a.f,a.g,a.gf,a.fg,fun x => congrArg (xor b) (a.color x),a.cost,a.deg⟩
def tintR (b : Bool) (p q : Packet) : Iso (p.times (tint b q)) (tint b (p.times q)) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x
  change xor (p.sign x.1) (xor b (q.sign x.2)) = xor b (xor (p.sign x.1) (q.sign x.2))
  cases b <;> cases p.sign x.1 <;> cases q.sign x.2 <;> rfl
def signedPart (i : Fin 6) (j : Fin 4) :
    Iso (D i j) (tint (negative j) (diagrams (idx i j))) := by
  let a := identify i j
  refine ⟨a.f,a.g,a.gf,a.fg,?_,a.cost,a.deg⟩
  intro x
  change negative j = xor (negative j) false
  cases negative j <;> rfl
theorem directWord (l : List A) :
    readWord (l.map (fun a => (false,a))) = word l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,readWord,ih]; rfl
theorem inverseWord (l : List A) :
    readWord (l.map (fun a => (true,a))) = invWord l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,readWord,ih]; rfl

abbrev factorTerm (i : Fin 6) (j : Fin 4) :=
  tint (negative j) ((word (factors (sym i j))).times (z (idx i j)))
noncomputable def targetIso (i : Fin 6) (j : Fin 4) :
    Iso (terms i target j) (factorTerm i j) := by
  let v := factors (sym i j)
  let w := den (idx i j)
  have a : Iso (readWord (target i j)) ((word v).times (invWord w)) := by
    rw [← directWord,← inverseWord]; exact separate _ _
  exact (((a.tensor (signedPart i j)).thenIso (tintR _ _ _)).thenIso
    (retint _ (assoc _ _ _)))

def map4 {p q : Fin 4 → Packet} (a : ∀ j, Iso (p j) (q j)) : Iso (four p) (four q) :=
  (a 2).join ((a 0).join ((a 1).join (a 3)))

noncomputable def signedRow (i : Fin 6) : Cancel (four (factorTerm i)) :=
  (map4 (p:=terms i target) (q:=factorTerm i) (targetIso i)).rev.pull (normalized i)

theorem signedFinite (i : Fin 6) : Proper (four (factorTerm i)).wt :=
  (map4 (p:=terms i target) (q:=factorTerm i) (targetIso i)).rev.finite (rowsFinite i target)
end Seven.Quint.Rows7.Normalize
