import Triple
namespace Seven

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem totalAdd (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem exchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m =
    total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change 0 = total (fun _ => 0) n
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ m ih =>
    simp only [total, totalAdd, ih]

-- Ferrers diagrams are finite order ideals of the nonnegative integer square.
structure Diagram (N : Nat) where
  cell : Nat → Nat → Bool
  ideal : ∀ i j a b, a ≤ i → b ≤ j → cell i j = true → cell a b = true
  bound : ∀ i j, cell i j = true → i < N ∧ j < N
  area : total (fun i => total (fun j => (cell i j).toNat) N) N = N

namespace Diagram
variable {N : Nat}
def star (p : Diagram N) : Diagram N where
  cell i j := p.cell j i
  ideal i j a b ha hb := p.ideal j i b a hb ha
  bound i j h := And.symm (p.bound j i h)
  area := (exchange (fun i j => (p.cell i j).toNat) N N).symm.trans p.area

theorem twice (p : Diagram N) : star (star p) = p := rfl
def width (p : Diagram N) := total (fun j => (p.cell 0 j).toNat) N
def length (p : Diagram N) := total (fun i => (p.cell i 0).toNat) N
def rank (p : Diagram N) : Int := (p.width:Int) - p.length
def residue (p : Diagram N) : Fin 7 := ⟨(p.rank%7).toNat,by omega⟩

theorem negate (p : Diagram N) : p.star.rank = -p.rank := by
  change (p.length:Int) - p.width = -((p.width:Int) - p.length)
  omega

theorem negate7 (p : Diagram N) : p.star.residue = neg7 p.residue := by
  apply Fin.ext
  change (p.star.rank%7).toNat = (7-(p.rank%7).toNat)%7
  rw [negate]
  omega

abbrev Links (N : Nat) := ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 3 →
  Match (Sum (Fiber (@residue N) 0) (Fiber (@residue N) i)) boundarySign

def triple (L : Links N) : Triple (Diagram N) :=
  ⟨residue,star,twice,negate7,L⟩

noncomputable def orbit (L : Links N) (p : Diagram N) (n : Nat) : Diagram N :=
  (triple L).chart.walk p n

theorem exactSeven (L : Links N) (p : Diagram N) (n : Nat) :
    orbit L p n = p ↔ 7 ∣ n := (triple L).chart.returns p n

theorem stepRank (L : Links N) (p : Diagram N) :
    (orbit L p 1).residue.val = (p.residue.val + 1)%7 :=
  (triple L).chart.rankStep p
end Diagram
end Seven
#print axioms Seven.Diagram.exactSeven
#print axioms Seven.Diagram.stepRank
