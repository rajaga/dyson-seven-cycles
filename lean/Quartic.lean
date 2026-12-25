import Family
namespace Seven.Gaussian.Quartic
abbrev V := Int × Int × Int × Int
abbrev Q := Sum V (Sum V V)
def term (u v r b : Int) (x : V) :=
  G u x.1 + (G v x.2.1 + (G (r-b) x.2.2.1 + G (-r-b) x.2.2.2))
def energy (b : Int) : Q → Int :=
  Sum.elim (term 1 1 2 b) (Sum.elim (term 2 2 1 b) (term 1 3 0 b))

def parity (k : Int) (x : V) := Shift.color (k+x.1+x.2.1+x.2.2.1+x.2.2.2)
def sign : Q → Bool := Sum.elim (parity 0) (Sum.elim (parity 1) (parity 0))
def deg (x : V) := x.2.2.1+x.2.2.2
def degree : Q → Int := Sum.elim deg (Sum.elim deg deg)
def act (h : Int) (x : V) : V := (x.1,x.2.1,x.2.2.1+h,x.2.2.2+h)
def up (h : Int) : Q → Q
  | .inl x => .inl (act h x)
  | .inr (.inl x) => .inr (.inl (act h x))
  | .inr (.inr x) => .inr (.inr (act h x))

theorem finite (u v r b : Int) : Proper (term u v r b) :=
  (proper u).add ((proper v).add ((proper (r-b)).add (proper (-r-b))))
theorem bound (u v r : Int) (x : V) : -48 ≤ term u v r 0 x :=
  Int.add_le_add (low _ _) (Int.add_le_add (low _ _) (Int.add_le_add (low _ _) (low _ _)))

theorem affineTerm (u v r b : Int) (x : V) :
    term u v r b x = term u v r 0 x - 14*b*deg x + 2*b*(7+b) := by
  unfold term G deg
  grind

def family : Family Q where
  u := quartic
  M := rfl
  dpos := by decide
  col := sign
  l := degree
  e := energy
  proper b := (finite _ _ _ b).union ((finite _ _ _ b).union (finite _ _ _ b))
  low := -48
  floor := by
    rintro (x|x|x) <;> exact bound _ _ _ x
  affine := by
    intro b
    change ∀ x, energy b x = energy 0 x - 14*b*degree x + 2*b*(7+b)-2*b*0
    rintro (x|x|x) <;> simp only [Int.mul_zero,Int.sub_zero,energy,degree,Sum.elim_inl,Sum.elim_inr] <;>
      exact affineTerm _ _ _ b x
  up := up
  undo := by
    intro h
    rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩) <;> simp [up,act] <;> omega
  raise := by
    intro h
    change ∀ x, degree (up h x) = degree x + 2*h
    rintro (x|x|x) <;> simp only [up,degree,Sum.elim_inl,Sum.elim_inr,deg,act] <;> omega
  translate := by
    intro b h
    rintro (x|x|x) <;> simp only [up,energy,Sum.elim_inl,Sum.elim_inr,term,act,G] <;> grind
  parity := by
    intro h
    change ∀ x, sign (up h x) = xor (decide ((2*h)%2=1)) (sign x)
    have e : decide ((2*h)%2=1) = false := by simp
    rw [e]
    rintro (x|x|x) <;> simp [up,sign,parity,act,Shift.color] <;> omega
  cap := 0
  bounded := by
    intro i h k
    change i < 2 at k
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide

def atZero : Q → Q
  | .inl (a,b,c,d) => .inr (.inl (c,1-d,a,1-b))
  | .inr (.inl (a,b,c,d)) => .inl (c,1-d,a,1-b)
  | .inr (.inr (a,b,c,d)) => .inr (.inr (a,b,1-c,d))

def atMinus : Q → Q
  | .inl (a,b,c,d) => .inr (.inr (a,c,b,1-d))
  | .inr (.inl (a,b,c,d)) => .inr (.inl (a,b,c,1-d))
  | .inr (.inr (a,b,c,d)) => .inl (a,c,b,1-d)

def zero : family.LocalNode 0 where
  mate := atZero
  back := by rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩) <;> simp [atZero] <;> omega
  flip := by
    change ∀ x, sign (atZero x) = !(sign x)
    rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩) <;> apply Bool.eq_iff_iff.mpr <;>
      simp [atZero,sign,parity,Shift.color] <;> omega
  wt := by
    change ∀ x, energy 0 (atZero x) = energy 0 x
    rintro (x|x|x) <;> simp only [atZero,energy,Sum.elim_inl,Sum.elim_inr,term,G] <;> grind

def minus : family.LocalNode (-1) where
  mate := atMinus
  back := by rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩) <;> simp [atMinus] <;> omega
  flip := by
    change ∀ x, sign (atMinus x) = !(sign x)
    rintro (⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩) <;> apply Bool.eq_iff_iff.mpr <;>
      simp [atMinus,sign,parity,Shift.color] <;> omega
  wt := by
    change ∀ x, energy (-1) (atMinus x) = energy (-1) x
    rintro (x|x|x) <;> simp only [atMinus,energy,Sum.elim_inl,Sum.elim_inr,term,G] <;> grind

def nodes (i : Int) : family.LocalNode (family.u.b i) := by
  change family.LocalNode (quarticNode i)
  unfold quarticNode
  rw [Int.add_comm]
  split
  · exact family.lift minus _
  · exact family.lift zero _

noncomputable def fixed : Match Q sign := (family.theta nodes).fixed
theorem fixedWt (s : Int) (x : Q) : energy s (fixed.mate x) = energy s x :=
  family.conserve nodes s x
theorem fixedCharge (x : Q) : degree (fixed.mate x) = degree x :=
  ((family.theta nodes).fixedCharge x).1

-- Specialize at x=t^3. Undo the index reflections and put the slots
-- into A, C, B order with signs plus, minus, plus respectively.
def word (a b c d : Int) (x : V) := G a x.1 + (G b x.2.1 + (G c x.2.2.1 + G d x.2.2.2))
def abcCost : Q → Int := Sum.elim (word 1 1 1 2) (Sum.elim (word 2 2 2 3) (word 1 3 3 3))
def abcSign : Q → Bool := sign
def pack : Q → Q
  | .inl (a,b,c,d) => .inl (a,b,-d,c)
  | .inr (.inl (a,b,c,d)) => .inr (.inl (a,b,-d,c))
  | .inr (.inr x) => .inr (.inr x)
def unpack : Q → Q
  | .inl (a,b,c,d) => .inl (a,b,d,-c)
  | .inr (.inl (a,b,c,d)) => .inr (.inl (a,b,d,-c))
  | .inr (.inr x) => .inr (.inr x)

theorem pk (x : Q) : pack (unpack x) = x := by
  rcases x with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|x <;> simp [pack,unpack]
theorem unpk (x : Q) : unpack (pack x) = x := by
  rcases x with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|x <;> simp [pack,unpack]

theorem sig (x : Q) : sign (pack x) = abcSign x := by
  rcases x with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
    simp [pack,abcSign,sign,parity,Shift.color] <;> omega

theorem cost (x : Q) : energy (-3) (pack x) = abcCost x := by
  rcases x with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
    simp only [energy,pack,abcCost,Sum.elim_inl,Sum.elim_inr,word,term,G] <;> grind

noncomputable def abc : Match Q abcSign where
  mate x := unpack (fixed.mate (pack x))
  back x := by rw [pk,fixed.back,unpk]
  flip x := by rw [← sig,pk,fixed.flip,sig]
theorem abcWeight (x : Q) : abcCost (abc.mate x) = abcCost x := by
  change abcCost (unpack (fixed.mate (pack x))) = _
  rw [← cost,pk,fixedWt,cost]
end Seven.Gaussian.Quartic
#print axioms Seven.Gaussian.Quartic.fixedWt
