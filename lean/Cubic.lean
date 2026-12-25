import Family
namespace Seven.Gaussian.Cubic
abbrev V := Int × Int × Int × Int × Int
abbrev P := Sum V (Sum V V)

def term (u v r s t b : Int) (x : V) :=
  G u x.1 + (G v x.2.1 + (G (r-b) x.2.2.1 +
    (G (s-b) x.2.2.2.1 + G (t-b) x.2.2.2.2)))
def energy (i b : Int) : P → Int :=
  Sum.elim (term (3*i) i i i i b)
    (Sum.elim (term i i (3*i) i (-i) b) (term (2*i) (2*i) 0 i (2*i) b))
def parity (k : Int) (x : V) := Shift.color (k+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2)
def sign : P → Bool := Sum.elim (parity 0) (Sum.elim (parity 0) (parity 1))
def deg (x : V) := x.2.2.1+x.2.2.2.1+x.2.2.2.2
def degree : P → Int := Sum.elim deg (Sum.elim deg deg)
def act (h : Int) (x : V) : V :=
  (x.1,x.2.1,x.2.2.1+h,x.2.2.2.1+h,x.2.2.2.2+h)
def up (h : Int) : P → P
  | .inl x => .inl (act h x)
  | .inr (.inl x) => .inr (.inl (act h x))
  | .inr (.inr x) => .inr (.inr (act h x))

theorem finite (u v r s t b : Int) : Proper (term u v r s t b) :=
  (proper u).add ((proper v).add ((proper (r-b)).add ((proper (s-b)).add (proper (t-b)))))
theorem bound (u v r s t : Int) (x : V) : -60 ≤ term u v r s t 0 x :=
  Int.add_le_add (low _ _) (Int.add_le_add (low _ _)
    (Int.add_le_add (low _ _) (Int.add_le_add (low _ _) (low _ _))))

structure Params where
  u : Nodes
  i : Int
  origin : Int
  mod7 : u.M = 7
  three : u.d = 3
  h : u.H = 3*i+7*origin
  cap : ∀ j : Int, 0 ≤ j → j < 3 → u.potential j ≤ 200

variable (p : Params)

def family : Family P where
  u := p.u
  M := p.mod7
  dpos := by rw [p.three]; decide
  col := sign
  l x := degree x - p.origin
  e := energy p.i
  proper b := (finite _ _ _ _ _ b).union ((finite _ _ _ _ _ b).union (finite _ _ _ _ _ b))
  low := -60
  floor := by rintro (x|x|x) <;> exact bound _ _ _ _ _ x
  affine := by
    intro b
    rw [p.three,p.h]
    rintro (x|x|x) <;> simp only [energy,degree,Sum.elim_inl,Sum.elim_inr,term,G,deg] <;> grind
  up := up
  undo := by
    intro h
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;> simp [up,act] <;> omega
  raise := by
    intro h
    rw [p.three]
    rintro (x|x|x) <;> simp only [up,degree,Sum.elim_inl,Sum.elim_inr,deg,act] <;> omega
  translate := by
    intro b h
    rintro (x|x|x) <;> simp only [up,energy,Sum.elim_inl,Sum.elim_inr,term,act,G] <;> grind
  parity := by
    intro h
    rw [p.three]
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      apply Bool.eq_iff_iff.mpr <;> simp [up,sign,parity,act,Shift.color] <;> omega
  cap := 200
  bounded := by rw [p.three]; exact p.cap

def zero : P → P
  | .inl (a,b,c,d,e) => .inr (.inl (b,c,a,d,1-e))
  | .inr (.inl (a,b,c,d,e)) => .inl (c,a,b,d,1-e)
  | .inr (.inr (a,b,c,d,e)) => .inr (.inr (a,b,1-c,d,e))
def one : P → P
  | .inl (a,b,c,d,e) => .inl (a,b,1-c,d,e)
  | .inr (.inl (a,b,c,d,e)) => .inr (.inl (a,b,c,1-d,e))
  | .inr (.inr (a,b,c,d,e)) => .inr (.inr (a,b,c,1-d,e))
def three : P → P
  | .inl (a,b,c,d,e) => .inr (.inr (1-c,1-d,1-a,e,1-b))
  | .inr (.inl (a,b,c,d,e)) => .inr (.inl (a,b,1-c,d,e))
  | .inr (.inr (a,b,c,d,e)) => .inl (1-c,1-e,1-a,1-b,d)

def zeroNode : (family p).LocalNode (0) where
  mate := zero
  back := by
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;> simp [zero] <;> omega
  flip := by
    change ∀ x, sign (zero x) = !(sign x)
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      apply Bool.eq_iff_iff.mpr <;> simp [zero,sign,parity,Shift.color] <;> omega
  wt := by
    change ∀ x, energy p.i (0) (zero x) = energy p.i (0) x
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      simp only [zero,energy,Sum.elim_inl,Sum.elim_inr,term,G] <;> grind

def oneNode : (family p).LocalNode (p.i) where
  mate := one
  back := by
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;> simp [one] <;> omega
  flip := by
    change ∀ x, sign (one x) = !(sign x)
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      apply Bool.eq_iff_iff.mpr <;> simp [one,sign,parity,Shift.color] <;> omega
  wt := by
    change ∀ x, energy p.i (p.i) (one x) = energy p.i (p.i) x
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      simp only [one,energy,Sum.elim_inl,Sum.elim_inr,term,G] <;> grind

def threeNode : (family p).LocalNode (3*p.i) where
  mate := three
  back := by
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;> simp [three] <;> omega
  flip := by
    change ∀ x, sign (three x) = !(sign x)
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      apply Bool.eq_iff_iff.mpr <;> simp [three,sign,parity,Shift.color] <;> omega
  wt := by
    change ∀ x, energy p.i (3*p.i) (three x) = energy p.i (3*p.i) x
    rintro (⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩) <;>
      simp only [three,energy,Sum.elim_inl,Sum.elim_inr,term,G] <;> grind
end Seven.Gaussian.Cubic
