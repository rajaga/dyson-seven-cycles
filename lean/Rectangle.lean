import Negative
namespace Seven.Rows
-- The width and height may be zero. Both inequalities matter at a tie.
structure Box (p : Rows) (j : Int) where
  u : Nat
  v : Nat
  diff : (u:Int)-v = j
  fits : ∀ i, i < u → v ≤ p.row i
  maximal : p.row u ≤ v

theorem boxUnique {p : Rows} {j : Int} (a b : Box p j) : a = b := by
  have da := a.diff
  have db := b.diff
  have ma := a.maximal
  have mb := b.maximal
  have e : a.u = b.u := by
    by_cases h : a.u < b.u
    · have := b.fits a.u h
      omega
    by_cases k : b.u < a.u
    · have := a.fits b.u k
      omega
    omega
  have f : a.v = b.v := by omega
  cases a; cases b; cases e; cases f; rfl

theorem boxExists (p : Rows) (j : Int) : Nonempty (Box p j) := by
  have aux (fuel u v : Nat) (h : (u:Int)-v = j) (t : p.row u ≤ v+fuel)
      (fit : ∀ i, i < u → v ≤ p.row i) : Nonempty (Box p j) := by
    induction fuel generalizing u v with
    | zero => exact ⟨⟨u,v,h,fit,by omega⟩⟩
    | succ k ih =>
      by_cases m : p.row u ≤ v
      · exact ⟨⟨u,v,h,fit,m⟩⟩
      apply ih (u+1) (v+1) (by omega)
      · have := p.mono u (u+1) (by omega)
        omega
      · intro i e
        have := p.mono i u (by omega)
        omega
  apply aux (p.row j.toNat) j.toNat (-j).toNat (by omega) (by omega)
  intro i h
  omega

-- Canonical nonincreasing rows from any eventually zero function.
theorem lengthExists (f : Nat → Nat) (m : ∀ i j, i ≤ j → f j ≤ f i)
    (n : Nat) (z : f n = 0) : ∃ k, ∀ i, 0 < f i ↔ i < k := by
  induction n with
  | zero =>
    exact ⟨0,by intro i; have := m 0 i (by omega); omega⟩
  | succ n ih =>
    by_cases h : f n = 0
    · exact ih h
    refine ⟨n+1,?_⟩
    intro i
    by_cases e : i ≤ n
    · have := m i n e
      omega
    · have := m (n+1) i (by omega)
      omega

noncomputable def pack (f : Nat → Nat) (m : ∀ i j, i ≤ j → f j ≤ f i)
    (n : Nat) (z : f n = 0) : Rows :=
  ⟨f,Classical.choose (lengthExists f m n z),m,Classical.choose_spec (lengthExists f m n z)⟩

structure Pieces (j : Int) where
  u : Nat
  v : Nat
  diff : (u:Int)-v = j
  right : Rows
  below : Rows
  bounded : right.len ≤ u
  narrow : below.row 0 ≤ v

namespace Pieces
variable {j : Int}
def atRow (s : Pieces j) (i : Nat) :=
  if i < s.u then s.v+s.right.row i else s.below.row (i-s.u)
theorem mono (s : Pieces j) (i k : Nat) (e : i ≤ k) : s.atRow k ≤ s.atRow i := by
  have := s.right.mono i k e
  have := s.below.mono (i-s.u) (k-s.u) (by omega)
  have := s.below.mono 0 (k-s.u) (by omega)
  have := s.narrow
  unfold atRow
  split <;> split <;> omega
noncomputable def glue (s : Pieces j) : Rows :=
  pack s.atRow s.mono (s.u+s.below.len) (by
    have := s.below.pos s.below.len
    simp [atRow,show ¬s.u + s.below.len < s.u by omega]
    omega)
noncomputable def box (s : Pieces j) : Box s.glue j where
  u := s.u
  v := s.v
  diff := s.diff
  fits i h := by change s.v ≤ s.atRow i; simp [atRow,h]
  maximal := by change s.atRow s.u ≤ s.v; simpa [atRow] using s.narrow
end Pieces

namespace Box
variable {p : Rows} {j : Int}
noncomputable def splitAt (b : Box p j) : Pieces j where
  u := b.u
  v := b.v
  diff := b.diff
  right := pack (fun i => p.row i-b.v) (by
    intro i k e; have := p.mono i k e; omega) b.u (Nat.sub_eq_zero_of_le b.maximal)
  below := pack (fun i => p.row (b.u+i)) (by
    intro i k e; exact p.mono _ _ (by omega)) p.len (by
      have := p.pos (b.u+p.len); omega)
  bounded := by
    apply Nat.le_of_not_lt
    intro e
    have t := (Rows.pos _ b.u).mpr e
    change 0 < p.row b.u-b.v at t
    have := b.maximal
    omega
  narrow := b.maximal

theorem glueSplit (b : Box p j) : b.splitAt.glue = p := by
  apply extRow
  intro i
  change (if i < b.u then b.v+(p.row i-b.v) else p.row (b.u+(i-b.u))) = p.row i
  split
  · rename_i h; have := b.fits i h; omega
  · rw [show b.u+(i-b.u) = i by omega]
end Box

theorem Pieces.splitGlue {j : Int} (s : Pieces j) : s.box.splitAt = s := by
  have a : s.box.splitAt.right = s.right := by
    apply extRow
    intro i
    change s.atRow i-s.v = s.right.row i
    have := s.right.pos i
    have := s.bounded
    have := s.narrow
    have := s.below.mono 0 (i-s.u) (by omega)
    unfold Pieces.atRow
    split <;> omega
  have b : s.box.splitAt.below = s.below := by
    apply extRow
    intro i
    change s.atRow (s.u+i) = s.below.row i
    simp [Pieces.atRow,show ¬s.u + i < s.u by omega]
  have aux (t : Pieces j) (hu : t.u = s.u) (hv : t.v = s.v)
      (hr : t.right = s.right) (hb : t.below = s.below) : t = s := by
    cases t; cases s; cases hu; cases hv; cases hr; cases hb; rfl
  exact aux _ rfl rfl a b

noncomputable def rectangle (j : Int) : Pairing Rows (Pieces j) where
  f p := (Classical.choice (boxExists p j)).splitAt
  g s := s.glue
  gf _ := Box.glueSplit _
  fg s := by rw [boxUnique (Classical.choice (boxExists s.glue j)) s.box]; exact s.splitGlue
theorem Pieces.weight {j : Int} (s : Pieces j) :
    s.glue.size = s.u*s.v + s.right.size + s.below.size := by
  have first (n : Nat) (h : n ≤ s.u) :
      total s.atRow n = n*s.v + total s.right.row n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      specialize ih (by omega)
      change total s.atRow n + s.atRow n = _ + (total s.right.row n + s.right.row n)
      rw [ih,Nat.succ_mul]
      have t : s.atRow n = s.v+s.right.row n := by simp [atRow,show n < s.u by omega]
      omega
  have last (n : Nat) : total s.atRow (s.u+n) =
      total s.atRow s.u + total s.below.row n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total s.atRow (s.u+n) + s.atRow (s.u+n) =
        total s.atRow s.u + (total s.below.row n + s.below.row n)
      rw [ih]
      simp [atRow,show ¬s.u+n < s.u by omega,Nat.add_assoc]
  have le : s.glue.len ≤ s.u+s.below.len := by
    have e := s.glue.pos (s.u+s.below.len)
    have t := s.below.pos s.below.len
    change 0 < s.atRow (s.u+s.below.len) ↔ _ at e
    simp [atRow,show ¬s.u+s.below.len < s.u by omega] at e
    omega
  rw [← s.glue.totalStable _ le]
  change total s.atRow _ = _
  rw [last,first _ (Nat.le_refl _),s.right.totalStable _ s.bounded]
  rfl

theorem staircase (u v : Int) : u*(u-1)+v*(v+1) = (u-v)*(u-v-1)+2*u*v := by grind
end Seven.Rows
#print axioms Seven.Rows.rectangle
