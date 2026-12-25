import Seven
import Paths
namespace Seven
def neg7 (i : Fin 7) : Fin 7 := ⟨(7-i.val)%7,by omega⟩
def half (i : Fin 7) : Fin 7 := if i.val ≤ 3 then i else neg7 i
theorem smallHalf (i : Fin 7) : (half i).val ≤ 3 := by
  unfold half neg7
  split
  · assumption
  · change (7-i.val)%7 ≤ 3
    omega
theorem negneg (i : Fin 7) : neg7 (neg7 i) = i := by
  apply Fin.ext
  unfold neg7
  simp only
  omega

-- A matching of the two positive partition classes, with opposite boundary signs.
def boundarySign {A B : Type} : Sum A B → Bool := Sum.elim (fun _ => true) (fun _ => false)
structure Pairing (A B : Type) where
  f : A → B
  g : B → A
  gf : ∀ x, g (f x) = x
  fg : ∀ y, f (g y) = y

noncomputable def Pairing.ofMatch {A B : Type} (m : Match (Sum A B) boundarySign) : Pairing A B := by
  have ef (x : A) : ∃ y, m.mate (.inl x) = .inr y := by
    have h := m.flip (.inl x)
    cases e : m.mate (.inl x) with
    | inl a => rw [e] at h; contradiction
    | inr b => exact ⟨b,rfl⟩
  have eg (y : B) : ∃ x, m.mate (.inr y) = .inl x := by
    have h := m.flip (.inr y)
    cases e : m.mate (.inr y) with
    | inr b => rw [e] at h; contradiction
    | inl a => exact ⟨a,rfl⟩
  let f x := Classical.choose (ef x)
  let g y := Classical.choose (eg y)
  have hf (x) : m.mate (.inl x) = .inr (f x) := Classical.choose_spec (ef x)
  have hg (y) : m.mate (.inr y) = .inl (g y) := Classical.choose_spec (eg y)
  refine ⟨f,g,?_,?_⟩
  · intro x
    have e := m.back (.inl x)
    rw [hf,hg] at e
    exact Sum.inl.inj e
  · intro y
    have e := m.back (.inr y)
    rw [hg,hf] at e
    exact Sum.inr.inj e

variable {P : Type}
abbrev Fiber (r : P → Fin 7) (i : Fin 7) := {x : P // r x = i}
structure Triple (P : Type) where
  rank : P → Fin 7
  star : P → P
  twice : ∀ p, star (star p) = p
  neg : ∀ p, rank (star p) = neg7 (rank p)
  matchAt : ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 3 →
    Match (Sum (Fiber rank 0) (Fiber rank i)) boundarySign

namespace Triple
variable (t : Triple P)
noncomputable def low (i : Fin 7) (h : i.val ≤ 3) :
    Pairing (Fiber t.rank 0) (Fiber t.rank i) := by
  by_cases e : i = 0
  · subst i
    exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  · exact Pairing.ofMatch (t.matchAt i (by omega) h)

def turn (i : Fin 7) (p : P) := if i.val ≤ 3 then p else t.star p

theorem invol (i : Fin 7) (p : P) : t.turn i (t.turn i p) = p := by
  unfold turn
  split <;> simp [t.twice]

theorem intoHalf (p : P) : t.rank (t.turn (t.rank p) p) = half (t.rank p) := by
  unfold turn half
  split <;> simp [t.neg]

noncomputable def encode (p : P) : Fiber t.rank 0 :=
  (t.low _ (smallHalf (t.rank p))).g ⟨_,t.intoHalf p⟩
noncomputable def atRank (x : Fiber t.rank 0) (i : Fin 7) :=
  t.turn i ((t.low _ (smallHalf i)).f x).val

theorem residue (x : Fiber t.rank 0) (i : Fin 7) : t.rank (t.atRank x i) = i := by
  unfold atRank turn
  have e := ((t.low _ (smallHalf i)).f x).property
  split
  · exact e.trans (ite_eq_left (by assumption))
  · rw [t.neg,e,half,ite_eq_right (by assumption),negneg]

theorem cover (p : P) : t.atRank (t.encode p) (t.rank p) = p := by
  unfold atRank encode
  rw [Pairing.fg]
  exact t.invol _ _

theorem inject (x y : Fiber t.rank 0) (i : Fin 7)
    (h : t.atRank x i = t.atRank y i) : x = y := by
  unfold atRank at h
  have e := congrArg (t.turn i) h
  rw [t.invol,t.invol] at e
  have a := congrArg (t.low _ (smallHalf i)).g (Subtype.ext e)
  rwa [Pairing.gf, Pairing.gf] at a

noncomputable def chart : Chart P (Fiber t.rank 0) where
  rank := t.rank
  seed := t.encode
  entry := t.atRank
  residue := t.residue
  cover := t.cover
  recover x i := by
    have e := t.cover (t.atRank x i)
    rw [t.residue] at e
    exact t.inject _ _ i e
end Triple
end Seven
#print axioms Seven.Triple.chart
