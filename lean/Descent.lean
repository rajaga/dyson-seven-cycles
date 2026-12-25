import Paths
namespace Seven
namespace Match
variable {A B : Type} {s : A → Bool} {t : B → Bool}
theorem free (m : Match A s) (x : A) : m.mate x ≠ x := by
  intro e
  have h := m.flip x
  rw [e] at h
  cases s x <;> simp_all

def splice (n : Match (Sum A B) (Sum.elim s t)) (m : Match B t)
    (fin : ∃ xs : List (Sum A B), ∀ a, a ∈ xs) :
    Circuit (Sum A B) (Sum.elim s t) where
  node := n
  join := Sum.elim Sum.inl (fun b => Sum.inr (m.mate b))
  back x := by cases x <;> simp [m.back]
  flip x := by
    cases x with
    | inl => simp
    | inr b => exact fun _ => m.flip b
  finite := fin

noncomputable def cancel (n : Match (Sum A B) (Sum.elim s t)) (m : Match B t)
    (fin : ∃ xs : List (Sum A B), ∀ a, a ∈ xs) : Match A s := by
  let c := splice n m fin
  let inc : A → c.Port := fun a => ⟨Sum.inl a,rfl⟩
  have all : ∀ p : c.Port, ∃ a, inc a = p := by
    rintro ⟨a|b,h⟩
    · exact ⟨a,rfl⟩
    · exact False.elim (m.free b (Sum.inr.inj h))
  let f (a : A) := Classical.choose (all (c.boundary.mate (inc a)))
  have spec (a : A) : inc (f a) = c.boundary.mate (inc a) :=
    Classical.choose_spec (all _)
  refine ⟨f,?_,?_⟩
  · intro a
    have e : inc (f (f a)) = inc a := by rw [spec,spec,c.boundary.back]
    exact Sum.inl.inj (congrArg Subtype.val e)
  · intro a
    have e := c.boundary.flip (inc a)
    rw [← spec] at e
    exact e
end Match

structure Descent (I : Type) where
  obj : I → Type
  sign : (i : I) → obj i → Bool
  height : I → Nat
  other : I → Type
  target : (i : I) → other i → I
  lower : ∀ i k, height (target i k) < height i
  twist : (i : I) → other i → Bool
  node : ∀ i, Match (Sum (obj i) ((k : other i) × obj (target i k)))
    (Sum.elim (sign i) (fun p => xor (twist i p.1) (sign (target i p.1) p.2)))
  finite : ∀ i, ∃ xs : List (Sum (obj i) ((k : other i) × obj (target i k))), ∀ a, a ∈ xs

namespace Descent
variable {I : Type} (d : Descent I)
def rest (i : I) := (k : d.other i) × d.obj (d.target i k)
def color (i : I) (p : d.rest i) := xor (d.twist i p.1) (d.sign (d.target i p.1) p.2)

def lift (i : I) (f : ∀ k : d.other i, Match (d.obj (d.target i k)) (d.sign (d.target i k))) :
    Match (d.rest i) (d.color i) where
  mate p := ⟨p.1,(f p.1).mate p.2⟩
  back := by
    rintro ⟨k,x⟩
    change Sigma.mk (β := fun j => d.obj (d.target i j)) k ((f k).mate ((f k).mate x)) = _
    rw [(f k).back]
  flip := by
    rintro ⟨k,x⟩
    change xor (d.twist i k) (d.sign _ ((f k).mate x)) = !(xor (d.twist i k) (d.sign _ x))
    rw [(f k).flip]
    cases d.twist i k <;> cases d.sign (d.target i k) x <;> rfl

noncomputable def solve (i : I) : Match (d.obj i) (d.sign i) :=
  Match.cancel (d.node i) (d.lift i (fun k => solve (d.target i k))) (d.finite i)
termination_by d.height i
decreasing_by exact d.lower i k
end Descent
end Seven
#print axioms Seven.Descent.solve
