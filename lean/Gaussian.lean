import Lanes
import Grids
import Packet
import Shift
namespace Seven
namespace Gaussian
-- All exponents are doubled.  G is the normalized Jacobi summand.
def G (a j : Int) := (7*j+a)*(7*j+a-7)

theorem expand (a j : Int) :
    G a j = 49*Shift.tri j + 14*a*j - a*(7-a) := by
  unfold G Shift.tri; grind

theorem shift (a j h : Int) : G (a+7*h) j = G a (j+h) := by
  unfold G; grind

theorem reflect (a j : Int) : G (-a) (1-j) = G a j := by
  unfold G; grind

theorem positive (z : Int) : 0 ≤ z*(z-1) := by
  by_cases e : z ≥ 1
  · exact Int.mul_nonneg (by omega) (by omega)
  · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

theorem low (a j : Int) : -12 ≤ G a j := by
  have e := positive (7*j+a-3)
  rw [show (7*j+a-3)*(7*j+a-3-1) = G a j + 12 by unfold G; grind] at e
  omega

theorem interval (a j : Int) : -(G a j+20) ≤ 7*j+a ∧ 7*j+a ≤ G a j+20 := by
  have u := positive (7*j+a-4)
  have v := positive (7*j+a-2)
  rw [show (7*j+a-4)*(7*j+a-4-1) = G a j - 2*(7*j+a)+20 by unfold G; grind] at u
  rw [show (7*j+a-2)*(7*j+a-2-1) = G a j + 2*(7*j+a)+6 by unfold G; grind] at v
  have := low a j
  omega

variable {A B : Type}
def Proper (f : A → Int) : Prop :=
  (∃ b, ∀ x, b ≤ f x) ∧ ∀ n, Listed {x : A // f x ≤ n}

theorem finiteInt {P : Int → Prop} (u v : Int) (h : ∀ x, P x → u ≤ x ∧ x ≤ v) :
    Listed {x : Int // P x} := by
  have l : Listed (Fin ((v-u).toNat+1)) := ⟨List.finRange _,by simp⟩
  let f (x : {x : Int // P x}) : Fin ((v-u).toNat+1) :=
    ⟨(x.val-u).toNat,by have := h x.val x.property; omega⟩
  apply l.emb f
  intro x y e
  have e' : (x.val-u).toNat = (y.val-u).toNat := congrArg Fin.val e
  have := h x.val x.property
  have := h y.val y.property
  apply Subtype.ext; omega

theorem proper (a : Int) : Proper (G a) := by
  refine ⟨⟨-12,low a⟩,?_⟩
  intro n
  apply finiteInt (-(n+20)-a.natAbs) (n+20+a.natAbs)
  intro x e
  have := interval a x
  omega

theorem Proper.add {f : A → Int} {g : B → Int} (hf : Proper f) (hg : Proper g) :
    Proper (fun x : A × B => f x.1 + g x.2) := by
  obtain ⟨⟨b,hb⟩,fin⟩ := hf
  obtain ⟨⟨c,hc⟩,gin⟩ := hg
  refine ⟨⟨b+c,fun x => Int.add_le_add (hb _) (hc _)⟩,?_⟩
  intro n
  apply ((fin (n-c)).prod (gin (n-b))).emb (fun x =>
    (⟨x.val.1,by have ex := x.property; dsimp only at ex; have := hc x.val.2; omega⟩,
     ⟨x.val.2,by have ex := x.property; dsimp only at ex; have := hb x.val.1; omega⟩))
  intro x y e
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e))

theorem Proper.union {f : A → Int} {g : B → Int} (hf : Proper f) (hg : Proper g) :
    Proper (Sum.elim f g) := by
  obtain ⟨⟨b,hb⟩,fin⟩ := hf
  obtain ⟨⟨c,hc⟩,gin⟩ := hg
  constructor
  · refine ⟨min b c,?_⟩
    rintro (x|y)
    · exact Int.le_trans (Int.min_le_left _ _) (hb x)
    · exact Int.le_trans (Int.min_le_right _ _) (hc y)
  intro n
  let toSum : {x : Sum A B // Sum.elim f g x ≤ n} →
      Sum {x // f x ≤ n} {x // g x ≤ n}
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
  apply ((fin n).sum (gin n)).emb toSum
  rintro ⟨a|a,h⟩ ⟨b|b,k⟩ e <;> simp [toSum] at e <;> cases e <;> rfl

theorem Proper.slice {f : A → Int} (hf : Proper f) (n : Int) :
    Listed {x : A // f x = n} := by
  apply (hf.2 n).emb (fun x => ⟨x.val,Int.le_of_eq x.property⟩)
  intro x y e; have t := congrArg Subtype.val e; exact Subtype.ext t

theorem Proper.offset {f : A → Int} (hf : Proper f) (d : Int) : Proper (fun x => f x+d) := by
  obtain ⟨⟨b,h⟩,e⟩ := hf
  refine ⟨⟨b+d,fun x => Int.add_le_add (h x) (Int.le_refl _)⟩,?_⟩
  intro n
  apply (e (n-d)).emb (fun x => ⟨x.val,by have ex := x.property; dsimp only at ex; omega⟩)
  intro x y e; have t := congrArg Subtype.val e; exact Subtype.ext t
end Gaussian
end Seven
