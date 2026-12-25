import PacketIso
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Cross
abbrev four (p : Fin 4 → Packet) := (p 2).plus ((p 0).plus ((p 1).plus (p 3)))
abbrev three (p : A → Packet) := (p x1).plus ((p x2).plus (p x3))
def inject (p : A → Packet) : (three p).Obj → (family p).Obj
  | .inl x => ⟨x1,x⟩
  | .inr (.inl x) => ⟨x2,x⟩
  | .inr (.inr x) => ⟨x3,x⟩
theorem unique (p : A → Packet) (x y : (three p).Obj) (h : inject p x=inject p y) : x=y := by
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [inject,x1,x2,x3] at h ⊢ <;> first | assumption | contradiction | omega
theorem hasPre (p : A → Packet) (x : (family p).Obj) : ∃ y, inject p y=x := by
  rcases x with ⟨a,x⟩
  have h : a=x1 ∨ a=x2 ∨ a=x3 := by
    have := a.property
    rcases show a.val=1 ∨ a.val=2 ∨ a.val=3 by omega with e|e|e
    · exact .inl (Subtype.ext e)
    · exact .inr (.inl (Subtype.ext e))
    · exact .inr (.inr (Subtype.ext e))
  rcases h with rfl|rfl|rfl
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr (.inl x),rfl⟩
  · exact ⟨.inr (.inr x),rfl⟩
noncomputable def collect (p : A → Packet) : Iso (three p) (family p) where
  f := inject p
  g x := Classical.choose (hasPre p x)
  gf x := unique _ _ _ (Classical.choose_spec (hasPre p _))
  fg x := Classical.choose_spec (hasPre p x)
  color := by rintro (x|x|x) <;> rfl
  cost := by rintro (x|x|x) <;> rfl
  deg := by rintro (x|x|x) <;> rfl

def shiftCol (j : Fin 4) : Int := match j.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | _ => 10
def negative (j : Fin 4) := decide (j.val=1 ∨ j.val=2)
abbrev D (i : Fin 6) (j : Fin 4) := part i (shiftCol j) (negative j)
abbrev col (j : Fin 4) := (column j).map (fun a => (false,a))
abbrev bare (i : Fin 6) (j : Fin 4) := (readWord (col j)).times (D i j)
abbrev side (i : Fin 6) (a : A) := (X (next a.val)).times (other i a)
def dropUnit (p q r : Packet) :
    Iso (p.times (q.times (r.times one))) (p.times (q.times r)) :=
  (idIso p).tensor ((idIso q).tensor ((commute r one).thenIso (unit r)))

def outer (i : Fin 6) (a : A) :
    Iso (((X (next a.val)).times ((X (next a.val)).times ((X (next (next a.val))).times one))).times
      (part i (off a.val) (Shift.color (a.val-1)))) (side i a) := by
  let p := X (next a.val)
  let q := X (next (next a.val))
  let d := part i (off a.val) (Shift.color (a.val-1))
  exact (((dropUnit p p q).tensor (idIso d)).thenIso (assoc p (p.times q) d)).thenIso
    ((idIso p).tensor (commute (p.times q) d))

noncomputable def layout (i : Fin 6) : Iso (four (bare i)) (cleared i) := by
  have c : Iso (bare i 2) ((part i 4 true).times xyz) :=
    ((dropUnit (X 1) (X 2) (X 3)).tensor (idIso _)).thenIso (commute _ _)
  have a : Iso (bare i 0) (side i x1) := outer i x1
  have b : Iso (bare i 1) (side i x2) := outer i x2
  have d : Iso (bare i 3) (side i x3) := outer i x3
  exact c.join ((a.join (b.join d)).thenIso (collect (side i)))
end Seven.Quint.Rows7.Normalize
