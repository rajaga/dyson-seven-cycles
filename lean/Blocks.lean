import Wiring
import Local

namespace Seven.Wiring
abbrev Port (P : Key → Type) (t : Terms) := (i : Fin t.length) × P (t.get i).2
def shade {P : Key → Type} (s : ∀ k, P k → Bool) (t : Terms) (x : Port P t) :=
  xor (t.get x.1).1 (s _ x.2)
abbrev Closed {P : Key → Type} (s : ∀ k, P k → Bool) (t : Terms) :=
  Match (Port P t) (shade s t)
variable {P : Key → Type} (s : ∀ k, P k → Bool)

theorem portsFinite (h : ∀ k, Listed (P k)) (t : Terms) : Listed (Port P t) := by
  have f : Listed (Fin t.length) := ⟨List.finRange _,by simp⟩
  exact f.sigma (fun i => h _)

namespace Split
variable (t u : Terms)
abbrev F := Fin (t++u).length
abbrev H := Sum (Fin t.length) (Fin u.length)
def glue : H t u → F t u
  | .inl i => ⟨i.val,by simp; omega⟩
  | .inr i => ⟨t.length+i.val,by simp⟩
def cut (i : F t u) : H t u :=
  if h : i.val < t.length then .inl ⟨i.val,h⟩ else
    .inr ⟨i.val-t.length,by have a := i.isLt; have b : (t++u).length=t.length+u.length := (by simp); omega⟩

theorem cg (x : H t u) : cut t u (glue t u x) = x := by
  cases x <;> simp [cut,glue]
theorem gc (x : F t u) : glue t u (cut t u x) = x := by
  unfold cut; split <;> apply Fin.ext <;> dsimp only [glue] <;> omega

def tag : H t u → Bool × Key := Sum.elim t.get u.get
theorem label (i : H t u) : (t++u).get (glue t u i) = tag t u i := by
  cases i with
  | inl i => simp [tag,glue,List.get_eq_getElem,List.getElem_append_left]
  | inr i => simp [tag,glue,List.get_eq_getElem,List.getElem_append_right]

abbrev D (P : Key → Type) := (i : H t u) × P (tag t u i).2
def mk : Sum (Port P t) (Port P u) → D t u P
  | .inl x => ⟨.inl x.1,x.2⟩
  | .inr x => ⟨.inr x.1,x.2⟩
def un : D t u P → Sum (Port P t) (Port P u)
  | ⟨.inl i,x⟩ => .inl ⟨i,x⟩
  | ⟨.inr i,x⟩ => .inr ⟨i,x⟩
def send (x : D t u P) : Port P (t++u) :=
  ⟨glue t u x.1, (label t u x.1).symm ▸ x.2⟩
def get (x : Port P (t++u)) : D t u P :=
  ⟨cut t u x.1, by rw [← label,gc]; exact x.2⟩

theorem gs (x : D t u P) : get t u (send t u x) = x := by
  apply Sigma.ext (cg t u x.1)
  simp [get,send]
  apply HEq.trans (cast_heq _ _)
  have aux (a b : Bool × Key) (h : a=b) (y : P b.2) : HEq (h.symm ▸ y : P a.2) y := by
    subst a; rfl
  exact aux _ _ (label t u x.1) x.2
theorem sg (x : Port P (t++u)) : send t u (get t u x) = x := by
  apply Sigma.ext (gc t u x.1)
  simp [get,send]

def f (x : Sum (Port P t) (Port P u)) := send t u (mk t u x)
def g (x : Port P (t++u)) := un t u (get t u x)
theorem gf (x : Sum (Port P t) (Port P u)) : g t u (f t u x) = x := by
  unfold g f; rw [gs]; cases x <;> rfl
theorem fg (x : Port P (t++u)) : f t u (g t u x) = x := by
  have e (a : D t u P) : mk t u (un t u a) = a := by rcases a with ⟨i|i,x⟩ <;> rfl
  unfold f g; rw [e,sg]

theorem color (x : Sum (Port P t) (Port P u)) :
    shade s (t++u) (f t u x) = Sum.elim (shade s t) (shade s u) x := by
  have aux (a b : Bool × Key) (e : a=b) (y : P b.2) :
      xor a.1 (s a.2 (e.symm ▸ y)) = xor b.1 (s b.2 y) := by subst b; rfl
  refine (aux _ _ (label t u (mk t u x).1) (mk t u x).2).trans ?_
  cases x <;> rfl
end Split

variable {t u : Terms}
def divide (m : Closed s (t++u)) :
    Match (Sum (Port P t) (Port P u)) (Sum.elim (shade s t) (shade s u)) where
  mate x := Split.g t u (m.mate (Split.f t u x))
  back x := by rw [Split.fg,m.back,Split.gf]
  flip x := by rw [← Split.color,← Split.color,Split.fg,m.flip]

def appendClosed (a : Closed s t) (b : Closed s u) : Closed s (t++u) := by
  let h := Sum.map a.mate b.mate
  have eq (x : Sum (Port P t) (Port P u)) : h (h x) = x := by
    cases x <;> simp [h,Match.back]
  have sign (x : Sum (Port P t) (Port P u)) :
      shade s (t++u) (Split.f t u (h x)) = !(shade s (t++u) (Split.f t u x)) := by
    rw [Split.color,Split.color]
    cases x with
    | inl x => exact a.flip _
    | inr x => exact b.flip _
  refine ⟨fun x => Split.f t u (h (Split.g t u x)),?_,?_⟩
  · intro x; rw [Split.gf,eq,Split.fg]
  · intro x; rw [sign,Split.fg]

noncomputable def removeRows (h : ∀ k, Listed (P k)) (m : Closed s (t++u))
    (r : Closed s u) : Closed s t :=
  Match.cancel (divide s m) r ((portsFinite h t).sum (portsFinite h u))
end Seven.Wiring
