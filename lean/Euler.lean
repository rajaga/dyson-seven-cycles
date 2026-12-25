import Paths
namespace Seven.Euler
-- At size j record membership of the distinct set and the multiplicity
-- of the ordinary part. The list begins at j = 1.
abbrev State := List (Bool × Nat)

def toggle : State → State
  | [] => []
  | (false,0)::xs => (false,0)::toggle xs
  | (false,n+1)::xs => (true,n)::xs
  | (true,n)::xs => (false,n+1)::xs

def sign : State → Bool
  | [] => false
  | (b,_)::xs => xor b (sign xs)
def wt (j : Nat) : State → Nat
  | [] => 0
  | (b,n)::xs => j*(n+b.toNat) + wt (j+1) xs

theorem back (s : State) : toggle (toggle s) = s := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨_|_,_|n⟩ <;> simp [toggle,ih]

theorem len (s : State) : (toggle s).length = s.length := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨_|_,_|n⟩ <;> simp [toggle,ih]

theorem same (s : State) (j : Nat) : wt j (toggle s) = wt j s := by
  induction s generalizing j with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨_|_,_|n⟩ <;> simp [toggle,wt,ih]

theorem reverse (s : State) (j : Nat) (h : wt j s ≠ 0) : sign (toggle s) = !(sign s) := by
  induction s generalizing j with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    rcases a with ⟨b,n⟩
    cases b with
    | true => simp [toggle,sign]
    | false =>
      cases n with
      | succ n => simp [toggle,sign]
      | zero =>
        simp [wt] at h
        simp [toggle,sign,ih _ h]

theorem empty (s : State) (j : Nat) (hj : j > 0) (h : wt j s = 0) :
    s = List.replicate s.length (false,0) := by
  induction s generalizing j with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨b,n⟩
    rw [wt] at h
    have hz : n+b.toNat = 0 := by
      by_cases e : n+b.toNat = 0
      · exact e
      have := Nat.mul_pos hj (show 0 < n+b.toNat by omega)
      omega
    specialize ih (j+1) (by omega) (by omega)
    cases b <;> simp at hz
    subst n
    rw [List.length_cons,List.replicate_succ]
    exact congrArg _ ih

def cancel (d w : Nat) (hw : w ≠ 0) :
    Match {s : State // s.length = d ∧ wt 1 s = w} (fun s => sign s.val) where
  mate s := ⟨toggle s.val,(len _).trans s.property.1,(same _ _).trans s.property.2⟩
  back s := Subtype.ext (back s.val)
  flip s := reverse _ 1 (by rw [s.property.2]; exact hw)
end Seven.Euler
#print axioms Seven.Euler.cancel
