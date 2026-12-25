import Stairs
namespace Seven.Bit
open Jacobi
-- A gap at index k splits a distinct set into the parts above and below n.
structure Gap (n : Nat) where
  s : Strict 0
  k : Nat
  bound : k ≤ s.n
  above : ∀ i, i < k → n < s.a i
  below : ∀ i, k ≤ i → i < s.n → s.a i < n

variable {n : Nat}
def add (g : Gap n) : Strict 0 where
  n := g.s.n+1
  a i := if i < g.k then g.s.a i else if i = g.k then n else g.s.a (i-1)
  dec i j h e := by
    have u := g.bound
    by_cases a : j < g.k
    · simp only [ite_eq_left a,ite_eq_left (show i < g.k by omega)]
      exact g.s.dec i j h (by omega)
    by_cases b : j = g.k
    · simp only [ite_eq_right a,ite_eq_left b,ite_eq_left (show i < g.k by omega)]
      exact g.above i (by omega)
    have t := g.below (j-1) (by omega) (by omega)
    by_cases c : i < g.k
    · have := g.above i c
      simp [a,b,c]; omega
    by_cases d : i = g.k
    · simp [a,b,d]; exact t
    simp [a,b,c,d]
    exact g.s.dec _ _ (by omega) (by omega)
  minPart _ _ := Nat.zero_le _
  tail i e := by
    have := g.bound
    simp only [ite_eq_right (show ¬i < g.k by omega),ite_eq_right (show i ≠ g.k by omega)]
    exact g.s.tail _ (by omega)

def drop (s : Strict 0) (k : Nat) (h : k < s.n) (v : s.a k = n) : Gap n where
  k := k
  s := {
    n := s.n-1
    a := fun i => s.a (if i < k then i else i+1)
    dec := by
      intro i j e hj
      apply s.dec
      · split <;> split <;> omega
      · split <;> omega
    minPart := fun _ _ => Nat.zero_le _
    tail := by intro i e; apply s.tail; split <;> omega }
  bound := by change k ≤ s.n-1; omega
  above i e := by
    simp only [ite_eq_left e,← v]
    exact s.dec _ _ e h
  below i e hi := by
    change i < s.n-1 at hi
    simp only [ite_eq_right (show ¬i < k by omega),← v]
    exact s.dec _ _ (by omega) (by omega)

theorem strictExt (s t : Strict 0) (hn : s.n=t.n) (ha : ∀ i, s.a i=t.a i) : s=t := by
  have := funext ha
  cases s; cases t; cases hn; cases this; rfl
theorem addDrop (s : Strict 0) (k : Nat) (h : k < s.n) (v : s.a k = n) :
    add (drop s k h v) = s := by
  apply strictExt
  · change s.n-1+1 = s.n; omega
  intro i
  dsimp [add,drop]
  by_cases e : i < k
  · simp [e]
  by_cases d : i = k
  · subst i; simp [v]
  simp [e,d,show ¬i-1<k by omega,show i-1+1=i by omega]

theorem gapExt (g h : Gap n) (e : g.s = h.s) : g=h := by
  have eq : g.k = h.k := by
    have := g.bound
    have := h.bound
    have en := congrArg Strict.n e
    by_cases t : g.k < h.k
    · have a := g.below g.k (by omega) (by omega)
      rw [e] at a
      have := h.above g.k t
      omega
    by_cases u : h.k < g.k
    · have a := h.below h.k (by omega) (by omega)
      rw [← e] at a
      have := g.above h.k u
      omega
    omega
  cases g; cases h; cases eq; cases e; rfl

theorem dropAdd (g : Gap n) (h : g.k < (add g).n) (v : (add g).a g.k = n) :
    drop (add g) g.k h v = g := by
  apply gapExt
  apply strictExt
  · rfl
  intro i
  by_cases a : i < g.k
  · simp [drop,add,a]
  · simp [drop,add,a,show ¬i+1 < g.k by omega,show i+1 ≠ g.k by omega]

def put (n : Nat) (t : Bool × Gap n) := if t.1 then add t.2 else t.2.s

theorem occurs (g : Gap n) : ∃ k, k < (add g).n ∧ (add g).a k = n :=
  ⟨g.k,Nat.lt_succ_of_le g.bound,by simp [add]⟩

theorem absent (g : Gap n) (k : Nat) (h : k < g.s.n) : g.s.a k ≠ n := by
  by_cases t : k < g.k
  · have := g.above _ t; omega
  · have := g.below _ (by omega) h; omega

theorem inject (n : Nat) (x y : Bool × Gap n) (e : put n x = put n y) : x=y := by
  rcases x with ⟨_|_,g⟩ <;> rcases y with ⟨_|_,h⟩ <;> simp [put] at e ⊢
  · exact gapExt g h e
  · obtain ⟨i,u,v⟩ := occurs h
    rw [← e] at u v
    exact absent g i u v
  · obtain ⟨i,u,v⟩ := occurs g
    rw [e] at u v
    exact absent h i u v
  · have eq : g.k = h.k := by
      have u : g.k < (add h).n := by rw [← e]; exact Nat.lt_succ_of_le g.bound
      have t : h.k < (add h).n := Nat.lt_succ_of_le h.bound
      have a : (add h).a g.k = n := by rw [← e]; simp [add]
      have b : (add h).a h.k = n := by simp [add]
      by_cases l : g.k < h.k
      · have := (add h).dec _ _ l t; omega
      by_cases r : h.k < g.k
      · have := (add h).dec _ _ r u; omega
      omega
    apply gapExt
    apply strictExt
    · have := congrArg Strict.n e; simp [add] at this; exact this
    intro i
    by_cases a : i < h.k
    · have k := congrArg (fun z => z.a i) e
      simpa [add,eq,a] using k
    · have k := congrArg (fun z => z.a (i+1)) e
      simpa [add,eq,show ¬i+1<h.k by omega,show i+1 ≠ h.k by omega] using k

theorem onto (n : Nat) (s : Strict 0) : ∃ x, put n x = s := by
  by_cases h : ∃ j, j < s.n ∧ s.a j = n
  · obtain ⟨j,h,v⟩ := h
    exact ⟨(true,drop s j h v),addDrop s j h v⟩
  have cut (r : Nat) (hr : r ≤ s.n) :
      ∃ k, k ≤ r ∧ (∀ i, i < k → n < s.a i) ∧ (∀ i, k ≤ i → i < r → s.a i < n) := by
    induction r with
    | zero => exact ⟨0,by omega,by intros; omega,by intros; omega⟩
    | succ r ih =>
      by_cases e : n < s.a r
      · refine ⟨r+1,by omega,?_,by intros; omega⟩
        intro i u
        by_cases t : i < r
        · have := s.dec _ _ t hr; omega
        · rw [show i=r by omega]; exact e
      · obtain ⟨k,a,b,c⟩ := ih (by omega)
        refine ⟨k,by omega,b,?_⟩
        intro i u v
        by_cases t : i < r
        · exact c i u t
        · have := show s.a r ≠ n from fun eq => h ⟨r,hr,eq⟩
          rw [show i=r by omega]; omega
  obtain ⟨k,a,b,c⟩ := cut s.n (by omega)
  exact ⟨(false,⟨s,k,a,b,c⟩),rfl⟩

noncomputable def splitBit (n : Nat) : Pairing (Strict 0) (Bool × Gap n) where
  f s := Classical.choose (onto n s)
  g := put n
  gf s := Classical.choose_spec (onto n s)
  fg x := inject n _ x (Classical.choose_spec (onto n _))

theorem gain (g : Gap n) :
    total (add g).a (add g).n = total g.s.a g.s.n + n := by
  have lo (j : Nat) (e : j ≤ g.k) : total (add g).a j = total g.s.a j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change total _ j + (add g).a j = total _ j + g.s.a j
      rw [ih (by omega)]
      simp [add,show j < g.k by omega]
  have hi (j : Nat) (e : g.k ≤ j) : total (add g).a (j+1) = total g.s.a j + n := by
    induction j with
    | zero =>
      have : g.k = 0 := by omega
      simp [total,add,this]
    | succ j ih =>
      by_cases d : j+1=g.k
      · change total (add g).a (j+1) + (add g).a (j+1) = _
        rw [lo _ (by omega), d]
        simp [add]
      · change total (add g).a (j+1) + (add g).a (j+1) = total g.s.a j + g.s.a j + n
        rw [ih (by omega)]
        have h : (add g).a (j+1) = g.s.a j := by
          simp [add,d,show ¬j+1<g.k by omega]
        rw [h]; omega
  exact hi _ g.bound
end Seven.Bit
#print axioms Seven.Bit.splitBit
#print axioms Seven.Bit.gain
