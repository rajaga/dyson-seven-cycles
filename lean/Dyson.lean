import Diagram
namespace Seven

structure Rows where
  row : Nat → Nat
  len : Nat
  mono : ∀ i j, i ≤ j → row j ≤ row i
  pos : ∀ i, 0 < row i ↔ i < len

namespace Rows
def size (p : Rows) := total p.row p.len
def rank (p : Rows) : Int := (p.row 0 : Int) - p.len

theorem totalStable (p : Rows) (n : Nat) (h : p.len ≤ n) : total p.row n = p.size := by
  have u : ∀ k, total p.row (p.len+k) = p.size := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,total,ih]
      have := p.pos (p.len+k)
      omega
  simpa [Nat.add_sub_of_le h] using u (n-p.len)

theorem cutExists (p : Rows) : ∃ k, k ≤ p.len ∧ ∀ i, 1 < p.row i ↔ i < k := by
  have aux (n : Nat) : ∃ k, k ≤ n ∧ ∀ i, i < n → (1 < p.row i ↔ i < k) := by
    induction n with
    | zero => exact ⟨0,by omega,by intros; omega⟩
    | succ n ih =>
      by_cases h : 1 < p.row n
      · exact ⟨n+1,by omega,by intro i e; have := p.mono i n (by omega); omega⟩
      · obtain ⟨k,a,b⟩ := ih
        refine ⟨k,by omega,?_⟩
        intro i e
        by_cases t : i < n
        · exact b i t
        · have : i = n := by omega
          subst i
          omega
  obtain ⟨k,a,b⟩ := aux p.len
  refine ⟨k,a,?_⟩
  intro i
  by_cases h : i < p.len
  · exact b i h
  · have := p.pos i
    omega

noncomputable def cut (p : Rows) := Classical.choose p.cutExists
theorem spec (p : Rows) : p.cut ≤ p.len ∧ ∀ i, 1 < p.row i ↔ i < p.cut :=
  Classical.choose_spec p.cutExists

def pushRow (p : Rows) (m : Nat) : Nat → Nat
  | 0 => p.len + m + 1
  | i+1 => p.row i - 1

noncomputable def push (p : Rows) (m : Nat) (h : p.rank ≤ (m:Int)+2) : Rows where
  row := p.pushRow m
  len := p.cut + 1
  mono := by
    intro i j e
    unfold rank at h
    cases i <;> cases j <;> simp only [pushRow]
    · omega
    · rename_i j
      have := p.mono 0 j (by omega)
      omega
    · omega
    · rename_i i j
      have := p.mono i j (by omega)
      omega
  pos := by
    intro i
    cases i with
    | zero => simp [pushRow]
    | succ i =>
      have := p.spec.2 i
      rw [pushRow]
      omega

theorem high (p : Rows) (m : Nat) (h : p.rank ≤ (m:Int)+2) :
    (m:Int) ≤ (p.push m h).rank := by
  change (m:Int) ≤ (↑(p.len + m + 1) : Int) - ↑(p.cut+1)
  have := p.spec.1
  omega

def pop (q : Rows) (m : Nat) (_hm : 1 ≤ m) (_h : (m:Int) ≤ q.rank) : Rows where
  row i := if i < q.row 0 - m - 1 then q.row (i+1)+1 else 0
  len := q.row 0 - m - 1
  mono := by
    intro i j e
    have := q.mono (i+1) (j+1) (by omega)
    split <;> split <;> omega
  pos := by intro i; split <;> omega

theorem low (q : Rows) (m : Nat) (hm : 1 ≤ m) (h : (m:Int) ≤ q.rank) :
    (q.pop m hm h).rank ≤ (m:Int)+2 := by
  have := q.mono 0 (0+1) (by omega)
  unfold rank pop
  simp only
  split <;> omega

theorem extRow (p q : Rows) (h : ∀ i, p.row i = q.row i) : p = q := by
  have e : p.len = q.len := by
    have a := p.pos q.len
    have b := q.pos q.len
    have c := p.pos p.len
    have d := q.pos p.len
    rw [h] at a c
    omega
  have f := funext h
  cases p; cases q; cases f; cases e; rfl

theorem popPush (p : Rows) (m : Nat) (hm : 1 ≤ m) (h : p.rank ≤ (m:Int)+2) :
    (p.push m h).pop m hm (p.high m h) = p := by
  apply extRow
  intro i
  have := p.pos i
  change (if i < p.len + m + 1 - m - 1 then p.row i - 1 + 1 else 0) = p.row i
  by_cases e : i < p.len + m + 1 - m - 1
  · rw [ite_eq_left e]; omega
  · rw [ite_eq_right e]; omega

theorem pushPop (q : Rows) (m : Nat) (hm : 1 ≤ m) (h : (m:Int) ≤ q.rank) :
    (q.pop m hm h).push m (q.low m hm h) = q := by
  apply extRow
  intro i
  unfold rank at h
  have t := q.pos 0
  cases i with
  | zero => simp only [push,pushRow,pop]; omega
  | succ i =>
    have := q.pos (i+1)
    simp only [push,pushRow,pop]
    split <;> omega

theorem gain (p : Rows) (m : Nat) (h : p.rank ≤ (m:Int)+2) :
    (p.push m h).size = p.size + m + 1 := by
  have e (n : Nat) (k : n ≤ p.len) :
      total (p.pushRow m) (n+1) + n = p.len + m + 1 + total p.row n := by
    induction n with
    | zero => simp [total,pushRow]
    | succ n ih =>
      specialize ih (by omega)
      have := (p.pos n).mpr k
      change total (p.pushRow m) (n+1) + (p.row n-1) + (n+1) = p.len+m+1+(total p.row n+p.row n)
      omega
  rw [← (p.push m h).totalStable (p.len+1) (by
    change p.cut+1 ≤ p.len+1
    have := p.spec.1
    omega)]
  change total (p.pushRow m) _ = total p.row p.len + m + 1
  have := e p.len (by omega)
  omega
end Rows
end Seven
#print axioms Seven.Rows.pushPop
#print axioms Seven.Rows.popPush
#print axioms Seven.Rows.gain
