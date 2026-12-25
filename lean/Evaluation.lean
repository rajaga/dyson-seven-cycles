import Shift
import Local
namespace Seven.Evaluation
open Shift

-- Each expression is twice a q-weight. For v<0 the cutoff itself supplies
-- the lower bound on the partition size. For v≥0 n is the completed index.
def jc (b j : Int) := 7*(tri j-2*b*j)
def reflection (b j : Int) := 2*b+1-j
theorem reflectCost (b j : Int) : jc b (reflection b j) = jc b j := by
  unfold jc reflection tri
  grind

def jacobiPair (b w : Int) :
    Match {j : Int // jc b j = w} (fun j => color j.val) where
  mate j := ⟨reflection b j.val,(reflectCost _ _).trans j.property⟩
  back j := by apply Subtype.ext; change reflection b (reflection b j.val) = j.val; unfold reflection; omega
  flip j := by
    change color (reflection b j.val) = !(color j.val)
    unfold reflection color
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem triPositive (j : Int) : 0 ≤ tri j := by
  unfold tri
  by_cases e : 0 ≤ j-1
  · exact Int.mul_nonneg (by omega) e
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

def budget (b w : Int) := w+7*b*(b+1)+7
theorem linear (b j : Int) :
    7*(j-b) ≤ budget b (jc b j) ∧ -7*(j-b) ≤ budget b (jc b j) := by
  have a := triPositive (j-b)
  have c := triPositive (j-b-1)
  have d := triPositive (j-b+1)
  unfold tri at a c d
  have e : budget b (jc b j) = 7*((j-b)*(j-b-1)+1) := by unfold budget jc tri; grind
  have h : (j-b-1)*(j-b-1-1) = (j-b)*(j-b-1)-2*(j-b)+2 := by grind
  have k : (j-b+1)*(j-b+1-1) = (j-b)*(j-b-1)+2*(j-b) := by grind
  rw [e]
  omega

theorem lower (b j : Int) : 0 ≤ budget b (jc b j) := by
  have := linear b j
  omega

theorem negativeFamily (k b j v p w : Int) (hk : k ≤ 2) (hb : 0 ≤ b)
    (hv : v < 0) (cut : -k-7*v+1 ≤ p)
    (h : 2*p-14*b*v+jc b j ≤ w) :
    -v ≤ budget b w ∧ 7*(j-b) ≤ budget b w ∧ -7*(j-b) ≤ budget b w := by
  have t := Int.mul_nonneg hb (show 0 ≤ -v by omega)
  rw [Int.mul_neg] at t
  rw [Int.mul_assoc 14] at h
  have := lower b j
  have := linear b j
  unfold budget at *
  omega

theorem positiveFamily (k b j n v w : Int) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hn : b < n) (hv : 0 ≤ v)
    (h : pent n+2*k*n+14*(n-b)*v+jc b j ≤ w) :
    n ≤ budget b w ∧ v ≤ budget b w ∧
    7*(j-b) ≤ budget b w ∧ -7*(j-b) ≤ budget b w := by
  have kn := Int.mul_nonneg hk (show 0 ≤ n by omega)
  have nv := Int.mul_le_mul_of_nonneg_right (show 1 ≤ n-b by omega) hv
  rw [Int.one_mul] at nv
  have nn := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 3*n+1 by omega) (show 0 ≤ n by omega)
  rw [Int.mul_one] at nn
  rw [Int.mul_assoc 14,Int.mul_assoc 2] at h
  have := lower b j
  have := linear b j
  unfold budget pent at *
  omega

theorem sampleCost (k b : Int) :
    pent b + 2*k*b - 7*b*(b+1) = 2*eta k b := by
  have := sectionShift k b
  omega

-- On factoring out the b-th bit, the remaining product is a spectator.
def zeroFactor (A : Type) (s : A → Bool) : Match (Bool × A) (fun p => xor p.1 (s p.2)) where
  mate p := (!p.1,p.2)
  back := by rintro ⟨b,x⟩; simp
  flip := by rintro ⟨b,x⟩; cases b <;> simp

theorem complement (d : Int) (b : Bool) :
    -d*(b.toNat:Int) = -d+d*((!b).toNat:Int) := by cases b <;> simp <;> omega
end Seven.Evaluation
#print axioms Seven.Evaluation.negativeFamily
#print axioms Seven.Evaluation.positiveFamily
