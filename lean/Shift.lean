import Paths
namespace Seven.Shift
-- All costs are doubled q-exponents.
def pent (n : Int) := n*(3*n+1)
def tri (j : Int) := j*(j-1)
def term (k l n : Int) := pent n + 2*(k+7*l)*n
def eta (k b : Int) := (k-3)*b-2*b*b

theorem skip (k l n : Int) :
    98*l + term k l n = 14*(10-k) + term k (l-3) (n+7) := by
  unfold term pent
  grind

theorem residual (k l b : Int) :
    14*(10-k) + term k (l-3) b = pent b + 2*k*b + 14*(10-k-3*b+b*l) := by
  unfold term pent
  grind

theorem sectionShift (k b : Int) : pent b + 2*k*b - 2*eta k b = 7*b*(b+1) := by
  unfold pent eta
  grind

def opposite (b j : Int) := 1-2*(7-b)-j
def color (j : Int) := decide (j%2 = 1)

def reflection (b : Int) : Match Int color where
  mate := opposite b
  back j := by unfold opposite; omega
  flip j := by unfold color opposite; apply Bool.eq_iff_iff.mpr; simp; omega

def rightCost (k b L j : Int) :=
  7*tri j + 98*j + 14*(10-k-3*b+b*(L-j))

theorem reflected (k b L j : Int) :
    rightCost k b L ((reflection b).mate j) = rightCost k b L j := by
  unfold rightCost tri
  simp only [reflection,opposite]
  grind

def zeroAt (k b L : Int) (w : Int) :
    Match {j : Int // rightCost k b L j = w} (fun j => color j.val) where
  mate j := ⟨(reflection b).mate j.val,(reflected _ _ _ _).trans j.property⟩
  back _ := Subtype.ext ((reflection b).back _)
  flip _ := (reflection b).flip _

-- Left-hand convolution after the cutoff paths have been completed.
theorem leftFirst (l j : Int) : 7*tri j + 98*j + 98*l = 7*tri j + 98*(l+j) := by omega

theorem leftSecond (k j : Int) :
    7*tri j + 98*j + 14*(10-k) = 7*tri (j+7) - 14*(11+k) := by
  unfold tri
  grind

theorem charge (l j : Int) : l - 3 + (j+7) = l+j+4 := by omega

theorem signs (j : Int) : color (j+7) = !(color j) := by
  unfold color
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem shiftedWeight (u v l j k : Int)
    (h : u+7*tri j+98*(l+j) = v+7*tri (j+7)-14*(11+k)) :
    v+7*tri (j+7) = u+7*tri j+14*(11+k+7*(l+j)) := by omega

theorem bilateralReflect (a d n : Int) (h : 2*a+1 = 3*d) :
    pent (-n-d) + 2*a*(-n-d) = pent n + 2*a*n ∧ color (-n-d) = !(color n) := by
  constructor
  · unfold pent
    have e := congrArg (fun x => x*(2*n+d)) h
    grind
  · unfold color; apply Bool.eq_iff_iff.mpr; simp; omega

theorem bilateralTranslate (a d e n : Int) (h : 2*a+1 = 6*d+e) (s : e = 1 ∨ e = -1) :
    3*(pent n+2*a*n-pent (e*(n+d))) = -a*(a+1) := by
  unfold pent
  rcases s with rfl|rfl
  · rw [show a = 3*d by omega]
    grind
  · rw [show a = 3*d-1 by omega]
    grind

theorem noEmpty (k l a : Int) (hk : 0 ≤ k ∧ k ≤ 2) (e : a = k+7*l)
    (h : 7 ∣ (2*a+1)^2) : False := by
  obtain ⟨u,hu⟩ := h
  have g : (2*k+1)^2 = 7*(u-4*l*(2*k+1)-28*l*l) := by
    subst a
    grind
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp only [Int.pow_succ,Int.pow_zero] at g <;> omega
end Seven.Shift
#print axioms Seven.Shift.zeroAt
#print axioms Seven.Shift.noEmpty
