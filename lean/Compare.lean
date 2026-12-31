import Strip

/-! Stability on the central window, including the factor of two for
unordered pairs of components. All estimates are finite. -/
namespace Contour.Pair
noncomputable section

private theorem short_step {x y a M : ℝ} (h : |y-x| ≤ a*(x+y)+2*a*M)
    (ha : 0 ≤ a) (hu : a ≤ 1/4) (hx : x ≤ 2*M) : |y-x| ≤ 8*a*M := by
  have d : x+y ≤ 4*M+|y-x| := by linarith [le_abs_self (y-x)]
  linarith [mul_le_mul_of_nonneg_left d ha,
    mul_le_mul_of_nonneg_right hu (abs_nonneg (y-x))]

theorem chain (x : ℕ → ℝ) {a M : ℝ} {J : ℕ}
    (h : ∀ j, j+1 ≤ J → |x (j+1)-x j| ≤ a*(x j+x (j+1))+2*a*M)
    (ha : 0 ≤ a) (hu : a ≤ 1/4) (hm : 0 ≤ M) (hx : x 0 ≤ M)
    (j : ℕ) (hj : j ≤ J) (small : 8*j*a ≤ 1) :
    |x j - x 0| ≤ 8*j*a*M := by
  induction j with
  | zero => simp
  | succ j ih =>
    have sub := ih (Nat.le_of_succ_le hj) (by push_cast at small;linarith)
    have xj : x j ≤ 2*M := by
      have b : 8*j*a ≤ 1 := by push_cast at small;linarith
      linarith [le_abs_self (x j - x 0),mul_le_mul_of_nonneg_right b hm]
    have t := short_step (h j hj) ha hu xj
    push_cast
    linarith [abs_sub_le (x (j+1)) (x j) (x 0)]

namespace Strip
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}
  {R : Finset V} {m J : ℕ} {a : ℝ} (U : Strip g R m J a)
include U

theorem marked (P : Pair g → Prop) (s : stable R P) (hu : a ≤ 1/4)
    (j : ℕ) (hj : j ≤ J) (small : 8*j*a ≤ 1) :
    |mass P (m+j) - mass P m| ≤ 8*j*a*total g m := by
  exact chain (fun i => mass P (m+i)) (fun _ h => U.one_level P s h)
    U.nn hu (by unfold total mass;positivity) (mass_le_total P _) j hj small

theorem window (hu : a ≤ 1/4) (j : ℕ) (hj : j ≤ J) (small : 8*j*a ≤ 1) :
    |total g (m+j) - total g m| ≤ 8*j*a*total g m :=
  U.marked _ (fun _ _ _ _ => trivial) hu j hj small

theorem three (ha : a ≤ 1/48) (hm : 0 < total g m) (hJ : 3 ≤ J)
    (j : ℕ) (hj : j ∈ ({1,2,3} : Finset ℕ)) :
    let q := (total g m / 2) / total g (m+j)
    1/3 ≤ q ∧ q ≤ 1 ∧ |q - 1/2| ≤ 24*a := by
  have hj' : j ≤ 3 := by simp at hj;omega
  have j3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj'
  have t : 8*j*a ≤ 24*a := by linarith [mul_le_mul_of_nonneg_right j3 U.nn]
  have p := U.window (by linarith) j (hj'.trans hJ) (by linarith)
  have b := abs_le.mp (p.trans (mul_le_mul_of_nonneg_right t hm.le))
  have h := mul_le_mul_of_nonneg_right ha hm.le
  have h2 : total g m ≤ 2*total g (m+j) := by linarith
  have pos : 0 < total g (m+j) := by linarith
  dsimp only
  refine ⟨(le_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith),?_⟩
  have w := mul_le_mul_of_nonneg_left h2 U.nn
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pos];linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ pos];linarith

#print axioms marked
#print axioms window
#print axioms three
end Strip
end
end Contour.Pair
