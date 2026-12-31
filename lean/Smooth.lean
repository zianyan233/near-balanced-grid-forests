import Compare

/-! Finite Abel summation for a central strip with a geometric bias.
Use mass zero at the far endpoint. No estimate worsens with strip length. -/
namespace Contour
noncomputable section
open Finset

def series (q : ℝ) (x : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range m, q^j * x j

theorem shifted (q : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, q^(j+1) * x (j+1) = series q x m + q^m*x m - x 0 := by
  unfold series
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,sum_range_succ];ring

theorem current (q : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, q^(j+1) * x j = q * series q x m := by
  unfold series
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_succ];ring

theorem abel {q a : ℝ} {m : ℕ} {x b : ℕ → ℝ} (hq : 0 ≤ q)
    (hx : x m = 0) (hb : b m = 0) (nn : 0 ≤ x 0) (nb : 0 ≤ b 0) (ha : 0 ≤ a)
    (h : ∀ j < m, |x (j+1)-x j| ≤ a*(x j+x (j+1))+ b j + b (j+1)) :
    |(1-q)*series q x m - x 0| ≤ (1+q)*(a*series q x m+series q b m) := by
  let f (j : ℕ) := q^(j+1) * (x (j+1)-x j)
  have e : ∑ j ∈ range m, f j = (1-q)*series q x m - x 0 := by
    unfold f
    simp only [mul_sub,sum_sub_distrib,shifted,current,hx]
    ring
  rw [← e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range m, (a*(q^(j+1)*x j + q^(j+1)*x (j+1)) +
        q^(j+1)*b j + q^(j+1)*b (j+1)) := by
      refine sum_le_sum ?_
      intro j hj
      have t := pow_nonneg hq (j+1)
      unfold f
      rw [abs_mul,abs_of_nonneg t]
      linarith [mul_le_mul_of_nonneg_left (h j (mem_range.mp hj)) t]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
        shifted,shifted,current,current,hx,hb]
      linarith [mul_nonneg ha nn]

theorem two_sided {q a : ℝ} {m : ℕ} {x b : ℕ → ℝ} (hq : 0 ≤ q)
    (hx : x m = 0) (hb : b m = 0) (nn : 0 ≤ x 0) (nb : 0 ≤ b 0) (ha : 0 ≤ a)
    (h : ∀ j < m, |x (j+1)-x j| ≤ a*(x j+x (j+1))+ b j + b (j+1)) :
    |(1-q)*(2*series q x m - x 0) - (1+q)*x 0| ≤
      2*(1+q)*(a*series q x m+series q b m) := by
  rw [show (1-q)*(2*series q x m - x 0) - (1+q)*x 0 =
    2*((1-q)*series q x m - x 0) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abel hq hx hb nn nb ha h]

#print axioms abel
#print axioms two_sided
end
end Contour
