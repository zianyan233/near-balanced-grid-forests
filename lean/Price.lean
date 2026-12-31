import Strip
import Mathlib.Data.Finset.Max

/-! Sum the stratum inequalities uniformly in the number of cut lengths. -/
namespace Contour
noncomputable section
open Finset Real

def decrement (i : ℕ) : ℝ := 1/(i:ℝ) - 1/((i:ℝ)+1)

theorem reciprocal_tail (S : Finset ℕ) (r : ℕ) (hr : 0 < r) (h : ∀ i ∈ S, r ≤ i) :
    ∑ i ∈ S, decrement i ≤ 1/(r:ℝ) := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let k := S.min' hn
      have hk : k ∈ S := min'_mem S hn
      have p := h k hk
      have b := ih _ (erase_ssubset hk) (k+1) (by omega) (by
        intro i hi
        obtain ⟨u,f⟩ := mem_erase.mp hi
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le S i f) u.symm))
      rw [← add_sum_erase S _ hk]
      unfold decrement at *
      push_cast at b
      have z : (r:ℝ) ≤ k := by exact_mod_cast p
      linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ)<r) z]
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

theorem payment {M T a : ℝ} {i r : ℕ} (hr : 12 ≤ r) (hi : r ≤ i)
    (hm : 0 ≤ M) (ht : T ≤ (r:ℝ)^10*M) (ha : 1/(r:ℝ) ≤ a) :
    6*T/(i:ℝ)^14 ≤ (a*M)*decrement i := by
  have x : (12:ℝ) ≤ r := by exact_mod_cast hr
  have y : (r:ℝ) ≤ i := by exact_mod_cast hi
  have rp : 0 < (r:ℝ) := by linarith
  have ip : 0 < (i:ℝ) := by linarith
  have d : decrement i = 1 / ((i:ℝ)*(i+1)) := by
    unfold decrement;field_simp;ring
  rw [d]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha hm) (by positivity))
  field_simp
  have t : 6*((i:ℝ)+1) ≤ (i:ℝ)^2 := by nlinarith
  calc
    _ ≤ 6 * ((r:ℝ)^10*M) * r * ((i:ℝ)+1) := by gcongr
    _ = (r:ℝ)^11 * (6*((i:ℝ)+1)) * M := by ring
    _ ≤ (i:ℝ)^11 * (i:ℝ)^2 * M := by gcongr
    _ = _ := by ring

namespace Pair.Stratum
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}
  {a : ℝ} {R : Finset V} {T : Finset (V → V → Prop)} (B : Stratum g R a T)

structure Cheap (i : ℕ) : Prop where
  short : 1 ≤ i
  trees : B.treeCap ≤ (i:ℝ)^3*T.card
  rare : (B.missed.card : ℝ) ≤ T.card/(i:ℝ)^14
  code : (i:ℝ)^17 ≤ 2^B.h
  tilt : 17*log (i:ℝ) ≤ B.e^2 * B.L/4

theorem cut_price {i : ℕ} (h : B.Cheap i) : B.price ≤ 6*T.card/(i:ℝ)^14 := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast h.short
  have c : 1/(2:ℝ)^B.h ≤ 1/(i:ℝ)^17 := one_div_le_one_div_of_le (by positivity) h.code
  have f : exp (-(B.e^2*B.L/4)) ≤ 1/(i:ℝ)^17 := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact_mod_cast h.tilt
  unfold price
  calc
    _ ≤ T.card/(i:ℝ)^14 + ((i:ℝ)^3*T.card) * (1/(i:ℝ)^17+4*(1/(i:ℝ)^17)) := by
      have nn : 0 ≤ B.treeCap := by unfold treeCap;positivity
      gcongr
      · exact h.rare
      · exact h.trees
    _ = _ := by field_simp;ring

#print axioms cut_price
#print axioms payment
end Pair.Stratum
end
end Contour
