import Price
import Compare

/-! Quantitative assembly. The assumptions on missed tile patterns,
tree counts and patch multiplicity enter separately. In particular no
mass estimate on a noncentral layer is assumed. -/
namespace Contour.Pair
noncomputable section
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}

structure Data (g : Board V) (R : Finset V) (m J : ℕ) (a : ℝ) where
  trees : Finset (V → V → Prop)
  split : Split g R
  degree : bounded g R
  r : ℕ
  scale : 12 ≤ r
  seed : (trees.card : ℝ) ≤ (r:ℝ)^10 * total g m
  tol : 1/(r:ℝ) ≤ a
  bins : ℕ → Finset ℕ
  large : ∀ j ≤ J, ∀ i ∈ bins j, r ≤ i
  box : ∀ j, (i : ℕ) → i ∈ bins j → Stratum g R a trees
  price : ∀ j ≤ J, ∀ i, ∀ hi : i ∈ bins j, (box j i hi).Cheap i
  cover : ∀ j ≤ J, ∀ F : Pair g, F.volume = m+j →
    ∃ i, ∃ hi : i ∈ bins j, F ∈ (box j i hi).part

namespace Data
variable {R : Finset V} {m J : ℕ} {a : ℝ} (U : Data g R m J a)
include U

theorem sum_bound (j : ℕ) (hj : j ≤ J) :
    (∑ i ∈ (U.bins j).attach, (U.box j i.1 i.2).price) ≤ a * total g m := by
  have hm : 0 ≤ total g m := by unfold total mass;positivity
  have rp : 1 ≤ (U.r:ℝ) := by
    have t : 12 ≤ (U.r:ℝ) := by exact_mod_cast U.scale
    linarith
  have t := reciprocal_tail (U.bins j) U.r (by have := U.scale;omega) (U.large j hj)
  have ht : ∑ i ∈ U.bins j, decrement i ≤ 1 :=
    t.trans (one_div_le_one_div_of_le (by norm_num) rp |>.trans (by norm_num))
  have nn : 0 ≤ a := le_trans (by positivity) U.tol
  calc
    _ ≤ ∑ i ∈ (U.bins j).attach, a * total g m * decrement i.1 := by
      apply sum_le_sum
      intro i _
      exact ((U.box j i.1 i.2).cut_price (U.price j hj _ _)).trans
        (payment U.scale (U.large j hj _ i.2) hm U.seed U.tol)
    _ = (a*total g m) * ∑ i ∈ U.bins j, decrement i := by
      rw [← mul_sum]
      exact congrArg (fun y => a * total g m * y) (sum_attach _ decrement)
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg nn hm) ht

def packet : Strip g R m J a :=
  ⟨U.trees,U.split,U.degree,le_trans (by positivity) U.tol,U.bins,U.box,U.cover,U.sum_bound⟩

theorem comparison (ha : a ≤ 1/48) (hm : 0 < total g m) (hJ : 3 ≤ J)
    (j : ℕ) (hj : j ∈ ({1,2,3} : Finset ℕ)) :
    let q := (total g m / 2) / total g (m+j)
    1/3 ≤ q ∧ q ≤ 1 ∧ |q - 1/2| ≤ 24*a :=
  U.packet.three ha hm hJ j hj

#print axioms sum_bound
#print axioms comparison
end Data
end
end Contour.Pair
