import Plant
import Degree

/-! A uniform finite-energy estimate from local completions. There is
no independence assumption on the success indicators. -/
namespace Contour
noncomputable section
open Finset
open scoped Classical

variable {X I : Type*}

structure Trials (A : Finset X) (I : Type*) (b : ℕ) where
  success : I → X → Prop
  fill : I → X → X
  old : I → X → Bits b
  stays : ∀ i, ∀ x ∈ A, fill i x ∈ A
  wins : ∀ i, ∀ x ∈ A, success i (fill i x)
  remote : ∀ i j, i ≠ j → ∀ x ∈ A, success j (fill i x) → success j x
  recover : ∀ i, ∀ x ∈ A, ∀ y ∈ A, fill i x = fill i y → old i x = old i y → x = y

namespace Trials
variable {b : ℕ} {A : Finset X} (T : Trials A I b)

def avoid (S : Finset I) : Finset X := A.filter fun x => ∀ i ∈ S, ¬ T.success i x

theorem add_trial (S : Finset I) (i : I) (hi : i ∉ S) :
    ((T.avoid (insert i S)).card : ℝ) ≤
      (1 - 1/(2:ℝ)^b) * (T.avoid S).card := by
  let U := T.avoid S
  let B := U.filter (T.success i)
  have k : U.card ≤ (B ×ˢ (univ : Finset (Bits b))).card := by
    refine count_code (fun x _ => (T.fill i x,T.old i x)) ?_ ?_
    · intro x hx
      obtain ⟨a,z⟩ := mem_filter.mp hx
      have h : T.fill i x ∈ U := by
        apply mem_filter.mpr
        refine ⟨T.stays i x a,?_⟩
        intro j hj w
        exact z j hj (T.remote i j (by rintro rfl;exact hi hj) x a w)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h,T.wins i x a⟩,mem_univ _⟩
    · intro x f y h eq
      exact T.recover i x (mem_filter.mp f).1 y (mem_filter.mp h).1
        (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  rw [card_product,bits] at k
  have sub : T.avoid (insert i S) = U.filter (fun x => ¬T.success i x) := by
    ext x
    simp [U,avoid,and_left_comm,and_comm]
  have t : (B.card : ℝ) + (T.avoid (insert i S)).card = (U.card : ℝ) := by
    rw [sub]
    exact_mod_cast card_filter_add_card_filter_not (s := U) (T.success i)
  have m : (U.card : ℝ) / 2^b ≤ (B.card : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast k)
  change _ ≤ (1 - 1/(2:ℝ)^b) * (U.card : ℝ)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

theorem failure (S : Finset I) : ((T.avoid S).card : ℝ) ≤
    (1-1/(2:ℝ)^b)^S.card * (A.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i S hi ih =>
    have k : 0 ≤ 1-1/(2:ℝ)^b := sub_nonneg.mpr
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    apply (T.add_trial S i hi).trans
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih k

#print axioms failure
end Trials
end
end Contour
