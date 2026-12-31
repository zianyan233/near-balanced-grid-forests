import Degree
/-! A site carries the reciprocal of the *larger* of the two available
degrees. Thus the weight is exactly reversible even on exceptional layers. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}
   (F : Pair g) (R : Finset V) (v : V) (b : Bool)

def transfer : ℝ := F.chosen v b / max (F.num R) ((F.toggle v).num R)
def flow : ℝ := ∑ w ∈ R, F.transfer R w b

theorem pay_reverse {F : Pair g} {v : V} (a : F.Active v) (h : F.red v = b) :
    F.transfer R v b = (F.toggle v).transfer R v (!b) := by
  have t : (F.toggle v).red v = !b := by
    have e := (switched a).changed
    rw [h] at e
    cases b <;> cases x : (F.toggle v).red v <;> simp [x] at e ⊢
  simp only [transfer,chosen,unitAt,h,t,twice,toggle_active,ite_true]
  rw [max_comm]

theorem pay_nn : 0 ≤ F.transfer R v b := div_nonneg (F.nonneg_side v b)
  (le_max_of_le_left (F.num_nn R))

theorem flow_nn : 0 ≤ F.flow R b := sum_nonneg fun w _ => F.pay_nn R w b

theorem pos_num (hv : v ∈ R) (ha : F.Active v) : 0 < F.num R := by
  rw [num_card]
  exact_mod_cast card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,ha⟩⟩

theorem absent (h : ¬(F.Active v ∧ F.red v = b)) : F.transfer R v b = 0 := by
  by_cases a : F.Active v
  · simp [transfer,chosen,show F.red v ≠ b from fun x => h ⟨a,x⟩]
  simp [transfer,chosen,unitAt,a]

theorem flow_upper : F.flow R b * F.num R ≤ F.side R b := by
  unfold flow side
  rw [sum_mul]
  apply sum_le_sum
  intro w hw
  by_cases e : F.Active w
  · have h : 0 < max (F.num R) ((F.toggle w).num R) :=
      lt_of_lt_of_le (F.pos_num R w hw e) (le_max_left _ _)
    calc
      _ ≤ F.transfer R w b * max (F.num R) ((F.toggle w).num R) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (F.pay_nn R w b)
      _ = _ := div_mul_cancel₀ _ h.ne'
  simp [transfer,chosen,unitAt,e]

theorem flow_le : F.flow R b ≤ 1 := by
  by_cases h : 0 < F.num R
  · apply le_of_mul_le_mul_right _ h
    rw [one_mul]
    apply (F.flow_upper R b).trans
    rw [← F.num_split R]
    cases b
    · exact le_add_of_nonneg_left (F.side_nn R true)
    · exact le_add_of_nonneg_right (F.side_nn R false)
  have e : F.flow R b = 0 := sum_eq_zero fun w hw =>
    F.absent R w b fun t => h (F.pos_num R w hw t.1)
  rw [e];norm_num

def bounded (g : Board V) (R : Finset V) : Prop :=
  ∀ v ∈ R, (R.filter (fun w => g.adj w v)).card ≤ 4

theorem flow_lower (hg : bounded g R) :
    F.side R b ≤ F.flow R b * (F.num R + 4) := by
  unfold side flow
  rw [sum_mul]
  refine sum_le_sum ?_
  intro w hw
  by_cases e : F.Active w
  · have h : 0 < max (F.num R) ((F.toggle w).num R) :=
      lt_of_lt_of_le (F.pos_num R w hw e) (le_max_left _ _)
    calc
      _ = F.transfer R w b * max (F.num R) ((F.toggle w).num R) :=
        (div_mul_cancel₀ _ h.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (max_le (by linarith) (F.num_change R w (hg w hw)))
        (F.pay_nn R w b)
  simp [transfer,chosen,unitAt,e]

def regular (a : ℝ) : Prop := |F.bias R| + 4 ≤ a * F.num R

theorem nearly_half {a : ℝ} (ha : 0 ≤ a) (hg : bounded g R) (h : F.regular R a) :
    |2 * F.flow R b - 1| ≤ a := by
  unfold regular at h
  have h0 : 0 < F.num R := by
    by_contra! e
    linarith [abs_nonneg (F.bias R),mul_nonpos_of_nonneg_of_nonpos ha e]
  have l : |2 * F.side R b - F.num R| = |F.bias R| := by
    rw [bias_split,← num_split]
    cases b
    · rw [show 2*F.side R false - (F.side R true + F.side R false) =
          -(F.side R true - F.side R false) by ring,abs_neg]
    · congr 1;ring
  rw [← l] at h
  have j := le_abs_self (2 * F.side R b - F.num R)
  have k := neg_le_abs (2 * F.side R b - F.num R)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < F.num R + 4 by linarith)
    linarith [F.flow_lower R b hg]
  · apply le_of_mul_le_mul_right _ h0
    linarith [F.flow_upper R b]

#print axioms pay_reverse
#print axioms flow_le
#print axioms nearly_half
end
end Contour.Pair
