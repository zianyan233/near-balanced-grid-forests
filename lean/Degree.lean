import Switch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Counts use only allowed sites R. No regularity of the vertex set,
choice of color classes, or boundary convention is built in. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}
    (F : Pair g) (R : Finset V) (v : V) (b : Bool)

def unitAt : ℝ := if F.Active v then 1 else 0
def chosen : ℝ := if F.red v = b then F.unitAt v else 0
def signAt : ℝ := F.chosen v true - F.chosen v false
def num : ℝ := ∑ w ∈ R, F.unitAt w
def side : ℝ := ∑ w ∈ R, F.chosen w b
def bias : ℝ := ∑ w ∈ R, F.signAt w

theorem nonneg_indicator : 0 ≤ F.unitAt v := by unfold unitAt; split <;> norm_num
theorem nonneg_side : 0 ≤ F.chosen v b := by
  unfold chosen; split
  · exact F.nonneg_indicator v
  · norm_num
theorem num_nn : 0 ≤ F.num R := sum_nonneg fun w _ => F.nonneg_indicator w
theorem side_nn : 0 ≤ F.side R b := sum_nonneg fun w _ => F.nonneg_side w b

theorem num_card : F.num R = ((R.filter F.Active).card : ℝ) := by
  simp [num,unitAt]

theorem num_split : F.side R true + F.side R false = F.num R := by
  unfold side num
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases h : F.red x <;> simp [chosen,h]

theorem bias_split : F.bias R = F.side R true - F.side R false := by
  simp [bias,signAt,side,sum_sub_distrib]

theorem toggle_active : (F.toggle v).Active v ↔ F.Active v := by
  by_cases h : F.Active v
  · exact iff_of_true (switched h).after h
  rw [idle h]

theorem negate : (F.toggle v).signAt v = -F.signAt v ∧
    (F.toggle v).unitAt v = F.unitAt v := by
  have e : (F.toggle v).unitAt v = F.unitAt v := by simp [unitAt,toggle_active]
  refine ⟨?_,e⟩
  by_cases h : F.Active v
  · have t := (switched h).changed
    cases hr : F.red v <;> cases hs : (F.toggle v).red v <;>
      simp_all only [signAt,chosen,ne_eq,not_true_eq_false,Bool.false_eq_true,
        Bool.true_eq_false,ite_true,ite_false,zero_sub,sub_zero,neg_neg]
  simp [idle h,signAt,chosen,unitAt,h]

theorem other_site {w : V} (hw : w ≠ v) (hn : ¬g.adj w v) :
    (F.toggle v).signAt w = F.signAt w ∧ (F.toggle v).unitAt w = F.unitAt w := by
  obtain ⟨h,t⟩ := F.local_action hw hn
  simp only [signAt,chosen,unitAt,h,t,and_self]

theorem num_change (hv : (R.filter (fun w => g.adj w v)).card ≤ 4) :
    (F.toggle v).num R ≤ F.num R + 4 := by
  have h : (F.toggle v).num R - F.num R ≤
      ∑ w ∈ R, (if g.adj w v then (1:ℝ) else 0) := by
    unfold num
    rw [← sum_sub_distrib]
    refine sum_le_sum ?_
    intro w _
    by_cases a : g.adj w v
    · rw [ite_eq_left a]
      have h1 : (F.toggle v).unitAt w ≤ 1 := by unfold unitAt;split <;> norm_num
      linarith [F.nonneg_indicator w]
    rw [ite_eq_right a]
    by_cases z : w = v
    · subst w;rw [(F.negate v).2,sub_self]
    rw [(F.other_site v z a).2,sub_self]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have t : ((R.filter (fun w => g.adj w v)).card : ℝ) ≤ 4 := by exact_mod_cast hv
  linarith

variable [Fintype V]
def volume : ℕ := (univ.filter (fun x => F.red x = true)).card

theorem plus_one {F : Pair g} {v : V} (h : F.Active v) (c : F.red v = false) :
    (F.toggle v).volume = F.volume + 1 := by
  have m := switched h
  have t : (F.toggle v).red v = true := by
    have e := m.changed
    rw [c] at e
    cases r : (F.toggle v).red v <;> simp [r] at e ⊢
  have e : (univ.filter fun x => (F.toggle v).red x = true) =
      insert v (univ.filter fun x => F.red x = true) := by
    ext w
    by_cases a : w = v
    · simp [a,t]
    simp [m.unpainted w a,a]
  unfold volume
  rw [e,card_insert_of_notMem (by simp [c])]

theorem minus_one {F : Pair g} {v : V} (h : F.Active v) (c : F.red v = true) :
    (F.toggle v).volume + 1 = F.volume := by
  have t : (F.toggle v).red v = false := by
    have e := (switched h).changed
    rw [c] at e
    cases r : (F.toggle v).red v <;> simp [r] at e ⊢
  simpa only [twice] using (plus_one (switched h).after t).symm

#print axioms num_change
#print axioms plus_one
#print axioms minus_one
end
end Contour.Pair
