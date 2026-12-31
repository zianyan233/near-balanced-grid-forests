import Degree

/-! Exponential tilt on any finite family closed under the site's
involutions. This need not be a single orbit. -/
namespace Contour.Pair
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}
    (F : Pair g) (v : V) (R : Finset V) (t : ℝ)

def separated (g : Board V) (R : Finset V) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬g.adj x y
def closed (A : Finset (Pair g)) (R : Finset V) : Prop :=
  ∀ v ∈ R, ∀ F ∈ A, F.toggle v ∈ A

def tilt : ℝ := exp (t * F.bias R - t^2/2 * F.num R)
def factor : ℝ := exp (t * F.signAt v - t^2/2 * F.unitAt v)

theorem tilt_insert (hv : v ∉ R) :
    F.tilt (insert v R) t = F.factor v t * F.tilt R t := by
  simp only [tilt,factor,bias,num,sum_insert hv,← exp_add]
  congr 1
  ring

theorem tilt_away (hv : v ∉ R) (h : separated g (insert v R)) :
    (F.toggle v).tilt R t = F.tilt R t := by
  have z : ∀ w ∈ R, (F.toggle v).signAt w = F.signAt w ∧
      (F.toggle v).unitAt w = F.unitAt w := by
    intro w hw
    have d : w ≠ v := by rintro rfl;exact hv hw
    exact F.other_site v d (h w (mem_insert_of_mem hw) v (mem_insert_self _ _) d)
  have a : (F.toggle v).bias R = F.bias R :=
    sum_congr rfl fun w hw => (z w hw).1
  have b : (F.toggle v).num R = F.num R :=
    sum_congr rfl fun w hw => (z w hw).2
  simp only [tilt,a,b]

theorem exp_pair (a : ℝ) :
    exp (a - a^2/2) + exp (-a - a^2/2) ≤ 2 := by
  rw [exp_sub,exp_sub,← add_div,div_le_iff₀ (exp_pos _)]
  have h := cosh_le_exp_half_sq a
  rw [cosh_eq] at h
  linarith

theorem one_site : F.factor v t + (F.toggle v).factor v t ≤ 2 := by
  unfold factor
  rw [(F.negate v).1,(F.negate v).2]
  by_cases h : F.Active v
  · cases e : F.red v
    · simpa [signAt,chosen,e,unitAt,h,add_comm] using exp_pair t
    · simpa [signAt,chosen,e,unitAt,h] using exp_pair t
  simp [signAt,chosen,unitAt,h]
  norm_num

theorem pair_bound (hv : v ∉ R) (h : separated g (insert v R)) :
    F.tilt (insert v R) t + (F.toggle v).tilt (insert v R) t ≤ 2 * F.tilt R t := by
  rw [F.tilt_insert v R t hv,(F.toggle v).tilt_insert v R t hv,
    F.tilt_away v R t hv h,← add_mul]
  exact mul_le_mul_of_nonneg_right (F.one_site v t) (exp_pos _).le

theorem tilted_sum (A : Finset (Pair g)) (h : separated g R) (ha : closed A R) :
    ∑ F ∈ A, F.tilt R t ≤ (A.card : ℝ) := by
  induction R using Finset.induction_on with
  | empty => simp [tilt,bias,num]
  | @insert v R hv ih =>
    have hr : separated g R :=
      fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have hc : closed A R := fun x hx => ha x (mem_insert_of_mem hx)
    have f := ha v (mem_insert_self _ _)
    have eq : ∑ F ∈ A, (F.toggle v).tilt (insert v R) t =
        ∑ F ∈ A, F.tilt (insert v R) t :=
      sum_bij' (fun F _ => F.toggle v) (fun F _ => F.toggle v) f f
        (fun F _ => F.twice v) (fun F _ => F.twice v) (fun _ _ => rfl)
    have z := sum_le_sum (s := A) fun F _ => F.pair_bound v R t hv h
    rw [sum_add_distrib,eq,← mul_sum] at z
    linarith [ih hr hc]

#print axioms tilted_sum
end
end Contour.Pair
