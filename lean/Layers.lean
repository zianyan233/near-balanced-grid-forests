import Conductance

/-! Adjacent volume layers. The test P need only be preserved by
allowed leaf transfers. It need not define a frequent event. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}
   (R : Finset V) (P : Pair g → Prop) (j : ℕ)

def stable : Prop := ∀ v ∈ R, ∀ F, P F → P (F.toggle v)

def layer : Finset (Pair g) :=
  let _ := Fintype.ofFinite (Pair g)
  univ.filter (fun F => P F ∧ F.volume = j)

omit [LinearOrder V] in
theorem in_layer {F : Pair g} : F ∈ layer P j ↔ P F ∧ F.volume = j := by
  unfold layer
  let _ := Fintype.ofFinite (Pair g)
  simp

def emit (A : Finset (Pair g)) (v : V) (b : Bool) :=
  A.filter (fun F => F.Active v ∧ F.red v = b)

omit [Fintype V] in
theorem filtered_flow (A : Finset (Pair g)) (v : V) (b : Bool) :
    ∑ F ∈ A, F.transfer R v b = ∑ F ∈ emit A v b, F.transfer R v b := by
  apply (sum_subset (filter_subset _ A) ?_).symm
  intro F hm hn
  exact F.absent R v b (fun h => hn (mem_filter.mpr ⟨hm,h⟩))

theorem mass_balance (s : stable R P) :
    ∑ F ∈ layer P j, F.flow R false = ∑ F ∈ layer P (j+1), F.flow R true := by
  unfold flow
  rw [sum_comm, sum_comm (s := layer P (j+1))]
  apply sum_congr rfl
  intro v hv
  rw [filtered_flow R (layer P j),filtered_flow R (layer P (j+1))]
  refine sum_bij' (fun F _ => F.toggle v) (fun F _ => F.toggle v) ?_ ?_
    (fun F _ => F.twice v) (fun F _ => F.twice v) ?_
  · intro F hm
    obtain ⟨h,a,b⟩ := mem_filter.mp hm
    obtain ⟨f,d⟩ := (in_layer P j).mp h
    have t := (switched a).changed
    rw [b] at t
    exact mem_filter.mpr ⟨(in_layer P _).mpr ⟨s v hv F f,by rw [plus_one a b,d]⟩,
      (switched a).after,by simpa using t⟩
  · intro F hm
    obtain ⟨h,a,b⟩ := mem_filter.mp hm
    obtain ⟨f,d⟩ := (in_layer P _).mp h
    have t := (switched a).changed
    rw [b] at t
    exact mem_filter.mpr ⟨(in_layer P j).mpr ⟨s v hv F f,
      Nat.add_right_cancel ((minus_one a b).trans d)⟩,
      (switched a).after,by simpa using t⟩
  · intro F hm
    obtain ⟨_,a,b⟩ := mem_filter.mp hm
    exact pay_reverse R false a b

def exceptional (A : Finset (Pair g)) (a : ℝ) : Finset (Pair g) :=
  A.filter fun F => ¬F.regular R a

omit [Fintype V] in
theorem flow_cost (A : Finset (Pair g)) (b : Bool) {a : ℝ} (ha : 0 ≤ a)
    (hg : bounded g R) :
    |2 * ∑ F ∈ A, F.flow R b - (A.card : ℝ)| ≤
      a * A.card + ((exceptional R A a).card : ℝ) := by
  have k : ∑ F ∈ A, (if ¬ F.regular R a then (1:ℝ) else 0) =
      ((exceptional R A a).card : ℝ) := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
    rfl
  have m : ∑ _F ∈ A, (1:ℝ) = A.card := by simp
  calc
    _ = |∑ F ∈ A, (2 * F.flow R b - 1)| := by rw [sum_sub_distrib,← mul_sum,m]
    _ ≤ ∑ F ∈ A, |2 * F.flow R b - 1| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ A, (a + if ¬ F.regular R a then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro F _
      by_cases h : F.regular R a
      · simpa [h] using F.nearly_half R b ha hg h
      rw [ite_eq_left h,abs_le]
      constructor <;> linarith [F.flow_nn R b,F.flow_le R b]
    _ = _ := by rw [sum_add_distrib,k,sum_const,nsmul_eq_mul,mul_comm]

def mass : ℝ := (layer P j).card
def loss (a : ℝ) : ℝ := (exceptional R (layer P j) a).card

theorem adjacent (s : stable R P) {a : ℝ} (ha : 0 ≤ a) (hg : bounded g R) :
    |mass P (j+1) - mass P j| ≤ a * (mass P j + mass P (j+1)) +
      loss R P j a + loss R P (j+1) a := by
  have p := abs_le.mp (flow_cost R (layer P j) false ha hg)
  have q := abs_le.mp (flow_cost R (layer P (j+1)) true ha hg)
  rw [mass_balance R P j s] at p
  unfold mass loss
  rw [abs_le];constructor <;> linarith

#print axioms mass_balance
#print axioms flow_cost
#print axioms adjacent
end
end Contour.Pair
