import Smooth

/-! The half-line is doubled off zero. For a label-invariant event this
is the geometric ensemble, since label reversal pairs opposite offsets. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}
  (P : Pair g → Prop) (R : Finset V) (m : ℕ) (q a : ℝ)

def weighted := series q (fun j => mass P (m+j)) m
def soft := 2 * weighted P m q - mass P m
def waste := series q (fun j => loss R P (m+j) a) m

omit [LinearOrder V] in
theorem end_layer (h : Fintype.card V = m+m) : layer P (m+m) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hf
  obtain ⟨v,hv⟩ := F.both false
  have b : F.volume < Fintype.card V := by
    unfold volume
    rw [← card_univ]
    refine card_lt_card ⟨filter_subset _ _,?_⟩
    intro j
    have t := (mem_filter.mp (j (mem_univ v))).2
    simp [hv] at t
  rw [h,((in_layer _ _).mp hf).2] at b
  exact (lt_irrefl _) b

theorem weighted_error (h : Fintype.card V = m+m) (s : stable R P)
    (hg : bounded g R) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    |(1-q)*soft P m q - (1+q)*mass P m| ≤
      2*(1+q)*(a*weighted P m q+waste P R m q a) := by
  apply two_sided (m := m) (x := fun j => mass P (m+j)) (b := fun j => loss R P (m+j) a)
    hq _ _ _ _ ha
  · intro j _
    rw [← Nat.add_assoc]
    exact adjacent R P (m+j) s ha hg
  · simp [mass,end_layer P m h]
  · simp [loss,exceptional,end_layer P m h]
  · unfold mass;positivity
  · unfold loss;positivity

omit [LinearOrder V] in
theorem mass_soft (hm : 0 < m) (hq : 0 ≤ q) :
    mass P m ≤ weighted P m q ∧ weighted P m q ≤ soft P m q := by
  have t : mass P m ≤ weighted P m q := by
    unfold weighted series
    have b := single_le_sum (s := range m) (f := fun j => q^j * mass P (m+j))
      (fun j _ => by unfold mass; positivity) (mem_range.mpr hm)
    simpa using b
  exact ⟨t,by unfold soft;linarith⟩

omit [LinearOrder V] in
theorem weighted_mono (hq : 0 ≤ q) : weighted P m q ≤
    weighted (fun _ : Pair g => True) m q := by
  unfold weighted series
  exact sum_le_sum (s := range m) fun j _ => mul_le_mul_of_nonneg_left (mass_le_total P (m+j)) (pow_nonneg hq j)

theorem waste_mono (hq : 0 ≤ q) : waste P R m q a ≤
    waste (fun _ : Pair g => True) R m q a := by
  unfold waste series
  refine sum_le_sum ?_
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq j)
  unfold loss
  apply Nat.cast_le.mpr
  apply card_le_card
  intro F h
  obtain ⟨hf,z⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(in_layer _ _).mpr ⟨trivial,((in_layer P _).mp hf).2⟩,z⟩


theorem ratio_error {p c w z l r d : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hp : 0 ≤ p) (hs : p ≤ c) (hr : 0 < r)
    (hf : |r*w-l*p| ≤ d) (ht : |r*z-l*c| ≤ d) :
    |w/z-p/c| ≤ 2*d/(r*z) := by
  have u : |(r*w-l*p)*c-(r*z-l*c)*p| ≤ d*c+d*p := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_nonneg hp]
    exact add_le_add (mul_le_mul_of_nonneg_right hf hc.le)
      (mul_le_mul_of_nonneg_right ht hp)
  have z0 : 0 ≤ d := (abs_nonneg _).trans ht
  rw [show (r*w-l*p)*c-(r*z-l*c)*p = r*(w*c-p*z) by ring,abs_mul,abs_of_pos hr] at u
  rw [div_sub_div _ _ hz.ne' hc.ne',abs_div,abs_of_pos (mul_pos hz hc)]
  rw [div_le_div_iff₀ (mul_pos hz hc) (mul_pos hr hz)]
  have v : r*|w*c-p*z| ≤ 2*d*c := by linarith [mul_le_mul_of_nonneg_left hs z0]
  rw [mul_comm z p]
  linarith [mul_le_mul_of_nonneg_right v hz.le]

theorem local_law (h : Fintype.card V = m+m) (hm : 0 < m)
    (s : stable R P) (hg : bounded g R) (hq : 0 ≤ q) (hu : q < 1)
    (ha : 0 ≤ a) (hc : 0 < total g m) :
    let All := fun _ : Pair g => True
    let Z := soft All m q
    |soft P m q/Z - mass P m/total g m| ≤
      2*(2*(1+q)*(a*Z+waste All R m q a))/((1-q)*Z) := by
  let All := fun _ : Pair g => True
  have w := mass_soft All m q hm hq
  have z : 0 < soft All m q := hc.trans_le (w.1.trans w.2)
  have t : 0 ≤ 2*(1+q) := by positivity
  apply ratio_error (l := 1+q) hc z (by unfold mass;positivity)
    (mass_le_total P m) (sub_pos.mpr hu)
  · apply (weighted_error P R m q a h s hg hq ha).trans
    apply mul_le_mul_of_nonneg_left _ t
    exact add_le_add (mul_le_mul_of_nonneg_left ((weighted_mono P m q hq).trans w.2) ha)
      (waste_mono P R m q a hq)
  · apply (weighted_error All R m q a h (fun _ _ _ _ => trivial) hg hq ha).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left w.2 ha) le_rfl) t

#print axioms weighted_error
#print axioms local_law
end
end Contour.Pair
