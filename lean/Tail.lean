import Tilt

/-! An explicit, invariant superset suffices: we ask for a single active
site in a known window S, not for preservation of the volume or cut size. -/
namespace Contour.Pair
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}
  (A : Finset (Pair g)) (R : Finset V) (L e : ℝ)

theorem estimate (h : separated g R) (ha : closed A R)
    (p : Pair g → Prop) (t : ℝ)
    (ht : ∀ F ∈ A, p F → e^2*L/4 ≤ t * F.bias R - t^2/2 * F.num R) :
    ((A.filter p).card : ℝ) ≤ (A.card : ℝ) * exp (-(e^2*L/4)) := by
  have hm : ∑ _F ∈ A.filter p, exp (e^2*L/4) ≤ ∑ F ∈ A, F.tilt R t := by
    refine le_trans (b := ∑ F ∈ A.filter p, F.tilt R t) ?_
      (sum_le_sum_of_subset_of_nonneg (filter_subset p A) (fun _ _ _ => (exp_pos _).le))
    refine sum_le_sum ?_
    intro F hF
    obtain ⟨h1,h2⟩ := mem_filter.mp hF
    exact exp_le_exp.mpr (ht F h1 h2)
  rw [sum_const,nsmul_eq_mul] at hm
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact hm.trans (tilted_sum R t A h ha)

theorem tail_bound (he : 0 ≤ e) (h : separated g R) (ha : closed A R)
    (hs : ∀ F ∈ A, F.num R ≤ 2*L) :
    ((A.filter (fun F => e*L < |F.bias R|)).card : ℝ) ≤
      2 * (A.card : ℝ) * exp (-(e^2*L/4)) := by
  let pos (F : Pair g) := e*L < F.bias R
  let neg (F : Pair g) := F.bias R < -(e*L)
  have hp := estimate A R L e h ha pos (e/2) (by
    intro F hf a
    unfold pos at a
    nlinarith [mul_le_mul_of_nonneg_left (hs F hf) (sq_nonneg e),
      mul_le_mul_of_nonneg_left a.le he])
  have hn := estimate A R L e h ha neg (-(e/2)) (by
    intro F hf a
    unfold neg at a
    nlinarith [mul_le_mul_of_nonneg_left (hs F hf) (sq_nonneg e),
      mul_le_mul_of_nonneg_left a.le he])
  have sub : (A.filter (fun F => e*L < |F.bias R|)) ⊆ A.filter pos ∪ A.filter neg := by
    intro F hf
    obtain ⟨a,b⟩ := mem_filter.mp hf
    rcases lt_abs.mp b with r|r
    · exact mem_union_left _ (mem_filter.mpr ⟨a,r⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a,by unfold neg;linarith⟩)
  have m := (card_le_card sub).trans (card_union_le _ _)
  have j : ((A.filter (fun F => e*L < |F.bias R|)).card : ℝ) ≤
      ((A.filter pos).card : ℝ) + ((A.filter neg).card : ℝ) := by exact_mod_cast m
  linarith

def visible (F : Pair g) (S : Finset V) : Prop := ∃ x ∈ S, F.Active x

theorem preserve (F : Pair g) (h : separated g R) {v : V} (hv : v ∈ R)
    {w : V} (hw : w ∈ R) : (F.toggle v).Active w ↔ F.Active w := by
  by_cases a : w = v
  · subst w; exact F.toggle_active v
  exact (F.local_action a (h w hw v hv a)).1

variable [Finite V]

def family (g : Board V) (R S : Finset V) (L : ℝ) : Finset (Pair g) :=
  @Finset.filter _ (fun F : Pair g => F.num R ≤ 2*L ∧ F.visible (R ∩ S)) _
    (@Finset.univ _ (Fintype.ofFinite (Pair g)))

theorem mem_family {S : Finset V} {F : Pair g} :
    F ∈ family g R S L ↔ F.num R ≤ 2*L ∧ F.visible (R ∩ S) := by
  unfold family
  let _ := Fintype.ofFinite (Pair g)
  simp

theorem family_closed (S : Finset V) (h : separated g R) :
    closed (family g R S L) R := by
  intro v hv F hf
  obtain ⟨u,x,hx,t⟩ := (mem_family R L).mp hf
  apply (mem_family R L).mpr
  refine ⟨?_,x,hx,(F.preserve R h hv (mem_inter.mp hx).1).mpr t⟩
  have z : R.filter (F.toggle v).Active = R.filter F.Active := by
    ext y
    simp only [mem_filter]
    exact and_congr_right fun hy => F.preserve R h hv hy
  rw [num_card,z,← num_card]
  exact u

theorem visible_tail (S : Finset V) (he : 0 ≤ e) (h : separated g R) :
    (((family g R S L).filter (fun F => e*L < |F.bias R|)).card : ℝ) ≤
      2 * ((family g R S L).card : ℝ) * exp (-(e^2*L/4)) :=
  tail_bound _ R L e he h (family_closed R L S h)
    (fun _ hF => ((mem_family R L).mp hF).1)

#print axioms tail_bound
#print axioms visible_tail
end
end Contour.Pair
