import Tail
import Layers

/-! A cut-length stratum. Only deterministic geometric hypotheses:
endpoint window, cap, two independent sets, and a count of sparse states. -/
namespace Contour.Pair
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}

structure Split (g : Board V) (R : Finset V) where
  left : Finset V
  right : Finset V
  cover : R = left ∪ right
  disjoint : Disjoint left right
  sepL : separated g left
  sepR : separated g right

variable {R : Finset V} (C : Split g R)

theorem bias_add (F : Pair g) :
    F.bias R = F.bias C.left + F.bias C.right := by
  unfold bias
  calc
    _ = ∑ w ∈ C.left ∪ C.right, F.signAt w :=
      congrArg (fun S : Finset V => ∑ w ∈ S, F.signAt w) C.cover
    _ = _ := sum_union C.disjoint

theorem monotone (F : Pair g) {S : Finset V} (h : S ⊆ R) :
    F.num S ≤ F.num R :=
  sum_le_sum_of_subset_of_nonneg h fun w _ _ => F.nonneg_indicator w

variable [Finite V]
def tailSet (g : Board V) (D S : Finset V) (L e : ℝ) :=
  (family g D S L).filter (fun F => e*L < |F.bias D|)

theorem biased_member {F : Pair g} {D S : Finset V} {L e : ℝ} (hl : 0 ≤ e*L)
    (hd : D ⊆ R) (hc : F.num R ≤ 2*L) (hw : ∀ x ∈ R, F.Active x → x ∈ S)
    (h : e*L < |F.bias D|) : F ∈ tailSet g D S L e := by
  refine mem_filter.mpr ⟨(mem_family D L).mpr ⟨(F.monotone hd).trans hc,?_⟩,h⟩
  by_contra hv
  have z : F.bias D = 0 := by
    refine sum_eq_zero ?_
    intro x hx
    have t : ¬ F.Active x := fun ax => hv ⟨x,mem_inter.mpr ⟨hx,hw x (hd hx) ax⟩,ax⟩
    simp [signAt,chosen,unitAt,t]
  rw [z,abs_zero] at h
  exact (not_lt_of_ge hl) h

def sparse (R : Finset V) (A : Finset (Pair g)) (d : ℝ) :=
  A.filter fun F => F.num R < d

theorem band_cost {L e d a : ℝ} (A : Finset (Pair g)) (S : Finset V)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hl : 0 ≤ L) (hm : 2*e*L + 4 ≤ a*d)
    (hc : ∀ F ∈ A, F.num R ≤ 2*L) (hw : ∀ F ∈ A, ∀ x ∈ R, F.Active x → x ∈ S) :
    ((exceptional R A a).card : ℝ) ≤ ((sparse R A d).card : ℝ) +
        2 * (((family g C.left S L).card : ℝ) + ((family g C.right S L).card : ℝ)) *
        exp (-(e^2*L/4)) := by
  have l : C.left ⊆ R := subset_union_left.trans (le_of_eq C.cover.symm)
  have r : C.right ⊆ R := subset_union_right.trans (le_of_eq C.cover.symm)
  have sub : exceptional R A a ⊆
      sparse R A d ∪ (tailSet g C.left S L e ∪ tailSet g C.right S L e) := by
    intro F hF
    obtain ⟨f,z⟩ := mem_filter.mp hF
    by_cases q : F.num R < d
    · exact mem_union_left _ (mem_filter.mpr ⟨f,q⟩)
    apply mem_union_right
    by_cases x : e*L < |F.bias C.left|
    · exact mem_union_left _ (biased_member (mul_nonneg he hl) l (hc F f) (hw F f) x)
    by_cases y : e*L < |F.bias C.right|
    · exact mem_union_right _ (biased_member (mul_nonneg he hl) r (hc F f) (hw F f) y)
    exfalso
    apply z
    unfold regular
    rw [bias_add C]
    linarith [abs_add_le (F.bias C.left) (F.bias C.right),
      mul_le_mul_of_nonneg_left (le_of_not_gt q) ha]
  have m := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_union_le (tailSet g C.left S L e) (tailSet g C.right S L e)) _))
  have j : ((exceptional R A a).card : ℝ) ≤ ((sparse R A d).card : ℝ) +
      (((tailSet g C.left S L e).card : ℝ) + ((tailSet g C.right S L e).card : ℝ)) := by
    exact_mod_cast m
  unfold tailSet at j
  linarith [visible_tail C.left L e S he C.sepL,visible_tail C.right L e S he C.sepR]

#print axioms band_cost
end
end Contour.Pair
