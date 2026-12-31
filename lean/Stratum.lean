import Plant
import Band
import Join

/-! Combine the entropy code, invariant sign tails and tree encoding.
The certificate records the combinatorial inputs, not a layer ratio. -/
namespace Contour.Pair
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}

def allVisible (g : Board V) (S : Finset V) :=
  let _ := Fintype.ofFinite (Pair g)
  univ.filter fun F : Pair g => F.visible S

omit [Fintype V] in
theorem active_edge {F : Pair g} {v : V}
    (a : F.Active v) : ∃ w, g.adj v w ∧ F.red v ≠ F.red w := by
  obtain ⟨_,w,_,_,hw,t⟩ := a
  exact ⟨w,hw.1,t.symm⟩

structure Stratum (g : Board V) (R : Finset V) (a : ℝ)
    (T : Finset (V → V → Prop)) where
  part : Finset (Pair g)
  window : Finset V
  edges : Finset (V × V)
  missed : Finset (Pair g)
  eligible : Finset (Pair g)
  L : ℝ
  d : ℝ
  e : ℝ
  h : ℕ
  scale : 0 ≤ L
  positive : 0 ≤ e
  tol : 2*e*L + 4 ≤ a*d
  cap : ∀ F ∈ part, F.num R ≤ 2*L
  locate : ∀ F ∈ part, ∀ x ∈ R, F.Active x → x ∈ window
  list : ∀ v ∈ window, ∀ w, g.adj v w → (v,w) ∈ edges
  cover : sparse R part d ⊆ missed ∪ eligible
  install : Plant h eligible (allVisible g window) (fun F => univ.filter F.Active)
  complete : joins g T

namespace Stratum
variable {a : ℝ} {R : Finset V} {T : Finset (V → V → Prop)} (B : Stratum g R a T)

def treeCap : ℝ := 2 * B.edges.card * T.card

def price : ℝ := B.missed.card + B.treeCap *
  (1 / (2:ℝ)^B.h + 4 * exp (-(B.e^2*B.L/4)))

theorem cost_visible : ((allVisible g B.window).card : ℝ) ≤ B.treeCap := by
  have seen : ∀ F ∈ allVisible g B.window, F.visible B.window := by
    let _ := Fintype.ofFinite (Pair g)
    intro F h
    exact (mem_filter.mp h).2
  unfold treeCap
  exact_mod_cast visible_bound _ _ _ _ B.complete B.list seen

theorem cost_cube (U : Finset V) :
    ((family g U B.window B.L).card : ℝ) ≤ B.treeCap := by
  have seen : ∀ F ∈ family g U B.window B.L, F.visible B.window := by
    intro F h
    obtain ⟨_,v,hv,t⟩ := (mem_family U B.L).mp h
    exact ⟨v,(mem_inter.mp hv).2,t⟩
  unfold treeCap
  exact_mod_cast visible_bound _ _ _ _ B.complete B.list seen

theorem cost_sparse : ((sparse R B.part B.d).card : ℝ) ≤
    B.missed.card + B.treeCap * (1 / (2:ℝ)^B.h) := by
  have z : (B.eligible.card : ℝ) * 2^B.h ≤ ((allVisible g B.window).card : ℝ) := by
    exact_mod_cast plant_bound B.install
  have x : ((sparse R B.part B.d).card : ℝ) ≤
      (B.missed.card : ℝ) + B.eligible.card := by
    exact_mod_cast (card_le_card B.cover).trans (card_union_le _ _)
  rw [← mul_div_assoc,mul_one]
  exact x.trans (add_le_add (le_refl _) ((le_div_iff₀ (by positivity)).mpr
    (z.trans B.cost_visible)))

theorem estimate_loss (C : Split g R) (ha : 0 ≤ a) :
    ((exceptional R B.part a).card : ℝ) ≤ B.price := by
  apply (band_cost C B.part B.window ha B.positive B.scale B.tol B.cap B.locate).trans
  have m := mul_le_mul_of_nonneg_right
    (add_le_add (B.cost_cube C.left) (B.cost_cube C.right))
    (exp_pos (-(B.e^2*B.L/4))).le
  unfold price
  linarith [B.cost_sparse]

#print axioms estimate_loss
end Stratum
end
end Contour.Pair
