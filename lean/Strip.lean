import Stratum
/-! A packet of cut-length strata pays for every preserved test at once.
Overlaps in the packet are harmless. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}

def total (g : Board V) (m : ℕ) := mass (fun _ : Pair g => True) m

omit [LinearOrder V] in
theorem mass_le_total (P : Pair g → Prop) (m : ℕ) : mass P m ≤ total g m := by
  have i : layer P m ⊆ layer (fun _ : Pair g => True) m :=
    fun F h => (in_layer _ m).mpr ⟨trivial,((in_layer _ m).mp h).2⟩
  unfold total mass
  exact_mod_cast card_le_card i

structure Strip (g : Board V) (R : Finset V) (m J : ℕ) (a : ℝ) where
  trees : Finset (V → V → Prop)
  split : Split g R
  degree : bounded g R
  nn : 0 ≤ a
  bins : ℕ → Finset ℕ
  box : ∀ j, (i : ℕ) → i ∈ bins j → Stratum g R a trees
  cover : ∀ j ≤ J, ∀ F : Pair g, F.volume = m+j →
    ∃ i, ∃ hi : i ∈ bins j, F ∈ (box j i hi).part
  budget : ∀ j ≤ J, (∑ i ∈ (bins j).attach, (box j i.1 i.2).price) ≤ a * total g m

namespace Strip
variable {R : Finset V} {m J : ℕ} {a : ℝ} (U : Strip g R m J a) (P : Pair g → Prop)
include U

theorem layer_loss {j : ℕ} (hj : j ≤ J) : loss R P (m+j) a ≤ a * total g m := by
  let E (i : ↥(U.bins j)) := exceptional R (U.box j i.1 i.2).part a
  have sub : exceptional R (layer P (m+j)) a ⊆ (U.bins j).attach.biUnion E := by
    intro F hF
    obtain ⟨h,t⟩ := mem_filter.mp hF
    obtain ⟨i,f,y⟩ := U.cover j hj F ((in_layer _ _).mp h).2
    exact mem_biUnion.mpr ⟨⟨i,f⟩,mem_attach _ _,mem_filter.mpr ⟨y,t⟩⟩
  apply le_trans _ (U.budget j hj)
  have b := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ i ∈ (U.bins j).attach, ((E i).card : ℝ) := by
      unfold loss
      exact_mod_cast b
    _ ≤ _ := sum_le_sum fun i _ => (U.box j i.1 i.2).estimate_loss U.split U.nn

theorem one_level (s : stable R P) {j : ℕ} (hj : j+1 ≤ J) :
    |mass P (m+(j+1)) - mass P (m+j)| ≤
      a * (mass P (m+j) + mass P (m+(j+1))) + 2*a*total g m := by
  have h := adjacent R P (m+j) s U.nn U.degree
  rw [Nat.add_assoc] at h
  linarith [U.layer_loss P (Nat.le_of_succ_le hj),U.layer_loss P hj]

#print axioms layer_loss
#print axioms one_level
end Strip
end
end Contour.Pair
