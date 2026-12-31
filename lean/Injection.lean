import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Contour
open Finset

theorem count_code {X Y : Type*} {A : Finset X} {B : Finset Y}
    (code : ∀ x : X, x ∈ A → Y)
    (hv : ∀ x (f : x ∈ A), code x f ∈ B)
    (hi : ∀ x (f : x ∈ A) y (h : y ∈ A), code x f = code y h → x = y) :
    A.card ≤ B.card := by
  let c : ↥A → ↥B := fun x => ⟨code x.1 x.2, hv x.1 x.2⟩
  have i : Function.Injective c := fun x y h =>
    Subtype.ext (hi _ _ _ _ (congrArg Subtype.val h))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective c i

end Contour
