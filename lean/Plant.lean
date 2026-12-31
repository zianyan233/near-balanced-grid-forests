import Injection
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GroupWithZero.Action.Basic

/-! Many choices of well-spaced patches and little information to undo
each installation. The output-dependent set of labels is counted only
over labels actually present in that output. -/
namespace Contour
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool

variable {X Y V : Type*}

structure Plant (h : ℕ) (A : Finset X) (B : Finset Y) (marks : Y → Finset V) where
  out : X → Bits (23*h) → Y
  sites : X → Bits (23*h) → Finset V
  old : X → Bits (23*h) → Bits (12*h)
  legal : ∀ x ∈ A, ∀ u, out x u ∈ B
  few : ∀ x ∈ A, ∀ u, (marks (out x u)).card ≤ 10*h
  planted : ∀ x ∈ A, ∀ u, sites x u ⊆ marks (out x u)
  decode : ∀ x ∈ A, ∀ u, ∀ y ∈ A, ∀ v, out x u = out y v → sites x u = sites y v →
    old x u = old y v → x = y ∧ u = v

theorem bits (n : ℕ) : (univ : Finset (Bits n)).card = 2^n := by
  simp [Bits]

theorem plant_bound {h : ℕ} {A : Finset X} {B : Finset Y} {marks : Y → Finset V}
    (p : Plant h A B marks) : A.card * 2^h ≤ B.card := by
  classical
  let D := B.filter (fun y => (marks y).card ≤ 10*h)
  let C (y : Y) := (marks y).powerset ×ˢ (univ : Finset (Bits (12*h)))
  have hc : (D.sigma C).card ≤ B.card * 2^(22*h) := by
    rw [card_sigma]
    have e : ∀ y ∈ D, (C y).card ≤ 2^(22*h) := by
      intro y hy
      have t := (mem_filter.mp hy).2
      unfold C
      rw [card_product,card_powerset,bits,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ ∑ _y ∈ D, 2^(22*h) := sum_le_sum e
      _ = D.card * 2^(22*h) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have bound : (A ×ˢ (univ : Finset (Bits (23*h)))).card ≤ (D.sigma C).card := by
    refine count_code (fun z _ => ⟨p.out z.1 z.2,p.sites z.1 z.2,p.old z.1 z.2⟩) ?_ ?_
    · rintro ⟨x,u⟩ f
      have hx : x ∈ A := (mem_product.mp f).1
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨p.legal x hx u,p.few x hx u⟩,
        mem_product.mpr ⟨mem_powerset.mpr (p.planted x hx u),mem_univ _⟩⟩
    · rintro ⟨x,u⟩ f ⟨y,v⟩ g e
      have a := congrArg Sigma.fst e
      have b := congrArg (fun z : Σ _ : Y, Finset V × Bits (12*h) => z.2.1) e
      have c := congrArg (fun z : Σ _ : Y, Finset V × Bits (12*h) => z.2.2) e
      obtain ⟨r,s⟩ := p.decode x (mem_product.mp f).1 u y (mem_product.mp g).1 v a b c
      exact Prod.ext r s
  rw [card_product,bits,show 23*h = h+22*h by omega,pow_add,← mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right (bound.trans hc) (by positivity)

#print axioms plant_bound
end Contour
