import Batch
import Square

/-! A packing certificate consists of site choices and ordinary geometry
of their patches. The decoding and counting are proved here. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {g : Board V}

structure Packing (A : Finset (Pair g)) (S : Finset V) (h : ℕ) where
  K : V → Set V
  small : ∀ w ∈ S, (univ.filter (fun x => x ∈ K w)).card ≤ 9
  slot : Finset V → Fin (12*h) → V × V
  indexed : ∀ D ⊆ S, D.card = h → ∀ w ∈ D, ∀ x ∈ K w, ∀ y ∈ K w, g.adj x y →
    ∃ i, slot D i = (x,y) ∨ slot D i = (y,x)
  positive : 0 < h
  choices : Pair g → Bits (23*h) → Finset V
  different : ∀ F ∈ A, Function.Injective (choices F)
  window : ∀ F ∈ A, ∀ u, choices F u ⊆ S
  count : ∀ F ∈ A, ∀ u, (choices F u).card = h
  sparse : ∀ F ∈ A, (univ.filter F.Active).card ≤ h
  apart : ∀ F ∈ A, ∀ u, ∀ w ∈ choices F u, ∀ t ∈ choices F u, w ≠ t → w ∉ K t
  localData : ∀ F ∈ A, ∀ u, ∀ t ∈ choices F u,
    ∃ (C : Patch g) (a b : ℤ) (c : Bool), C.core = t ∧ C.square = K t ∧ 2 ≤ a ∧
      F.red C.nose ≠ c ∧
      ∀ i r : ℤ, 0 ≤ i → i ≤ 2 → C.row r →
        |a-i| + |b-r| < a + |b| → F.red (C.point i r) = c

namespace Packing
variable {A : Finset (Pair g)} {S : Finset V} {h : ℕ} (P : Packing A S h)

theorem exists_batch (F : Pair g) (f : F ∈ A) (u : Bits (23*h)) :
    ∃ G, Batch P.K (P.choices F u) F G := by
  refine perform P.K _ F (P.apart F f u) ?_
  intro t ht H e
  obtain ⟨C,a,b,c,r,s,n,d,z⟩ := P.localData F f u t ht
  rw [← s,← r]
  exact C.installation H a b n c (by rw [e];exact d)
    (fun i l j k q p => by rw [e];exact z i l j k q p)

def result (F : Pair g) (u : Bits (23*h)) : Pair g :=
  if f : F ∈ A then (P.exists_batch F f u).choose else F

theorem batch (F : Pair g) (f : F ∈ A) (u : Bits (23*h)) :
    Batch P.K (P.choices F u) F (P.result F u) := by
  rw [result,dite_eq_left f]
  exact (P.exists_batch F f u).choose_spec

def record (F : Pair g) (D : Finset V) (i : Fin (12*h)) : Bool :=
  decide (F.edge (P.slot D i).1 (P.slot D i).2)

theorem retrieve {F G J : Pair g} {D : Finset V} (ds : D ⊆ S) (dh : D.card = h)
    (f : Batch P.K D F J) (e : Batch P.K D G J)
    (r : P.record F D = P.record G D) : F = G := by
  refine identical (fun x => congrFun (f.fixed.symm.trans e.fixed) x) ?_
  intro x y
  by_cases a : g.adj x y
  · by_cases t : ∃ w ∈ D, x ∈ P.K w ∧ y ∈ P.K w
    · obtain ⟨w,hw,xw,yw⟩ := t
      obtain ⟨i,l⟩ := P.indexed D ds dh w hw x xw y yw a
      have ri := congrFun r i
      rcases l with l|l
      · simpa [record,l] using ri
      have b : F.edge y x ↔ G.edge y x := by simpa [record,l] using ri
      exact ⟨fun o => G.symm (b.mp (F.symm o)),fun o => F.symm (b.mpr (G.symm o))⟩
    have outside : ∀ w ∈ D, x ∉ P.K w ∨ y ∉ P.K w := by
      intro w hw
      by_cases i : x ∈ P.K w
      · exact Or.inr fun j => t ⟨w,hw,i,j⟩
      exact Or.inl i
    exact (f.outside x y outside).symm.trans (e.outside x y outside)
  exact iff_of_false (fun b => a (F.legal b)) (fun b => a (G.legal b))

def code : Plant h A (allVisible g S) (fun F => univ.filter F.Active) where
  out := P.result
  sites := P.choices
  old := fun F u => P.record F (P.choices F u)
  legal := by
    intro F f u
    have n : 0 < (P.choices F u).card := (P.count F f u).symm ▸ P.positive
    obtain ⟨w,hw⟩ := card_pos.mp n
    let _ := Fintype.ofFinite (Pair g)
    exact mem_filter.mpr ⟨mem_univ _,w,P.window F f u hw,(P.batch F f u).all w hw⟩
  few := by
    intro F f u
    have t := batch_card _ _ _ _ (P.batch F f u)
      (fun w hw => P.small w (P.window F f u hw)) (by rw [P.count F f u];exact P.sparse F f)
    rwa [P.count F f u] at t
  planted := fun F f u w hw => mem_filter.mpr ⟨mem_univ _,(P.batch F f u).all w hw⟩
  decode := by
    intro F f u G g' v eq sets r
    have e := P.batch G g' v
    rw [← eq,← sets] at e
    rw [← sets] at r
    have z := P.retrieve (P.window F f u) (P.count F f u) (P.batch F f u) e r
    subst G
    exact ⟨rfl,P.different F f sets⟩

include P in
theorem discount : A.card * 2^h ≤ (allVisible g S).card :=
  plant_bound P.code

#print axioms retrieve
#print axioms discount
end Packing
end
end Contour.Pair
