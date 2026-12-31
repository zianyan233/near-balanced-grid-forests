import Repair
import Stratum

/-! Simultaneous installations. The active sites need not have been
inactive originally. Remote sites keep both their parent and priority. -/
namespace Contour.Pair
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V}
  (K : V → Set V) (D : Finset V) (F G : Pair g)

structure Batch : Prop where
  fixed : G.red = F.red
  all : ∀ w ∈ D, G.Active w
  outside : ∀ x y, (∀ w ∈ D, x ∉ K w ∨ y ∉ K w) → (G.edge x y ↔ F.edge x y)

theorem retain {F G : Pair g} {w : V} (r : G.red = F.red)
    (edge : ∀ y, G.edge w y ↔ F.edge w y) (a : F.Active w) :
    G.Active w := by
  obtain ⟨p,q,hp,t,u,d⟩ := a
  refine ⟨p,q,fun y => (edge y).trans (hp y),?_,?_,by rw [r];exact d⟩
  · exact t.swap fun _ _ => congrFun r _
  · exact u.swap fun _ _ => congrFun r _

theorem perform
    (sep : ∀ w ∈ D, ∀ t ∈ D, w ≠ t → w ∉ K t)
    (run : ∀ t ∈ D, ∀ H : Pair g, H.red = F.red → ∃ J, H.Planted (K t) t J) :
    ∃ G, Batch K D F G := by
  induction D using Finset.induction_on with
  | empty => exact ⟨F,rfl,by simp,fun _ _ _ => Iff.rfl⟩
  | @insert t D ht ih =>
    have s : ∀ w ∈ D, ∀ u ∈ D, w ≠ u → w ∉ K u :=
      fun w hw u hu => sep w (mem_insert_of_mem hw) u (mem_insert_of_mem hu)
    obtain ⟨H,h⟩ := ih s (fun u hu => run u (mem_insert_of_mem hu))
    obtain ⟨J,j⟩ := run t (mem_insert_self _ _) H h.fixed
    refine ⟨J,j.fixed.trans h.fixed,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|wD
      · exact j.site
      have wt : w ≠ t := by rintro rfl;exact ht wD
      exact retain j.fixed (fun y =>
        j.exterior w y (Or.inl (sep w hw t (mem_insert_self _ _) wt))) (h.all w wD)
    · intro x y o
      exact (j.exterior x y (o t (mem_insert_self _ _))).trans
        (h.outside x y fun w hw => o w (mem_insert_of_mem hw))

variable [Fintype V]

theorem batch_card (b : Batch K D F G)
    (size : ∀ w ∈ D, (univ.filter (fun x => x ∈ K w)).card ≤ 9)
    (h : (univ.filter F.Active).card ≤ D.card) :
    (univ.filter G.Active).card ≤ 10 * D.card := by
  let U (w : V) := univ.filter (fun x => x ∈ K w)
  have sub : univ.filter G.Active ⊆ univ.filter F.Active ∪ D.biUnion U := by
    intro x hx
    by_cases p : x ∈ D.biUnion U
    · exact mem_union_right _ p
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply retain b.fixed.symm _ (mem_filter.mp hx).2
    intro y
    apply (b.outside x y ?_).symm
    intro w hw
    exact Or.inl fun xw => p (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,xw⟩⟩)
  have q : (D.biUnion U).card ≤ 9*D.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _w ∈ D, 9 := sum_le_sum size
      _ = _ := by simp [Nat.mul_comm]
  have t := (card_le_card sub).trans (card_union_le _ _)
  omega

#print axioms perform
#print axioms batch_card
end
end Contour.Pair
