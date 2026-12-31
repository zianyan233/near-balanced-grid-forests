import Tail
import Injection

/-! Encoding by a spanning tree with a distinguished ordered edge.
The set T of allowed tree relations is explicit; the estimate uses
only inclusion of the joins in this set. -/
namespace Contour.Pair
noncomputable section
open Finset Relation
open scoped Classical
variable {V : Type*} {g : Board V} (F : Pair g)

def joinAt (v w x y : V) : Prop :=
  F.edge x y ∨ (x = v ∧ y = w) ∨ (y = v ∧ x = w)

theorem along {x y : V} (t : ReflTransGen F.edge x y) : F.red x = F.red y := by
  induction t with
  | refl => rfl
  | tail _ r h => exact h.trans (F.same r)

theorem recover {G : Pair g} {v w : V} (a : F.red v ≠ F.red w)
    (b : G.red v ≠ G.red w) (r : F.red v = G.red v)
    (j : F.joinAt v w = G.joinAt v w) : F = G := by
  have e : F.edge = G.edge := by
    funext x y
    have t := congrFun (congrFun j x) y
    apply propext
    constructor
    · intro h
      have p : G.joinAt v w x y := t ▸ Or.inl h
      rcases p with p | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact p
      · exact False.elim (a (F.same h))
      · exact False.elim (a (F.same h).symm)
    · intro h
      have p : F.joinAt v w x y := t.symm ▸ Or.inl h
      rcases p with p | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact p
      · exact False.elim (b (G.same h))
      · exact False.elim (b (G.same h).symm)
  refine identical ?_ (by rw [e];simp)
  intro x
  have q : F.red x = F.red v ↔ G.red x = G.red v := by
    constructor
    · intro u;apply G.along;rw [← e];exact F.conn u
    · intro u;apply F.along;rw [e];exact G.conn u
  rw [r] at q
  cases i : G.red v <;> cases k : F.red x <;> cases m : G.red x <;>
    simp [i,k,m] at q ⊢

def joins (g : Board V) (T : Finset (V → V → Prop)) : Prop :=
  ∀ (F : Pair g) v w, g.adj v w → F.red v ≠ F.red w → F.joinAt v w ∈ T

theorem encoding (A : Finset (Pair g)) (D : Finset (V × V)) (T : Finset (V → V → Prop))
    (ht : joins g T)
    (h : ∀ F ∈ A, ∃ p ∈ D, g.adj p.1 p.2 ∧ F.red p.1 ≠ F.red p.2) :
    A.card ≤ 2 * D.card * T.card := by
  let p (F : Pair g) (f : F ∈ A) := (h F f).choose
  have hp : ∀ F (f : F ∈ A), p F f ∈ D ∧
      g.adj (p F f).1 (p F f).2 ∧ F.red (p F f).1 ≠ F.red (p F f).2 :=
    fun F f => (h F f).choose_spec
  let code (F : Pair g) (f : F ∈ A) :=
    ((F.red (p F f).1,p F f),F.joinAt (p F f).1 (p F f).2)
  have bound : A.card ≤ (((univ : Finset Bool) ×ˢ D) ×ˢ T).card := by
    refine count_code code ?_ ?_
    · intro F f
      obtain ⟨d,u,v⟩ := hp F f
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,d⟩,ht F _ _ u v⟩
    · intro F f G hG z
      simp only [code,Prod.mk.injEq] at z
      obtain ⟨⟨u,v⟩,w⟩ := z
      rw [v] at u w
      have t := (hp F f).2.2
      rw [v] at t
      exact F.recover t (hp G hG).2.2 u w
  simpa only [card_product,card_univ,Fintype.card_bool] using bound

variable [LinearOrder V]
theorem visible_bound (A : Finset (Pair g)) (S : Finset V) (D : Finset (V × V))
    (T : Finset (V → V → Prop)) (ht : joins g T)
    (hd : ∀ v ∈ S, ∀ w, g.adj v w → (v,w) ∈ D)
    (hw : ∀ F ∈ A, F.visible S) : A.card ≤ 2 * D.card * T.card := by
  refine encoding A D T ht ?_
  intro F f
  obtain ⟨v,hv,_,w,_,_,h,t⟩ := hw F f
  exact ⟨(v,w),hd v hv w h.1,h.1,t.symm⟩

#print axioms recover
#print axioms visible_bound
end
end Contour.Pair
