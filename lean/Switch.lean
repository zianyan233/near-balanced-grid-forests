import Pair

/-! Two designated parents per vertex when both colors are present.
The choice of parent within each color uses a fixed vertex order. -/
namespace Contour.Pair
noncomputable section
open scoped Classical
variable {V : Type*} [LinearOrder V] {g : Board V} (F : Pair g)

def First (v p : V) : Prop :=
  g.adj v p ∧ ∀ y, g.adj v y → F.red y = F.red p → p ≤ y

def Active (v : V) : Prop :=
  ∃ p q, F.Leaf v p ∧ F.First v p ∧ F.First v q ∧ F.red q ≠ F.red v

structure Switch (v : V) (G : Pair g) : Prop where
  before : F.Active v
  after : G.Active v
  changed : G.red v ≠ F.red v
  unpainted : ∀ x, x ≠ v → G.red x = F.red x
  untouched : ∀ x y, x ≠ v → y ≠ v → (G.edge x y ↔ F.edge x y)

variable {F G H : Pair g} {v w p : V}

theorem First.swap (h : F.First w p) (e : ∀ x, g.adj w x → G.red x = F.red x) :
    G.First w p := by
  refine ⟨h.1,fun y hy r => h.2 y hy ?_⟩
  rw [← e y hy,← e p h.1,r]

theorem available (h : F.Active v) : ∃ G, F.Switch v G := by
  obtain ⟨p,q,hp,a,b,d⟩ := h
  let G := F.move hp b.1
  have r : ∀ x, x ≠ v → G.red x = F.red x := by
    intro x hx
    change F.paint v q x = _
    simp [paint,hx]
  have t : ∀ x, g.adj v x → G.red x = F.red x := by
    intro x hx
    exact r x (by rintro rfl; exact g.loop x hx)
  have s : G.red v = F.red q := by change F.paint v q v = _; simp [paint]
  refine ⟨G,⟨p,q,hp,a,b,d⟩,⟨q,p,F.new_leaf hp b.1,b.swap t,a.swap t,?_⟩,
    by rw [s]; exact d,r,fun x y hx hy => F.away v q hx hy⟩
  rw [t p a.1,s,← F.same ((hp p).mpr rfl)]
  exact Ne.symm d

namespace Switch
theorem reverse (a : F.Switch v G) : G.Switch v F :=
  ⟨a.after,a.before,a.changed.symm,fun x hx => (a.unpainted x hx).symm,
    fun x y hx hy => (a.untouched x y hx hy).symm⟩

theorem unique (a : F.Switch v G) (b : F.Switch v H) : G = H := by
  have he : ∀ x, G.red x = H.red x := by
    intro x
    by_cases h : x = v
    · subst x
      have f := a.changed
      have n := b.changed
      cases e : F.red v <;> cases i : G.red v <;> cases j : H.red v <;>
        simp_all only [Bool.false_eq_true,Bool.true_eq_false,ne_eq,not_true_eq_false]
    rw [a.unpainted x h,b.unpainted x h]
  obtain ⟨p,_,hp,r,_⟩ := a.after
  obtain ⟨q,_,hq,s,_⟩ := b.after
  have eq : G.red q = G.red p := by
    rw [← G.same ((hp p).mpr rfl),he q,he v,← H.same ((hq q).mpr rfl)]
  have pe : p = q := le_antisymm (r.2 q s.1 eq)
    (s.2 p r.1 (by rw [← he p,← he q,eq]))
  subst q
  refine identical he ?_
  intro x y
  by_cases hx : x = v
  · subst x; exact (hp y).trans (hq y).symm
  by_cases hy : y = v
  · subst y
    exact ⟨fun f => H.symm ((hq x).mpr ((hp x).mp (G.symm f))),
      fun f => G.symm ((hp x).mpr ((hq x).mp (H.symm f)))⟩
  exact (a.untouched x y hx hy).trans (b.untouched x y hx hy).symm

theorem distant (a : F.Switch v G) (hw : w ≠ v) (hn : ¬g.adj w v)
    (h : F.Active w) : G.Active w := by
  obtain ⟨p,q,hp,r,s,d⟩ := h
  have t : ∀ x, g.adj w x → G.red x = F.red x :=
    fun x hx => a.unpainted x (by rintro rfl; exact hn hx)
  refine ⟨p,q,?_,r.swap t,s.swap t,by rw [t q s.1,a.unpainted w hw];exact d⟩
  intro x
  by_cases hx : x = v
  · subst x
    exact iff_of_false (fun f => hn (G.legal f)) (by rintro rfl;exact hn r.1)
  exact (a.untouched w x hw hx).trans (hp x)
end Switch

def toggle (F : Pair g) (v : V) : Pair g :=
  if h : F.Active v then (available h).choose else F

theorem switched (h : F.Active v) : F.Switch v (F.toggle v) := by
  rw [toggle,dite_eq_left h]
  exact (available h).choose_spec

theorem idle (h : ¬ F.Active v) : F.toggle v = F := by
  rw [toggle,dite_eq_right h]

theorem twice (F : Pair g) (v : V) : (F.toggle v).toggle v = F := by
  by_cases h : F.Active v
  · exact (switched (switched h).after).unique (switched h).reverse
  rw [idle h,idle h]

theorem local_action (F : Pair g) {v w : V} (hw : w ≠ v) (hn : ¬g.adj w v) :
    ((F.toggle v).Active w ↔ F.Active w) ∧ (F.toggle v).red w = F.red w := by
  by_cases h : F.Active v
  · exact ⟨⟨(switched h).reverse.distant hw hn,(switched h).distant hw hn⟩,
      (switched h).unpainted w hw⟩
  rw [idle h];simp

#print axioms available
#print axioms twice
#print axioms local_action
end
end Contour.Pair
