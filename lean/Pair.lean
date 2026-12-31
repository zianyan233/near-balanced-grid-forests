import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Relation

/-! Unrooted two-forests. Acyclicity is expressed by the induced-subgraph
degree test. A new leaf can be attached across the cut without changing
any other color or any edge disjoint from its vertex. -/
namespace Contour
open Relation
universe u
variable {V : Type u}

structure Board (V : Type u) where
  adj : V → V → Prop
  rev : ∀ {x y}, adj x y → adj y x
  loop : ∀ x, ¬ adj x x

structure Pair (g : Board V) where
  red : V → Bool
  edge : V → V → Prop
  both : ∀ b, ∃ x, red x = b
  symm : ∀ {x y}, edge x y → edge y x
  legal : ∀ {x y}, edge x y → g.adj x y
  same : ∀ {x y}, edge x y → red x = red y
  conn : ∀ {x y}, red x = red y → ReflTransGen edge x y
  tree : ∀ W : Set V, W.Nonempty → ∃ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
    edge x y → edge x z → y = z

namespace Pair
variable {g : Board V} (F : Pair g) {v p q : V}

@[ext] theorem identical {A B : Pair g} (hr : ∀ x, A.red x = B.red x)
    (he : ∀ x y, A.edge x y ↔ B.edge x y) : A = B := by
  have h1 := funext hr
  have h2 := funext fun x => funext fun y => propext (he x y)
  cases A
  cases B
  simp_all

instance [Finite V] : Finite (Pair g) :=
  Finite.of_injective (fun a => (a.red, a.edge)) (by
    intro a b h
    have r := congrArg Prod.fst h
    have e := congrArg Prod.snd h
    change a.red = b.red at r
    change a.edge = b.edge at e
    exact identical (fun _ => by rw [r]) (fun _ _ => by rw [e]))

def Leaf (v p : V) : Prop := ∀ x, F.edge v x ↔ x = p

def swing (v q x y : V) : Prop :=
  (x = v ∧ y = q) ∨ (y = v ∧ x = q) ∨ (x ≠ v ∧ y ≠ v ∧ F.edge x y)

theorem away (v q : V) {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    F.swing v q x y ↔ F.edge x y := by simp [swing,hx,hy]

theorem swing_at (v q y : V) : F.swing v q v y ↔ y = q := by
  simp only [swing, true_and, ne_eq, not_true_eq_false, false_and, or_false]
  exact ⟨fun h => h.elim id (fun a => a.1.trans a.2), Or.inl⟩

theorem symmetric (v q : V) {x y : V} : F.swing v q x y → F.swing v q y x := by
  rintro (h|h|⟨a,b,e⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨b,a,F.symm e⟩)

variable [DecidableEq V]

def paint (v q x : V) : Bool := if x = v then F.red q else F.red x

theorem back_path (hp : F.Leaf v p) (q : V) {x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (h : F.red x = F.red y) : ReflTransGen (F.swing v q) x y := by
  let r (a : V) := if a = v then p else a
  have aux : ∀ a b, F.edge a b → ReflTransGen (F.swing v q) (r a) (r b) := by
    intro a b e
    by_cases ha : a = v
    · subst a
      have hbp := (hp b).mp e
      subst b
      simp [r]
      exact .refl
    by_cases hb : b = v
    · subst b
      have hap := (hp a).mp (F.symm e)
      subst a
      simp [r]
      exact .refl
    simp only [r, ite_eq_right ha, ite_eq_right hb]
    exact .single ((F.away v q ha hb).mpr e)
  have step : ReflTransGen (F.swing v q) (r x) (r y) :=
    ReflTransGen.lift' r aux x y (F.conn h)
  simpa [r,hx,hy] using step

theorem joined (hp : F.Leaf v p) (hq : g.adj v q) {x y : V}
    (h : F.paint v q x = F.paint v q y) : ReflTransGen (F.swing v q) x y := by
  have hn : q ≠ v := by rintro rfl; exact g.loop q hq
  have e := (F.swing_at v q q).mpr rfl
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · subst y; exact .refl
    exact .head e (F.back_path hp q hn hy (by simpa [paint,hy] using h))
  by_cases hy : y = v
  · subst y
    exact .tail (F.back_path hp q hx hn (by simpa [paint,hx] using h)) (F.symmetric v q e)
  exact F.back_path hp q hx hy (by simpa [paint,hx,hy] using h)

def move (hp : F.Leaf v p) (hq : g.adj v q) : Pair g where
  red := F.paint v q
  edge := F.swing v q
  both := by
    intro b
    obtain ⟨x,h⟩ := F.both b
    by_cases hx : x = v
    · subst x
      have ep := (hp p).mpr rfl
      have hn : p ≠ v := by rintro rfl; exact g.loop p (F.legal ep)
      exact ⟨p,by simpa [paint,hn] using (F.same ep).symm.trans h⟩
    exact ⟨x,by simpa [paint,hx]⟩
  symm := F.symmetric v q
  legal := by
    rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,e⟩)
    · exact hq
    · exact g.rev hq
    · exact F.legal e
  same := by
    rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hx,hy,e⟩)
    · simp [paint]
    · simp [paint]
    · simpa [paint,hx,hy] using F.same e
  conn := F.joined hp hq
  tree := by
    intro W hW
    by_cases hu : v ∈ W
    · exact ⟨v,hu,fun y _ z _ ey ez =>
        ((F.swing_at v q y).mp ey).trans ((F.swing_at v q z).mp ez).symm⟩
    obtain ⟨x,hx,t⟩ := F.tree W hW
    have h : ∀ a ∈ W, a ≠ v := by rintro a ha rfl; exact hu ha
    exact ⟨x,hx,fun y hy z hz e f => t y hy z hz
      ((F.away v q (h x hx) (h y hy)).mp e)
      ((F.away v q (h x hx) (h z hz)).mp f)⟩

theorem new_leaf (hp : F.Leaf v p) (hq : g.adj v q) : (F.move hp hq).Leaf v q :=
  F.swing_at v q

#print axioms Pair.back_path
#print axioms Pair.move
end Pair
end Contour
