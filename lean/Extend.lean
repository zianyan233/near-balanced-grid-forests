import Pair
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

/-! Extend obligatory forest edges inside a permitted graph. We use an
elementary finite degeneracy argument, including isolated vertices. -/
namespace Contour
open Relation Finset
open scoped Classical
variable {V : Type*} {r s : V → V → Prop}

def Thin (r : V → V → Prop) (W : Set V) (x : V) :=
  ∀ y ∈ W, ∀ z ∈ W, r x y → r x z → y = z

def Acyclic (r : V → V → Prop) :=
  ∀ W : Set V, W.Nonempty → ∃ x ∈ W, Thin r W x

theorem Acyclic.sub (h : Acyclic s) (hr : r ≤ s) : Acyclic r := by
  intro W hw
  obtain ⟨x,hx,t⟩ := h W hw
  exact ⟨x,hx,fun y hy z hz a b => t y hy z hz (hr _ _ a) (hr _ _ b)⟩

theorem Acyclic.except_one (hr : Acyclic r) (sym : ∀ x y, r x y → r y x)
    (loop : ∀ x, ¬ r x x) (W : Finset V) (a : V) (ha : a ∈ W)
    (hb : ∃ b ∈ W, b ≠ a) :
    ∃ x ∈ W, x ≠ a ∧ Thin r (↑W) x := by
  induction W using Finset.strongInductionOn generalizing a with
  | _ W ih =>
    obtain ⟨x,hx,t⟩ := hr (↑W) ⟨a,ha⟩
    by_cases d : x = a
    · subst x
      obtain ⟨b,hb,d⟩ := hb
      by_cases e : ∃ y ∈ W, r a y
      · obtain ⟨y,hy,ey⟩ := e
        have hya : y ≠ a := by rintro rfl;exact loop y ey
        have f : y ∈ W.erase a := mem_erase.mpr ⟨hya,hy⟩
        by_cases f' : ∃ z ∈ W.erase a, z ≠ y
        · obtain ⟨z,hz,n,m⟩ := ih (W.erase a) (erase_ssubset ha) y f f'
          obtain ⟨za,zw⟩ := mem_erase.mp hz
          have q : ¬ r z a := fun h => n (t z zw y hy (sym _ _ h) ey)
          refine ⟨z,zw,za,?_⟩
          intro i hi j hj u v
          have ii : i ≠ a := by rintro rfl;exact q u
          have jj : j ≠ a := by rintro rfl;exact q v
          exact m i (mem_erase.mpr ⟨ii,hi⟩) j (mem_erase.mpr ⟨jj,hj⟩) u v
        refine ⟨y,hy,hya,?_⟩
        have w : ∀ i ∈ W, r y i → i = a := by
          intro i hi ri
          by_contra no
          exact f' ⟨i,mem_erase.mpr ⟨no,hi⟩,by rintro rfl;exact loop i ri⟩
        exact fun i hi j hj u v => (w i hi u).trans (w j hj v).symm
      obtain ⟨z,hz,m⟩ := hr (↑(W.erase a)) ⟨b,mem_erase.mpr ⟨d,hb⟩⟩
      obtain ⟨za,zw⟩ := mem_erase.mp hz
      have q : ¬ r z a := fun h => e ⟨z,zw,sym _ _ h⟩
      refine ⟨z,zw,za,?_⟩
      intro i hi j hj u v
      have ii : i ≠ a := by rintro rfl;exact q u
      have jj : j ≠ a := by rintro rfl;exact q v
      exact m i (mem_erase.mpr ⟨ii,hi⟩) j (mem_erase.mpr ⟨jj,hj⟩) u v
    exact ⟨x,hx,d,t⟩

def addLink (r : V → V → Prop) (a b x y : V) : Prop :=
  r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

variable [Finite V]

theorem Acyclic.insert_link (hr : Acyclic r) (sym : ∀ x y, r x y → r y x)
    (loop : ∀ x, ¬ r x x) (a b : V) (sep : ¬ ReflTransGen r a b) :
    Acyclic (addLink r a b) := by
  intro W hW
  by_cases h : a ∈ W
  · let U : Set V := {x | x ∈ W ∧ ReflTransGen r a x}
    have ha : a ∈ U := ⟨h,.refl⟩
    by_cases other : ∃ y ∈ U, y ≠ a
    · let D := (Set.toFinite U).toFinset
      have hd : (↑D : Set V) = U := Set.Finite.coe_toFinset _
      obtain ⟨x,hx,ne,t⟩ := hr.except_one sym loop D a
        (show a ∈ (↑D : Set V) by rw [hd];exact ha)
        (show ∃ y ∈ (↑D : Set V), y ≠ a by rw [hd];exact other)
      rw [hd] at t
      have xu : x ∈ U := by rw [← hd];exact hx
      have nb : x ≠ b := by rintro rfl;exact sep xu.2
      refine ⟨x,xu.1,?_⟩
      intro i hi j hj e f
      have v : r x i := by simpa [addLink,ne,nb] using e
      have w : r x j := by simpa [addLink,ne,nb] using f
      exact t i ⟨hi,xu.2.tail v⟩ j ⟨hj,xu.2.tail w⟩ v w
    have ab : a ≠ b := by rintro rfl;exact sep .refl
    have single : ∀ i ∈ W, addLink r a b a i → i = b := by
      rintro i hi (p|p|p)
      · exact False.elim (other ⟨i,⟨hi,.single p⟩,by rintro rfl;exact loop i p⟩)
      · exact p.2
      · exact False.elim (ab p.1)
    exact ⟨a,h,fun y hy z hz e f => (single y hy e).trans (single z hz f).symm⟩
  obtain ⟨x,hx,t⟩ := hr W hW
  have stay : ∀ i ∈ W, addLink r a b x i → r x i := by
    rintro i hi (p|p|p)
    · exact p
    · exact False.elim (h (p.1 ▸ hx))
    · exact False.elim (h (p.2 ▸ hi))
  exact ⟨x,hx,fun y hy z hz e f => t y hy z hz (stay y hy e) (stay z hz f)⟩

def Sym (r : V → V → Prop) : Prop := ∀ x y, r x y → r y x

theorem extend (hr : Acyclic r) (sr : Sym r) (hs : Sym s) (rs : r ≤ s)
    (loop : ∀ x, ¬s x x) :
    ∃ e : V → V → Prop, r ≤ e ∧ e ≤ s ∧ Sym e ∧ Acyclic e ∧ s ≤ ReflTransGen e := by
  let W := {e : V → V → Prop | r ≤ e ∧ e ≤ s ∧ Sym e ∧ Acyclic e}
  obtain ⟨e,⟨re,es,se,ae⟩,me⟩ := (Set.toFinite W).exists_maximal
    ⟨r,le_rfl,rs,sr,hr⟩
  refine ⟨e,re,es,se,ae,?_⟩
  intro a b p
  by_contra bad
  have u : e ≤ addLink e a b := fun _ _ h => Or.inl h
  have j : addLink e a b ∈ W := by
    refine ⟨re.trans u,?_,?_,ae.insert_link se
      (fun x h => loop x (es x x h)) a b bad⟩
    · rintro x y (v|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact es _ _ v
      · exact p
      · exact hs _ _ p
    · rintro x y (v|⟨l,m⟩|⟨l,m⟩)
      · exact Or.inl (se _ _ v)
      · exact Or.inr (Or.inr ⟨m,l⟩)
      · exact Or.inr (Or.inl ⟨m,l⟩)
  exact bad (.single (me j u a b (Or.inr (Or.inl ⟨rfl,rfl⟩))))

#print axioms Acyclic.insert_link
#print axioms extend
end Contour
