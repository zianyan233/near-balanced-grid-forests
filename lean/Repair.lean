import Extend
import Switch

/-! Plant a switchable site without changing the coloring. Outside the
patch even the forest edges, not just connectivity, are retained. -/
namespace Contour.Pair
noncomputable section
open Relation
open scoped Classical
variable {V : Type*} {g : Board V} (F : Pair g)

def localEdge (K : Set V) (w x y : V) : Prop :=
  x ∈ K ∧ y ∈ K ∧ x ≠ w ∧ y ≠ w ∧ g.adj x y ∧ F.red x = F.red y

def routes (K : Set V) (w : V) : Prop :=
  ∀ x y, g.adj w x → g.adj w y → F.red w = F.red x → F.red w = F.red y →
    ReflTransGen (F.localEdge K w) x y

theorem swing_tree (w p : V) : Acyclic (F.swing w p) := by
  intro W hW
  by_cases hw : w ∈ W
  · exact ⟨w,hw,fun y _ z _ a b =>
      ((F.swing_at w p y).mp a).trans ((F.swing_at w p z).mp b).symm⟩
  obtain ⟨x,hx,t⟩ := F.tree W hW
  have h : ∀ x ∈ W, x ≠ w := by rintro x hx rfl;exact hw hx
  exact ⟨x,hx,fun y hy z hz a b => t y hy z hz
    ((F.away w p (h x hx) (h y hy)).mp a)
    ((F.away w p (h x hx) (h z hz)).mp b)⟩

theorem local_sym (K : Set V) (w : V) : Sym (F.localEdge K w) := by
  rintro x y ⟨hx,hy,ix,iy,a,c⟩
  exact ⟨hy,hx,iy,ix,g.rev a,c.symm⟩

theorem detour {w p : V} {K : Set V} (a : g.adj w p) (r : F.red w = F.red p)
    (h : F.routes K w) :
    F.edge ≤ ReflTransGen (F.swing w p ⊔ F.localEdge K w) := by
  have u : F.localEdge K w ≤ F.swing w p ⊔ F.localEdge K w := le_sup_right
  have e : F.swing w p w p := (F.swing_at w p p).mpr rfl
  intro x y q
  by_cases i : x = w
  · subst x
    exact .head (Or.inl e) (ReflTransGen.mono u _ _ (h p y a (F.legal q) r (F.same q)))
  by_cases j : y = w
  · subst y
    exact .tail (ReflTransGen.mono u _ _ (h x p (F.legal (F.symm q)) a (F.same q).symm r))
      (Or.inl (F.symmetric w p e))
  exact .single (Or.inl ((F.away w p i j).mpr q))

variable [Finite V] [LinearOrder V]
theorem first_exists (w x : V) (a : g.adj w x) :
    ∃ p, F.First w p ∧ F.red p = F.red x := by
  let S := {y | g.adj w y ∧ F.red y = F.red x}
  obtain ⟨p,h,t⟩ := (Set.toFinite S).exists_minimal ⟨x,a,rfl⟩
  change g.adj w p ∧ F.red p = F.red x at h
  exact ⟨p,⟨h.1,fun y hy r => le_of_not_gt fun d =>
    (not_lt_of_ge (t (show y ∈ S from ⟨hy,r.trans h.2⟩) d.le)) d⟩,h.2⟩

structure Planted (K : Set V) (w : V) (G : Pair g) : Prop where
  fixed : G.red = F.red
  site : G.Active w
  exterior : ∀ x y, (x ∉ K ∨ y ∉ K) → (G.edge x y ↔ F.edge x y)

theorem repair {K : Set V} {w v z : V} (hw : w ∈ K)
    (box : ∀ x, g.adj w x → x ∈ K)
    (ha : g.adj w v) (hb : g.adj w z) (hc : F.red w ≠ F.red v)
    (hz : F.red w = F.red z) (h : F.routes K w) :
    ∃ G, F.Planted K w G := by
  obtain ⟨p,fp,rp⟩ := F.first_exists w z hb
  obtain ⟨q,fq,rq⟩ := F.first_exists w v ha
  have r := hz.trans rp.symm
  let S := F.swing w p ⊔ F.localEdge K w
  have sy : Sym S := fun x y u => u.elim
    (fun b => Or.inl (F.symmetric w p b)) (fun b => Or.inr (F.local_sym K w x y b))
  have ok : ∀ x y, S x y → g.adj x y ∧ F.red x = F.red y := by
    rintro x y ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,e⟩)|⟨_,_,_,_,i,j⟩)
    · exact ⟨fp.1,r⟩
    · exact ⟨g.rev fp.1,r.symm⟩
    · exact ⟨F.legal e,F.same e⟩
    · exact ⟨i,j⟩
  obtain ⟨e,incl,safe,rev,ac,span⟩ := extend (F.swing_tree w p)
    (fun _ _ => F.symmetric w p) sy le_sup_left
    (fun x l => g.loop x (ok x x l).1)
  have lift : F.edge ≤ ReflTransGen e := by
    intro x y xy
    have d : ReflTransGen S x y := F.detour fp.1 r h x y xy
    clear xy
    induction d with
    | refl => exact .refl
    | tail _ a ih => exact ih.trans (span _ _ a)
  have t : ∀ x y, F.red x = F.red y → ReflTransGen e x y := by
    intro x y xy
    have d := F.conn xy
    clear xy
    induction d with
    | refl => exact .refl
    | tail _ a ih => exact ih.trans (lift _ _ a)
  let G : Pair g :=
    ⟨F.red,e,F.both,fun {_ _} => rev _ _,fun {x y} k => (ok x y (safe x y k)).1,
      fun {x y} k => (ok x y (safe x y k)).2,fun {_ _} => t _ _,ac⟩
  have leaf : G.Leaf w p := by
    intro y
    constructor
    · intro a
      rcases safe w y a with j|j
      · exact (F.swing_at w p y).mp j
      · exact (j.2.2.1 rfl).elim
    · exact fun j => incl w y ((F.swing_at w p y).mpr j)
  refine ⟨G,rfl,⟨p,q,leaf,fp,fq,?_⟩,?_⟩
  · change F.red q ≠ F.red w
    rw [rq]; exact hc.symm
  intro x y out
  constructor
  · intro d
    rcases safe x y d with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,a⟩)|⟨xk,yk,_⟩
    · exact (out.elim (fun u => u hw) (fun u => u (box _ fp.1))).elim
    · exact (out.elim (fun u => u (box _ fp.1)) (fun u => u hw)).elim
    · exact a
    · exact (out.elim (fun u => u xk) (fun u => u yk)).elim
  intro d
  have i : x ≠ w := by
    rintro rfl
    exact out.elim (fun u => u hw) (fun u => u (box _ (F.legal d)))
  have j : y ≠ w := by
    rintro rfl
    exact out.elim (fun u => u (box _ (g.rev (F.legal d)))) (fun u => u hw)
  exact incl _ _ ((F.away w p i j).mpr d)

#print axioms detour
#print axioms repair
end
end Contour.Pair
