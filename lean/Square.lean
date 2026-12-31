import Repair
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Abs

/-! Translate the nearest outside vertex to (0,0), and turn the axis so
the center has first coordinate a ≥ 2. These are local charts: a missing
top or bottom row is allowed. -/
namespace Contour
open Relation
variable {V : Type*} {g : Board V}

structure Patch (g : Board V) where
  point : ℤ → ℤ → V
  row : ℤ → Prop
  middle : row 0
  narrow : ∀ h, row h → h = -1 ∨ h = 0 ∨ h = 1
  left : g.adj (point 1 0) (point 0 0)
  right : g.adj (point 1 0) (point 2 0)
  list : ∀ x, g.adj (point 1 0) x →
    x = point 0 0 ∨ x = point 2 0 ∨ ∃ h, row h ∧ h ≠ 0 ∧ x = point 1 h
  turn : ∀ h, row h → h ≠ 0 →
    g.adj (point 1 h) (point 2 h) ∧ g.adj (point 2 h) (point 2 0) ∧
    point 2 h ≠ point 1 0

namespace Patch
variable (C : Patch g)
def square : Set V :=
  {x | ∃ i h : ℤ, 0 ≤ i ∧ i ≤ 2 ∧ C.row h ∧ x = C.point i h}
def core := C.point 1 0
def rear := C.point 2 0
def nose := C.point 0 0

theorem member (i h : ℤ) (hi : 0 ≤ i) (hj : i ≤ 2) (hh : C.row h) :
    C.point i h ∈ C.square := ⟨i,h,hi,hj,hh,rfl⟩

theorem box : ∀ x, g.adj C.core x → x ∈ C.square := by
  intro x hx
  rcases C.list x hx with rfl|rfl|⟨h,r,_,rfl⟩
  · exact C.member 0 0 (by decide) (by decide) C.middle
  · exact C.member 2 0 (by decide) (by decide) C.middle
  · exact C.member 1 h (by decide) (by decide) r

theorem bypass {F : Pair g} (d : F.red C.core ≠ F.red C.nose)
    (z : ∀ h, C.row h → F.red (C.point 2 h) = F.red C.core)
    {x : V} (hx : g.adj C.core x) (e : F.red C.core = F.red x) :
    ReflTransGen (F.localEdge C.square C.core) x C.rear := by
  have u : x ≠ C.core := by rintro rfl; exact g.loop _ hx
  have v : C.rear ≠ C.core := by
    have l : g.adj C.core C.rear := C.right
    intro a;rw [a] at l;exact g.loop _ l
  rcases C.list x hx with rfl|rfl|⟨h,r,n,rfl⟩
  · exact False.elim (d e)
  · exact .refl
  obtain ⟨s,t,b⟩ := C.turn h r n
  have p := C.member 2 h (by decide) (by decide) r
  have j := C.member 2 0 (by decide) (by decide) C.middle
  exact .head ⟨C.box _ hx,p,u,b,s,e.symm.trans (z h r).symm⟩
    (.single ⟨p,j,b,v,t,(z h r).trans (z 0 C.middle).symm⟩)

variable [Finite V] [LinearOrder V]

theorem installation (F : Pair g) (a b : ℤ) (ha : 2 ≤ a) (color : Bool)
    (opposite : F.red C.nose ≠ color)
    (nearest : ∀ i h : ℤ, 0 ≤ i → i ≤ 2 → C.row h →
      |a-i| + |b-h| < a + |b| → F.red (C.point i h) = color) :
    ∃ G, F.Planted C.square C.core G := by
  have w : F.red C.core = color := nearest 1 0 (by decide) (by decide) C.middle
    (by rw [sub_zero,abs_of_nonneg (show 0 ≤ a-1 by omega)];omega)
  have n : F.red C.core ≠ F.red C.nose := by rw [w];exact opposite.symm
  have z : ∀ h, C.row h → F.red (C.point 2 h) = F.red C.core := by
    intro h t
    rw [w]
    refine nearest 2 h (by decide) (by decide) t ?_
    rw [abs_of_nonneg (show 0 ≤ a-2 by omega)]
    have e := abs_sub b h
    have hb : |h| ≤ 1 := by
      rcases C.narrow h t with rfl|rfl|rfl <;> decide
    omega
  apply F.repair (C.member 1 0 (by decide) (by decide) C.middle)
    C.box C.left C.right n (z 0 C.middle).symm
  intro x y hx hy ex ey
  have p := C.bypass n z hx ex
  have q := C.bypass n z hy ey
  have r : ReflTransGen (F.localEdge C.square C.core) C.rear y := by
    let _ : Std.Symm (F.localEdge C.square C.core) := ⟨F.local_sym C.square C.core⟩
    exact ReflTransGen.stdSymm.symm _ _ q
  exact p.trans r

#print axioms bypass
#print axioms installation
end Patch
end Contour
