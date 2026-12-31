import Degree

/-! Horizontal escape of a simple random walk in a wired strip. The
finite-horizon bound uses the harmonic quadratic, with no stopping lemma. -/
namespace Contour.Walk
noncomputable section
variable (k : ℤ) (r : ℝ)

def energy (x y : ℤ) : ℝ := (x:ℝ)^2 + (y:ℝ)*((k:ℝ)-y)

theorem harmonic (x y : ℤ) :
    energy k (x+1) y + energy k (x-1) y +
    energy k x (y+1) + energy k x (y-1) = 4 * energy k x y := by
  unfold energy
  push_cast
  ring

def exitAt : ℕ → ℤ → ℤ → ℝ
  | 0,x,_ => if r^2 ≤ (x:ℝ)^2 then 1 else 0
  | n+1,x,y => if r^2 ≤ (x:ℝ)^2 then 1 else
      if y = 0 ∨ y = k then 0 else
      (exitAt n (x+1) y + exitAt n (x-1) y +
       exitAt n x (y+1) + exitAt n x (y-1)) / 4

theorem barrier (n : ℕ) (x y : ℤ) (hy : 0 ≤ y) (hu : y ≤ k) :
    r^2 * exitAt k r n x y ≤ energy k x y := by
  have h0 : 0 ≤ (y:ℝ)*((k:ℝ)-y) :=
    mul_nonneg (by exact_mod_cast hy) (sub_nonneg.mpr (by exact_mod_cast hu))
  induction n generalizing x y with
  | zero =>
    rw [exitAt]
    split <;> unfold energy <;> nlinarith [sq_nonneg (x:ℝ)]
  | succ n ih =>
    rw [exitAt]
    split
    · unfold energy;nlinarith
    split
    · unfold energy;nlinarith [sq_nonneg (x:ℝ)]
    rename_i active
    have aux : ∀ z : ℤ, 0 ≤ z → z ≤ k → 0 ≤ (z:ℝ)*((k:ℝ)-z) := by
      intro z h t
      exact mul_nonneg (by exact_mod_cast h) (sub_nonneg.mpr (by exact_mod_cast t))
    have u := ih (x+1) y hy hu h0
    have d := ih (x-1) y hy hu h0
    have l := ih x (y+1) (by omega) (by omega) (aux _ (by omega) (by omega))
    have w := ih x (y-1) (by omega) (by omega) (aux _ (by omega) (by omega))
    linarith [harmonic k x y]

theorem escape (n : ℕ) (y : ℤ) (hy : 0 ≤ y) (hu : y ≤ k)
    (b : ℝ) (hb : 0 < b) :
    exitAt k (b/8) n 0 y ≤ 16*(k:ℝ)^2/b^2 := by
  have p := barrier k (b/8) n 0 y hy hu
  simp only [energy,Int.cast_zero] at p
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [sq_nonneg ((k:ℝ)-2*y)]

theorem margin {k b s t : ℝ} (hk : 0 < k) (hb : 1024*k^5 ≤ b)
    (hs : 1/(4*b*k^3) ≤ s) (ht : s ≤ t+32*k^2/b^2) :
    1/(8*b*k^3) ≤ t := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have g : 32*k^2/b^2 ≤ 1/(8*b*k^3) := by
    field_simp
    linarith [show 0 < k^5 by positivity]
  have e : 1/(4*b*k^3) = 2*(1/(8*b*k^3)) := by field_simp;ring
  linarith

#print axioms barrier
#print axioms escape
#print axioms margin
end
end Contour.Walk
