import UpChebLaw
namespace Erdos137.PrimeSplit
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (Row Box prime_log_pos)
open scoped Classical Topology
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (φ : Gal(E/ℚ)) {t : ℝ} (m : Mesh t)
  (A : ↥m.s → ℕ) (y : Gal(E/F) → E)
  (S : Finset (FinPlace E)) (fl : FinPlace E → Erdos364.Relative.Flag F)
  (d : ℝ) (D : Band)


theorem unique_range {i j : ↥m.s} {p : Nat.Primes}
    (hi : inRange (m.band i) D p) (hj : inRange (m.band j) D p) : i = j := by
  by_contra h
  have ht : D.lo / p.val ≤ D.hi / p.val :=
    div_le_div_of_nonneg_right D.lt.le (by positivity)
  rcases m.separation h with h'|h'
  · exact hi.2.not_ge ((h'.trans hj.1).trans ht)
  · exact hj.2.not_ge ((h'.trans hi.1).trans ht)

theorem std_pole (v : FinPlace E) {x : Row E} (hx : Box.std.Contains v x)
    {z : E} (hz : v.abv z ≤ 1) (a : ℕ) : (resonance v z a).Contains v x := by
  rw [pole_exact]
  refine ⟨(Box.integral_std v hx 0).trans (one_le_exp_iff.mpr ?_),?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le
  rw [sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [map_neg_eq_map,map_mul]
  exact max_le (Box.integral_std v hx 1)
    (mul_le_one₀ hz (v.abv.nonneg _) (Box.integral_std v hx 0))

theorem both_rows (X : Fin 2 → Row E) (h : ∀ i, allowed φ m A y S fl d D (X i))
    {v : FinPlace E} (hv : v ∉ S) :
    (∀ i, Box.std.Contains v (X i)) ∨
    ∃ (g : Gal(E/F)) (j : ↥m.s), frob v = target φ g ∧ inRange (m.band j) D v.resPrime ∧
      v.abv (y g) ≤ 1 ∧ ∀ i, (resonance v (y g) (A j)).Contains v (X i) := by
  by_cases h₀ : ∀ i, Box.std.Contains v (X i)
  · exact Or.inl h₀
  obtain ⟨k,hk⟩ := not_forall.mp h₀
  obtain ⟨g,j,hg,hj,hy,_⟩ := ((h k).2.1 v hv).resolve_left hk
  refine Or.inr ⟨g,j,hg,hj,hy,fun i => ?_⟩
  rcases (h i).2.1 v hv with hx|⟨u,l,hu,hl,_,hx⟩
  · exact std_pole v hx hy _
  have he := target_inj φ (hg.symm.trans hu)
  have hjl := unique_range m D hj hl
  subst u l
  exact hx

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.both_rows
