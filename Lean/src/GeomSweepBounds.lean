import GeomSweepPerm

/- One common bound for the vector and the real phase at a node.
   It depends on the fixed matrix C, independently of the incoming
   covariance, the seed alphabet or any choice of phases. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped Classical
variable {I X : Type} [Fintype I] (N : Node I)

theorem node_bounds (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : State I) (h : Vec I), size p.W ≤ B → size h ≤ B →
      size (N.update p h).W ≤ D ∧ |(N.amplitude p h).re| ≤ D := by
  obtain ⟨ρ,hρ,_,hc⟩ := N.strict.margin
  let d := 3*B/ρ
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨max d (B*(4*B) + (3*B)*d),hd.trans (le_max_left ..),?_⟩
  intro p h hp hh
  have h₀ : size (run p.Z (bar h)) ≤ B :=
    (size_le p.hz _).trans (by rwa [size_bar])
  have h₁ : size (Node.shifted p h) ≤ 3*B := by
    exact (size_add _ _).trans ((add_le_add ((size_add _ _).trans (add_le_add hp hh)) h₀).trans
      (by linarith))
  have h₂ : size (p.W + p.W + h + run p.Z (bar h)) ≤ 4*B :=
    (size_add _ _).trans ((add_le_add ((size_add _ _).trans
      (add_le_add ((size_add _ _).trans (add_le_add hp hp)) hh)) h₀).trans (by linarith))
  have h₃ := (N.solve_bound p.hz hρ hc (Node.shifted p h)).trans
    (div_le_div_of_nonneg_right h₁ hρ.le)
  constructor
  · refine le_max_of_le_left (le_trans ?_ h₃)
    change size (run N.T _) ≤ _
    apply le_of_sq_le_sq _ (size_nonneg _)
    rw [size_sq,size_sq,N.norm_T]
    exact sub_le_self _ (energy_nonneg _)
  refine le_max_of_le_right ?_
  rw [Node.amplitude,Complex.sub_re,pairing_re,pairing_re]
  exact (abs_sub _ _).trans (add_le_add
    ((dot_bound _ _).trans (mul_le_mul (by rwa [size_bar]) h₂ (size_nonneg _) hB))
    ((dot_bound _ _).trans (mul_le_mul h₁ ((size_le N.strict _).trans h₃)
      (size_nonneg _) (by positivity))))

theorem Step.height (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : Type) (s : Step I X), s.N = N → ∀ p x,
      size p.W ≤ B → size (s.h x) ≤ B →
      size (s.value p x).W ≤ D ∧ |(s.correction p x).re| ≤ D := by
  obtain ⟨D,hD,h⟩ := node_bounds N B hB
  refine ⟨D+D,add_nonneg hD hD,?_⟩
  rintro X s rfl p x hp hx
  have hy : size (s.incoming p).W ≤ B := by
    refine le_trans ?_ hp
    apply le_of_sq_le_sq _ (size_nonneg _)
    rw [size_sq,size_sq]
    exact phase_bound s.d s.hd p.W
  obtain ⟨hv,hc⟩ := h (s.incoming p) (s.h x) hy hx
  have hz := (h (.start 0) (s.h x) (by simpa [State.start] using hB) hx).2
  refine ⟨hv.trans (le_add_of_nonneg_right hD),?_⟩
  rw [Step.correction,Complex.sub_re]
  exact (abs_sub _ _).trans (add_le_add hc hz)

theorem vector_envelope {S : Type} (f : S → Vec I)
    (h : ∀ i, ∃ B : ℝ, ∀ s, ‖f s i‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, size (f s) ≤ B := by
  choose b hb using h
  refine ⟨Real.sqrt (∑ i, b i ^2),Real.sqrt_nonneg _,fun s => Real.sqrt_le_sqrt ?_⟩
  rw [energy,dot_bar]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i s) _

theorem run_envelope {S : Type} (L : Op I) (f : S → Vec I)
    (h : ∀ i, ∃ B : ℝ, ∀ s, ‖f s i‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, size (L (f s)) ≤ B := by
  choose b hb using h
  refine vector_envelope _ fun i => ⟨∑ j, ‖asMat L i j‖ * b j,fun s => ?_⟩
  have he : L (f s) i = ∑ j, asMat L i j * f s j :=
    congrArg (fun l : Op I => l (f s) i) (run_mat L).symm
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Step.height
#print axioms Erdos137.Relative.Hermite.run_envelope
