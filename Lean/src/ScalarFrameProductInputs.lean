import ScalarFrameBlockSweep

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Cold OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter
open scoped Classical BigOperators
noncomputable section
variable {K X Y : Type} [Field K] [NumberField K] [Fintype X]
    [Fintype Y] [Nonempty Y] {D : X → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem product_inputs (g : X → Y → 𝓞 K) (e : Y ≃ ∀ i, D i) (r : ∀ i, D i → 𝓞 K)
    (hr : ∀ j y, g j y = r j (e y j))
    (S : (K →+* ℂ) → X → ℝ) (hS : ∀ (σ : K →+* ℂ) j z, ‖σ (r j z)‖ ≤ S σ j / 2) :
    ∃ μ : (K →+* ℂ) → X → ℂ,
      (∀ σ : K →+* ℂ, OrthogonalInputs (fun j y => σ (g j y) - μ σ j)) ∧
      (∀ (σ : K →+* ℂ) j, (𝔼 y, ‖σ (g j y) - μ σ j‖ ^ 2) ≤ S σ j ^ 2) := by
  let w (σ : K →+* ℂ) := fun j (z : D j) => σ (r j z)
  let μ (σ : K →+* ℂ) (j : X) := 𝔼 z, w σ j z
  have hh (σ : K →+* ℂ) (j : X) (y : Y) : σ (g j y) - μ σ j = Cold.centered (w σ) j (e y) := by
    rw [hr]; rfl
  refine ⟨μ,?_,?_⟩
  · intro σ i j h
    refine Eq.trans ?_ (centered_orthogonal (w σ) i j h)
    exact Fintype.expect_equiv e _ _ fun y => by simp only [hh]
  intro σ j
  have hv := centered_bound (w σ) (fun i => S σ i / 2) (hS σ) j
  rw [show 2 * (S σ j / 2) = S σ j by ring] at hv
  refine le_trans (le_of_eq ?_) hv
  exact Fintype.expect_equiv e _ _ fun y => by simp only [hh]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

theorem serial_typed {A : Env Y} {T : Sector} (h : ∀ j, A.Typed T (signal Φ j))
    (i : FeeIndex I n J) : A.Typed T (serial M o Φ i) := by
  intro x y e
  rw [serial_expansion,serial_expansion]
  exact congrArg (fun z => (byRow M o *ᵥ z) i) (funext fun j => h j e)

theorem serial_tap {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
    {W : World L} {x : W.Val (fun _ => Y)} {H : ℝ} {k : ℕ}
    (h : ∀ j, W.HasTapMod c H k (fun l w => signal Φ j (x l w)))
    (i : FeeIndex I n J) : W.HasTapMod c H k (fun l w => serial M o Φ i (x l w)) := by
  simp_rw [serial_expansion,Matrix.mulVec,dotProduct]
  exact World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun j l w => byRow M o i j * signal Φ j (x l w))
    (fun j _ => (h j).mul_left _)

end
end Erdos137.Scalar.Frame.Polar
