import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/- Signed elementary errors only. A common truncation is selected for
the *sum* after the field, all packet data, and the finite mesh have
been fixed. No pointwise or absolute-mean convergence is used. -/
namespace Erdos137.Scalar
open Filter Topology MeasureTheory Submodule
noncomputable section
variable {A X B : Type} (atom : A → X → ℝ)

def signed := span ℝ (Set.range atom)

theorem signed_atom (a : A) : atom a ∈ signed atom := subset_span ⟨a,rfl⟩

theorem signed_repr {f : X → ℝ} (h : f ∈ signed atom) :
    ∃ (s : Finset A) (c : A → ℝ), ∀ x, f x = ∑ i ∈ s, c i * atom i x := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact ⟨c.support,c,fun x => by rw [← hc]; simp [Finsupp.sum,Finset.sum_apply]⟩

variable [MeasurableSpace X] (μ : B → Measure X) (F : Filter B)

theorem signed_mean (hi : ∀ a, ∀ᶠ b in F, Integrable (atom a) (μ b))
    (ht : ∀ a, Tendsto (fun b => ∫ x, atom a x ∂μ b) F (𝓝 0))
    {f : X → ℝ} (h : f ∈ signed atom) :
    (∀ᶠ b in F, Integrable f (μ b)) ∧
      Tendsto (fun b => ∫ x, f x ∂μ b) F (𝓝 0) := by
  unfold signed at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨hi a,ht a⟩
  | zero => simp; exact tendsto_const_nhds
  | add x y _ _ hx hy =>
    constructor
    · filter_upwards [hx.1,hy.1] with b hb hc
      exact hb.add hc
    · apply (show Tendsto _ _ (𝓝 (0:ℝ)) by
        simpa only [add_zero] using hx.2.add hy.2).congr'
      filter_upwards [hx.1,hy.1] with b hb hc
      exact (integral_add hb hc).symm
  | smul c x _ hx =>
    constructor
    · filter_upwards [hx.1] with b hb
      exact hb.smul c
    · simpa only [Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_zero] using hx.2.const_mul c

theorem common_cutoff [F.NeBot] [∀ b, IsProbabilityMeasure (μ b)]
    (hi : ∀ a, ∀ᶠ b in F, Integrable (atom a) (μ b))
    (ht : ∀ a, Tendsto (fun b => ∫ x, atom a x ∂μ b) F (𝓝 0))
    {f : X → ℝ} (h : f ∈ signed atom) {ε : ℝ} (he : 0 < ε)
    {P : X → Prop} (hp : ∀ᶠ b in F, ∀ᵐ x ∂μ b, P x) :
    ∃ x, P x ∧ f x < ε := by
  obtain ⟨hs,hlim⟩ := signed_mean atom μ F hi ht h
  obtain ⟨b,hb,hsmall,hp'⟩ := (hs.and ((hlim.eventually (gt_mem_nhds he)).and hp)).exists
  by_contra! hf
  have hh : ∀ᵐ x ∂μ b, ε ≤ f x := hp'.mono (fun x hx => hf x hx)
  have hle := integral_mono_ae (integrable_const ε) hb hh
  exact not_lt_of_ge (by simpa using hle : ε ≤ ∫ x, f x ∂μ b) hsmall

end
end Erdos137.Scalar
