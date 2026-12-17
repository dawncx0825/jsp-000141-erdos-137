import PriceLeafPool
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open Erdos137.Relative.Joint
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] {t : ℝ} (m : Mesh t) (W : I → Actual E)
  (c : I → ℝ) (hc : ∀ i, 0 < c i)

include hm hg hu hP in
theorem leaf_all (hkn : ∀ i σ, knots 1 t (W i σ) ⊆ m.s)
    (hbit : ∀ i σ u, 0 < u → (W i σ).eval u = 0 ∨ (W i σ).eval u = 1)
    (hz : ∀ i σ u, 0 < u → u < 1 → (W i σ).eval u = 0) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ {κ : ℝ} (hk : 0 < κ) (H : ℝ), u ≤ H →
    ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {b : ℕ}
      {ω : I → ℝ} (C : ∀ i, Current E A b (ω i)),
      WarmUB v κ (leafPool m W c hc hk C H) 0
        (∑ i, ω i * b * ((packet hζ 1 t (W i)).B * H - atPlace hζ 1 t (W i) v.mathlib / c i)) := by
  choose u hp h using fun i => leaf_cost hζ hm hg hu v hP m (W i) (hkn i) (hbit i) (hz i)
  have hn (i) (_ : i ∈ univ) := div_nonneg (hp i) (hc i).le
  refine ⟨_,sum_nonneg hn,?_⟩
  intro κ hk H hH X _ _ A b ω C
  have he (i) : u i ≤ c i * H :=
    (div_le_iff₀' (hc i)).mp ((single_le_sum hn (mem_univ i)).trans hH)
  have hh := WarmUB.sum (S:=univ) (fun i _ => WarmUB.sum (S:=univ)
    (fun j _ => h i hk (hc i) H (he i) ((C i).typed j)))
  simp only [Current.mass,sum_const_zero,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  simp only [leafPool,mul_assoc,mul_left_comm, mul_comm] at hh ⊢
  exact hh
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_all
