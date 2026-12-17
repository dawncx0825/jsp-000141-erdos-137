import ScalarFrameRebate

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section

variable {E I : Type} {n : ℕ} [Field E] [NumberField E]
  (T : (Fin n → E) ≃ₗ[E] (I → E)) (R : Fin n → I → 𝓞 E)
  (hT : ∀ i, T (Pi.single i (1:E)) = liftRows (algebraMap (𝓞 E) E) (R i))


variable [Fintype I] [IsGalois ℚ E]
  (S : ℕ → Set (I → 𝓞 E)) (N : ℕ) (i : Fin n)

def pivotSum :=
  ∑ k ∈ Finset.range N, ((finrank E (↥(fieldSpan (S (k+1)) ⊓
    fieldSpan (initial R (i.val+1)))):ℝ) -
      finrank E (↥(fieldSpan (S (k+1)) ⊓ fieldSpan (initial R i.val))))

omit [Fintype I] [IsGalois ℚ E] in
include hT in
theorem pivot_sum_eq :
    pivotSum R S N i = (peak (fun k => coefficient T (S k)) N i : ℝ) := by
  unfold pivotSum
  simp_rw [← ordered_dim T R hT]
  exact peak_sum (fun k => coefficient T (S k)) N i

omit [Fintype I] [IsGalois ℚ E] [NumberField E] in
theorem coeff_anti (hs : Antitone S) : Antitone (fun k => coefficient T (S k)) :=
  fun _ _ h => Submodule.comap_mono (Submodule.span_mono (Set.image_mono (hs h)))

include hT in
theorem jet_reduction (hs : Antitone S)
    {B : ℝ} (hb : 1 ≤ B)
    (hu : ∀ x ∈ S 1 ∪ Set.range R, ∀ (v : E →ₐ[ℚ] ℂ) j, ‖v (x j:E)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (h : (2*B)^(3^(Fintype.card I)*finrank ℚ E) < p) (L : ℕ) :
    ∃ k ≤ N, pivotSum R S N i = k ∧
      (0 < k → ∃ x ∈ span (𝓞 E) (S k ∪ initial R i.val),
        ∃ z : I → 𝓞 E, R i = x + (p:𝓞 E)^L • z) := by
  let V := fun k => coefficient T (S k)
  let k := peak V N i
  have ha := peak_iff V N i (coeff_anti T S hs)
  refine ⟨k,?_,pivot_sum_eq T R hT S N i,?_⟩
  · exact le_of_not_gt fun hn => (lt_irrefl N) (((ha N).mp hn).1)
  intro hk
  have hm : pivot (V k) i := by
    have ht := ((ha (k-1)).mp (show k-1 < k by omega)).2
    rwa [Nat.sub_add_cancel hk] at ht
  have hu' : S k ∪ initial R i.val ⊆ S 1 ∪ Set.range R := by
    rintro x (hx|⟨j,_,rfl⟩)
    · exact Or.inl (hs hk hx)
    exact Or.inr ⟨j,rfl⟩
  exact Clear.reduce _ _ (row_available T R hT _ i hm) hb
    (fun x hx => hu x (hu' hx)) hp h L

end
end Erdos137.Scalar.Frame.Polar
