import ScalarFrameJetClaim

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear Erdos137.Up
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [NumberField E] [DecidableEq I] [DecidableEq J]
  [Fintype I] [Fintype J] {n : ℕ} [IsGalois ℚ E] {t : ℝ} (m : Mesh t)
  (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)
  (q : Gal(E/ℚ) → ↥m.s → I → ℕ) (N p d : ℕ)

def deductions (b : Gal(E/ℚ) → ↥m.s → FeeIndex I n J → ℕ) (c : Option J) : ℝ :=
  let key := pureKey I n o
  ∑ σ, ∑ x, (∑ i, if key (arrange key i) = o c+1 then (b σ x i:ℝ) else 0) *
    (m.band x).len

theorem deductions_eq (b : Gal(E/ℚ) → ↥m.s → FeeIndex I n J → ℕ)
    (hb : ∀ σ x, Due L o (q σ x) N p d (b σ x)) :
    deductions m o b = pureBeta m N o (coeRows L) q := by
  funext c
  unfold deductions pureBeta
  exact sum_congr rfl fun σ _ => sum_congr rfl fun x _ =>
    congrArg (· * (m.band x).len) (due_sum L o (q σ x) N p d (b σ x) (hb σ x) c)

theorem deductions_exist
    {B : ℝ} (hb : 1 ≤ B) (hL : ∀ i (v : E →ₐ[ℚ] ℂ) j, ‖v (L i j:E)‖ ≤ B)
    (hp : p.Prime) (h : (2*B)^(3^(Fintype.card (I ⊕ Coordinates n J))*finrank ℚ E) < p) :
    ∃ b : Gal(E/ℚ) → ↥m.s → FeeIndex I n J → ℕ, (∀ σ x, Due L o (q σ x) N p d (b σ x)) ∧
      deductions m o b = pureBeta m N o (coeRows L) q := by
  choose b hg using fun σ x => due_exists L o (q σ x) N hb hL hp h d
  exact ⟨b,hg,deductions_eq m L o q N p d b hg⟩

end
end Erdos137.Scalar.Frame.Polar
