import ScalarFrameBlockPrice
import ScalarFrameDiagBound

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Erdos137.Up Cold
open scoped Classical BigOperators
noncomputable section
variable {K I J : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ)

def back (σ : K →+* ℂ) : Matrix (I ⊕ Coordinates n J) (FeeIndex I n J) ℂ :=
  ((pureMatrix (-M)).map (σ.comp (algebraMap (𝓞 K) K))).submatrix id (arrange (pureKey I n o))

omit [NumberField K] in
theorem back_ok (σ : K →+* ℂ) : overC (byRow M o) σ * back M o σ = 1 := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  let e := arrange (pureKey I n o)
  have he : pureMatrix M * pureMatrix (-M) = 1 := by
    rw [pureMatrix,pureMatrix,fromBlocks_multiply]
    simp [fromBlocks_one]
  ext i j
  have h := congrArg (fun Q : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 K) => f (Q (e i) (e j))) he
  simpa [overC,byRow,back,Matrix.mul_apply,Matrix.one_apply,f,e,apply_ite] using h

theorem gs_lower (hS : ∀ σ j, 0 < S σ j)
    {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hM : ∀ i (e : K →ₐ[ℚ] ℂ) j, ‖e (M i j:K)‖ ≤ R)
    (hwidth : ∀ σ j, R * (Fintype.card (I ⊕ Coordinates n J) * D) ≤ S σ j)
    (ν : FeeIndex I n J → (K →+* ℂ) → ℝ)
    (hpos : ∀ i σ, 0 < ν i σ)
    (hfront : ∀ σ l, prefixLog M o S σ l =
      ∑ i : Reverse.Before (Fintype.card (I ⊕ Coordinates n J)) l, Real.log (ν i.val σ))
    (i : FeeIndex I n J) (σ : K →+* ℂ) : D ≤ ν i σ := by
  obtain ⟨U,r,_,hd,hp,he,hv⟩ :=
    scaled_gs (byRow M o) (arrange (pureKey I n o)) σ (S σ) (hS σ) (byRow_unit M o)
  have hh : (fun j => ν j σ) = r :=
    unique_lengths (fun j => hpos j σ) hp (fun l => (hfront σ l).symm.trans (hv l))
  rw [show ν i σ = r i from congrFun hh i]
  refine diagonal_bound _ _ U i (back_ok M o σ) (hd i) (S σ) (hS σ) (hp i) hD
    (he i) ?_ (Nat.zero_lt_of_lt i.isLt)
  intro j
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hwidth σ j)
  exact bound_matrix (-M) hR (fun a e b => by simpa using hM a e b) j σ.toRatAlgHom
    (arrange (pureKey I n o) i)

end
end Erdos137.Scalar.Frame.Polar
