import GeomHermiteArray

/- One integral matrix at the joint output site. All rational
   coefficients are units for the geometric cold price. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset Newton

variable {A X I K : Type} [Field A] [CharZero A] [Field K] [NumberField K]
  [Fintype I] [Finite X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {R : Wired A X ι} {j : K →+* A} (S : Gauss.System j)

def rational : ℚ →+* S.cold.int :=
  (S.arena.emb.comp (algebraMap ℚ A)).codRestrict S.cold.int fun q => by
    rw [PriceAt.mem_int, RingHom.comp_apply, S.cold_emb]
    exact trivAV_le_one _

omit [CharZero A] [Nonempty X] [Finite X] in
theorem marker_cold (w : Option (Var X ι) → ℝ)
    (hw : ∀ i k, 0 ≤ w (some (.inr (i, k))))
    (i : I) (k : Fin (Nat.card X)) : S.arena.eval w (marker i k) ∈ S.cold.int := by
  unfold marker mark
  split
  · rw [map_one]
    exact one_mem _
  · rw [PriceAt.mem_int, Arena.eval_X, S.generic_cold.av_x, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hw i k)

namespace Model
variable (M : Model R)

/-- Only the linear inputs depend on the assignment. They can be any
    integral polynomials in the signals, in particular affine ones. -/
def IntegralAt (w : Option (Var X ι) → ℝ) (f : I → X → S.B) : Prop :=
  S.arena.eval w M.φ ∈ S.cold.int ∧ (∀ i j, S.arena.eval w (M.Z i j) ∈ S.cold.int) ∧
    ∃ Y : I → MvPolynomial I S.cold.int, ∀ x i,
      S.arena.eval w (M.y x i) =
        MvPolynomial.eval₂Hom S.cold.int.subtype (fun j => f j x) (Y i)

set_option maxHeartbeats 800000 in
theorem cold (b : ℕ) (w : Option (Var X ι) → ℝ)
    (hw : ∀ i k, 0 ≤ w (some (.inr (i, k))))
    (H : Plane) (hs : ∀ i, R.trial.site i = H)
    (f : I → X → S.B) (hf : ∀ i x, S.cold.av (f i x) ≤ 1)
    (hint : M.IntegralAt S w f) :
    ((∑ i, Leg.power S.cold.lab (f i)).atSite H).out.Sim S.cold.int
      ((M.coupled b).gears.mapCoeff (S.arena.eval w)) := by
  obtain ⟨hφ, hZ, Y, hY⟩ := hint
  let _ : Algebra ℚ S.cold.int := (rational S).toAlgebra
  let c (u : Poly A X ι) (h : S.arena.eval w u ∈ S.cold.int) : MvPolynomial I S.cold.int :=
    MvPolynomial.C ⟨S.arena.eval w u, h⟩
  let P (k : I → Fin (Nat.card X)) :=
    (∏ i, c _ (marker_cold S w hw i (k i))) * (c _ hφ)^b *
      entry (scalar b) Y (fun i j => c _ (hZ i j)) (degree k)
  refine (M.coupled b).polynomial_sim S.arena S.cold w H hs f hf P ?_
  intro x k
  let σ := MvPolynomial.eval₂Hom S.cold.int.subtype (fun i => f i x)
  have hc (u : Poly A X ι) (h : S.arena.eval w u ∈ S.cold.int) :
      σ (c u h) = S.arena.eval w u := by
    simp [σ, c]
  change S.arena.eval w (M.array b x k) = σ (P k)
  refine (M.evaluated (S.arena.eval w) b x k).trans ?_
  have hy (i) : S.arena.eval w (M.y x i) = σ (Y i) := hY x i
  simp only [P, map_mul, map_prod, hc, map_pow, map_entry, hy, scalar, RingHom.map_rat_algebraMap]

end Model
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Model.cold
