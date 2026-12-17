import ScalarFrameCarryCompact
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K X S : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite S] {A : Env X} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {I J : Type} [Fintype I] [Fintype J] {m n : ℕ} {a : Angle} {H ℓ : ℝ}
    {x : X → I → R} {y : X → J → R}


namespace Compact
open Jets
variable (f : Vec K m →+ (I × J → R)) (hf : Function.Surjective f)
  (hx : A.Typed a.left x) (hy : A.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)

theorem error [Finite R] :
    (stage (RingOfIntegers.basis K) f hf hx hy hh hs).err ≤
      rate (m * (Module.finrank ℚ K : ℝ)) H (Fintype.card (I × J) * log (Nat.card R)) ℓ := by
  let Z := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have h : (Nat.card (Fin m × Z):ℝ) = m * (Module.finrank ℚ K : ℝ) := by
    rw [Nat.card_prod,Nat.card_fin,Nat.cast_mul,← RingOfIntegers.rank,
      Module.finrank_eq_card_basis (RingOfIntegers.basis K),Nat.card_eq_fintype_card]
  rw [← h]
  exact overhead_le a (Nat.cast_nonneg _) hh le_rfl
    (radius_nonneg _ _) (bound (x:=x) (y:=y) f hf) hs

end Compact

structure Model (K : Type) [Field K] (n : ℕ) (δ : 𝓞 K) (R F : Type)
    [CommRing R] [Field F] where
  s : Uniform R F
  r : 𝓞 K →+* R
  pow : s.T^n = r δ
  onto : Function.Surjective (s.reduce.comp r)

namespace Model
variable [NeZero n] {δ : 𝓞 K} (M : Model K n δ R F)

def extraction (N : ℕ) := Polynomial.truncated M.s M.r n N

omit [NumberField K] in
theorem onto_extract (N : ℕ) : Function.Surjective (M.extraction N) :=
  Polynomial.onto M.s M.r δ M.pow M.onto N

omit [NumberField K] in
theorem multiply (N : ℕ) (u w : Vec K n) :
    M.extraction N ((Polynomial.residue n δ).prod u w) =
      M.extraction N u * M.extraction N w :=
  Polynomial.compatible M.s M.r δ M.pow N u w

omit [NumberField K] in
theorem onto_pack (N : ℕ) (U : Type) [Fintype U] :
    Function.Surjective (Bundle.replicate U (M.extraction N)) :=
  Bundle.replicate_onto U _ (M.onto_extract N)

end Model

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
