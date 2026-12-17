import PriceUniform
import PricePlaces

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open Erdos364.Stability Erdos137.Relative OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M p : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)

def equal (P : Ideal (𝓞 E)) (p : ℕ) (ϖ : 𝓞 E) (f : Gal(E/ℚ) → ℝ) (g : Gal(E/ℚ)) :=
  log p * (∑ σ : inertia P, (multiplicity P (Ideal.span {σ.val • ϖ - ϖ}) : ℝ) *
    (f g - f (σ.val * g))) / (Nat.card (inertia P):ℝ)

include hm hg hu in
theorem equal_M (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M:ℤ)})]
    (f : ℕ → ℝ) (g : Gal(E/ℚ)) :
    equal P M (hζ.toInteger - 1) (fun t => f (expo hζ t)) g =
    ∑ i ∈ tags M, diagonal M i (expo hζ g) * f i := by
  have he (σ : inertia P) :
      (multiplicity P (Ideal.span {σ.val • (hζ.toInteger - 1) - (hζ.toInteger - 1)}) : ℝ) *
        (f (expo hζ g) - f (expo hζ (σ.val * g))) =
        (f (expo hζ g) - f (expo hζ (σ.val * g))) := by
    by_cases hs : σ = 1
    · simp [hs]
    · rw [inertia_diff hζ hm P hg hu σ hs,Nat.cast_one,one_mul]
  have ht : expo hζ g ∈ tags M := (tag hζ hm g).property
  have hs := inertia_sum hζ hm P hg hu 1 g f
  simp only [one_mul] at hs
  simp only [equal,he,sum_sub_distrib,hs,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    inertia_card_M hζ hm P hg hu,Nat.cast_sub hm.one_lt.le,Nat.cast_one,diagonal,mul_assoc,
    sub_mul,ite_mul,one_mul,zero_mul,← mul_sum,sum_ite_eq',ht,ite_true]
  have h : (M:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne_one)
  field_simp
  <;> ring

include hm in
theorem equal_other (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    [Finite (𝓞 E ⧸ P)] (hp : p.Prime) (hne : p ≠ M) (ϖ : 𝓞 E)
    (f : ℕ → ℝ) (g : Gal(E/ℚ)) :
    equal P p ϖ (fun t => f (expo hζ t)) g = 0 := by
  have h (σ : inertia P) : expo hζ (σ.val * g) = expo hζ g := by
    simpa only [pow_zero,one_mul,Nat.mod_eq_of_lt (bounds hζ hm.one_lt g).2]
      using frob_label hζ hm P hp hne 0 σ g
  simp [equal,h]

def localParam (v : FinitePlace E) : 𝓞 E :=
  if prime v = M then hζ.toInteger - 1 else (place v).intValuation_exists_uniformizer.choose

include hm hg hu in
theorem localParam_spec (v : FinitePlace E) :
    (place v).intValuation (localParam hζ v) = WithZero.exp (-1) := by
  unfold localParam
  split
  next h =>
    have hv : v ∈ above E M := by rw [← h]; exact prime_above v
    let _ := lies_above hm hv
    have hz : hζ.toInteger - 1 ≠ 0 := sub_ne_zero.mpr
      (hζ.toInteger_isPrimitiveRoot.ne_one hm.one_lt)
    rw [(place v).intValuation_eq_exp_neg_multiplicity hz,
      uniformizer hζ hm (place v).asIdeal hg hu,Nat.cast_one]
  next => exact (place v).intValuation_exists_uniformizer.choose_spec

def localDiag (a X : ℝ) (S T : Actual E) (v : FinitePlace E) :=
  ∑ g, equal (place v).asIdeal (prime v) (localParam hζ v)
    (fun t => contact a X (T g).eval (S t).eval 1) g

include hm hg hu ha hx in
theorem localDiag_project (F : Rows) (T : Actual E) (v : FinitePlace E) :
    localDiag hζ a X (lift hζ F) T v =
      if v ∈ above E M then size hζ * linked a X M 1 (diagonal M) (project hζ T) F else 0 := by
  by_cases hv : v ∈ above E M
  · let _ := lies_above hm hv
    have he := prime_unique (prime_prime v) hm (prime_above v) hv
    rw [ite_eq_left hv,← linked_left hζ hm ha hx]
    simp only [localDiag,localParam,he,ite_true,lift]
    exact sum_congr rfl fun g _ => equal_M hζ hm hg hu _ (fun i => contact a X (T g).eval (F i).eval 1) g
  · let _ := lies_above (prime_prime v) (prime_above v)
    let _ := finite_at v
    have he : prime v ≠ M := fun h => hv (h ▸ prime_above v)
    rw [ite_eq_right hv,localDiag]
    exact sum_eq_zero fun g _ => equal_other hζ hm _ (prime_prime v) he _
      (fun i => contact a X (T g).eval (F i).eval 1) g

end
end Erdos137.Price
#print axioms Erdos137.Price.localDiag_project
#print axioms Erdos137.Price.localParam_spec
