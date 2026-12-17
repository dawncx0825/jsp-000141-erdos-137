import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
/- Adapted from OpenAI math d8a83e95, NeutralSubstitution/Star and
   RowRealization (Apache-2.0). Indexing by an arbitrary finite set. -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

structure Cleared (x : I → K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : I → 𝓞 K
  eqn (i : I) : (num i:K) = d*x i

theorem exists_clear (x : I → K) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d,nonZeroDivisors.coe_ne_zero _,n,hn⟩⟩

def clear (x : I → K) : Cleared x := Classical.choice (exists_clear x)

theorem clear_eq (x : I → K) (y : I → 𝓞 K) :
    ((∑ i, (clear x).num i * y i : 𝓞 K) : K) = (clear x).d * ∑ i, x i * y i := by
  simp [Cleared.eqn,mul_sum,mul_assoc]

def realizes (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (x : I → K)
    (y : I → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clear x).d)))
    (fun j ω => ∑ i, (clear x).num i * y i j ω)

variable {y : I → W.Val (fun _ => 𝓞 K)} {x : I → K}
  [L.WindowLaws]

theorem combine {J : Type} [Fintype J] (u : J → W.Val (fun _ => 𝓞 K))
    (a : J → K) (f : J → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hu : ∀ i, L.RealizesProfile W c (f i) (u i))
    (hy : ∀ j ω, ∑ k, x k * y k j ω = ∑ i, a i * u i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t*r + κ*log (v.abv (a i)) ≤ f i r*r) :
    realizes W c D t x y := by
  let d := (clear x).d
  refine ScaledModel.RealizesProfile.linearCombination univ (fun i => d * a i) (fun i _ => hu i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq,hy,mul_sum]
    simp only [d,mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

end
end Erdos137.Taps
#print axioms Erdos137.Taps.combine
