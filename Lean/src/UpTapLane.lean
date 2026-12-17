import UpTapEmit
import UpTapClear
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

open NeutralSubstitution (cooling denominators)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
    [IsGalois ℚ E] [Profiles] {κ a δ : ℝ} (hk : 0 < κ)
    {D B B₀ : Band} {L : ScaledModel v κ} [L.WindowLaws]
    (Y : Bundle E I A) (N : Test E A)

def sends (v : FinPlace E) (hk : 0 < κ) (a : ℝ) (B : Band)
    (Y : Bundle E I A) (N : Test E A)
    (g : Gal(E/ℚ)) (H : Matrix I I (𝓞 E)) (q : I → ℕ) : Prop :=
  ∀ L : ScaledModel v κ, [L.WindowLaws] →
    ∀ (W : World L.series) (x : W.Val (fun _ => X)), W.Sees (N.read L) x →
    ∀ i, 0 < q i → Feed W Y.cut ⟨g⁻¹,B.scale κ hk⟩ (q i) (a*(Y.top+1))
      (applied H (Y.values x) i)

def receives (v : FinPlace E) (hk : 0 < κ) (a : ℝ)
    (Y : Bundle E I A) (N : Test E A) : Prop :=
  ∀ L : ScaledModel v κ, [L.WindowLaws] →
    ((Y.taps 0).scale a).read L ≤ N.read L

theorem idle {U : Matrix I I E}
    (hn : receives v hk a Y N) (hu : ∀ i k, v.abv (U i k) ≤ 1) :
    Family.point Y σ D U N a L hk := by
  intro W x hx i
  have ht := Read.le_iff.mp (hn L) W x hx
  exact plain σ _ ((Y.scaled_taps hx.assigns a).mp ht) (.inr (hu i))

theorem lane (lower : Jets.Lower E) (hB : B ≤ B₀)
    (hδ : 0 < δ) (hu : v.abv (discr E) = 1)
    (hp : v.resPrime ∈ denominators B D)
    (ha : a = cooling B₀ δ v.resPrime)
    (hn : receives v hk a Y N)
    (g : Gal(E/ℚ)) (H : Matrix I I (𝓞 E)) (q : I → ℕ)
    (hg : frob v = σ * g⁻¹)
    (hq : ∀ i, q i * δ ≤ 2)
    (hs : sends v hk a B Y N g H q)
    {U : Matrix I I E}
    (he : ∃ P : Matrix I I E, U = P * conjugate σ H ∧
      ∀ i k, v.abv (P i k) ≤ exp ((q k:ℝ)*log v.resPrime.val)) :
    Family.point Y σ D U N a L hk := by
  obtain ⟨P,rfl,hP⟩ := he
  intro W x hx i
  have ht := Read.le_iff.mp (hn L) W x hx
  exact generator hk lower hB hu hp hδ Y.pos ha hg (Y.values x) H P q hq
    ((Y.scaled_taps hx.assigns a).mp ht) (hs L W x hx) hP i

end
end Erdos137.Taps
#print axioms Erdos137.Taps.idle
#print axioms Erdos137.Taps.lane
