import UpChebSweepProject
namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

open ProbeCalculus.BProbe Erdos137.Scalar.Frame.Clear
variable {α β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [IsGalois ℚ K] [Profiles] [Fintype σ] [Nonempty σ] [NeZero n]
    {A : Env X} {B : Env Y} (x : State K σ G (n+n)) (D H : ℝ)
    (F : σ → Split K Λ A B b p t) (s : σ) (C : Menu K α β σ G (n+n))
    (v : FinPlace K) (ρ : σ × Fin n → FinPlace K)
    (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (k : ℕ) (j : Λ)

local notation "m₀" => width p n
local notation "lane" => laneBase (m:=fun _ : Fin G => n+n) p t D x.step
local notation "R₀" => ledger p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "S₀" => scales p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "W₀" => factors p x
local notation "f₀" => F s
local notation "Φ₀" => fun u => repack p t ((F s).g u)
local notation "ℓ₀" => fun i => ((F i).program x D 0 0 0).Φ
local notation "G₀" => ((F s).program x D 0 0 0).Ψ
local notation "h₀" => evenDepth n H
local notation "step" => ((Fintype.card σ:ℝ)⁻¹ * (H/2))
local notation "endpoints" => level p t x D (H/2+step)
attribute [local instance] nonempty

set_option linter.unusedSectionVars false
local notation "wd" => (fun _ : Fin G => n+n)
local notation "a₀" => (x.basal p s).history
variable (P : History G σ → Packets K Λ G (n+n) b) (ks : Λ → ℕ) {B₁ top cap : ℝ}
    (m : SweepScale C ks B₁ top cap)


theorem blank_size
    (hweight : ∀ τ (i : Fin n), C.weight τ p (Fin.natAdd n i) = 0)
    (hscale : ∀ τ (i : Fin n), C.scale a₀ τ p (Fin.natAdd n i) = 1)
    (τ : K →+* ℂ) (w : Word (width p n)) :
    size (m:=wd) C.r (C.scale a₀) τ (embed p w) ≤ size C.r S₀ τ w := by
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => (C.scale_pos _ _ _ _).le)
    (fun i _ => ?_)) (C.pos _).le
  by_cases hi : i = p
  · subst i
    simp only [embed,scales,liftAt,dite_true,hscale]
    rw [Menu.scale,hweight,zero_add,Real.one_le_exp_iff]
    exact div_nonneg (C.credit_nonneg _ _ _) (by positivity)
  have he : C.credit a₀ i = C.credit x.history i := by
    funext a
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : C.R.pos u = i
    · simp [Menu.ledger,State.basal,hu,Function.update_of_ne hi]
    simp [hu]
  unfold scales embed
  rw [lift_off p _ _ hi,lift_off p _ _ hi,Menu.scale,Menu.scale,he]

/-- The product decomposition on the blank half is the only extra information
about digits. Its archimedean size estimate comes from the full packet. -/
def digits
    (hf : P a₀ = (F s).packets)
    (r₀ : RawPacket C ks P m a₀)
    (hweight : ∀ τ (i : Fin n), C.weight τ p (Fin.natAdd n i) = 0)
    (hscale : ∀ τ (i : Fin n), C.scale a₀ τ p (Fin.natAdd n i) = 1)
    (Z : Word (width p n) → Type) [∀ w, Fintype (Z w)] [∀ w, Nonempty (Z w)]
    (E : Y ≃ ∀ w, Z w) (z : Fin b → ∀ w, Z w → 𝓞 K)
    (hz : ∀ u w y, datum (m:=m₀) (repack p t ((F s).g u)) w y = z u w (E y w)) :
    Digits p t x F s C where
  box := Z
  perm := fun _ => E
  z := z
  value := hz
  size_le := by
    intro u τ w y
    let a := Classical.arbitrary X
    let Y₀ := Function.update (fun q => Classical.arbitrary (Z q)) w y
    have ho : E (E.symm Y₀) w = y := by rw [E.apply_symm_apply]; exact Function.update_self ..
    have hval := hz u w (E.symm Y₀)
    rw [ho] at hval
    have hu : ∀ y, ‖τ (datum (m:=wd) ((P a₀).Φ u) (embed p w) y : K)‖ ≤
        size (m:=wd) C.r (C.scale a₀) τ (embed p w) / 2 := by
      intro y
      rw [r₀.value]; exact r₀.small u τ _ _
    rw [hf] at hu
    rw [← hval,← blank_datum p t F s u w a]
    exact (hu (a,E.symm Y₀)).trans
      (div_le_div_of_nonneg_right (blank_size p x s C hweight hscale τ w) (by norm_num))

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.digits
