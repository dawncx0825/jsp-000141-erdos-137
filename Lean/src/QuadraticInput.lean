/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/Spectral.lean
under Apache 2.0. The field of the flags, embedding fibres, graph scaling,
jet hypotheses and degree factors are specialized to the quadratic case.
-/
import RelativePsi
import JSP300.Jet
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Beal.Jets.Prism

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Matrix Classical BigOperators

structure Flag (F : Type) [Field F] [NumberField F] where
  mat : Matrix (Fin 2) (Fin 2) (𝓞 F)
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

namespace Flag
variable (f : Flag F)

def scalar := profile f.w f.c f.d f.w_nonneg f.c_nonneg f.d_le

def α (E : Type) [Field E] [Algebra F E] (i : Fin 2) : E :=
  algebraMap F E (f.mat 0 i : F)

def β (E : Type) [Field E] [Algebra F E] (i : Fin 2) : E :=
  algebraMap F E (f.mat 1 i : F)

def cross (z : Fin 2 → E) := f.α E 0 * z 1 - f.α E 1 * z 0
def pivot (z : Fin 2 → E) := z 0 * f.β E 1 - z 1 * f.β E 0
def slope (z : Fin 2 → E) := f.cross z / f.pivot z

def Fits (r : 𝓞 F) (v : FinPlace E) (z : Fin 2 → E) : Prop :=
  f.pivot z ≠ 0 ∧ v.abv (f.slope z) ≤ exp (-f.c) ∧
    ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), (PPlace.ofHom p σ).val = v →
      ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (r : F))) →
        ‖J.D (σ (f.slope z))‖ ≤ exp (-f.d)

def psi := f.scalar.psi band

def fee (σ : E →+* ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i => σ (f.α E i)
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ star a‖ / 2

def Null : Prop := f.w = 0 ∧ f.c = 0 ∧ f.d = 0
end Flag

def Stable (flag : FinPlace E → Flag F) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → E, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

structure Input (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] where
  r : 𝓞 F
  hr : r^2 = 3
  hF : Module.finrank ℚ F = 2
  hk : 2 ≤ Module.finrank F E
  x : Fin 2 → 𝓞 E
  x_ne_zero : x ≠ 0
  rank : ∃ τ : Gal(E/F), (x 0 : E)*τ (x 1) ≠ (x 1 : E)*τ (x 0)
  flag : FinPlace E → Flag F
  fits : ∀ v, (flag v).Fits r v (fun i => x i)
  stable : Stable flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 E)
  slot : Gal(E/F) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : E)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace Input
variable (s : Input F E)

abbrev Rows := Fin s.m ⊕ Fin 2

def D (E : Type) [Field E] [NumberField E] : ℝ := 4*band.len/Module.finrank ℚ E

def Xi (σ : E →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x => σ x
  1 + (exp (-D E):ℂ) • (Tᴴ * T)

def j : ℝ := 𝔼 σ : E →+* ℂ, log ‖(s.Xi σ).det‖ / 2

def S (v : FinPlace E) : ℝ :=
  𝔼 σ : E →+* ℂ, (s.flag v).fee σ (s.Xi σ)

def δ (v : FinPlace E) : ℝ :=
  -log (max (v.abv (s.x 0)) (v.abv (s.x 1)))

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi + 2*band.width*s.δ v - 2*(s.flag v).w*s.S v) ≤
      band.width*(s.j + band.len + D E + log 12 + 4*Score.theta)
end Input

def SpectralInequality : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois ℚ E] [IsTotallyComplex E] [IsGalois F E] (s : Input F E), s.Bound

end Erdos364.Relative
