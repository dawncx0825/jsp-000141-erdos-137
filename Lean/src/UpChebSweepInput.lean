import UpChebSweepSound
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

def noise (N : ℕ) :=
  max 1 (ModO.repConstant (RingOfIntegers.basis K) *
    (v.resPrime.val^N * orbitMod ρ : ℕ))

/-- The blank input is a product of independent digits indexed by the
half-word, with the same prior at every candidate. -/
structure Digits where
  box : Word (width p n) → Type
  [finite : ∀ w, Fintype (box w)]
  [inh : ∀ w, Nonempty (box w)]
  perm : Fin b → Y ≃ ∀ w, box w
  z : Fin b → ∀ w, box w → 𝓞 K
  value : ∀ u w y, datum (m:=m₀) (repack p t ((F s).g u)) w y = z u w (perm u y w)
  size_le : ∀ u (τ : K →+* ℂ) w y, ‖τ (z u w y)‖ ≤ size C.r S₀ τ w / 2

attribute [instance] Digits.finite Digits.inh

def Wide := ∀ τ w, noise v ρ C.N * k ≤ size C.r (lengthAt W₀ S₀) τ w

def PriorReads :=
  ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ u : Fin b,
  (∀ W : World L.series, ∀ y, W.Sees (((f₀).T j).read L) y →
    ∀ i, ∀ w, W.HasTapMod ((f₀).c u) ((endpoints) i) k
      (fun a z => datum (m:=m₀) (repack p t ((f₀).g u)) w (y a z))) ∧
  (∀ W : World L.series, ∀ y, W.Sees (((f₀).T j).read L) y → ∀ i,
    ∀ a ∈ (R₀).U, ∀ b' ∈ (R₀).slots a, ∀ r, 0 < (R₀).q a b' r →
    ∀ w : Word (width p n), w ((R₀).pos a) = r →
    Cold.Emits L W ((R₀).τ a b') ((f₀).c u).J
      (Cold.physical v.resPrime ((R₀).shift a) ((R₀).D a b'))
      ((R₀).q a b' r) ((endpoints) i)
      (fun y₁ z => datum (m:=m₀) (repack p t ((f₀).g u)) w (y y₁ z)))

def ActiveReads :=
  ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ u : Fin b,
    ∀ g : Rows, ∀ a ∈ U, ∀ b' ∈ (R₀).slots a, ∀ W : World L.series,
    ∀ y, W.Sees (((F (l a)).S j).read L) y → ∀ i, 0 < q a b' i →
    Cold.Emits L W ((R₀).τ a b') ((f₀).c u).J
      (Cold.physical v.resPrime ((R₀).shift a) ((R₀).D a b'))
      (q a b' i) (lane g + H) (fun y₁ z => (ℓ₀) (l a) (u,g) (basis i) (y y₁ z))

/-- The additional primes are distinct split places and coprime to the tested prefix. -/
structure Orbit : Prop where
  inj : Function.Injective (fun i => (ρ i).resPrime.val)
  unram : ∀ i, (ρ i).e = 1
  split : ∀ i, (ρ i).f = 1
  fresh : ∀ i, v.resPrime.val.Coprime (ρ i).resPrime.val
  prime : ∀ i, k.Coprime (ρ i).resPrime.val

end
end Erdos137.Calibration.Edge.Half

