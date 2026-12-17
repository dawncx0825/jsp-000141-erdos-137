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

set_option maxHeartbeats 1500000 in
theorem prior (hx : Valid B₁ H p.val x) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (htop : D+G*H+H ≤ top) (hf : P a₀ = (F s).packets)
    (r₀ : RawPacket C ks P m a₀) :
    PriorReads p t x D H F s C m.v (ks j) j := by
  have hu₀ := step_le (σ:=σ) H hH
  have hm (w : Word (width p n)) : (endpoints) w ∈ Set.Icc 0 top := by
    have h := lane_bounds p t x hx hD (restore p t w)
    exact ⟨add_nonneg h.1 (add_nonneg (by positivity) hu₀.1),
      (add_le_add h.2 (by linarith only [hu₀.2] : H/2+step ≤ H)).trans htop⟩
  let z := Classical.arbitrary X
  intro κ hκ L u
  constructor
  · intro V y hy i w
    have h := r₀.taps j κ hκ L
    rw [hf] at h
    have hv := h V (fun a b => (z,y a b)) (see_pair p t F s m.v j L V z y hy) u (embed p w)
    simp_rw [blank_datum p t F s] at hv
    exact hv.mono (hm i).2
  intro V y hy i a ha r hr l' hl w hw
  subst l'
  have hn : C.R.pos a ≠ p := by
    intro he
    exact hl.ne (inactive p _ C ((hx.used p).mpr le_rfl) a he r _).symm
  have ho := order_old p x s C hn r w
  have h := r₀.emits j κ hκ L
  rw [hf] at h
  have hv := h V (fun a b => (z,y a b)) (see_pair p t F s m.v j L V z y hy) u
    ((endpoints) i) (hm i) a ha r hr (embed p w) (hl.trans_eq ho)
  simp_rw [blank_datum p t F s,← ho] at hv
  exact hv

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.prior
