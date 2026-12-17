import UpChebSweepAlign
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

set_option maxHeartbeats 1600000
variable (M Q : σ → Factor K n) (W : WindowPrice.System K) {B₁ : ℝ}

theorem core
    (hx : Valid B₁ H p.val x) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hB : 1 ≤ B₁) (hv : (2*B₁)^(3^(n+n)*Module.finrank ℚ K) < v.resPrime.val)
    (hdisc : v.abv (discr K) = 1)
    (hshort : C.R.envelope.hi ≤ v.resPrime.val * C.R.envelope.lo)
    (hN : 1 ≤ C.N) (hU : U ⊆ C.R.U) (hpos : ∀ a ∈ U, C.R.pos a = p)
    (hq : ∀ a ∈ U, ∀ b' ∈ C.R.slots a, ∀ i, q a b' i ≤ C.N)
    (hb : 0 < b) (hw : 0 < (F s).ω) (hmass : ∀ u, ((F s).c u).J.mass = (F s).ω)
    (hc : ∀ i, (F i).Shared (F s))
    (hblank : ((F s).T j).Pure) (hleft : ∀ i, ((F i).S j).Pure)
    (hM : ∀ i, IsUnit (M i)) (hl : ∀ i, (Q i).IsLowerTriangular)
    (hi : ∀ i, (Q i).det ≠ 0)
    (hd : ∀ i r, Q i r r = (ρ (i,r)).resPrime.val)
    (hu : ∀ i (τ : K →ₐ[ℚ] ℂ) r z, ‖τ ((Q i*M i) r z:K)‖ ≤ B₁)
    (hor : Orbit v ρ k) (hk : k.Coprime v.resPrime.val) (hk₀ : 0 < k)
    (T : Digits p t x F s C)
    (hh : Wide p x C v ρ k) (hp : PriorReads p t x D H F s C v k j)
    (ha : ActiveReads p t x D H F s C v U l q j) :
    (F s).rightPay W x D (H/2+step) j -
      (step * ((n:ℝ)*(C.offset p k + 𝔼 i : Fin n, ∑ τ, C.weight τ p (Fin.natAdd n i))) -
        (𝔼 i, extraBill H (innerPoint n H) (jetRate R₀ C.N U l q M i) (residueRate ρ i))/2 +
        step * n * overhead K) ≤
      (𝔼 i, (F i).frontPay W x D H (M i) (Q i) j)/2 +
      (𝔼 i, (F i).rearPay W x D H (M i) (Q i) j)/2 -
      (𝔼 i, (F i).leftMid W x D H j) := by
  haveI : Nonempty Rows := ⟨⟨fun _ => t,rfl⟩⟩
  have hr₀ : h₀ 0 = H := by simp [evenDepth]
  have hu₀ := step_le (σ:=σ) H hH
  have hmax (w : Word (width p n)) : (endpoints) w ≤ D + G*H + H := by
    unfold level
    exact add_le_add (lane_bounds p t x hx hD _).2 (by linarith only [hu₀.2])
  have hn (w : Word (width p n)) : 0 ≤ level p t x D (H/2) w :=
    add_nonneg (lane_bounds p t x hx hD _).1 (by positivity)
  have hpr : (2*B₁)^(3^n*Module.finrank ℚ K) < v.resPrime.val := by
    have h := prime_le (n:=n) p K hB p
    rw [width_here] at h
    exact h.trans_lt hv
  have hsnd := sound p (fun i : Fin n => Fin.natAdd n i) C x.history x hx hB hH hv hdisc hshort
  have he := program_sweep (v:=v) (B:=B₁) (top:=D+G*H+H)
    W₀ R₀ C.N (F s).c Φ₀ (blank_typed p t (F s)) ((F s).T j) W
    (level p t x D (H/2)) endpoints (F s).ω (lanes p t) lane h₀ G₀
    U l q M Q ℓ₀ (fun i => (F i).S j) ρ (active_typed p t x D F s hc)
    ((F s).program x D 0 0 0).spare hb hw hmass hblank hleft hl hi
    (blank_basis p t x (F s) D) (anti p t) (lane_range p t x hx hH hD)
    (by intro g i; rw [level_lanes,mid,hr₀])
    (by intro g i; rw [level_lanes,mid,hr₀,add_assoc])
    hN (by positivity) hmax hsnd hn (fun i => add_le_add_right
      (le_add_of_nonneg_right hu₀.1) _) (level_anti p t x hx _ _) hk hU
    (fun a ha b' _ i => inactive p _ C ((hx.used p).mpr le_rfl) a (hpos a ha) b' i)
    hor.inj hor.unram hor.split hd hor.fresh hor.prime hM hB
    (fun i r τ z => hu i τ r z) hpr hq hk₀
    (le_max_left 1 _) (le_max_right _ _) C.r S₀ C.pos (scales_pos p _ C _)
    T.perm T.z T.value T.size_le hh
    (fun κ hκ L u => ⟨(hp κ hκ L u).1,(hp κ hκ L u).2,by rw [hr₀]; exact ha κ hκ L u⟩)
  rw [hr₀,blank_cost,bill] at he
  simp_rw [sameProgram p t x D H F s hc M Q] at he
  unfold Split.frontPay Split.rearPay Split.leftMid Split.scale
  simp_rw [fun i => (hc i).tests,fun i => (hc i).mass]
  exact he

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.core
